"use strict";
const assert=(v,m="assert")=>{if(!v)throw Error(m)};
const n=128,d=64,dv=64,r=3, F=Math.fround, dbuf=new DataView(new ArrayBuffer(4));
function intval(x){ // x exactly finite F32, in units 2^-149
  if(!Number.isFinite(x)||F(x)!==x)throw Error("not finite F32");
  dbuf.setFloat32(0,x,true);
  const b=dbuf.getUint32(0,true), e=(b>>>23)&255, m=b&0x7fffff;
  const a=e?BigInt(m|0x800000)<<BigInt(e-1):BigInt(m);
  return b>>>31?-a:a;
}
const scale=1n<<149n;
function guard(q){if(!Array.isArray(q)||q.length!==d)return false;try{let n=0n;for(let i=0;i<d;i++){if(!Object.hasOwn(q,i))return false;n+=intval(q[i])**2n}return n<=scale**2n}catch{return false}}
const axes=Array.from({length:d},(_,j)=>Array.from({length:d},(_,i)=>+(i===j)));
const K2=Array.from({length:n},(_,i)=>axes[i>>1].map(x=>(i%2?-1:1)*x)),
 V2=Array.from({length:n},(_,i)=>Array.from({length:dv},(_,c)=>(i>>1)===(c>>4)?(i%2?0:2):1));
const raw=new ArrayBuffer(n*(d+dv)*4), rw=new DataView(raw);
let off=0; for(const rows of [K2,V2])for(const row of rows)for(const x of row){rw.setFloat32(off,x/2,true);off+=4}
const K=[],V=[];
off=0;for(const rows of [K,V])for(let i=0;i<n;i++){rows.push(Array.from({length:d},()=>{const x=rw.getFloat32(off,true);off+=4;return x}))}
for(let i=0;i<n;i++){for(let j=0;j<d;j++)assert(K[i][j]===K2[i][j]/2&&K[i][j]===-K[i^1][j]);for(let c=0;c<dv;c++)assert(V[i][c]===V2[i][c]/2)}
for(let j=0;j<d;j++){assert(K.reduce((a,k)=>a+k[j],0)===0);for(let l=0;l<d;l++)assert(K.reduce((a,k)=>a+k[j]*k[l],0)===(j===l?.5:0))}
for(let c=0;c<dv;c++){const v=V.map(z=>z[c]);assert(v.reduce((a,x)=>a+x,0)===n/2&&Math.min(...v)===0&&Math.max(...v)===1);for(let j=0;j<d;j++)assert(K.reduce((a,k,i)=>a+k[j]*v[i],0)===(j===(c>>4)?.5:0))}
const header=[0x50303933,1,d,dv,r,n,4,580], means=Array(dv).fill(.5),
  L=Array.from({length:r*d},(_,i)=>i%d===Math.floor(i/d)?1:i%d===3?-1:0),
  B=Array.from({length:dv*r},(_,i)=>(4*+(i%r===(Math.floor(i/r)>>4))-1)/1024),
  mins=Array(dv).fill(0),maxs=Array(dv).fill(1),cert=[1,651,327680,2**-22],
  payload=[...means,...L,...B,...mins,...maxs,...cert];
const packet=new ArrayBuffer(4*(header.length+payload.length)),w=new DataView(packet);off=0;
for(const x of header){w.setUint32(off,x,true);off+=4}for(const x of payload){w.setFloat32(off,x,true);off+=4}
function parse(p){assert(p.byteLength===2352,"size");let off=0;const w=new DataView(p);
 for(const x of header){assert(w.getUint32(off,true)===x,"header");off+=4}
 const v=payload.map(x=>{const y=w.getFloat32(off,true);off+=4;assert(x===y,"fixture field");return y});
 assert(off===p.byteLength);return {m:v.slice(0,64),L:v.slice(64,256),B:v.slice(256,448),min:v.slice(448,512),max:v.slice(512,576),cert:v.slice(576)};
}
const z=parse(packet);assert(raw.byteLength===65536&&packet.byteLength===2352);
for(let c=0;c<dv;c++)for(let j=0;j<d;j++){let a=0;for(let h=0;h<r;h++)a+=z.B[c*r+h]*z.L[h*d+j];assert(a===(j<4?(4*+(j===(c>>4))-1)/1024:0))}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
function compress(q){assert(guard(q),"radius/non-F32");
 return Array.from({length:r},(_,i)=>F(dot(z.L.slice(i*d,(i+1)*d),q)));
}
function decode(u){assert(u.length===r);return Array.from({length:dv},(_,c)=>{
 let a=0;for(let h=0;h<r;h++)a=F(a+F(z.B[c*r+h]*u[h]));
 return Math.min(z.max[c],Math.max(z.min[c],F(z.m[c]+a)));
})}
function dense(q){const exp=K.map(k=>Math.exp(dot(k,q))),sum=exp.reduce((a,x)=>a+x,0);return Array.from({length:dv},(_,c)=>V.reduce((a,v,i)=>a+v[c]*exp[i],0)/sum)}
function analytic(q){const D=2*q.reduce((s,x)=>s+Math.cosh(x/2),0);return Array.from({length:dv},(_,c)=>.5+Math.sinh(q[c>>4]/2)/D)}
const budgetNum=651n*(1n<<22n)+327680n,budgetDen=327680n*(1n<<22n);assert(budgetNum*500n<budgetDen);
// Exact lower proof checks: 3*(11/20)^2<1 and (11/20)/(2*130)>1/500.
assert(3*121<400&&11*500>40*130);
// Rounding proof: u err <=2^-23, product err <=2^-30, each sum err <=2^-29, final <=2^-24.
// multiplier max 3/1024; scale common denominator 2^33:
assert(3n*(3n+8n)+3n*16n+512n < (1n<<11n));
let maxErr=0, maxDenseAnalytic=0,maxArithmetic=0,worst=null,num=0,arithChecks=0;
function test(q){assert(guard(q),"test rejected");const u=compress(q),o=decode(u),f=dense(q),g=analytic(q),sum=q.slice(0,4).reduce((a,x)=>a+intval(x),0n);
 for(let c=0;c<dv;c++){
 const realNum=512n*scale+4n*intval(q[c>>4])-sum, diff=1024n*intval(o[c])-realNum;
 assert((diff<0n?-diff:diff)<=(1n<<137n),"exact dyadic readout >2^-22");arithChecks++;
 const ar=Math.abs(Number(diff)/2**159);maxArithmetic=Math.max(maxArithmetic,ar);
 const e=Math.abs(o[c]-f[c]);if(e>maxErr){maxErr=e;worst={q:q.slice(0,4),c}}
 maxDenseAnalytic=Math.max(maxDenseAnalytic,Math.abs(f[c]-g[c]));
 assert(e<1/500&&Math.abs(f[c]-g[c])<2e-14);
 }num++;
}
test(Array(d).fill(0)); for(const e of axes)for(const s of [-1,1])test(e.map(x=>s*x));
for(let mask=0;mask<16;mask++)test(Array.from({length:d},(_,j)=>j<4?((mask>>j)&1?.5:-.5):0));
const fit=q=>{q=q.map(F);while(!guard(q))q=q.map(x=>F(x*(1-2**-22)));return q};
for(let h=0;h<4;h++)for(let i=0;i<=512;i++){
 const a=i/512,b=Math.sqrt((1-a*a)/3);
 for(const s of [-1,1])test(fit(Array.from({length:d},(_,j)=>j===h?s*a:j<4?s*b:0)));
}
let state=0x19968009;
function rand(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state/2**32}
for(let i=0;i<512;i++){
 let q=Array.from({length:d},()=>2*rand()-1),norm=Math.sqrt(dot(q,q));
 test(fit(q.map(x=>x/norm*(i%3===0?rand():1))));
}
test(Array.from({length:d},(_,j)=>j===0?2**-149:0));
test(Array.from({length:d},(_,j)=>j===0?.5:j===3?2**-149:0));
const negatives=[axes[0].map(x=>2*x),Array(d).fill(.25),[...axes[0].slice(0,-1),NaN],axes[0].slice(1),Array(d).fill(.1),Array(d).fill(Infinity),Array(d),Array(d).fill(null)];
for(const q of negatives){assert(!guard(q));let ok=false;try{compress(q)}catch{ok=true}assert(ok)}
const bad=[packet.slice(0,-4),packet.slice(0),packet.slice(0),packet.slice(0)];
new DataView(bad[1]).setUint32(0,0,true);new DataView(bad[2]).setFloat32(32,NaN,true);new DataView(bad[3]).setFloat32(32+4*64,0,true);
for(const p of bad){let rejected=false;try{parse(p)}catch{rejected=true}assert(rejected)}
require("fs").writeFileSync("P09-three.packet",Buffer.from(packet));require("fs").writeFileSync("P09-three.raw",Buffer.from(raw));
console.log(JSON.stringify({n,d,dv,original_covariance_rank:4,readout_dimension:3,raw_bytes:raw.byteLength,packet_bytes:packet.byteLength,old_rank4_packet_bytes:2864,source_scatter_checks:d*d,source_covariance_checks:d*dv,projection_checks:d*dv,queries:num,arithChecks,negative_guards:negatives.length,malformed_packets:bad.length,maxErr,maxDenseAnalytic,maxArithmetic,worst,uniform_exact_bound:"651/327680 + 2^-22 < 1/500",scope:"original fixed fixture; one full mask; finite F32 query radius<=1; no fallback or arbitrary masks; dense FP64 diagnostics, exact source/arith/analytic all-ball proof"},null,2));
