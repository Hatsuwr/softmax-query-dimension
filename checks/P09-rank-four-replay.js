console.log(JSON.stringify((function(){
// P09 exact positive affine full-mask fixture, dependency-free JS.
function assert(b,m="assert"){if(!b)throw Error(m)}
const n=128,d=64,dv=64,r=4;
const K2=Array.from({length:n},(_,i)=>Array.from({length:d},(_,j)=>j===(i>>1)?(i%2?-1:1):0));
const V2=Array.from({length:n},(_,i)=>Array.from({length:dv},(_,c)=>(i>>1)===(c>>4)?(i%2?0:2):1));
const p=[];
for(let j=0;j<d;j++){
 assert(K2.reduce((s,k)=>s+k[j],0)===0,"mean K");
 for(let l=0;l<d;l++)assert(K2.reduce((s,k)=>s+k[j]*k[l],0)===(j===l?2:0),"scatter");
}
for(let c=0;c<dv;c++){
 const v=V2.map(x=>x[c]);assert(v.reduce((a,b)=>a+b,0)===n,"mean V");
 assert(Math.min(...v)===0&&Math.max(...v)===2,"original range");
 for(let j=0;j<d;j++)assert(K2.reduce((s,k,i)=>s+k[j]*v[i],0)===(j===(c>>4)?2:0),"covariance");
}
for(let i=0;i<n;i++)assert(K2[i].reduce((s,k)=>s+k*k,0)===1&&K2[i].every((k,j)=>k===-K2[i^1][j]),"norm/pair");
const raw=new ArrayBuffer(4*n*(d+dv));const rw=new DataView(raw);let offset=0;
for(const rows of [K2,V2])for(const row of rows)for(const x of row){rw.setFloat32(offset,x/2,true);offset+=4}
assert(offset===65536);
let off=0;for(const rows of [K2,V2])for(const row of rows)for(const x of row){assert(rw.getFloat32(off,true)===x/2);off+=4}
const header=[0x50303941,1,d,dv,r,n,4,708];const means=Array(dv).fill(.5),L=Array.from({length:r*d},(_,i)=>+(Math.floor(i/d)===i%d)),B=Array.from({length:dv*r},(_,i)=>i%r===(Math.floor(i/r)>>4)?1/256:0),mins=Array(dv).fill(0),maxs=Array(dv).fill(1),certs=[1,.5,1/256,0];
const payload=[...means,...L,...B,...mins,...maxs,...certs];assert(payload.length===708);
const packet=new ArrayBuffer(4*(header.length+payload.length));const w=new DataView(packet);offset=0;
for(const x of header){w.setUint32(offset,x,true);offset+=4}for(const x of payload){w.setFloat32(offset,x,true);offset+=4}
assert(offset===2864&&packet.byteLength===2864);
off=0;for(const x of header){assert(w.getUint32(off,true)===x);off+=4}const decoded=[];for(const x of payload){const z=w.getFloat32(off,true);assert(z===x,"packet exact");decoded.push(z);off+=4}
const dm=decoded.slice(0,64),dl=decoded.slice(64,320),db=decoded.slice(320,576);
for(let c=0;c<dv;c++){assert(dm[c]===.5);for(let j=0;j<d;j++){let z=0;for(let h=0;h<r;h++)z+=db[c*r+h]*dl[h*d+j];assert(z===(j===(c>>4)?1/256:0),"rank map")}}
function less(a,b,c,d){return BigInt(a)*BigInt(d)<BigInt(c)*BigInt(b)}
// Exact rational geometric cosh bound 1/8 * 1/(1-1/48) =6/47;
// all query ||q||<=1 gives tau≤3/1504 hence tau/(1+tau)≤3/1507.
assert(less(3,1507,1,500));const fpN=3n*(1n<<24n)+1507n,fpD=1507n*(1n<<24n);assert(fpN*500n<fpD,"F32 rounding budget");
// At q=±e_j, output contrast about .5 has lower bound 47/12056>1/500,
// so even an arbitrary query-independent constant fails at least one.
assert(less(1,500,47,12056));
function qguard(q){ // exact dyadic F32 norm gate; nonfinite and non-F32 reject.
 if(!Array.isArray(q)||q.length!==d)return false;const f=new DataView(new ArrayBuffer(4));let norm=0n;for(const x of q){if(!Number.isFinite(x)||Math.fround(x)!==x)return false;f.setFloat32(0,x,true);let b=f.getUint32(0,true),e=(b>>>23)&255,m=b&0x7fffff;if(e===255)return false;let a=e?BigInt(m|0x800000)<<BigInt(e-1):BigInt(m);norm+=a*a;}return norm<=(1n<<298n);
}
const eq=j=>Array.from({length:d},(_,i)=>+(i===j));const qtests=[eq(0),eq(0).map(x=>-x),eq(63),Array(d).fill(1/8),eq(0).map(x=>2*x),Array(d).fill(1/4),eq(63).map(x=>2*x)];
const want=[true,true,true,true,false,false,false];let guards=[];for(let i=0;i<qtests.length;i++){let x=qguard(qtests[i]);assert(x===want[i],"radius guard");guards.push(x);if(x)for(let c=0;c<dv;c++){let j=c>>4;let y=Math.fround(Math.fround(qtests[i][j]/256)+.5);assert(y>=0&&y<=1,"range");}}
return {n,d,dv,r,raw_bytes:raw.byteLength,packet_bytes:packet.byteLength,checked_key_scatter:d*d,checked_value_covariance:d*dv,guard_results:guards,exact_error:"3/1507 + 2^-24 < 1/500",constant_lower:"47/12056 > 1/500",scope:"uniform full mask, guarded actual dyadic queries; no raw fallback stored"};
})(),null,2));
