# Individual softmax calls · measurement replay

The two attention studies share one input panel. The query paper uses the first panel for the full-mask, prefix and exception tests. The cache paper compares storage at the 1/4 and 3/4 starts in each book. Its separate Gram screens use the 1/2 and 3/4 starts. Both repositories include the same replay kit. Do not count the two copies as independent experiments. The fractions in the output specify the starting token position within each book. The protocol in Protocol.md was fixed before the three-quarter run. Its SHA-256 digest is 10fa7c64ecdfa5e7b6a3c9b94199c8b8c76ed126a74f473a53ca02982c93adba.

## Inputs

Use a directory called INPUTS in the commands below or substitute its actual path. The 15 entries in inputs.json give exact local names, source links, sizes and SHA-256 checksums. Separately obtain the files under the applicable terms. The scripts read local data only. They include no source text, token sequences, weights or recorded model activations.

Each model directory contains config.json, tokenizer.json and model.safetensors. The two TinyStories weight revisions differ from the configuration revisions.

| Directory | Configuration and tokenizer | Model weights |
| --- | --- | --- |
| stories-8M | [8612e3b1](https://huggingface.co/roneneldan/TinyStories-8M/tree/8612e3b15c66ffa94eaa6ee0de5c96edd2d630af) | [435099cc](https://huggingface.co/roneneldan/TinyStories-8M/tree/435099cc6e9c4796044ca31cfa66081c9629b01f) |
| stories-28M | [52dabea9](https://huggingface.co/roneneldan/TinyStories-28M/tree/52dabea9997faf578489d619249616926e54ed18) | [c6fa5b4c](https://huggingface.co/roneneldan/TinyStories-28M/tree/c6fa5b4c94fd98814f2ceafd4e22c536fe750e28) |
| distilgpt2 | [2290a626](https://huggingface.co/distilbert/distilgpt2/tree/2290a62682d06624634c1f46a6ad5be0f47f38aa) | Same revision |

Use original UTF-8 text files including their headers, with original line endings. In public-texts name the files pg11.txt, pg55.txt, pg1661.txt, pg35.txt, pg1342.txt and pg36.txt. Book order in Project Gutenberg is [11](https://www.gutenberg.org/ebooks/11) · [55](https://www.gutenberg.org/ebooks/55) · [1661](https://www.gutenberg.org/ebooks/1661) · [35](https://www.gutenberg.org/ebooks/35) · [1342](https://www.gutenberg.org/ebooks/1342) · [36](https://www.gutenberg.org/ebooks/36). These sources can change. A newer copy with a different digest is a different input. Do not bypass the hash test to compare against the reported values.

## Main run

Tested on Windows x64 with Python 3.12.10 and the versions in requirements.txt. In an isolated environment install these dependencies, then run with assertions enabled.

    python -m pip install -r requirements.txt
    python -B reproduce.py INPUTS --report observed.json
    python -I -B -S compare.py observed.json

The output path must be new. Use --quarter 1, --quarter 2 or --quarter 3 to select individual runs. The default runs all three and keeps generated arrays in memory. The aggregate report should reproduce expected.json. The comparison tests every field including both payload hashes. Floating-point differences can arise with different libraries and processors. The two maximum-error diagnostics allow absolute drift of 1e-12. A changed payload digest invalidates the exact historical replay even when the counts happen to match.

In units of the original coordinate range the pass threshold is 0.002. For each of the 18 records, the original values are fixed for both storage policies. Quantized keys also use a norm guard. Counts include the metadata in the paper. A rejected storage format falls back to raw storage plus a header. No record here needed that fallback. At 1/4 and 3/4, 144 of 144 original queries passed under each policy. Replacing exact keys and eight-bit values with quantized keys and nine-bit values reduced 596,952 bytes to 383,384 and 384,792 respectively. At 2/4 and 3/4 a separate Gram test retained all 1,200 raw blocks in each run. The paired windows use the same books and models. No inference speed, downstream quality or general admission rate is inferred.

## Exact checks on the first passages

The optional local cache contains derived model arrays. Keep it local. Use Python 3.12 for the full-mask checks and Node.js 24.24.0 for the prefix and exception checks. All three read the exact same reconstruction.

    python -B reproduce.py INPUTS --quarter 1 --local-cache first.bin
    python -I -B -S full_mask.py first.bin
    node exceptions.js first.bin
    node prefix.js first.bin

The cache is 979,018 bytes, with SHA-256 digest 1e1bcbd57bc91cf6f73c8c5bcb50bdde0debb5b3e13867ba1c51ece3d1613483. Its payload is 967,680 bytes.

### Single full mask

[full_mask.py](full_mask.py) uses only the Python standard library after the cache is built. It verifies the input hash and reads [integer recipes](full-mask-witnesses.json) for the witnesses. All decisions use integer or rational arithmetic. A successful run prints a JSON report after comparing every field to [full-mask-results.json](full-mask-results.json).

Each record has one mask containing all 176 rows. At normalized coordinate tolerance 101/50000, the checks establish the following bounds on the specified query balls. Each list follows the book order above.

| Width | Exposed pairs per record | Continuous dimension lower bounds |
| --- | --- | --- |
| 16 | 16 | 4, 5, 3, 5, 4, 3 |
| 32 | 32 | 4, 3, 4, 3, 3, 4 |
| 64 | 64 | 8, 8, 6, 8, 10, 7 |

**Linear queries.** Each pair recipe starts with two zero-based row indices and an integer p. The remaining indices specify steps toward projected midpoint differences. The verifier reconstructs a direction orthogonal to the key difference and uses radius Q/p. It checks both selected rows against all 174 outsiders, bounds the extra mass and floors the scaled key differences at M = 65,536. The Gram matrix passes the positive-definiteness test even with twice the required shift. The resulting 672 pairs force full rank on each record separately.

**Continuous queries.** Each record uses one sphere. Thirteen recipes test groups of output coordinates with a verified bound on the largest value covariance eigenvalue. Three use shifted centers. Two centers are reconstructed from centered key rows and one uses a rounded random direction. Their masses are enclosed by repeated squaring with relative tolerance 10⁻⁸. The remaining two recipes use weighted singleton and signed pair tests. Each test lists its multiplicity and signed one-based coordinate indices, averaged after applying the signs. All other indices are zero-based. Integer subspace iteration proposes a basis for these two records. The verifier checks rank, projected diameter over every row pair, the sphere radius and the strictly positive covariance form for every record. No convergence assumption is needed.

The search used the same records. The recipes regenerate sufficient witnesses and omit the exploratory search. These are lower bounds under the specified information and continuity assumptions. The tests make no claim that the model visits every query in a ball.

### Prefixes and exceptions

Compare the Node.js reports against [exceptions-results.json](exceptions-results.json) and [prefix-results.json](prefix-results.json). The dimension-four exception table takes maxima within each group before summing and minimizing across records. The prefix check regenerates 66 queries covering 277,200 prefix comparisons and checks fresh witnesses for the 18 grouped dimensions. It uses 377 coordinate tests over 159 groups. The recorded search used 410 coordinate tests. The replay may find different witnesses for the same dimensions. Exact tests verify the numerical proposals.

The extra random queries, malformed-packet probes and outward arithmetic checks remain outside this replay. The [synthetic packet and arithmetic tests](https://github.com/Hatsuwr/softmax-query-dimension/tree/v1.0.0/checks) accompany the query paper.
