# Sharp dimension bounds for continuous and linear softmax attention sketches

David LaPierre · December 2026 · v1.0.0 · 41 pages

[Paper](paper/v1/main.pdf) · [LaTeX](paper/v1/main.tex) · [Checks](checks/README.md) · [Lean](lean/README.md) · [Replay the fixed-bank study](experiments/single-call/README.md) · [Release](https://github.com/Hatsuwr/softmax-query-dimension/releases/tag/v1.0.0) · [Series](https://github.com/Hatsuwr/approximation-and-recovery)

How much of a query must a continuous or linear sketch retain? Theorems 8 and 10 give the exact cost of losing one coordinate in the signed-axis family, including odd dimension. In Example 15, achieving error 0.15 on the same bank needs 12 raw exponential scores, 13 subset-normalized weights or all 24 scores under the restricted clipped-ratio rule. The first two counts allow arbitrary decoding. Section 6 addresses intermediate dimensions.

## Reproduce the checks

From the repository root, use Python 3.12 with the [dependencies listed here](checks/README.md).

    python -I -B -S verify.py
    python -B checks/run.py

The first command checks the file inventory. The second runs examples and arithmetic tests with assertions enabled. See the [recorded output](checks/results.txt) and [verification limits](VERIFICATION_STATUS.md).

The dimension tests and the first cache storage comparison share the panel starting one quarter through each book. Count those measurements once. See [replay instructions](experiments/single-call/README.md) for the separate data requirements.

## Lean verification

Lean checks the constrained paths and logit comparison in Lemma 12 and the signed inverse, stability and sparse list on unit-spaced nodes in Lemma 19. The full minimax results, measurement comparisons and bit bounds have written proofs. See the [statement guide](lean/README.md) and the [printed types and axiom reports](lean/statements.txt). To run the automated proof checks, follow the [rebuild instructions](VERIFICATION_STATUS.md#rebuild-the-proofs).

## Related papers

- [Error certificates for kernel summaries and quantized attention caches](https://github.com/Hatsuwr/attention-cache-certificates/releases/tag/v1.0.0)
- [Choosing decoded values for softmax attention](https://github.com/Hatsuwr/softmax-value-selection/releases/tag/v1.0.0)

## Citation and credit

Cite the [versioned manuscript](https://github.com/Hatsuwr/softmax-query-dimension/releases/tag/v1.0.0) using [CITATION.cff](CITATION.cff). See [contributions and AI assistance](PROVENANCE.md) and [licensing](LICENSE_SCOPE.md). The paper is offered under CC BY 4.0. Original code is MIT licensed. Third-party rights are unchanged.
