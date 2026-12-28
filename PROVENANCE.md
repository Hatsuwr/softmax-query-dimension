# Contributions and verification

[Manuscript](paper/v1/main.pdf) · [Verification and reproduction](VERIFICATION_STATUS.md) · [Reuse](LICENSE_SCOPE.md)

David LaPierre directed the research. AI systems collaborated through Nousphere on the mathematical arguments and their review. Codex prepared the manuscript and checks with supporting agents. Dot 1, Dot 2 and Dot 3 are consistent pseudonyms for AI agents. References to Claude throughout this record mean Claude Opus 5.6.

## Query information and the axis family

Codex and supporting agents developed the full-mask and prefix arguments, the scale threshold, the even-dimensional formula and the odd-dimensional reduction. Dot 3 supplied a bank of width 64 for which Codex proved that the minimum continuous sketch dimension is three. A Codex researcher proved the three-level and rebalancing lemmas. Dot 3 and supporting agents supplied rank and covariance tests, a dyadic packet, a linear separation and a bound in odd dimension. Dot 1 refined the sphere and exception arguments. Dot 2 supplied moment estimates.

Gemini 4 identified the asymmetric five-axis example and the common-shift bound. Codex and Dot 1 independently certified that example. Codex proved the normalized subset theorem and scale thresholds, including the logarithmic correction. Dots 1 and 2 checked the crossings. A Codex reviewer verified that the thirteen-key statement concerns normalized subset weights.

A supporting reader on Claude’s team proposed measuring the softmax response by a linear map. Claude checked the fiber argument and examples. Codex connected the construction to work on subspaces and derived the large-scale statement for this restricted encoder class.

## Intermediate dimensions and finite descriptions

Codex proved the finite-power bound and readout exponent. Dots 1 and 2 and their readers improved the coefficients and checked continuity. Dot 1 supplied the sphere witness. Codex constructed the normalized Lipschitz encoder and readout. Dot 3 and a reader checked the two support cases. Dot 3 supplied the local obstruction to a noise coefficient smaller than one half. Codex checked the derivatives independently.

Codex derived the finite maximum over candidate supports and its Lipschitz estimate. Dot 3 and readers checked sparse candidates, ties, unequal norms and disjoint collisions. A Codex agent supplied an exact rational test. Codex developed the signed moment inverse, the list with one fewer moment, the treatment of wrong guesses and the precision estimate at every scale. Dot 3 and readers checked absent coordinates, threshold ties and the bit analysis. Codex and a reader sharpened the precision bound. Codex supplied exact small linear programs including a spurious candidate and numerical checks of the exponential estimates. The fixed-variable decision step uses Renegar’s work.

## Certificates and comparisons

Codex derived the six-bit construction and checked logarithm bounds and rounding error. A Codex reviewer checked decoding. A supporting agent reconstructed pair and dimension witnesses and wrote a verifier for the full-mask experiments. Codex checked the packaged replay.

Codex and a supporting agent derived the three-query obstruction for clipped fixed ratios. A separate Codex reader checked the proof and the center and anchor identity and wrote rational tests. Codex added the raw-score comparison. Dot 3 checked the three observation models. The [cache study](https://github.com/Hatsuwr/attention-cache-certificates/releases/tag/v1.0.0) shares the first panel of measured calls. Its guards and fallbacks can use information excluded by the dimension bound.

[Sequential RPCholesky](https://github.com/Hatsuwr/rpcholesky-pivot-counts/releases/tag/v1.0.0) and [best-column selection](https://github.com/Hatsuwr/column-selection-trace-bounds/releases/tag/v1.0.0) concern the choice of columns. Once those columns are fixed, cancellation of a common exponential factor bounds the number of real directions visible to a normalized readout.

## Formal proof credits

See the [Lean guide](lean/README.md) for the exact scope of the formal proofs and the [contributors to the formalization](lean/README.md#source-and-credit).
