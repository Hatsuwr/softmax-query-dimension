# Rebalancing and signed moments

## Rebalancing two levels along two paths

These proofs concern the scalar comparison inside Lemma 12. The last case compares the quotient at two endpoints of the same energy. The path proof starts with the inequalities below.

| File | Result in the proof |
| --- | --- |
| [Hyperbolic](P09X/Hyperbolic.lean) | On the positive half-line, tanh x lies strictly between x − x³/3 and x and sinh x exceeds x + x³/6. The definitions of U, W, V, ell and r match the manuscript. |
| [Order](P09X/Order.lean) | U is strictly decreasing and W is strictly increasing. The strict bounds 1/3 < W < 1 give the control of the correction in D₀. The proof of the sign of the derivative of W uses the cubic bounds above. |
| [Signs](P09X/Signs.lean) | The proofs establish r = U − V, V > r, the two expressions for ell, 0 < ell < tanh, and a positive derivative of cosh x times ell x. |
| [Legs](P09X/Legs.lean) | Theorems `D_signs`, `N_first` and `N_second` verify the five signs on the right sides of the partial derivative formulas in Lemma 12. |

The arguments take s > d > 0. For D₀ the signed parameter has absolute value below one. The claims for N₀ impose V(d) ≤ U(s), and the second leg takes 0 < h < 1. The derivative of W and the derivative of the product cosh x · ell x are handled directly in Lean. The five derivatives have explicit constraints. The two derivatives of D₀ eliminate the signed parameter at fixed energy. For N₀ the first path eliminates that parameter with d held constant. The second path uses both coordinate derivatives at fixed positive h.

## From derivatives to the endpoint comparison

[Energy](P09Y/Energy.lean) and [Numerator](P09Y/Numerator.lean) identify the derivatives and apply the sign lemmas. [Ratio](P09Y/Ratio.lean) handles the positive factors and the region V(d) ≤ U(s). [Level](P09Y/Level.lean) constructs the positive branch on each constant-energy path. The [first path](P09Y/First.lean) increases the signed parameter while d is fixed. The [second path](P09Y/Second.lean) increases d at fixed positive h. Its numerator comparison uses a rectangle and its denominator comparison follows the energy curve.

[Comparison](P09Y/Comparison.lean) proves `P09Y.rebalancing_quotient`. Take 0 < h < 1, β ≥ 0, sY > dY > 0, sX > dX > dY, equal energies at the two endpoints and V(dY) ≤ U(sY). Then the displayed quotient is strictly smaller at (sY,dY,−h) than at (sX,dX,h). The proof derives positivity and the intermediate region conditions.

[Profile](P09Z/Profile.lean) takes the last step. The theorem `P09Z.logit_order` identifies the expression used in the proof with the two logit profiles and proves their strict order under the endpoint hypotheses. Selection of the minimizing levels, the other cases of Lemma 12 and the conclusion of Theorem 10 remain written arguments.

## A finite list from signed moments

Lemma 19 separates inversion from the use of the candidate list in Theorem 20.

- [Exact](P09M/Exact.lean) proves `P09M.exact_readout` for signed weights of support at most k on a finite grid with separation at least one. The formula takes the supremum over feasible polynomial coefficients and compares the two signs. It works also when the target grid point is absent from the support.
- [Lipschitz](P09M/Lipschitz.lean) proves `P09M.readout_lipschitz` for perturbations of all 2k moments. The bound comes from coefficient control on the full feasible set.
- [List](P09M/List.lean) uses 2k − 1 moments for k ≥ 1 on a nonempty finite grid. Each guessed point supplies a shorter problem on reweighted data. Soft thresholding ensures that every resulting vector has at most k nonzero coordinates. The declarations `list_sparse`, `list_exact` and `list_lipschitz` prove this sparsity, inclusion of the true vector on exact input and coordinatewise stability of each candidate.

The formal proofs cover the mathematical inverse and sparse list on a grid with separation at least one. The scaled nodes, implementation of the linear programs, full decoder, precision and complexity estimates in Theorem 20 use written proofs. The query obstructions, subset thresholds and full minimax results lie outside this project.

## Reproduction

The project contains 24 Lean files including the entry file and supporting modules. [The entry file](Paper09Check.lean) prints the types and axiom reports for 145 named declarations. These include intermediate lemmas. Several declarations can contribute to one manuscript theorem.

The [toolchain](lean-toolchain) pins Lean 4.37.1 (`6be762c4573d467cf3159beda61a8e74cc269a36`). The [manifest](lake-manifest.json) pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and records all other dependency revisions. Run the commands from this directory with Lean and Lake available.

    lake exe cache get Paper09Check.lean
    lake build
    lake env lean -s65536 Paper09Check.lean

Compare the final output with [statements.txt](statements.txt), which lists the types followed by their axiom reports. [AXIOMS.txt](AXIOMS.txt) gives a shorter, dependency-only view. The listed declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, or a subset. [SHA256SUMS.txt](SHA256SUMS.txt) lists the distributed files in this directory except the inventory itself.

For a separate kernel replay after the build, use the following command. The prefixes cover the project libraries and the entry module.

    lake env leanchecker -v P09M P09X P09Y P09Z Paper09Check

## Source and credit

Codex and a supporting Codex agent formalized the scalar estimates, constrained derivatives and comparison. Dots 2 and 3 and additional readers checked the sign conditions. Dot 3 and three readers checked the derivative identities and the two paths, including the endpoint hypotheses. Codex formalized the identification of the logit expressions and the signed-moment results. Dot 3 and independent readers checked the inverse and candidate argument.

Original Lean code and configuration use the [MIT license](LICENSE-MIT). Dependencies retain their respective licenses.
