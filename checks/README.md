# Checks for Sharp dimension bounds for continuous and linear softmax attention sketches

Run in this folder with Python 3.12, NumPy 2.2.6 and Node.js 24. Use an environment in which the packages are visible to isolated Python. Each script can also be run separately. Keep assertions enabled.

    python -B run.py
    python -I -B power-readout.py

The first command runs the full local suite in a temporary copy and prints the results. The second runs the focused check described next. [Recorded output](results.txt) gives a reference run. Floating-point diagnostics, numerical search counts and formatting can vary by platform.

The readout check computes a Vandermonde inverse bound and the circuit ratio exactly. It then tests 12,000 pairs of responses and the equal-profile perturbation used for sharpness. The tests of floating-point inequalities use the specified parameters only.

The finite-power check tests both coefficients following Theorem 18 on 84,420 ordered two-level profiles. It also checks an unequal profile outside these sufficient regimes. These floating-point evaluations test the inequalities on a grid. The proof chooses the finite power using the null-vector ratio.

The scale check uses a stable evaluation on symmetric trial chords at three fixed tolerances. Its use of log n avoids constructing large matrices. Only the analytic argument controls all competing chords.

The subset example uses rational lower bounds, counts the cases through twelve keys, tests all 4,096 orientations of the signed shift and inverts thirteen measurements. The five-axis and seven-axis brackets use integer inequalities. The remaining tests include floating-point calculations on selected inputs, dimension comparisons and the synthetic packet. The measurement scripts are separate.

A passing run checks the stated examples. The general results rely on the arguments in the paper.

## Additional checks

[normalized-sketch.py](normalized-sketch.py)

Exercises the Lipschitz bounds on thresholded inputs, including collisions with disjoint supports. [Five derivatives](path-derivatives.py) checks the five identities independently by exact Laurent polynomial arithmetic. The Lean supplement treats the analytic steps in the two paths.

[finite-decoder.py](finite-decoder.py)

Tests the finite support readout on rational profiles, including disjoint collisions and received-code perturbations. These are constructed threshold data. For the later polynomial list, the Lean project also verifies the signed inverse and list bounds.

## [signed-moments.py](signed-moments.py)

In Lemma 19 the inverse must also handle missing targets and inconsistent data. The script checks LP vertices with fractions on 191 sparse inputs and 36 perturbations. It constructs disjoint-support collisions and a seventh node whose wrong guess survives thresholding. This last example explains the consistency penalty in Theorem 20. The exponential cutoff is tested against high-precision decimal values.

## [normalized-grid.py](normalized-grid.py)

Exact calculations check the coefficient cap, the ratios of null coordinates, and normalized moment residuals with present or missing targets in Theorem 20.

## [six-bit.py](six-bit.py)

In Example 15, check the log range with rational bounds and all 8,192 corners of the rounding error cube. Exercise the 78-bit message on 48 numerical examples. The uniform guarantee uses exact arithmetic before rounding and Theorem 1.

## [ratio-obstruction.py](ratio-obstruction.py)

Use rational exponential bounds for the three queries in the signed-axis comparison preceding Example 15 and a second witness with half-drop above 0.192. The finite monotonicity test covers 200 signed ratios with positive endpoint denominators. The proof treats the zero default separately.
