# Scripts

The Python scripts cited in [Lee]. They need only Python 3 and its standard library. Run them from
this folder. Every check marked exact uses rational arithmetic (`fractions.Fraction`).

| Script | What it does | Time |
|---|---|---|
| `optimal_or.py n d` | The exact algorithm of Theorem 2 (`thm:algorithm`) for `1 ≤ d ≤ √(n − 1)`: prints the contact nodes, the exact optimal error and the coefficients of the optimal polynomial, in powers of the number `z` of zero bits. `python3 optimal_or.py 90 5` gives the example of Remark 34 (`rem:counterexample`). | < 1 s |
| `face_signs_high_degree.py` | Checks the constants of the face-sign estimates for degrees `d ≥ 7` (Section 6, `sec:high`). | < 1 s |
| `face_signs_small_degree.py [--lean PATH]` | Checks the face-sign inequalities in degrees 3 to 6 (Section 7, `sec:low`). With `--lean PATH` it writes the Lean file that proves the same inequalities; the result is [`ApproxDegOr/Rounding/LowDegreeTables.lean`](../ApproxDegOr/Rounding/LowDegreeTables.lean), byte for byte. | < 1 s |
| `or_approx_numerics.py` | Computes exact optimal errors by discrete exchange, certifies them with the criterion of [Lee], and compares them with the bounds. Writes `or_approx_table.tex` and the `or_approx_*.dat` data files next to itself. | about 45 s |
| `figure_data.py` | Prints the data behind the figures of [Lee]. It imports `or_approx_numerics.py`. | a few seconds |

Numbers refer to version 1 of [Lee], and labels such as `thm:algorithm` to its LaTeX source.

[Lee] Troy Lee. *Optimal polynomial approximation of OR by rounding Chebyshev extrema.* Hexagon
2612.03715v1, 2026, [hexagonmath.org/2612.03715v1](https://hexagonmath.org/2612.03715v1).
