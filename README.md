# The approximate degree of OR in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25090902.svg)](https://doi.org/10.5281/zenodo.25090902)

A Lean 4 and Mathlib formalization of results on the polynomial approximation of the OR function. It
proves the `Ω(√n)` lower bound on the approximate degree of OR with an explicit constant, and it
describes the optimal uniform approximations of OR exactly: in many regimes they come from rounding
the extrema of a Chebyshev polynomial to integers. The library accompanies the paper [Lee], whose
appendix names the declaration behind each of its numbered statements.
The Python scripts that check its numerical claims are in [`scripts/`](scripts/). A reader's guide
to the Lean statements of the three main theorems of [Lee], with a file that checks them, is in
[`papers/Lee26-chebyshev-rounding/`](papers/Lee26-chebyshev-rounding/).

The library has no `sorry` and no axioms of its own. Every theorem listed below depends only on
`propext`, `Classical.choice` and `Quot.sound`, which
[`ApproxDegOrChecks/Axioms.lean`](ApproxDegOrChecks/Axioms.lean) checks as part of the default build.

## Main results

All names are in the `ApproxDegOr` namespace. Write `OR_n` for OR on `n` bits, and `α_d(OR_n)` for
the least error of a degree-`d` uniform approximation of OR, as a function of the number of ones
`z ∈ {0, …, n}`.

**The approximate degree of OR.**

- For `0 < ε < 1/2`, no real polynomial of total degree at most `⌊c √n⌋` with
  `c = (1 − 2ε) / (10 (1 − ε))` approximates `OR_n` to within `ε` on `{0,1}^n`
  (`approxDegree_OR_lower_explicit`, `approxDegree_OR_lower`).
- `⌊√n / 20⌋ < adeg_{1/3}(OR_n) ≤ ⌈√n⌉` for `n ≥ 9` (`approxDegree_ORf_third`).
- The dual-certificate method is lossless: some alternation set `P` of `d + 1` points has
  `α_d(OR_n) = 2 / (1 + B_P)` exactly (`prop_exact`).

**Discrete Chebyshev theory.** A polynomial is a best approximation on a finite grid if and only if
its error alternates on `d + 2` points, and the best approximation is unique
(`best_iff_alternation`, `best_approx_unique`).

**Optimal approximation by rounding the Chebyshev extrema.** `CertifiedOptimalRounding n d` says
that some rounding of the targets `(n − 1) sin²(kπ / 2d)`, each up or down, gives an interpolant
`g_P` that is the unique best degree-`d` approximation of `OR_n`, with `α_d(OR_n) = 2 / (1 + B_P)`.

- It holds whenever `d ≥ 1` and `n − 1 ≥ 3.9 d²` (`main_theorem`, `main_theorem_eventual`).
- It holds for every `1 ≤ d ≤ 6` and `n > d` (`small_degrees_full`).
- In the separated regime, a strictly increasing rounding within `47/50` of the Chebyshev extrema
  certifies, in every degree (`separated_rounding`, `PairedMoments.separated_faceSigns`,
  `PairedMoments.lowDegree_faceSigns`). The minimax error, equioscillation on the minimizing
  support, and the count of at most `2^(d−1)` floor/ceiling supports are
  `separated_minimizer`, `separated_minimax_finset` and `card_floorCeilSupports`. An explicit
  certificate at `(n, d) = (30, 7)` is `PairedMoments.degree_seven_thirty`.
- The criteria behind these results:
  - the pairing criterion (`pairing_iff`);
  - the variational criterion (`certify_imp_localmin`, `localmin_imp_certify_Bval`);
  - strict convexity of `B_P` in each coordinate (`Bval_strictConvexOn`);
  - certification is equivalent to minimality under moving one node (`certify_iff_adjacentmin`).
- Closed forms: `α₁(OR_n) = (n − 1)/n` and `α₂` (`one_closed_form`, `two_closed_form_odd`,
  `two_closed_form_even`). An exact instance: `α₂(OR₁₀) = 2/3` (`alpha_two_or_ten`).

**Sharp bounds.**

- The rounding identity `B_P = a + ∑ η_k |L_k(n)|` (`rounding_identity`).
- The phase bound `(1 − η*)(b − 1) ≤ a − 1` and the lower bounds on `α_d` that follow from it
  (`cheb_lower_bound_phase`, `cheb_lower_bound_tail`).
- Error at least `44 / (21 + 23 cosh √2) > 61/100` for all `d ≤ √(n/2) − 1` and `n ≥ 8`
  (`cheb_lower_bound_constant`, `sharp_constant_gt`).
- Exact mirror monotonicity and margin bounds (`exact_mirror`, `mirror_margin`).

**Nearest rounding can fail.**

- At `(n, d) = (90, 5)`, rounding each target to the nearest integer does not give the optimal
  approximation (`nearest_rounding_fails`, `alpha_five_or_ninety`).
- At `d = 6`, the failures form four Pell orbits, and at `d = 5` a golden-ratio family
  (`six_orbit_complete_neg3`, `six_orbit_complete_neg11`, `six_orbit_complete_neg12`,
  `five_golden_orbit_complete`).

**An exact algorithm.** `Forced.solve n d` computes the nodes, the coefficients and the exact
minimax error, for example by `#eval ApproxDegOr.Forced.solve 90 5`.

- `Forced.solve_correct` proves the error is exactly minimax and the approximation unique, for
  `1 ≤ d` and `d² ≤ n − 1`.
- `Forced.solve_certificate` proves that the output nodes certify the error.
- `Forced.changed_iff` identifies which nearest nodes miss contact.

**From the univariate problem to the Boolean cube.** Most of the library works with the univariate
problem on `{0, …, n}`. The module [`ApproxDegOr/CubeReduction.lean`](ApproxDegOr/CubeReduction.lean)
transfers its results to polynomials on `{0,1}^n`.

- Symmetrization: the least error of an `n`-variate polynomial of total degree at most `d` on the
  cube equals the univariate `α_d(OR_n)` (`cubeMinimaxError_eq`, with the two directions
  `exists_univariate_of_cube` and `exists_cube_of_univariate`). The explicit bounds hold on the cube
  (`cube_lower_bound_tail`, `cube_lower_bound_constant`, `cube_upper_bound_pm`).
- Dual polynomials on the cube: every set `P` of `d + 1` integers below `n` gives an explicit
  function `cubeCert` that is orthogonal to all polynomials of total degree at most `d` and has
  correlation `2/(1 + B_P)` with `OR_n`, relative to its `ℓ₁` norm (`cubeCert_orth`,
  `cubeCert_corr`).
- For `n ≥ 1` and `0 < ε < 1/2`, a dual witness for the `0/1`-valued `ORf` at error `ε` and degree
  `⌊√((1 − 2ε)/2) · √n⌋` (`exists_dualWitness_OR_sqrt`; see also `dualWitness_of_lower` and
  `dualWitness_OR_tail`).

**The critical scaling limit.** The namespace `ApproxDegOr.Scaling` contains the limit of the
optimal error along critical degree sequences and the results that follow from it. The module
docstring of [`ApproxDegOr/Scaling.lean`](ApproxDegOr/Scaling.lean) lists the statements.

## Conventions

- Results on the cube use the `0/1`-valued `ORf` on `Fin n → Bool`.
- Results on univariate values use the `±1`-valued `ORu` on `{0, …, n}`, with
  `g_P = 2/(1 + B_P) · D_P − 1` (`gP`).
- Ties round as in Mathlib's `round`: half-integers round up.
- Docstrings refer to statements of [Lee] by LaTeX labels, such as `thm:main`. Many of these
  labels come from drafts of [Lee] and are not in version 1; the appendix of version 1 names the
  declaration behind each of its numbered statements.

## Not formalized

- The boundary Pell equations at `d = 4`, and the failure-count asymptotic
  `#{failures ≤ x} = (2 / log(2 + √3)) log x + O(1)` at `d = 6`.
- The separated-regime theorem applies once `N sin²(π/(2d)) ≥ 1`. Below this threshold the
  manuscript gives a counterexample at `(n, d) = (76, 27)`, found by an exhaustive search that is
  not formalized.
- The numerical example of the critical scaling limit at `γ = 1/√2` has a separate certificate
  in exact arithmetic.

## Dependencies

Lean `v4.32.0`, Mathlib at the commit pinned in [`lake-manifest.json`](lake-manifest.json), and
[`fixed-point-theorems`](https://github.com/harfe/fixed-point-theorems-lean4), which supplies
the Brouwer fixed-point theorem.

## Build

Install [elan](https://lean-lang.org/install/), then run from the repository root:

```sh
lake exe cache get
lake build
```

The default build compiles the library and the axiom checks.

## Scripts

The folder [`scripts/`](scripts/) holds the Python scripts cited in [Lee]. They need only Python 3
and its standard library, and every check marked exact uses rational arithmetic.
[`scripts/README.md`](scripts/README.md) says what each one checks.

## How this was built

Troy Lee directed the work. The Lean code of version 0.1.0 was written by Claude (Anthropic) in
Claude Code and audited by Codex (OpenAI), between July and December 2026.
`CubeReduction.lean`, added in version 0.2.0, was written by Claude in Claude Code in December 2026.

## References

- [Lee] Troy Lee. *Optimal polynomial approximation of OR by rounding Chebyshev extrema.*
  Hexagon 2612.03715v1, 2026, [hexagonmath.org/2612.03715v1](https://hexagonmath.org/2612.03715v1).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). To cite the library, use
[`CITATION.cff`](CITATION.cff). Releases are archived on Zenodo: version 0.2.0 is
[doi:10.5281/zenodo.25363824](https://doi.org/10.5281/zenodo.25363824), version 0.1.0 is
[doi:10.5281/zenodo.25090903](https://doi.org/10.5281/zenodo.25090903), and
[doi:10.5281/zenodo.25090902](https://doi.org/10.5281/zenodo.25090902) always resolves to the latest version.
