# Changelog

## 0.2.0 (2026-12-17)

Archived on Zenodo as [doi:10.5281/zenodo.25363824](https://doi.org/10.5281/zenodo.25363824).

- New module `ApproxDegOr/CubeReduction.lean` (`prop:cube`, `cor:cube-dual` of [Lee]):
  symmetrization from polynomials on `{0,1}^n` to the univariate problem
  (`cubeMinimaxError_eq`), the explicit bounds on the cube, explicit dual polynomials on the
  cube (`cubeCert_orth`, `cubeCert_corr`), and dual witnesses for `ORf` at degree
  `⌊√((1 − 2ε)/2) · √n⌋` (`exists_dualWitness_OR_sqrt`). Its main results are added to the
  axiom checks.
- New folder `scripts/` with the Python scripts cited in [Lee].
- The manuscript is now titled *Optimal polynomial approximation of OR by rounding Chebyshev
  extrema*.
- No declaration of version 0.1.0 was changed or removed.

## 0.1.0 (2026-12-11)

First release. Archived on Zenodo as
[doi:10.5281/zenodo.25090903](https://doi.org/10.5281/zenodo.25090903).
