# Rounding Chebyshev extrema in Lean: the headline theorems

**Paper:** Troy Lee, [*Optimal polynomial approximation of OR by rounding Chebyshev
extrema*](https://hexagonmath.org/2612.03715v1), Hexagon 2612.03715v1, 2026 ([PDF](https://hexagonmath.org/pdf/2612.03715v1)). Theorem numbers on this page are
those of version 1. The page also gives each theorem's LaTeX label (`thm:main`, …), which the
library's docstrings use.

This page shows the Lean statements of the paper's three main theorems and explains how to
read them. You do not need to read any Lean proofs. Lean's kernel checks those, so what matters
is whether the *statements* say what the paper says. With the reading guide below, you can
compare each statement with the paper in a few minutes. At the end we explain how to confirm
that the proofs are complete.

| Paper | Lean theorem (namespace `ApproxDegOr`) |
| --- | --- |
| Theorem 1 (`thm:main`): existence of an optimal rounding | [`separated_minimizer`](#theorem-1-existence-of-an-optimal-rounding) |
| Theorem 2 (`thm:algorithm`): computing the optimal polynomial | [`Forced.solve_correct`](#theorem-2-computing-the-optimal-polynomial) |
| Theorem 3 (`thm:explicit`): explicit error bounds | [`cheb_upper_bound`, `cheb_lower_bound_tail`, `cheb_lower_bound_constant`](#theorem-3-explicit-error-bounds) |

Source links on this page point into this repository, at the version you are browsing. Each
Lean block is copied exactly from the linked file; proofs are omitted.

## How to read the statements

### OR, polynomials and the optimal error

The paper works on the Boolean cube and then, by symmetrization, on the number of zero bits.
Most of the library works directly with the second, univariate problem; the cube comes back
[below](#the-boolean-cube).

| Paper | Lean | Meaning |
| --- | --- | --- |
| `n`, `N = n − 1`, degree `d` | `n d : ℕ` | natural numbers; `N` is written `n - 1` or `(n : ℝ) - 1` |
| `[n] = {0, …, n}` | `range (n + 1)` | `Finset.range m = {0, …, m − 1}` |
| `f(z)`, OR as a function of the number `z` of zero bits | `ORu n z` | `−1` for `z < n`, `+1` at `z = n` |
| real polynomial `q` of degree at most `d` | `q : ℝ[X]` with `q.natDegree ≤ d` | `natDegree` of the zero polynomial is `0` |
| `q(z)` | `q.eval (z : ℝ)` | evaluation at the real number `z` |
| `α_d(OR_n)` | `orMinimaxError n d`, or `cubeMinimaxError n d` on the cube | the least uniform error; the two are equal |
| extremum `s_k = N sin²(kπ/2d)` | `sNode n d k` | written `(N/2)(1 − cos(kπ/d))` |
| `⌊x⌋`, `⌈x⌉` | `⌊x⌋`, `⌈x⌉` (integers), `⌊x⌋₊`, `⌈x⌉₊` (natural numbers) | floor and ceiling |
| nearest integer | `round x` | Mathlib's `round`; a half-integer rounds up |
| `P = {t_0, …, t_d}` | `t : ℕ → ℕ` and `nodesP d t` | only `t 0, …, t d` matter |
| `D_P` | `DP d (fun i => (t i : ℝ))` | the interpolant alternating between `±1` on `P` |
| `B_P = D_P(n)` | `BP n P` | defined as `∑_{p∈P} \|L_p(n)\|`; see below |
| `g_P = 2/(1 + B_P) · D_P − 1` | `gP n d t` | the candidate optimal polynomial |
| `√x`, `ln x`, `cosh x` | `Real.sqrt x`, `Real.log x`, `Real.cosh x` | |
| `n` as a real number | `(n : ℝ)` | Lean writes conversions between number types explicitly |

OR and the optimal error,
[Univariate/Certificate.lean](../../ApproxDegOr/Univariate/Certificate.lean#L37) and
[Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L91):

```lean
def ORu (n z : ℕ) : ℝ := if z = n then 1 else -1
```

```lean
def orMinimaxError (n d : ℕ) : ℝ :=
  sInf {ε : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
    ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε}
```

As in the paper, `z` counts the *zero* bits: every input with at least one `1` has `z ≤ N` and
value `−1`, and the all-zero input has `z = n` and value `+1`. `orMinimaxError n d` is the
infimum of the errors `ε` that some polynomial of degree at most `d` achieves at every point of
`{0, …, n}`. In Lean, `sInf` of an empty set, or of a set with no lower bound, is `0`. Neither
happens here: the zero polynomial has error `1`, and every error is at least `0`
(`errorSet_one_mem_zero_lower` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean)).
So `orMinimaxError n d` is the true infimum, and Theorems 1 and 2 below show that it is attained in their ranges.
The same file proves the two ways of bounding it: a polynomial with error at most `ε`
everywhere gives `orMinimaxError n d ≤ ε` (`orMinimaxError_le_of`), and if every polynomial has
error at least `ε` somewhere then `ε ≤ orMinimaxError n d` (`le_orMinimaxError_of`).

The Chebyshev extrema, [Univariate/Chebyshev.lean](../../ApproxDegOr/Univariate/Chebyshev.lean#L50),
where the file declares `variable (n d : ℕ)`, so the full name is `sNode n d k`:

```lean
def sNode (k : ℕ) : ℝ := ((n : ℝ) - 1) / 2 * (1 - Real.cos ((k : ℝ) * π / (d : ℝ)))
```

This is the paper's `s_k = N sin²(kπ/(2d))`, by the half-angle formula; `sNode_eq_sin_sq` in
the verification file proves the identity. Here `π` is `Real.pi`. The end extrema are
`s_0 = 0` and, for `d ≥ 1`, `s_d = N` (`sNode_ends` in the same file).

The interpolant, the value `B_P` and the candidate polynomial,
[Univariate/RoundedNodes.lean](../../ApproxDegOr/Univariate/RoundedNodes.lean#L29),
[Rounding/Exchange.lean](../../ApproxDegOr/Rounding/Exchange.lean#L33),
[Univariate/Certificate.lean](../../ApproxDegOr/Univariate/Certificate.lean#L43) and
[Rounding/MainTheorem.lean](../../ApproxDegOr/Rounding/MainTheorem.lean#L61):

```lean
def nodesP (d : ℕ) (t : ℕ → ℕ) : Finset ℕ := (range (d + 1)).image t
```

```lean
noncomputable def DP (d : ℕ) (t : ℕ → ℝ) : ℝ[X] :=
  (Lagrange.interpolate (range (d + 1)) t) (fun k => (-1 : ℝ) ^ (d + k))
```

```lean
noncomputable def Lval (p : ℕ) : ℝ := ∏ j ∈ P.erase p, (((n : ℝ) - j) / ((p : ℝ) - j))
```

```lean
noncomputable def BP : ℝ := ∑ p ∈ P, |Lval n P p|
```

```lean
noncomputable def gP (n d : ℕ) (t : ℕ → ℕ) : ℝ[X] :=
  C (2 / (1 + BP n (nodesP d t))) * DP d (fun i => ((t i : ℕ) : ℝ)) - 1
```

A node set is a function `t : ℕ → ℕ` whose values `t 0, …, t d` are the nodes; its values at
larger arguments are never used. `nodesP d t` is the set `{t 0, …, t d}`. `DP d t` is Mathlib's
[`Lagrange.interpolate`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Lagrange.html#Lagrange.interpolate)
through the points `(t k, (−1)^(d+k))` for `k = 0, …, d`. When the nodes are distinct, which
every theorem below assumes through `t k < t (k + 1)`, this is the unique polynomial of degree
at most `d` with these values, the paper's `D_P`. `C c` is the constant polynomial `c`.

In `Certificate.lean`, `n` and `P` are declared by `variable (n : ℕ) (P : Finset ℕ)`, so the
full names are `Lval n P p` and `BP n P`. `Lval n P p` is the value at `n` of the Lagrange basis
polynomial of the node `p`. The library defines `B_P` as the sum of their absolute values, not
as `D_P(n)`. The two agree for every node set the theorems use
([Rounding/OneTwoCase.lean](../../ApproxDegOr/Rounding/OneTwoCase.lean#L54)):

```lean
lemma BP_eq_DP_eval {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k, k < d → t k < t (k + 1)) (htn : ∀ k, k ≤ d → t k < n) :
    BP n (nodesP d t) = (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((n : ℕ) : ℝ)
```

For a set `P` rather than a list of nodes, `BP_eq_DP_eval_of_card` in the verification file
lists any set of `d + 1` integers below `n` in increasing order and concludes `BP n P = D_P(n)`.
So `BP n P` is the paper's `B_P` for every set that the paper considers.

A rounding, [Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L12):

```lean
def FloorCeilRounding (n d : ℕ) (t : ℕ → ℕ) : Prop :=
  t 0 = 0 ∧ t d + 1 = n ∧ (∀ k < d, t k < t (k + 1)) ∧
    ∀ k, 0 < k → k < d → (t k : ℤ) = ⌊sNode n d k⌋ ∨ (t k : ℤ) = ⌈sNode n d k⌉
```

`FloorCeilRounding n d t` says that `t_0 = 0`, `t_d = N`, the nodes strictly increase, and each
interior node is the floor or the ceiling of its extremum. The comparison is made in `ℤ`. Since
`s_0 = 0` and `s_d = N`, this is exactly the paper's "strictly increasing rounding" when
`d ≥ 1`, which every theorem below assumes.

### The Boolean cube

| Paper | Lean | Meaning |
| --- | --- | --- |
| `x ∈ {0,1}^n` | `x : Fin n → Bool` | `true` is the bit `1` |
| `OR_n(x)` | `ORpm x` | `+1` at the all-zero point, `−1` elsewhere |
| polynomial `p(x_1, …, x_n)` of degree at most `d` | `p : MvPolynomial (Fin n) ℝ` with `p.totalDegree ≤ d` | real coefficients, total degree |
| `p(x)` | `evalB p x` | evaluation at the `0/1` vector of `x` |

[CubeReduction.lean](../../ApproxDegOr/CubeReduction.lean#L50),
[Upper.lean](../../ApproxDegOr/Upper.lean#L150) and [Cube.lean](../../ApproxDegOr/Cube.lean#L29):

```lean
def ORpm (x : Fin n → Bool) : ℝ := ORu n (n - wt x)
```

```lean
def wt {n : ℕ} (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true).card
```

```lean
def toReal (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0
```

```lean
noncomputable def evalB (p : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  MvPolynomial.eval (toReal x) p
```

`toReal` and `evalB` are in the root namespace, not in `ApproxDegOr`. `wt x` is the Hamming weight, so `n - wt x` is the number of zero bits, and `ORpm` is `ORu` at
that number. (The subtraction is in `ℕ`, but `wt x ≤ n` by `wt_le`, so nothing is cut off.)
The orientation is easy to get wrong, so the verification file checks it on three bits:

```lean
example : ORpm (fun _ : Fin 3 => false) = 1 ∧ ORpm (fun i : Fin 3 => decide (i = 0)) = -1 := by
  constructor
  · show ORu 3 (3 - wt fun _ : Fin 3 => false) = 1
    rw [show (wt fun _ : Fin 3 => false) = 0 by decide]
    simp [ORu]
  · show ORu 3 (3 - wt fun i : Fin 3 => decide (i = 0)) = -1
    rw [show (wt fun i : Fin 3 => decide (i = 0)) = 1 by decide]
    simp [ORu]
```

The all-zero point gives `+1`, and the point with only its first bit set gives `−1`.

The optimal error on the cube, and its equality with the univariate one, which is the paper's
symmetrization step (`prop:cube`(a)),
[CubeReduction.lean](../../ApproxDegOr/CubeReduction.lean#L249):

```lean
def cubeMinimaxError (n d : ℕ) : ℝ :=
  sInf {ε : ℝ | ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧
    ∀ x : Fin n → Bool, |ORpm x - evalB p x| ≤ ε}
```

```lean
theorem cubeMinimaxError_eq (n d : ℕ) : cubeMinimaxError n d = orMinimaxError n d
```

`cubeMinimaxError n d` is the paper's definition of `α_d(OR_n)`, with "the least `ε`" written
as an infimum. The polynomial `p` need not be multilinear, as in the paper. Because of `cubeMinimaxError_eq`, a statement
about `orMinimaxError n d` is a statement about the paper's `α_d(OR_n)`.

### The shape of the statements

Each theorem below is built from four kinds of clauses about the grid `{0, …, n}`:

```text
-- exact value
orMinimaxError n d = ε
-- upper bound: one polynomial has error at most ε everywhere
∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε
-- lower bound: every polynomial has error at least ε somewhere
∀ q : ℝ[X], q.natDegree ≤ d → ∃ z ∈ range (n + 1), ε ≤ |ORu n z - q.eval (z : ℝ)|
-- uniqueness: g is the only polynomial with error at most ε everywhere
∀ q : ℝ[X], q.natDegree ≤ d → (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε) → q = g
```

Check these points when reading one:

1. **Univariate or cube.** The headline statements are univariate. `cubeMinimaxError_eq`
   transfers values and bounds to the cube. The verification file restates the value or the
   bounds of each theorem for `cubeMinimaxError` (the three `_paper_form` theorems), and
   `solve_lift_optimal` shows that the polynomial returned in Theorem 2, lifted to
   `g(n − x_1 − ⋯ − x_n)`, is optimal on the cube.
2. **The order of quantifiers in a lower bound.** The point `z` comes after `q`, so it may
   depend on `q`, as it must: no single point is bad for every polynomial.
3. **Exact value.** An upper bound and a lower bound with the same `ε` give the exact value.
   Theorems 1 and 2 state the value `orMinimaxError n d = ε` directly.
4. **Uniqueness.** Uniqueness is equality of polynomials, among all real polynomials of degree
   at most `d`. Since `n + 1 > d`, it is the same as equality on the grid.
5. **Hypotheses.** Compare each with the paper's. Watch for natural-number subtraction: in
   `d ^ 2 ≤ n - 1` it stops at `0`, which matters only when `n = 0`, and then `d ≥ 1` already
   makes the hypothesis false.
6. **`let`.** A `let x := v` inside a statement only abbreviates `v`.

## Theorem 1: existence of an optimal rounding

**Paper (`thm:main`).** Let `1 ≤ d < n`, `N = n − 1`, and `s_k = N sin²(kπ/(2d))` for
`0 ≤ k ≤ d`. If `s_1 ≥ 1`, equivalently `N(1 − cos(π/d)) ≥ 2`, then there are integers
`0 = t_0 < t_1 < ⋯ < t_d = N` with `|t_k − s_k| ≤ 0.94` for `0 ≤ k ≤ d`, such that
`P = {t_0, …, t_d}` satisfies `|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]`. In particular `P`
is a rounding. Consequently:
(a) `g_P = 2/(1 + B_P) · D_P − 1` is the unique best univariate degree-`d` approximation of
`f`, and its error equioscillates on `P ∪ {n}`;
(b) `α_d(OR_n) = 2/(1 + B_P) = 2/(1 + min_{P'} B_{P'})`, where the minimum runs over the
strictly increasing roundings `P'` of `s_0, …, s_d`, of which there are at most `2^{d−1}`; the
same minimum is attained over all `(d+1)`-subsets `P'` of `{0, …, N}`.

The theorem minimizes over the set of roundings
([Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L22)):

```lean
def floorCeilSupports (n d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (univ.filter (fun b ↦ FloorCeilRounding n d (chosenNodes n d b))).image
    (fun b ↦ nodesP d (chosenNodes n d b))
```

The private helper `chosenNodes` turns `d − 1` bits into a choice of floor or ceiling at each
interior extremum. What the set contains, and how large it is, is stated outright
([Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L27)):

```lean
theorem mem_floorCeilSupports {n d : ℕ} {P : Finset ℕ} :
    P ∈ floorCeilSupports n d ↔ ∃ t, FloorCeilRounding n d t ∧ nodesP d t = P
```

```lean
theorem card_floorCeilSupports (n d : ℕ) : (floorCeilSupports n d).card ≤ 2 ^ (d - 1)
```

So `floorCeilSupports n d` is the set of the paper's strictly increasing roundings, and there
are at most `2^{d−1}` of them.

The theorem, [Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L96):

```lean
theorem separated_minimizer {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      IsLeast ((BP n) '' (floorCeilSupports n d : Set (Finset ℕ))) (BP n (nodesP d t)) ∧
      (let ε := 2 / (1 + BP n (nodesP d t))
       orMinimaxError n d = ε ∧
       (∀ k ≤ d, ORu n (t k) - (gP n d t).eval (t k : ℝ) = -ε * (-1 : ℝ) ^ (d + k)) ∧
       ORu n n - (gP n d t).eval (n : ℝ) = ε)
```

**Reading it.**
- The hypotheses are the paper's: `1 ≤ d < n` and `s_1 ≥ 1`. The paper's equivalent form
  `N(1 − cos(π/d)) ≥ 2` is `first_gap_iff_cos` below.
- `∃ t, FloorCeilRounding n d t`: a strictly increasing rounding `0 = t_0 < ⋯ < t_d = N`.
- `|t_k − s_k| ≤ 47/50 = 0.94` for every `k ≤ d`, in `ℝ`.
- `IsLeast ((BP n) '' S) (BP n (nodesP d t))`: among the values `B_{P'}` for `P'` in
  `S = floorCeilSupports n d`, the value at `P = nodesP d t` is one of them and is the least.
  (`P` itself is in `S` by `mem_floorCeilSupports`, since `t` is a rounding.) This is the
  minimum over roundings in (b).
- `orMinimaxError n d = ε` with `ε = 2/(1 + B_P)`: the first equality of (b), univariate.
- The last two clauses are the equioscillation in (a). At the nodes,
  `f(t_k) − g_P(t_k) = −ε (−1)^{d+k}`, so the error alternates in sign along `t_0, …, t_d` and
  is `−ε` at `t_d`; at `n` it is `+ε`. So the error is `±ε` with alternating signs on the
  `d + 2` points of `P ∪ {n}`.

**Differences from the paper.**
- *The certificate and uniqueness are in companion statements.* `separated_minimizer` does
  not state `|D_P| ≤ 1` on the grid, that `g_P` has error at most `ε` everywhere, that `g_P` is
  unique, or the minimum over all `(d+1)`-subsets. The certificate is `separated_support`,
  uniqueness is `gP_eq_of_error_le`, and the minimum over all subsets is
  `certifying_minimizes_BP`, all shown below. The error bound for `g_P` is the library's
  `gP_error_le`, with `gP_natDegree_le` for its degree. `separated_minimizer` and
  `separated_support` each have their own `∃ t`, so as stated they need not talk about the same
  `t`. `main_paper_form` in [VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) proves
  that one `t` has every property at once: the bound `0.94`, the certificate, `B_P = D_P(n)`,
  the optimal error on the cube and on the grid, `g_P` attaining it, uniqueness,
  equioscillation, the minimum over the at most `2^{d−1}` roundings, and the minimum over all
  sets of `d + 1` integers below `n`. In both minima the other sets `P'` enter through
  `BP n P'`, the sum `∑ |L_p(n)|`; `BP_eq_DP_eval_of_card` shows that this is `D_{P'}(n)`.
  Together the two facts give the paper's statement.
- *Univariate.* The value is `orMinimaxError`, and uniqueness is among univariate polynomials,
  as the paper's (a) says. `main_paper_form` also states the value on the cube, through
  `cubeMinimaxError_eq`.
- *`B_P`.* `BP` is `∑ |L_p(n)|`, which equals the paper's `D_P(n)` here (`BP_eq_DP_eval`).
- *The range.* The paper notes that separation holds for all `d ≤ √(n − 1)`.
  `separated_of_sq_le` in the verification file proves this: `1 ≤ d` and `d² ≤ n − 1` imply
  `1 ≤ sNode n d 1`. The paper's further remark, that separation persists up to
  `d = (π/2 − o(1))√n`, is not formalized; the theorem itself is stated under `s_1 ≥ 1`, so
  nothing depends on it.

**Companion statements.** The certificate,
[Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L67):

```lean
theorem separated_support {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      ∀ z < n, |(DP d (fun i ↦ (t i : ℝ))).eval (z : ℝ)| ≤ 1
```

Uniqueness, given the certificate, [Rounding/MainTheorem.lean](../../ApproxDegOr/Rounding/MainTheorem.lean#L149),
where the file declares `variable {n d : ℕ} {t : ℕ → ℕ}`:

```lean
theorem gP_eq_of_error_le (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n)
    (hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1)
    {q : ℝ[X]} (hqd : q.natDegree ≤ d)
    (hq : ∀ z ∈ Finset.range (n + 1),
      |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) :
    q = gP n d t
```

The minimum over all sets of `d + 1` integers below `n`,
[Rounding/SeparatedRounding.lean](../../ApproxDegOr/Rounding/SeparatedRounding.lean#L253):

```lean
theorem certifying_minimizes_BP {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    (hgrid : ∀ z < n, |(DP d (fun k ↦ (t k : ℝ))).eval (z : ℝ)| ≤ 1)
    {P : Finset ℕ} (hP : ∀ z ∈ P, z < n) (hcard : P.card = d + 1) :
    BP n (nodesP d t) ≤ BP n P
```

The cosine form of the hypothesis,
[Rounding/SeparatedSupports.lean](../../ApproxDegOr/Rounding/SeparatedSupports.lean#L146):

```lean
theorem first_gap_iff_cos (n d : ℕ) :
    1 ≤ sNode n d 1 ↔ 2 ≤ ((n : ℝ) - 1) * (1 - Real.cos (Real.pi / d))
```

**Other results on optimal roundings.** The library also proves, without the separation
hypothesis, that some strictly increasing rounding certifies for every `1 ≤ d ≤ 6` and `n > d`
(`small_degrees_full`; the paper mentions this after Theorem 1 but does not prove it). It
proves the same for `n − 1 ≥ 3.9 d²` (`main_theorem`); that the best error is always
`2/(1 + B_P)` for some set `P` when `d < n` (`prop_exact`); the alternation theorem with uniqueness
(`best_iff_alternation`, `best_approx_unique`); the closed forms for `d ≤ 2` (`one_closed_form`,
`two_closed_form_odd`, `two_closed_form_even`); the failure of nearest rounding at
`(n, d) = (90, 5)` (`nearest_rounding_fails`, `alpha_five_or_ninety`); and a certifying rounding
at `(30, 7)` (`PairedMoments.degree_seven_thirty`).

## Theorem 2: computing the optimal polynomial

**Paper (`thm:algorithm`).** Let `1 ≤ d ≤ √(n − 1)`, and let `s_k = (n − 1) sin²(kπ/(2d))`
for `0 ≤ k ≤ d`. Starting at the nearest integers to the `s_k`, the algorithm returns nodes
`0 = t_0 < ⋯ < t_d = n − 1` after at most `d − 1` changes. Let `D` be the polynomial of degree
at most `d` with `D(t_k) = (−1)^{d+k}`. The unique best univariate approximation and its error
are `g_*(z) = 2D(z)/(1 + D(n)) − 1` and `α_d(OR_n) = 2/(1 + D(n))`. At each index the algorithm
changes, only the replacement integer attains the prescribed level of `D` among the two
roundings of `s_k`. Given the floor, ceiling and nearest integer for each `s_k`, the algorithm
uses `O(d²)` rational operations. From `n, d` alone it uses `O(d² log(n + 1))` arithmetic
operations on numbers of polynomial bit length in `d` and `log(n + 1)`.

The algorithm is the function `Forced.solve n d`. It returns a record
([Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L9),
[Rounding/ForcedCoefficients.lean](../../ApproxDegOr/Rounding/ForcedCoefficients.lean#L116)):

```lean
structure Solution where
  nodes : Array ℕ
  changes : List ℕ
  visits : ℕ
  polynomial : PolynomialOutput
  deriving Repr
```

```lean
structure PolynomialOutput where
  coefficients : List ℚ
  error : ℚ
  deriving Repr
```

`nodes` holds `t_0, …, t_d`; `changes` lists the indices the algorithm changed, in order;
`visits` counts the score rows that the exchange loop examines; and `polynomial` holds the output polynomial's
rational coefficients, in increasing powers of `z`, and the rational error. Two small functions
read the record ([Rounding/ForcedCoefficients.lean](../../ApproxDegOr/Rounding/ForcedCoefficients.lean#L9),
[Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L16)):

```lean
noncomputable def asPoly : List ℚ → ℝ[X]
  | [] => 0
  | q :: qs => C (q : ℝ) + X * asPoly qs
```

```lean
def lookupNode (a : Array ℕ) (k : ℕ) : ℕ := a[k]?.getD 0
```

`asPoly [a_0, …, a_m]` is the real polynomial `a_0 + a_1 z + ⋯ + a_m z^m`, and
`lookupNode a k` is the `k`-th entry of the array (`0` past its end). `solve` itself is shown in
the [appendix](#appendix-the-algorithm-and-its-cost-counts). It is an ordinary computable
function of `n` and `d`. For example, `#eval ApproxDegOr.Forced.solve 90 5` prints the
following, which the verification file checks with `#guard_msgs`:

```text
{ nodes := #[0, 9, 31, 58, 80, 89],
  changes := [1, 4],
  visits := 16,
  polynomial := { coefficients := [(-4651586 : Rat)/2635825,
                                   (2042776 : Rat)/4744485,
                                   (-5508121 : Rat)/142334550,
                                   (86638 : Rat)/71167275,
                                   (-89 : Rat)/5693382,
                                   (1 : Rat)/14233455],
                  error := (2015761 : Rat)/2635825 } }
```

The theorem, [Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L40):

```lean
theorem solve_correct {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let s := solve n d
    let g := asPoly s.polynomial.coefficients
    let e := (s.polynomial.error : ℝ)
    orMinimaxError n d = e ∧ g.natDegree ≤ d ∧
      (∀ z ∈ range (n + 1), |ORu n z - g.eval (z : ℝ)| ≤ e) ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ e) → q = g) ∧
      s.changes.length ≤ d - 1 ∧ s.visits ≤ 2 * (d - 1) ^ 2
```

**Reading it.**
- The hypotheses `1 ≤ d` and `d² ≤ n − 1` are the paper's `1 ≤ d ≤ √(n − 1)`, for natural
  numbers.
- `g` is the returned polynomial and `e` the returned error, a rational number read as a real.
- `orMinimaxError n d = e`: the returned error is exactly the optimal error.
- `g` has degree at most `d` and error at most `e` everywhere, so it is a best approximation.
- Every polynomial of degree at most `d` with error at most `e` everywhere equals `g`: the best
  approximation is unique.
- `s.changes.length ≤ d − 1` and `s.visits ≤ 2(d − 1)²`: at most `d − 1` changes, and a bound
  on the rows the exchange loop examines. Both hold by construction, because `solve` runs the
  exchange loop with a budget of `d − 1` rounds (`outcome` in the appendix). The content of the
  theorem is that the loop, so capped, still ends at an optimal rounding; that is what the first
  four clauses say.

**Differences from the paper.**
- *The formula for `g_*`.* `solve_correct` says what the output is (optimal and unique) but not
  that it equals `2D/(1 + D(n)) − 1` for the returned nodes. `solve_paper_form` in the
  verification file proves this: with `t = lookupNode (solve n d).nodes` and `D = DP d t`, the
  returned nodes form a certifying rounding, the returned polynomial is
  `C (2 / (1 + D.eval n)) * D - 1`, and the returned error is `2/(1 + D(n))`, which equals
  `cubeMinimaxError n d`.
- *Starting at the nearest integers.* `integerCells_valid` below says that `integerCells n d`
  records `round(s_k)` as `near k`, and the other of `⌊s_k⌋` and `⌈s_k⌉` as `other k`. That
  `solve` starts from these integers, and that an index it never changes keeps `near k`, is
  read off the definitions of `solve` and of the exchange loop in the appendix. When `s_k` is a half-integer, both are nearest and Lean starts from the
  upper one.
- *The cost bounds are bounds on formulas, not on a machine model.* Lean has no built-in
  measure of running time. The library defines counts, `rationalWork` and `arithmeticWork`, as
  sums that follow the loops of the algorithm term by term, and proves `O(d²)` and
  `O(d² log n)` bounds on them with explicit constants. Most terms are closed-form sums of loop
  lengths, so these bounds are close to plain arithmetic. The exceptions are `visits` and the
  comparison counts, which the exchange loop and the binary search compute as they run, and
  which are capped by their budgets. That the formulas count the operations `solve` performs is
  checked by reading the definitions in the appendix, not by a theorem.
- *Bit lengths.* `output_bits` bounds the bit length of the returned coefficients and error by
  `bitBound n d = 10(d + 2)²(⌊log₂ n⌋ + 1) + 1`. For the scores, `score_bits` gives the same
  bound for every rational within `scoreBound n d`, and `row_fits` shows that every score row
  consistent with the cells (`Consistent`, the invariant the library's proof of the exchange
  loop maintains) is within it. `recurrence_bits` bounds the integers of the Chebyshev
  recurrence. The library also bounds the
  magnitudes of the intermediate weights and expansion coefficients (`weights_fit`,
  `expansion_fits`), but does not restate those as bit lengths.
- *`d = 0`.* The paper's discussion after the theorem gives the answer for `d = 0`: the constant
  `0`, with error `1`. That is `solve_zero` below.

**Companion statements.** The returned nodes and their certificate,
[Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L62):

```lean
theorem solve_endpoints {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    t 0 = 0 ∧ t d = n - 1 ∧ ∀ i < d, t i < t (i + 1)
```

```lean
theorem solve_certificate {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    FloorCeilRounding n d t ∧ ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1
```

The starting point. `Forced.integerCells n d` records, for each `k`, the integer `near k` the
algorithm starts from and the alternative `other k`
([Rounding/ForcedCells.lean](../../ApproxDegOr/Rounding/ForcedCells.lean#L9),
[Univariate/Chebyshev.lean](../../ApproxDegOr/Univariate/Chebyshev.lean#L53),
[Rounding/ForcedInit.lean](../../ApproxDegOr/Rounding/ForcedInit.lean#L136)):

```lean
structure Cells where
  near : ℕ → ℕ
  other : ℕ → ℕ
```

```lean
structure Cells.Valid (c : Cells) (n d : ℕ) : Prop where
  nearest : ∀ k ≤ d, c.near k = tNode n d k
  pair : ∀ k ≤ d, (c.near k = ⌊sNode n d k⌋₊ ∧ c.other k = ⌈sNode n d k⌉₊) ∨
    (c.near k = ⌈sNode n d k⌉₊ ∧ c.other k = ⌊sNode n d k⌋₊)
```

```lean
def tNode (k : ℕ) : ℕ := (round (sNode n d k)).toNat
```

```lean
theorem integerCells_valid {n d : ℕ} (hn : 1 < n) (hd : 1 ≤ d) :
    (integerCells n d).Valid n d
```

`tNode n d k` is the nearest integer to `s_k`; since `s_k ≥ 0` when `n > 1` (`sNode_nonneg`),
`toNat` loses nothing. `integerCells_valid` assumes `n > 1`, which the hypotheses of the
theorems above imply. How
`integerCells` computes these integers from `n` and `d` alone is in the appendix.

The forced changes, [Rounding/ForcedScore.lean](../../ApproxDegOr/Rounding/ForcedScore.lean#L9) and
[Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L93):

```lean
abbrev signAt (d k : ℕ) : ℝ := (-1 : ℝ) ^ (d + k)
```

```lean
theorem solve_forced {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {t : ℕ → ℕ}
    (ht : FloorCeilRounding n d t) (grid : ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1)
    {j : ℕ} (hj : j ∈ (solve n d).changes) :
    let f := DP d (fun i => (t i : ℝ))
    (f.eval ((integerCells n d).near j : ℝ) ≠ signAt d j) ∧
      f.eval ((integerCells n d).other j : ℝ) = signAt d j
```

```lean
theorem changed_iff {n d j : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (hj : j ≤ d) :
    let t := lookupNode (solve n d).nodes
    j ∈ (solve n d).changes ↔
      (DP d (fun i => (t i : ℝ))).eval ((integerCells n d).near j : ℝ) ≠ signAt d j
```

`signAt d j = (−1)^{d+j}` is the level that `D` must take at the `j`-th node. `changed_iff`
gives half of the paper's sentence for the returned nodes: the algorithm changes index `j`
exactly when the interpolant on the returned nodes misses the level `(−1)^{d+j}` at the
starting integer. The other half, that the replacement attains the level, is `solve_forced`
applied to the returned nodes, which form a certifying rounding by `solve_certificate`.
`solve_forced` is stronger than the paper's sentence: for *every* certifying rounding `t`, at
each changed index the starting integer misses the level and the alternative attains it. So
every change the algorithm makes is forced in every certifying rounding.

The degree-zero case and the worked example,
[Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L145):

```lean
theorem solve_zero {n : ℕ} (hn : 0 < n) :
    (solve n 0).polynomial = ⟨[0], 1⟩ ∧ orMinimaxError n 0 = 1 ∧
      ∀ q : ℝ[X], q.natDegree ≤ 0 →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ 1) → q = 0
```

```lean
theorem example_ninety :
    (solve 90 5).nodes.toList = [0, 9, 31, 58, 80, 89] ∧
      (solve 90 5).changes = [1, 4] ∧ (solve 90 5).polynomial.error = 2015761 / 2635825
```

In `solve_zero`, `⟨[0], 1⟩` is the `PolynomialOutput` with coefficient list `[0]`, the zero
polynomial, and error `1`. `example_ninety` runs the algorithm inside Lean's kernel: at
`(n, d) = (90, 5)` it changes index `1` and then index `4`, returns the nodes
`0, 9, 31, 58, 80, 89`, and returns the paper's `α_5(OR_90) = 2015761/2635825`.

The cost counts and bit lengths,
[Rounding/ForcedWork.lean](../../ApproxDegOr/Rounding/ForcedWork.lean#L31) and
[Rounding/ForcedBits.lean](../../ApproxDegOr/Rounding/ForcedBits.lean#L27):

```lean
theorem rationalWork_le (c : Cells) (d : ℕ) : rationalWork c d ≤ 9 * (d + 1) ^ 2
```

```lean
theorem arithmeticWork_le (n d : ℕ) :
    arithmeticWork n d ≤ (d + 1) ^ 2 * (Nat.log 2 n + 12)
```

```lean
def bitBound (n d : ℕ) := 10 * (d + 2) ^ 2 * (Nat.log 2 n + 1) + 1
```

```lean
theorem output_bits {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {q : ℚ}
    (hq : q = (solve n d).polynomial.error ∨ q ∈ (solve n d).polynomial.coefficients) :
    q.num.natAbs.size ≤ bitBound n d ∧ q.den.size ≤ bitBound n d
```

`rationalWork c d` counts the rational operations of the exchange phase and the coefficient
expansion when the integers `near` and `other` are given as the cells `c`; the bound holds for
every `c`, which is the paper's "given the floor, ceiling and nearest integer". The bound
`9(d + 1)²` is the paper's `O(d²)`. `arithmeticWork n d` adds the comparisons that locate the
`s_k` from `n` and `d`; `Nat.log 2 n` is `⌊log₂ n⌋`, and `(d + 1)²(⌊log₂ n⌋ + 12)` is the paper's
`O(d² log(n + 1))`. `x.size` is the number of binary digits of the natural number `x`; a
rational `q` is stored as a reduced fraction with numerator `q.num` and denominator `q.den`.

## Theorem 3: explicit error bounds

**Paper (`thm:explicit`).** Let `n ≥ 2` and `d ≥ 0`, and let
`a = cosh(d ln((√n + 1)/(√n − 1)))`. Then `α_d(OR_n) ≤ 2/(1 + a)`. If `d ≥ 1` and
`d² ≤ (n − 1)/2`, then `α_d(OR_n) ≥ (1 − d⁶/(4n³)) · 2/(1 + a)`. If `n ≥ 8` and
`d ≤ √(n/2) − 1`, then `α_d(OR_n) ≥ 44/(21 + 23 cosh √2) > 0.61`.

The theorems, [Upper.lean](../../ApproxDegOr/Upper.lean#L89) and
[Univariate/SharpPhase.lean](../../ApproxDegOr/Univariate/SharpPhase.lean#L750), where the
second file declares `variable (n d : ℕ)`, so `n` and `d` are the first two explicit arguments:

```lean
theorem cheb_upper_bound (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ∈ range (n + 1),
      |ORu n z - q.eval (z : ℝ)|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
```

```lean
theorem cheb_lower_bound_tail (hd : 1 ≤ d) (hd2 : ((d : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
          * (2 / (1 + Real.cosh ((d : ℝ)
              * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
        ≤ |ORu n z - q.eval (z : ℝ)|
```

```lean
theorem cheb_lower_bound_constant (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1) (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    ∃ z ∈ range (n + 1),
      44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORu n z - q.eval (z : ℝ)|
```

```lean
lemma sharp_constant_gt : (61 : ℝ) / 100 < 44 / (21 + 23 * Real.cosh (Real.sqrt 2))
```

**Reading it.**
- The upper bound exhibits, for every `d` and every `n` with `1 < n` (as a real number, so
  `n ≥ 2`), a polynomial of degree at most `d` with error at most `2/(1 + a)` everywhere.
- The two lower bounds say that every polynomial of degree at most `d` has error at least the
  bound at some point of `{0, …, n}`. Their hypotheses are the paper's, compared in `ℝ`:
  `d ≥ 1` and `d² ≤ (n − 1)/2`; and `n ≥ 8` and `d ≤ √(n/2) − 1`.
- `sharp_constant_gt` is the numerical claim `44/(21 + 23 cosh √2) > 0.61`.
- All arithmetic in the bounds is in `ℝ`: quotients such as `((n : ℝ) - 1) / 2` and
  `(61 : ℝ) / 100` are real numbers, not natural-number quotients.

**Differences from the paper.**
- *Univariate, stated as bounds.* The paper states bounds on `α_d(OR_n)`. Lean states the
  underlying upper and lower bounds on the grid. `explicit_paper_form` in the verification file
  turns them into the paper's three inequalities for `cubeMinimaxError n d`, including
  `0.61 < α_d(OR_n)`.
- *Junk values.* At `n = 1`, `√n − 1 = 0` and Lean's division by zero would make `a = 1`. The
  hypothesis `1 < n` excludes this, as the paper's `n ≥ 2` does, and the other two theorems
  force `n ≥ 3` and `n ≥ 8`.

**Companion statements.** The same bounds on the cube,
[CubeReduction.lean](../../ApproxDegOr/CubeReduction.lean#L298), where the file declares
`variable {n : ℕ}`:

```lean
theorem cube_upper_bound_pm (n d : ℕ) (hn : (1 : ℝ) < (n : ℝ)) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x : Fin n → Bool,
      |ORpm x - evalB p x|
        ≤ 2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
```

```lean
theorem cube_lower_bound_tail {d : ℕ} (hd : 1 ≤ d) (hd2 : (d : ℝ) ^ 2 ≤ ((n : ℝ) - 1) / 2)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, (1 - (d : ℝ) ^ 6 / (4 * (n : ℝ) ^ 3))
        * (2 / (1 + Real.cosh ((d : ℝ) * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))))
      ≤ |ORpm x - evalB p x|
```

```lean
theorem cube_lower_bound_constant {d : ℕ} (hn : 8 ≤ n)
    (hd : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) - 1)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ d) :
    ∃ x : Fin n → Bool, 44 / (21 + 23 * Real.cosh (Real.sqrt 2)) ≤ |ORpm x - evalB p x|
```

**Other results on the error.** The library also proves the phase bound behind Theorem 3
(`cheb_lower_bound_phase`), under two extra hypotheses on `n` and `d` that the paper says hold
whenever `d² < n − 1`; that remark is not formalized. It proves Linial and Nisan's bound
`2/(1 + λa)` for `d² < n − 1` (`cheb_lower_bound`), and the paper's dual polynomials on the
cube (`cor:cube-dual`) for the `0/1`-valued OR: for `n ≥ 1` and `0 < ε < 1/2`, a dual witness
at error `ε` and degree `⌊√((1 − 2ε)/2) · √n⌋` (`exists_dualWitness_OR_sqrt`). With values
`±1` all errors double, so this is the paper's statement at error `2ε` and degree
`⌊√((1 − 2ε)n/2)⌋`.

## What is not formalized

- The asymptotic form of the bounds (`rem:sech`) and the corollary for quantum query algorithms
  (`cor:quantum`), which needs the quantum query model.
- The remark that separation persists up to `d = (π/2 − o(1))√n`. The theorems are stated under
  `s_1 ≥ 1` itself, and `separated_of_sq_le` covers `d ≤ √(n − 1)`.
- The cost model of Theorem 2. The operation counts are formulas that follow the algorithm's
  loops, and their bounds are theorems; that the formulas count what `solve` does is read off
  the definitions. Bit lengths are stated for the output, the scores and the recurrence
  integers, not for every intermediate number.
- The remark that the hypotheses of the phase bound `cheb_lower_bound_phase` hold for all
  `d² < n − 1`. Theorem 3 does not depend on it.
- The paper's other remarks in the introduction, apart from the facts listed above under "Other
  results".

## Check it yourself

[VerifyHeadlineTheorems.lean](VerifyHeadlineTheorems.lean) settles whether the statements on
this page are what the library proves, with complete proofs:

- For each theorem shown on this page, it has a `check_` theorem that restates it word for word
  and is proved by citing the library theorem, nothing more. If the file compiles, the
  library proves exactly the displayed statement.
- The file does not check the *definitions* shown on this page. The `check_` theorems use the
  library's own definitions, so what they mean depends on those. Each definition on this page
  is copied verbatim from the linked source line; compare it there if in doubt.
- After every theorem in the file, `#print axioms` lists the axioms its proof depends on,
  following every dependency down to the axioms, and `#guard_msgs` fails the compilation unless
  the list is exactly `propext`, `Classical.choice` and `Quot.sound`, Lean's three standard
  axioms. An unfinished proof anywhere beneath a theorem would show up as `sorryAx`.
- It also proves the small facts this page cites (`main_paper_form`, `solve_paper_form`,
  `explicit_paper_form`, `solve_lift_optimal`, `BP_eq_DP_eval_of_card`, `separated_of_sq_le`,
  `sNode_eq_sin_sq`, `sNode_ends` and the bounds on `orMinimaxError`), checks the output of
  `#eval ApproxDegOr.Forced.solve 90 5`, and contains the example of the reading guide.

Lean's kernel checks every proof when the library is compiled. Compiling this file loads the
compiled library and does not check the library's proofs again, so build the library first. To
run the check, install [elan](https://lean-lang.org/install/), then:

```sh
git clone https://github.com/troyjlee/approx-degree-or.git
cd approx-degree-or
lake exe cache get
lake build ApproxDegOr.CubeReduction ApproxDegOr.Rounding.ForcedBits
lake env lean papers/Lee26-chebyshev-rounding/VerifyHeadlineTheorems.lean
```

The last command prints nothing when every check passes. The library's own axiom checks, for a
longer list of theorems, are in
[ApproxDegOrChecks/Axioms.lean](../../ApproxDegOrChecks/Axioms.lean) and run with `lake build`.

## Appendix: the algorithm and its cost counts

You do not need this appendix to read Theorem 2: `solve_correct` and its companions say what
the output is, whatever `solve` does inside. It shows how `solve` and the cost counts are
built, for readers who want to compare them with the paper's algorithm.

`solve` reads the starting integers, runs the exchange loop (`outcome`), and expands the
output polynomial from the final nodes
([Rounding/ForcedAlgorithm.lean](../../ApproxDegOr/Rounding/ForcedAlgorithm.lean#L19),
[Rounding/ForcedCoefficients.lean](../../ApproxDegOr/Rounding/ForcedCoefficients.lean#L121)):

```lean
def solve (n d : ℕ) : Solution :=
  let c := integerCells n d
  let r := outcome c d
  let remaining := indices r.remaining
  let a := Array.ofFn fun j : Fin (d + 1) => c.atSet remaining j
  ⟨a, r.changes, r.visits, fromNodes n d (lookupNode a)⟩
```

```lean
def fromNodes (n d : ℕ) (t : ℕ → ℕ) : PolynomialOutput :=
  let a := (expand t (weights d t) (d + 1)).2
  let e := 2 / (1 + horner n a)
  ⟨coeffAdd (scale e a) [-1], e⟩
```

At index `j`, `c.atSet remaining j` is `near j` if `j` was never changed and `other j` if it was.
`fromNodes` expands `D` from the barycentric weights, evaluates it at `n` by Horner's rule, and
returns `2/(1 + D(n)) · D − 1` and `2/(1 + D(n))`, in exact rational arithmetic.

The exchange loop ([Rounding/ForcedLoop.lean](../../ApproxDegOr/Rounding/ForcedLoop.lean#L15),
[Rounding/ForcedOptimal.lean](../../ApproxDegOr/Rounding/ForcedOptimal.lean#L68)):

```lean
def initialRows (d : ℕ) (c : Cells) : List Row :=
  let weights := Array.ofFn fun j : Fin (d + 1) => rationalWeight d c j
  ((List.range (d + 1)).filter (fun k => 0 < k ∧ k < d ∧ c.near k ≠ c.other k)).map fun k =>
    (k, 2 * ((c.other k : ℚ) - c.near k) * ∑ j ∈ (range (d + 1)).filter (fun j => Odd (j + k)),
      weights[j]?.getD 0 / ((c.other k : ℚ) - c.near j))
```

```lean
def updateRows (c : Cells) (p : Row) (rows : List Row) : List Row :=
  (rows.filter (fun r => r.1 ≠ p.1)).map fun r =>
    (r.1, (((c.other r.1 : ℚ) - c.near p.1) * r.2 - ((c.other r.1 : ℚ) - c.near r.1) * p.2) /
      ((c.other r.1 : ℚ) - c.other p.1))
```

```lean
def run (c : Cells) : ℕ → List Row → Outcome
  | 0, rows => ⟨rows, [], 0⟩
  | fuel + 1, rows =>
    match rows.argmax Prod.snd with
    | none => ⟨rows, [], rows.length⟩
    | some p =>
      if 0 < p.2 then
        let r := run c fuel (updateRows c p rows)
        ⟨r.remaining, p.1 :: r.changes, 2 * rows.length + r.visits⟩
      else ⟨rows, [], rows.length⟩
```

```lean
def outcome (c : Cells) (d : ℕ) := run c (d - 1) (initialRows d c)
```

A `Row` is a pair `(k, score)` of an index and a rational number. `initialRows` makes one row for
each interior index `k` whose two integers differ, in increasing order of `k`. Its score is the
paper's overshoot score at the alternative integer `u_k = other k`, in barycentric form:
`2(u_k − t_k) ∑_{j+k odd} w_j/(u_k − t_j)`, where `t_j = near j` are the starting nodes and
`w_j = |∏_{i≠j} (t_j − t_i)^{−1}|` their weights (`rationalWeight`). The library's
`score_eq_bary` proves that this barycentric form equals the library's `score`: the overshoot
`D(u_k) − (−1)^{d+k}` of the interpolant at `u_k`, divided by a nodal polynomial evaluated at
`u_k`. `score_update` proves the update rule in `updateRows`. `run` takes the row with the largest
score; `List.argmax` keeps the first maximum, so ties go to the smallest index. If that score is
positive, `run` records the change, drops the row, updates the other scores, and continues;
otherwise it stops. `outcome` gives the loop `d − 1` rounds of fuel, which is why
`s.changes.length ≤ d − 1` holds by construction. That the loop, so capped, still ends at a
certifying rounding is the content of `solve_certificate` and `solve_correct`.

The starting integers come from a binary search that compares `s_k` with half-integers using an
exact integer recurrence ([Rounding/ForcedInit.lean](../../ApproxDegOr/Rounding/ForcedInit.lean#L36)):

```lean
structure RoundingInfo where
  points : ℕ × ℕ
  comparisons : ℕ
  deriving Repr
```

```lean
def roundingInfo (n d k : ℕ) : RoundingInfo :=
  if k = 0 then ⟨(0, 0), 0⟩ else if k = d then ⟨(n - 1, n - 1), 0⟩ else
    let cmp := halfCompare (n - 1) d k
    let r := floorSearch (fun j => decide (cmp (2 * j) ≠ .lt)) (Nat.log 2 n + 1) 0 n
    if cmp (2 * r.1) = .eq then ⟨(r.1, r.1), r.2 + 1⟩
    else if cmp (2 * r.1 + 1) = .lt then ⟨(r.1, r.1 + 1), r.2 + 2⟩
    else ⟨(r.1 + 1, r.1), r.2 + 2⟩
```

```lean
def integerCells (n d : ℕ) : Cells :=
  let table := Array.ofFn fun k : Fin (d + 1) => (roundingInfo n d k).points
  ⟨fun k => (table[k]?.getD (0, 0)).1, fun k => (table[k]?.getD (0, 0)).2⟩
```

`points` is the pair `(near k, other k)`, and `comparisons` counts the comparisons the search
made; `floorSearch` returns its step count as `r.2`. The cost counts
([Rounding/ForcedWork.lean](../../ApproxDegOr/Rounding/ForcedWork.lean#L9)):

```lean
def comparisons (n d : ℕ) := ∑ k ∈ range (d + 1), (roundingInfo n d k).comparisons
```

```lean
def rationalWork (c : Cells) (d : ℕ) :=
  2 * weightTerms d + scoreTerms c d + (outcome c d).visits +
    expansionTerms (support c d) d + (d + 2)
```

```lean
def arithmeticWork (n d : ℕ) :=
  d * comparisons n d + rationalWork (integerCells n d) d
```

The private terms of `rationalWork` count loop bodies: `weightTerms d` counts the products in
one table of barycentric weights (there are two tables), `scoreTerms c d` the terms of the
initial score sums, `visits` the rows the exchange loop examines, `expansionTerms` the entries of
the coefficient lists built while expanding `D`, and `d + 2` the final normalization. Each loop
body does a bounded number of rational operations. In `arithmeticWork`, each comparison takes
at most `d − 1` steps of the integer recurrence, which the factor `d` covers.
