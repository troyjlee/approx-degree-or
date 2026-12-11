import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option linter.style.header false

/-!
# Exact trigonometric identities for the Step-3 sums (`thm:inwardexp`)

Step 3 of the mirror bound evaluates three sums over the Chebyshev extrema
`ξ_j = sin²(jh)` (`h = π/2d`, `λ_i = sin(2ih) = sin θ_i`) by *exact*
trigonometric identities.  This file collects those identities:

* `sin_sq_sub_sin_sq` — `sin²A − sin²B = sin(A−B) sin(A+B)`, which factors the
  node differences `ξ_k − ξ_{k∓m}`;
* `cot_add_cot`, `cot_sub_cot` — the cotangent addition formulas;
* `inv_sin_sq_sub_sin_sq` — the reciprocal `1/(ξ_A − ξ_B)` written through
  cotangents, the shape summed by telescoping in Step 3;
* `sin_two_mul_sq` — `λ² = 4 ξ (1 − ξ)`, linking `(λ_k/λ_i)²` to `ξ`;
* `partial_fraction` — the decomposition
  `y(1−y)/(x(1−x)(x−y)) = 1/(x−y) − (1−y)/x + y/(1−x)` behind the `Q_k^+` bound.

These are the algebra of Step 3.  The remaining, harder content — the actual
sum asymptotics (`Σ csc² = (4d²−1)/3`, harmonic-number bounds, the resulting
`T_k ≤ 1.39 d²`, `T_k^+ ≤ d²`, `Q_k^+ < (5/3) d²`) — is not formalized here.
-/

namespace ApproxDegOr

open Real

/-- `sin²A − sin²B = sin(A−B) · sin(A+B)`: factors the differences of Chebyshev
extrema `ξ_j = sin²(jh)`. -/
lemma sin_sq_sub_sin_sq (A B : ℝ) : sin A ^ 2 - sin B ^ 2 = sin (A - B) * sin (A + B) := by
  rw [sin_sub, sin_add]; nlinarith [sin_sq_add_cos_sq A, sin_sq_add_cos_sq B]

/-- `λ² = 4 ξ (1 − ξ)` with `λ = sin 2θ`, `ξ = sin²θ`. -/
lemma sin_two_mul_sq (θ : ℝ) : sin (2 * θ) ^ 2 = 4 * sin θ ^ 2 * (1 - sin θ ^ 2) := by
  rw [sin_two_mul]; nlinarith [sin_sq_add_cos_sq θ]

/-- Cotangent addition: `cot a + cot b = sin(a+b)/(sin a · sin b)`. -/
lemma cot_add_cot {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    cot a + cot b = sin (a + b) / (sin a * sin b) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_add]; field_simp; ring

/-- Cotangent subtraction: `cot a − cot b = sin(b−a)/(sin a · sin b)`. -/
lemma cot_sub_cot {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) :
    cot a - cot b = sin (b - a) / (sin a * sin b) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_sub]; field_simp

/-- **The reciprocal node-difference identity** (Step 3).  With `A = kh`,
`B = (k∓m)h`, this is `1/(ξ_k − ξ_{k∓m}) = (cot(A−B) + cot(A+B))/λ_k`, the term
summed by cotangent telescoping. -/
lemma inv_sin_sq_sub_sin_sq {A B : ℝ} (hAB : sin (A - B) ≠ 0) (hApB : sin (A + B) ≠ 0)
    (h2A : sin (2 * A) ≠ 0) :
    (sin A ^ 2 - sin B ^ 2)⁻¹ = (cot (A - B) + cot (A + B)) / sin (2 * A) := by
  rw [sin_sq_sub_sin_sq, cot_add_cot hAB hApB, show A - B + (A + B) = 2 * A from by ring,
    div_div, mul_comm (sin (A - B) * sin (A + B)) (sin (2 * A)), ← div_div, div_self h2A, one_div]

/-- **The `Q_k^+` partial fraction** (Step 3).  With `x = ξ_i`, `y = ξ_k`, and
`(λ_k/λ_i)² = y(1−y)/(x(1−x))` (`sin_two_mul_sq`),
`(λ_k/λ_i)²/(ξ_i − ξ_k) = 1/(x−y) − (1−y)/x + y/(1−x)`. -/
lemma partial_fraction {x y : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxy : x ≠ y) :
    y * (1 - y) / (x * (1 - x) * (x - y)) = 1 / (x - y) - (1 - y) / x + y / (1 - x) := by
  have h1 : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have h2 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp
  ring

end ApproxDegOr
