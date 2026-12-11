import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option linter.style.header false

/-!
# Deficiency and penalty estimates (Step 5 of `thm:inwardexp` of [Lee])

In the mirror bound, the deviation of the interpolant from the Chebyshev
comparison at a perturbed point of angular displacement `u` is measured by the
*deficiency* `1 - cos u = 2 sin²(u/2)` (for the tested point `w`) and the
*penalties* `η_i = 1 - cos(dφ_i)` (for the rounded nodes).  Step 5 bounds these:
the penalties from above by the quadratic `x²/2`, and the deficiency from below
by `x²/2` minus a quartic correction.

Combined with the `eq:psi` displacement bounds (Step 4) as hypotheses, these
give the explicit Step-5 outputs `penalty_bound` (`η_i ≤ 1.05 κ_i δ_i²/N²`) and
`deficiency_bound` (`Def(w) ≥ 0.906 κ_k a²/N²`, κ = 2d²/λ²) that feed the
Step-6 assembly.
-/

namespace ApproxDegOr

open Real

/-- **Penalty upper bound.**  `η = 1 - cos x ≤ x²/2` (the paper's
`η_i = 2 sin²(dφ_i/2) ≤ (dφ_i)²/2`). -/
lemma one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x); linarith

/-- **Deficiency Taylor bound.**  For `|x| ≤ 1`,
`x²/2 - (5/96) x⁴ ≤ 1 - cos x`, from the quartic Taylor estimate `cos_bound`. -/
lemma one_sub_cos_ge {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 / 2 - (5 / 96) * x ^ 4 ≤ 1 - Real.cos x := by
  have h := Real.cos_bound hx
  rw [abs_le] at h
  have h2 : |x| ^ 4 = x ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  nlinarith [h.2, h2]

/-- **The deficiency estimate** (`thm:inwardexp`, Step 5).  If the deviation
angle `u` is trapped between `0 ≤ ℓ ≤ u ≤ β ≤ 1`, then the deficiency is bounded
below by `(1 - (5/48) β²) ℓ² / 2`.  (In the paper, `u = dΔ`, the lower bound
`ℓ` comes from `Δ ≥ 1.91 a/(Nλ_k)`, and `β ≤ 0.24` from `dΔ/2 ≤ 0.12`, giving
`Def(w) ≳ ℓ²/2`.) -/
lemma deficiency_lower {u ℓ β : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓu : ℓ ≤ u) (huβ : u ≤ β) (hβ : β ≤ 1) :
    (1 - (5 / 48) * β ^ 2) * ℓ ^ 2 / 2 ≤ 1 - Real.cos u := by
  have hu1 : |u| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h := one_sub_cos_ge hu1
  have hu2 : ℓ ^ 2 ≤ u ^ 2 := by nlinarith
  have hu3 : u ^ 2 ≤ β ^ 2 := by nlinarith
  have hfac : (0 : ℝ) ≤ 1 - (5 / 48) * u ^ 2 := by nlinarith
  have hA : (0 : ℝ) ≤ (u ^ 2 - ℓ ^ 2) * (1 - (5 / 48) * u ^ 2) := mul_nonneg (by linarith) hfac
  have hB : (0 : ℝ) ≤ ℓ ^ 2 * ((5 / 48) * (β ^ 2 - u ^ 2)) := mul_nonneg (sq_nonneg ℓ) (by nlinarith)
  nlinarith [h, hA, hB]

/-- **Penalty bound** (Step 5).  With the eq:psi displacement bound
`φ ≤ 2.049 |δ|/(Nλ)`, the penalty `η = 1 - cos(dφ) ≤ 1.05 κ δ²/N²`
(`κ = 2d²/λ²`). -/
lemma penalty_bound {N d lam δ φ : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hd : 0 < d)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2.049 * |δ| / (N * lam)) :
    1 - Real.cos (d * φ) ≤ 1.05 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2 := by
  refine le_trans (one_sub_cos_le (d * φ)) ?_
  have hdφ0 : 0 ≤ d * φ := mul_nonneg hd.le hφ0
  have hub : d * φ ≤ 2.049 * |δ| * d / (N * lam) := by
    calc d * φ ≤ d * (2.049 * |δ| / (N * lam)) := mul_le_mul_of_nonneg_left hφ hd.le
      _ = 2.049 * |δ| * d / (N * lam) := by ring
  have hsq : (d * φ) ^ 2 ≤ (2.049 * |δ| * d / (N * lam)) ^ 2 := pow_le_pow_left₀ hdφ0 hub 2
  have hkey : (2.049 * |δ| * d / (N * lam)) ^ 2 / 2 ≤ 1.05 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2 := by
    rw [show (2.049 * |δ| * d / (N * lam)) ^ 2 = 2.049 ^ 2 * |δ| ^ 2 * d ^ 2 / (N ^ 2 * lam ^ 2)
      from by ring, sq_abs]
    rw [← sub_nonneg,
      show 1.05 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2 - 2.049 ^ 2 * δ ^ 2 * d ^ 2 / (N ^ 2 * lam ^ 2) / 2
        = (1.05 * 2 - 2.049 ^ 2 / 2) * (δ ^ 2 * d ^ 2) / (N ^ 2 * lam ^ 2) from by field_simp]
    apply div_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)
  linarith [hsq, hkey]

/-- **Deficiency bound** (Step 5).  With the eq:psi displacement bounds
`Δ ≥ 1.91 a/(Nλ)` and `dΔ/2 ≤ 0.12`, the deficiency
`1 - cos(dΔ) ≥ 0.906 κ a²/N²` (`κ = 2d²/λ²`). -/
lemma deficiency_bound {N d lam a Δ : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hd : 0 < d)
    (ha : 0 ≤ a) (hΔlo : 1.91 * a / (N * lam) ≤ Δ) (hΔhi : d * Δ / 2 ≤ 0.12) :
    0.906 * (2 * d ^ 2 / lam ^ 2) * a ^ 2 / N ^ 2 ≤ 1 - Real.cos (d * Δ) := by
  have hℓ0 : (0 : ℝ) ≤ 1.91 * a * d / (N * lam) := by positivity
  have hℓu : 1.91 * a * d / (N * lam) ≤ d * Δ := by
    calc 1.91 * a * d / (N * lam) = d * (1.91 * a / (N * lam)) := by ring
      _ ≤ d * Δ := mul_le_mul_of_nonneg_left hΔlo hd.le
  have huβ : d * Δ ≤ 0.24 := by linarith
  have hdef := deficiency_lower hℓ0 hℓu huβ (by norm_num)
  refine le_trans ?_ hdef
  rw [← sub_nonneg,
    show (1 - 5 / 48 * (0.24 : ℝ) ^ 2) * (1.91 * a * d / (N * lam)) ^ 2 / 2
        - 0.906 * (2 * d ^ 2 / lam ^ 2) * a ^ 2 / N ^ 2
      = ((1 - 5 / 48 * (0.24 : ℝ) ^ 2) * 1.91 ^ 2 / 2 - 0.906 * 2) * (a ^ 2 * d ^ 2)
        / (N ^ 2 * lam ^ 2) from by field_simp]
  apply div_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)

end ApproxDegOr
