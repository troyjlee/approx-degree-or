import ApproxDegOr.Rounding.PairedMoments
import ApproxDegOr.Rounding.SeparatedGeometry
import ApproxDegOr.Rounding.FiniteBounds

/-! # Scalar estimates for the integrals on the faces of the moment box -/

namespace ApproxDegOr.PairedMoments

open Finset Real
noncomputable section

/-- A fourth-order rational majorant on the unit interval. -/
def expUpper (x : ℝ) : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + 5 * x ^ 4 / 96

theorem exp_le_expUpper {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ expUpper x := by
  have h := Real.exp_bound' hx h1 (n := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  unfold expUpper
  linarith only [h]

/-- The integral of `t * expUpper (a*t)` from zero to `x`. -/
def crossPrimitive (a x : ℝ) : ℝ :=
  x ^ 2 / 2 + a * x ^ 3 / 3 + a ^ 2 * x ^ 4 / 8 + a ^ 3 * x ^ 5 / 30 + 5 * a ^ 4 * x ^ 6 / 576

theorem crossPrimitive_deriv (a x : ℝ) :
    HasDerivAt (crossPrimitive a) (x * expUpper (a * x)) x := by
  unfold crossPrimitive expUpper
  convert! (by fun_prop : DifferentiableAt ℝ
    (fun t : ℝ ↦ t ^ 2 / 2 + a * t ^ 3 / 3 + a ^ 2 * t ^ 4 / 8 + a ^ 3 * t ^ 5 / 30
      + 5 * a ^ 4 * t ^ 6 / 576) x).hasDerivAt
    using 1
  simp (disch := fun_prop) [deriv_div_const]
  ring

/-- Lower logarithm bound for factors in the cardinal product. -/
theorem log_factor_lower {u a : ℝ} (ha : |u| ≤ a) (ha1 : a < 1) :
    u - u ^ 2 / (2 * (1 - a)) ≤ log (1 + u) := by
  have ha0 := (abs_nonneg u).trans ha
  have hu := abs_le.mp ha
  let F (t : ℝ) := log (1 + t * u) - t * u + u ^ 2 / (2 * (1 - a)) * t ^ 2
  have hpos (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < 1 + t * u := by
    have := mul_nonneg ht.1 (by linarith [hu.1] : 0 ≤ u + a)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ha0]
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt F
      (u / (1 + t * u) - u + u ^ 2 / (1 - a) * t) t := by
    have hlin := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const u)
    have h := ((hlin.log (hpos t ht).ne').sub ((hasDerivAt_id t).mul_const u)).add
      ((hasDerivAt_pow 2 t).const_mul (u ^ 2 / (2 * (1 - a))))
    convert! h using 1
    simp
    field_simp [(sub_pos.mpr ha1).ne']
  have hmon : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hd t ht').deriv]
    have hlow : 1 - a ≤ 1 + t * u := by
      nlinarith [mul_nonneg ht'.1 (show 0 ≤ u + a by linarith [hu.1]),
        mul_nonneg (sub_nonneg.mpr ht'.2) ha0]
    have hident : u / (1 + t * u) - u + u ^ 2 / (1 - a) * t =
        (t * u ^ 2) * ((1 + t * u) - (1 - a)) / ((1 - a) * (1 + t * u)) := by
      set v := 1 + t * u
      set w := 1 - a
      have hv : v ≠ 0 := (hpos t ht').ne'
      have hw : w ≠ 0 := (sub_pos.mpr ha1).ne'
      field_simp [hv, hw]
      dsimp [v, w]
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg (mul_nonneg ht'.1 (sq_nonneg _)) (sub_nonneg.mpr hlow))
      (mul_nonneg (sub_nonneg.mpr ha1.le) (hpos _ ht').le)
  have h := hmon (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (by norm_num)
  norm_num [F] at h
  linarith

/-- Elementwise log estimates control a whole product using just its first
two power sums. -/
theorem product_enclosure {ι : Type*} (I : Finset ι) (u : ι → ℝ) {a : ℝ}
    (ha : a < 1) (hu : ∀ i ∈ I, |u i| ≤ a) :
    exp ((∑ i ∈ I, u i) - (∑ i ∈ I, u i ^ 2) / (2 * (1 - a))) ≤ ∏ i ∈ I, (1 + u i) ∧
    (∏ i ∈ I, (1 + u i)) ≤ exp (∑ i ∈ I, u i) := by
  have hp i (hi : i ∈ I) : 0 < 1 + u i := by have := (abs_le.mp (hu i hi)).1; linarith
  have he : exp (∑ i ∈ I, log (1 + u i)) = ∏ i ∈ I, (1 + u i) := by
    rw [Real.exp_sum]; exact prod_congr rfl fun i hi ↦ exp_log (hp i hi)
  constructor
  · rw [← he, exp_le_exp, sum_div, ← sum_sub_distrib]
    exact sum_le_sum fun i hi ↦ log_factor_lower (hu i hi) ha
  · rw [← he, exp_le_exp]
    exact sum_le_sum fun i hi ↦ by linarith [log_le_sub_one_of_pos (hp i hi)]

/-- The first four values of the parameters dominate all rows farther from an endpoint. -/
def uBound (m : ℕ) : ℝ := 3 / (4 * (m : ℝ) ^ 2)
def gapBound (m : ℕ) : ℝ := if m ≤ 2 then 279 / 100 else 6 * (m : ℝ) / 5
def squaresBound (m : ℕ) : ℝ :=
  if m = 1 then uBound 1 / gapBound 1
  else if m = 2 then (2 / gapBound 2 + uBound 2) / gapBound 2 else 203 / (100 * (m : ℝ) ^ 2)
def slope (m : ℕ) : ℝ := if m = 1 then uBound m else uBound m + 1 / gapBound m

def crossBound (m : ℕ) : ℝ := if m ≤ 1 then 191 / 1000 else if m = 2 then 237 / 1000 else 261 / 1000
def diagonalBound (m : ℕ) : ℝ :=
  if m ≤ 1 then 24 / 1000 else if m = 2 then 262 / 1000
  else if m = 3 then 372 / 1000 else 418 / 1000

theorem moment_constants {m : ℕ} (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    let r := radius m
    let R := 1 / 2 + r
    let A := slope m
    let C := (expUpper (R * uBound m) - 1) / R
    (crossPrimitive A R + crossPrimitive A (1 / 2 - r)) / 2 < crossBound m ∧
    diagonalBound m < r - C / 2 * (r ^ 2 + 1 / 4) -
      squaresBound m * (R ^ 3 + (1 / 2 - r) ^ 3) / (12 * (1 - R / gapBound m)) := by
  interval_cases m <;> norm_num [radius, slope, uBound, gapBound, squaresBound,
    expUpper, crossPrimitive, crossBound, diagonalBound]

/-- The pointwise majorant for nodes to the left of `k` in the first half. -/
def leftWeight (k j : ℕ) : ℝ := 1 / (j : ℝ) ^ 2 + (π / 2) * (1 / ((k : ℝ) ^ 2 - (j : ℝ) ^ 2))

private lemma leftWeight_ge {k j : ℕ} (hj : j < k) : 1 / (j : ℝ) ^ 2 ≤ leftWeight k j := by
  have h : (j : ℝ) ^ 2 < (k : ℝ) ^ 2 := by exact_mod_cast Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity)
    (one_div_nonneg.mpr (sub_nonneg.mpr h.le)))

/-- The existing bounds on `A_k + B_k` and `A_k + 4 B_k` yield the required
uniform estimate by a convex combination. -/
theorem sum_leftWeight (k : ℕ) : ∑ j ∈ Ico 1 k, leftWeight k j ≤ 1875 / 1000 := by
  simp only [leftWeight, sum_add_distrib, ← mul_sum]
  change Am k + π / 2 * Bm k ≤ _
  have hB : 0 ≤ Bm k := by
    apply sum_nonneg
    intro j hj
    have h : (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (mem_Ico.mp hj).2.le 2
    exact one_div_nonneg.mpr (sub_nonneg.mpr h)
  have hπ : π / 2 ≤ 1571 / 1000 := by linarith [pi_lt_d4]
  linarith [mul_le_mul_of_nonneg_right hπ hB, AB1 k, AB2 k]

theorem weighted_left_tail {k : ℕ} (hk : 3 ≤ k) :
    ∑ j ∈ Ico 1 k, crossBound j * leftWeight k j ≤ 414 / 1000 := by
  let w := leftWeight k
  have ht : (∑ j ∈ Ico 3 k, crossBound j * w j) = 261 / 1000 * ∑ j ∈ Ico 3 k, w j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj3 := (mem_Ico.mp hj).1
    simp [crossBound, show ¬j ≤ 1 by omega, show j ≠ 2 by omega]
  have hdecomp (f : ℕ → ℝ) :
      (∑ j ∈ Ico 1 k, f j) = f 1 + f 2 + ∑ j ∈ Ico 3 k, f j := by
    rw [← sum_Ico_consecutive f (by decide : 1 ≤ 3) hk]
    norm_num [sum_Ico_succ_top]
  have htotal := sum_leftWeight k
  change ∑ j ∈ Ico 1 k, w j ≤ _ at htotal
  rw [hdecomp] at htotal
  change ∑ j ∈ Ico 1 k, crossBound j * w j ≤ _
  rw [hdecomp, ht]
  have h1 : 1 ≤ w 1 := by simpa using leftWeight_ge (show 1 < k by omega)
  have h2 : 1 / 4 ≤ w 2 := by convert leftWeight_ge (show 2 < k by omega) using 1; norm_num
  norm_num [crossBound]
  linarith

/-- The small rows use the exact weight at `k=2` and a sharper sum at `k=3`. -/
theorem small_left_bounds :
    4 / 3 * crossBound 1 < 255 / 1000 ∧
    ∑ j ∈ Ico 1 3, crossBound j * leftWeight 3 j < 363 / 1000 := by
  norm_num [crossBound, leftWeight, sum_Ico_succ_top]
  linarith [pi_lt_d4]

theorem right_bound (k : ℕ) {p : ℝ}
    (hp : p ≤ if k = 1 then 51 / 1000 else if k = 2 then 202 / 1000
      else if k = 3 then 4 / 10 else 1 / 2) :
    261 / 1000 * (3 / 4 + π ^ 2 / 6 * p - (1 - p) / (k + 1 : ℝ) ^ 2) <
      if k = 1 then 156 / 1000 else if k = 2 then 260 / 1000
      else if k = 3 then 358 / 1000 else 411 / 1000 := by
  have hπ : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ pi_pos.le (by linarith [pi_lt_d6]) 2
  split_ifs at hp ⊢ with h1 h2 h3
  · subst k; norm_num; nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hp)]
  · subst k; norm_num; nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hp)]
  · subst k; norm_num; nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hp)]
  · have h0 : 0 ≤ (1 - p) / (k + 1 : ℝ) ^ 2 := by apply div_nonneg <;> [linarith; positivity]
    nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.mpr hp)]

end
end ApproxDegOr.PairedMoments
