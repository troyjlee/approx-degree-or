import ApproxDegOr.Rounding.TwoSidedSum

set_option linter.style.header false

/-!
# High-order Taylor sandwiches and the part-(ii) unimodality inequality

Mathlib provides only order-2/3 trig bounds (`cos ≥ 1 - x²/2`, `sin ≥ x - x³/6`)
restricted to `|x| ≤ 1`.  Bootstrapping four more levels by the derivative-
monotonicity argument (each bound's derivative is the previous bound), valid on
all of `[0,∞)`:

* `cos_le_taylor4`, `sin_le_taylor5`, `cos_ge_taylor6`, `sin_ge_taylor7`.

From these, `E_pos` proves the elementary inequality
`E(u) = u²(1-cos u) + u sin u(1+2cos u) - 3sin²u > 0` on `(0, π/2]` — the rigorous
form of the "companion-script" unimodality claim behind part (ii)'s `k > d/2`
case (`ρ(z) = -ψ'(z)/φ'(z)` increasing ⟺ `E(2z) > 0`).  `E` vanishes to 6th order
at `0`, so the proof bounds it below by `u⁶ P(u²)` (all four sandwiches feed in)
with `P > 0` on `[0, 5/2]`.
-/

namespace ApproxDegOr

open Real Set


/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0` (order-4 Taylor upper bound). -/
lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t, deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
    intro t; simp (disch := fun_prop) [f]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have htp : (0:ℝ) < t := by rw [interior_Ici] at ht; exact ht
    linarith [Real.sin_ge_sub_cube (le_of_lt htp)]
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici hx hx
  rw [h0] at this; simp only [f] at this; linarith

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0` (order-5 Taylor upper bound). -/
lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t, deriv f t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    intro t; simp (disch := fun_prop) [f]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have htp : (0:ℝ) < t := by rw [interior_Ici] at ht; exact ht
    linarith [cos_le_taylor4 (le_of_lt htp)]
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici hx hx
  rw [h0] at this; simp only [f] at this; linarith

/-- `cos x ≥ 1 - x²/2 + x⁴/24 - x⁶/720` for `x ≥ 0` (order-6 Taylor lower bound). -/
lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hderiv : ∀ t, deriv f t = (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    intro t; simp (disch := fun_prop) [f]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have htp : (0:ℝ) < t := by rw [interior_Ici] at ht; exact ht
    linarith [sin_le_taylor5 (le_of_lt htp)]
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici hx hx
  rw [h0] at this; simp only [f] at this; linarith

/-- `sin x ≥ x - x³/6 + x⁵/120 - x⁷/5040` for `x ≥ 0` (order-7 Taylor lower bound). -/
lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hderiv : ∀ t, deriv f t = Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    intro t; simp (disch := fun_prop) [f]; ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hderiv]
    have htp : (0:ℝ) < t := by rw [interior_Ici] at ht; exact ht
    linarith [cos_ge_taylor6 (le_of_lt htp)]
  have h0 : f 0 = 0 := by simp [f]
  have := hmono Set.self_mem_Ici hx hx
  rw [h0] at this; simp only [f] at this; linarith


/-- The unimodality inequality `E(u) > 0` for `u ∈ (0, π/2]`, where
`E(u) = u²(1-cos u) + u sin u(1+2cos u) - 3sin²u`.  This is the rigorous form of
part (ii)'s "companion-script" unimodality claim.  Proved by bounding `E` below
by `u⁶ P(u²)` via the order-4/5/6/7 Taylor sandwiches, with `P > 0` on `[0,5/2]`. -/
lemma E_pos {u : ℝ} (hu0 : 0 < u) (hu : u ≤ Real.pi / 2) :
    0 < u ^ 2 * (1 - Real.cos u) + u * Real.sin u * (1 + 2 * Real.cos u) - 3 * Real.sin u ^ 2 := by
  have hu0' : 0 ≤ u := le_of_lt hu0
  have hcosup := cos_le_taylor4 hu0'
  have hsinup := sin_le_taylor5 hu0'
  have hcoslo := cos_ge_taylor6 hu0'
  have hsinlo := sin_ge_taylor7 hu0'
  have hsinpos : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0' (by linarith [Real.pi_pos])
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hu2 : u ^ 2 ≤ 5 / 2 := by nlinarith [hu, hu0', Real.pi_pos, hpi2]
  have hv : (0:ℝ) ≤ 5 / 2 - u ^ 2 := by linarith
  have hsinlo0 : 0 ≤ u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 := by
    nlinarith [hu0', hu2, sq_nonneg u, mul_nonneg hu0' hv, mul_nonneg (mul_nonneg hu0' hv) (sq_nonneg u)]
  have h1p2coslo0 : 0 ≤ 1 + 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) := by
    nlinarith [hu2, sq_nonneg u, mul_nonneg hv (sq_nonneg u), mul_nonneg hv (sq_nonneg (u ^ 2))]
  have hprod : (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        * (1 + 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
      ≤ Real.sin u * (1 + 2 * Real.cos u) := mul_le_mul hsinlo (by linarith) h1p2coslo0 hsinpos
  have hT1 : u ^ 2 * (u ^ 2 / 2 - u ^ 4 / 24) ≤ u ^ 2 * (1 - Real.cos u) := by
    nlinarith [hcosup, sq_nonneg u]
  have hT2 : u * ((u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        * (1 + 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)))
      ≤ u * (Real.sin u * (1 + 2 * Real.cos u)) := mul_le_mul_of_nonneg_left hprod hu0'
  have hT3 : Real.sin u ^ 2 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 := by
    nlinarith [hsinup, hsinpos]
  have hP : 0 < 1 / 10 - 29 * u ^ 2 / 1680 + 347 * u ^ 4 / 302400 - u ^ 6 / 25200
      + u ^ 8 / 1814400 := by
    nlinarith [hu2, sq_nonneg u, mul_nonneg hv (sq_nonneg (u ^ 2)), mul_nonneg hv (sq_nonneg u),
      hv, sq_nonneg (u ^ 2), sq_nonneg (u ^ 3), sq_nonneg (u ^ 4)]
  have hElow : 0 < u ^ 2 * (u ^ 2 / 2 - u ^ 4 / 24)
      + u * ((u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        * (1 + 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)))
      - 3 * (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 := by
    have heq : u ^ 2 * (u ^ 2 / 2 - u ^ 4 / 24)
        + u * ((u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
          * (1 + 2 * (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)))
        - 3 * (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2
        = u ^ 6 * (1 / 10 - 29 * u ^ 2 / 1680 + 347 * u ^ 4 / 302400 - u ^ 6 / 25200
          + u ^ 8 / 1814400) := by ring
    rw [heq]; exact mul_pos (pow_pos hu0 6) hP
  nlinarith [hT1, hT2, hT3, hElow]

end ApproxDegOr
