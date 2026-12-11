import ApproxDegOr.Rounding.MomentBounds

/-! # Integrating cardinal-product bounds over a split pair -/

namespace ApproxDegOr.PairedMoments
open Polynomial Finset Real Set
open scoped Interval
noncomputable section

/-- A symmetric pointwise majorant for the integrand integrates in either orientation. -/
private theorem abs_oriented_integral {f M g : ℝ → ℝ} {s δ R : ℝ}
    (hδ : |δ| ≤ R) (hM : ∀ x, HasDerivAt M (g x) x) (hg : Continuous g)
    (h0 : M 0 = 0) (hf : ∀ t, |t| ≤ R → |f (s + t)| ≤ g |t|) :
    |∫ x in s..s + δ, f x| ≤ M |δ| := by
  let ε : ℝ := if 0 ≤ δ then 1 else - 1
  have hε : |ε| = 1 := by unfold ε; split_ifs <;> norm_num
  have hεδ : ε * |δ| = δ := by
    unfold ε; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := |δ|) f ε s
  simp only [smul_eq_mul, mul_zero, add_zero, hεδ] at he
  rw [← he, abs_mul, hε, one_mul]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (f := fun u ↦ f (s + ε * u))
    (μ := MeasureTheory.volume) (abs_nonneg δ) (Filter.Eventually.of_forall
      (fun u (hu : u ∈ Ioc 0 |δ|) ↦ by
        have ha : |ε * u| = u := by rw [abs_mul, hε, abs_of_nonneg hu.1.le, one_mul]
        simpa only [Real.norm_eq_abs, ha] using hf (ε * u) (ha.trans_le (hu.2.trans hδ))))
    (hg.intervalIntegrable 0 |δ|)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hM x)
    (hg.intervalIntegrable 0 |δ|), h0, sub_zero] at hi
  exact hi

/-- On another pair, `W |t| exp(A |t|)` yields the polynomial primitive after integration. -/
theorem cross_integral_bound {q : ℝ[X]} {W A R s δ : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hδ : |δ| ≤ R) (hAR : A * R ≤ 1)
    (hq : ∀ t, |t| ≤ R → |q.eval (s + t)| ≤ W * |t| * exp (A * |t|)) :
    |∫ x in s..s + δ, q.eval x| ≤ W * crossPrimitive A |δ| := by
  apply abs_oriented_integral (f := q.eval) (M := fun u ↦ W * crossPrimitive A u)
    (g := fun u ↦ W * (u * expUpper (A * u))) hδ
  · exact fun x ↦ (crossPrimitive_deriv A x).const_mul W
  · unfold expUpper; fun_prop
  · simp [crossPrimitive]
  · intro t ht
    exact (hq t ht).trans (by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hW (abs_nonneg t))
      exact exp_le_expUpper (mul_nonneg hA (abs_nonneg t))
        ((mul_le_mul_of_nonneg_left ht hA).trans hAR))

/-- On the diagonal the integral has linear part `δ` and a quadratic/cubic error. -/
theorem diagonal_integral_bound {q : ℝ[X]} {C B R s δ : ℝ} (hδ : |δ| ≤ R)
    (hq : ∀ t, |t| ≤ R → |q.eval (s + t) - 1| ≤ C * |t| + B * |t| ^ 2) :
    |(∫ x in s..s + δ, q.eval x) - δ| ≤ C * |δ| ^ 2 / 2 + B * |δ| ^ 3 / 3 := by
  have he : (∫ x in s..s + δ, q.eval x) - δ = ∫ x in s..s + δ, (q.eval x - 1) := by
    rw [intervalIntegral.integral_sub (q.continuous.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp
  rw [he]
  apply abs_oriented_integral (s := s) (f := fun u ↦ q.eval u - 1)
    (M := fun u ↦ C * u ^ 2 / 2 + B * u ^ 3 / 3)
    (g := fun u ↦ C * u + B * u ^ 2) hδ _ (by fun_prop) (by ring) hq
  intro x
  convert! ((((hasDerivAt_pow 2 x).const_mul C).div_const 2).add
    (((hasDerivAt_pow 3 x).const_mul B).div_const 3)) using 1
  push_cast
  ring

/-- A symmetric average of an even convex function is largest at the corners
of the rectangle in center displacement and half-width. -/
theorem pair_average_max (f : ℝ → ℝ) (hf : ConvexOn ℝ univ f) (he : ∀ x, f (-x) = f x)
    {b e r h : ℝ} (hb : |b| ≤ r) (hh : |e| ≤ h) :
    f (b - e) + f (b + e) ≤ f (r - h) + f (r + h) := by
  have hconv (v : ℝ) : ConvexOn ℝ univ (fun x ↦ f (x - v) + f (x + v)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hsub := hf.2 (Set.mem_univ (x - v)) (Set.mem_univ (y - v)) ha hb hab
    have hadd := hf.2 (Set.mem_univ (x + v)) (Set.mem_univ (y + v)) ha hb hab
    simp only [smul_eq_mul] at *
    rw [show a * (x - v) + b * (y - v) = a * x + b * y - v by linear_combination - v * hab] at hsub
    rw [show a * (x + v) + b * (y + v) = a * x + b * y + v by linear_combination v * hab] at hadd
    linarith
  have hsym (x v : ℝ) : f (-x - v) + f (-x + v) = f (x - v) + f (x + v) := by
    rw [show - x - v = -(x + v) by ring, show - x + v = -(x - v) by ring, he, he, add_comm]
  have hswap (x v : ℝ) : f (x - v) + f (x + v) = f (v - x) + f (v + x) := by
    rw [show x - v = -(v - x) by ring, he, add_comm x v]
  have h1 := (hconv e).le_max_of_mem_Icc (Set.mem_univ (-r)) (Set.mem_univ r) (abs_le.mp hb)
  have h2 := (hconv r).le_max_of_mem_Icc (Set.mem_univ (-h)) (Set.mem_univ h) (abs_le.mp hh)
  rw [hsym, max_self] at h1 h2
  exact h1.trans ((hswap r e).le.trans (h2.trans (hswap h r).le))

/-- Integrating a function with the sign of the displacement gives a nonnegative
integral in either direction. -/
theorem oriented_nonneg {f : ℝ → ℝ} {s δ R : ℝ} (hδ : |δ| ≤ R) (h0 : f s = 0)
    (hf : ∀ t, |t| ≤ R → 0 ≤ t * f (s + t)) : 0 ≤ ∫ x in s..s + δ, f x := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f δ s
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h | h
  · rw [← h]; simp [h0]
  · have ha : |δ * u| ≤ R := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans hδ
    apply le_of_mul_le_mul_left (a := u) _ h
    rw [mul_zero]
    linarith only [hf (δ * u) ha]

private theorem abs_pair_pow {b e r h : ℝ} (hb : |b| ≤ r) (hh : |e| ≤ h) (n : ℕ) :
    |b - e| ^ n + |b + e| ^ n ≤ |r - h| ^ n + |r + h| ^ n := by
  apply pair_average_max (fun x : ℝ ↦ |x| ^ n) _ (fun x ↦ by rw [abs_neg]) hb hh
  exact (convexOn_univ_norm (E := ℝ)).pow (fun x _ ↦ norm_nonneg x) n

private theorem pair_data {s c r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hb : |c - s| ≤ r) :
    let b := c - s
    let e := halfWidth c
    s + (b - e) = left c ∧ s + (b + e) = right c ∧ |b - e| ≤ 1 / 2 + r ∧ |b + e| ≤ 1 / 2 + r ∧
    ∀ p : ℕ, |b - e| ^ p + |b + e| ^ p ≤ (1 / 2 - r) ^ p + (1 / 2 + r) ^ p := by
  dsimp only
  have he : |halfWidth c| ≤ 1 / 2 := by
    rw [abs_of_nonneg (show 0 ≤ halfWidth c from abs_nonneg _)]; exact halfWidth_le c
  refine ⟨by unfold left; ring, by unfold right; ring, ?_, ?_, fun p ↦ ?_⟩
  · linarith only [(abs_sub (c - s) (halfWidth c)).trans (add_le_add hb he)]
  · linarith only [(abs_add_le (c - s) (halfWidth c)).trans (add_le_add hb he)]
  · have h := abs_pair_pow hb he p
    rwa [abs_of_nonpos (sub_nonpos.mpr hr'), abs_of_nonneg (by linarith : 0 ≤ r + 1 / 2),
      neg_sub, add_comm r] at h

/-- The mean error on a pair, obtained by integrating the diagonal enclosure. -/
theorem diagonal_change_bound {q : ℝ[X]} {s c r C B : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hb : |c - s| ≤ r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hq : ∀ t, |t| ≤ 1 / 2 + r → |q.eval (s + t) - 1| ≤ C * |t| + B * |t| ^ 2) :
    |change s c q - (c - s)| ≤
      C / 2 * (r ^ 2 + 1 / 4) + B / 6 * ((1 / 2 + r) ^ 3 + (1 / 2 - r) ^ 3) := by
  let b := c - s
  let e := halfWidth c
  obtain ⟨hl, hu, hlR, huR, hpow⟩ := pair_data hr hr' hb
  have h1 := diagonal_integral_bound hlR hq
  have h2 := diagonal_integral_bound huR hq
  rw [hl] at h1
  rw [hu] at h2
  let l := ∫ x in s..left c, q.eval x
  let u := ∫ x in s..right c, q.eval x
  change |l - (b - e)| ≤ _ at h1
  change |u - (b + e)| ≤ _ at h2
  change |(l + u) / 2 - b| ≤ _
  rw [show (l + u) / 2 - b = ((l - (b - e)) + (u - (b + e))) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num)]
  apply (abs_add_le ..).trans ((add_le_add h1 h2).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (hpow 2) hC, mul_le_mul_of_nonneg_left (hpow 3) hB]

/-- The mean cross integral is bounded by the same corner of the box for every pair. -/
theorem cross_change_bound {q : ℝ[X]} {s c r W A : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hb : |c - s| ≤ r) (hW : 0 ≤ W) (hA : 0 ≤ A) (hAR : A * (1 / 2 + r) ≤ 1)
    (hq : ∀ t, |t| ≤ 1 / 2 + r → |q.eval (s + t)| ≤ W * |t| * exp (A * |t|)) :
    |change s c q| ≤ W * ((crossPrimitive A (1 / 2 + r) + crossPrimitive A (1 / 2 - r)) / 2) := by
  obtain ⟨hl, hu, hlR, huR, hpow⟩ := pair_data hr hr' hb
  have h1 := cross_integral_bound hW hA hlR hAR hq
  have h2 := cross_integral_bound hW hA huR hAR hq
  rw [hl] at h1
  rw [hu] at h2
  unfold change
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  apply (abs_add_le ..).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_add, mul_assoc, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ hW
  unfold crossPrimitive
  linarith only [hpow 2, mul_le_mul_of_nonneg_left (hpow 3) hA,
    mul_le_mul_of_nonneg_left (hpow 4) (sq_nonneg A),
    mul_le_mul_of_nonneg_left (hpow 5) (pow_nonneg hA 3),
    mul_le_mul_of_nonneg_left (hpow 6) (pow_nonneg hA 4)]

end
end ApproxDegOr.PairedMoments
