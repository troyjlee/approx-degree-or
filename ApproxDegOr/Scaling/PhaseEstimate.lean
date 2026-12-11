import ApproxDegOr.Scaling.PhaseLimit

/-! Uniform relative phase estimates in terms of the displacement of a
rounded quadratic node from its ideal location. -/

namespace ApproxDegOr.Scaling
open Real Filter Topology
noncomputable section

private theorem sinc_sq_error (x : ℝ) : |Real.sinc x^2-1| ≤ x^2/3 := by
  suffices hp : ∀ t : ℝ, 0 < t → |Real.sinc t^2-1| ≤ t^2/3 by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simpa using hp (-x) (neg_pos.mpr h)
    · simp
    · exact hp x h
  intro t ht
  have h₁ := Real.sinc_le_one t
  have h₂ := Real.neg_one_le_sinc t
  have hl : 1-t^2/6 ≤ Real.sinc t := by
    rw [Real.sinc_of_ne_zero ht.ne',le_div_iff₀ ht]
    nlinarith [Real.sin_ge_sub_cube ht.le]
  have hsq := (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one t)
  rw [abs_of_nonpos (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₁)]

set_option maxHeartbeats 800000 in
/-- For each positive index, extract the squared rounding displacement.
The remaining factor differs from one by O(1/(v j²)) uniformly in the rounding. -/
theorem QuadraticRounding.phase_factor {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ}
    (hr : QuadraticRounding v r) {j : ℕ} (hj : 0 < j) :
    ∃ q : ℝ, 0 ≤ q ∧
      phaseLoss (π/√v) r j = π^2/(8*v^2)*((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^2*q ∧
      |q-1| ≤ (3+π^2/12)/(v*(j:ℝ)^2) := by
  let S := √v*(j:ℝ)
  let T := √(r j:ℝ)
  let e := (r j:ℝ)-v*(j:ℝ)^2
  let τ := π/√v
  let x := τ*(T-S)/2
  let u := 2*S/(T+S)
  have hv0 := zero_lt_one.trans hv
  have hs : 0 < S := by dsimp [S]; positivity
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have hden : 0 < T+S := by linarith
  have hd : |e| ≤ 1 := (hr j).le
  have hr2 := Real.sq_sqrt hv0.le
  have hS : S^2 = v*(j:ℝ)^2 := by dsimp [S]; rw [mul_pow,hr2]
  have hid : (T-S)*(T+S) = e := by
    have hT : T^2 = (r j:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    dsimp [e]; nlinarith
  have hτ : τ*S = π*j := by dsimp [τ,S]; field_simp
  have hx : phaseLoss τ r j = 2*(Real.sin x)^2 := by
    have hphase : Real.cos (τ*T-π*j) = (-1:ℝ)^j*Real.cos (τ*T) := by
      rw [Real.cos_sub,mul_comm π (j:ℝ),Real.sin_nat_mul_pi,Real.cos_nat_mul_pi]
      ring
    change 1-(-1:ℝ)^j*Real.cos (τ*T) = _
    rw [← hphase,show τ*T-π*j = 2*x by dsimp [x]; linear_combination hτ,Real.cos_two_mul_eq_one_sub]
    ring
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hden.le
  have hu2 : u ≤ 2 := (div_le_iff₀ hden).2 (by linarith)
  have hue : u-1 = -e/(T+S)^2 := by
    dsimp [u]
    rw [← hid]; field_simp; ring
  have hdel : |u-1| ≤ 1/(v*(j:ℝ)^2) := by
    rw [hue,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (T+S)),← hS]
    exact (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hs) (by nlinarith [mul_nonneg ht hs.le,sq_nonneg T]))
  have husq : |u^2-1| ≤ 3/(v*(j:ℝ)^2) := by
    rw [show u^2-1 = (u-1)*(u+1) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u+1)]
    have h := mul_le_mul hdel (by linarith : u+1 ≤ 3) (by linarith : 0 ≤ u+1)
      (by positivity : 0 ≤ 1/(v*(j:ℝ)^2))
    exact h.trans_eq (by ring)
  have hxden : x = τ*e/(2*(T+S)) := by dsimp [x]; rw [← hid]; field_simp
  have hxbound : |x| ≤ π/(2*v*j) := by
    rw [hxden,abs_div,abs_mul,abs_of_pos (by dsimp [τ]; positivity : 0 < τ),abs_of_pos (by positivity : 0 < 2*(T+S))]
    have hb := div_le_div_of_nonneg_left (by dsimp [τ]; positivity : 0 ≤ τ) (by positivity : 0 < 2*S)
      (by linarith : 2*S ≤ 2*(T+S))
    apply (div_le_div_of_nonneg_right (b := τ*1) (by gcongr) (by positivity : 0 ≤ 2*(T+S))).trans
    rw [mul_one]
    apply hb.trans_eq
    dsimp [τ,S]
    field_simp
    nlinarith [hr2]
  have hxs : x^2/3 ≤ (π^2/12)/(v*(j:ℝ)^2) := by
    have hsq := mul_self_le_mul_self (abs_nonneg x) hxbound
    rw [← sq, sq_abs] at hsq
    have hpos : 0 < v*(j:ℝ)^2 := by positivity
    rw [le_div_iff₀ hpos]
    have hs' : x^2*(2*v*j)^2 ≤ π^2 := by
      rw [← le_div_iff₀ (by positivity : 0 < (2*v*j)^2),← div_pow]
      nlinarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ x^2*(j:ℝ)^2*v) (sub_nonneg.mpr hv.le)]
  refine ⟨u^2*(Real.sinc x)^2,by positivity,?_,?_⟩
  · have hsin : Real.sin x = x*Real.sinc x := by
      by_cases hx : x = 0
      · simp [hx]
      · rw [Real.sinc_of_ne_zero hx]; field_simp
    have hscale : τ = (π/(v*j))*S := by
      dsimp [τ,S]
      field_simp
      nlinarith [hr2]
    have hxrel : x = π/(4*v*j)*e*u := by
      rw [hxden,hscale]; dsimp only [u]; field_simp [hden.ne']; ring
    have hmain : 2*x^2 = π^2/(8*v^2)*e^2/(j:ℝ)^2*u^2 := by
      rw [hxrel]; ring
    change phaseLoss τ r j = π^2/(8*v^2)*e^2/(j:ℝ)^2*(u^2*Real.sinc x^2)
    rw [hx,hsin,mul_pow,← mul_assoc,hmain]
    ring
  · have hh : u^2*(Real.sinc x)^2-1 = (u^2-1)*(Real.sinc x)^2+((Real.sinc x)^2-1) := by ring
    rw [hh]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg (Real.sinc x))]
    have hc := (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one x)
    have h₁ := mul_le_of_le_one_right (abs_nonneg (u^2-1)) hc
    have h₂ := (sinc_sq_error x).trans hxs
    linarith [show (3+π^2/12)/(v*(j:ℝ)^2) = 3/(v*(j:ℝ)^2)+(π^2/12)/(v*(j:ℝ)^2) by ring]

end
end ApproxDegOr.Scaling
