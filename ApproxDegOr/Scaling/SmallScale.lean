import ApproxDegOr.Scaling.Truncation
import ApproxDegOr.Scaling.Profile
import ApproxDegOr.Scaling.RelativeBounds

/-! Uniform arithmetic correction as the critical scale approaches zero. -/

namespace ApproxDegOr.Scaling
open Real Filter Topology
noncomputable section

private def phaseConstant : ℝ := 3+π^2/12
private def leading (v : ℝ) : ℝ := π^2/(4*v^3)
private def endpoint (v : ℝ) : ℝ := Real.sinh (π/√v)/(π/√v)
private def lowerFactor (A v : ℝ) : ℝ :=
  (1-phaseConstant/v)*endpoint v*Real.exp (-A/v)/(1+1/v)
private def upperFactor (A v : ℝ) : ℝ :=
  (1+phaseConstant/v)*endpoint v*Real.exp (A/v)

private theorem endpoint_pos {v : ℝ} (hv : 0 < v) : 0 < endpoint v :=
  div_pos (Real.sinh_pos_iff.mpr (by positivity)) (by positivity)

private theorem phase_weight_bounds {A v : ℝ} (hv : 1 < v) (hK : phaseConstant ≤ v)
    {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) (hj : 0 < j)
    (hW : 2*endpoint v/(1+v*(j:ℝ)^2)*Real.exp (-A/v) ≤ infiniteWeight r j ∧
      infiniteWeight r j ≤ 2*endpoint v/(1+v*(j:ℝ)^2)*Real.exp (A/v)) :
    let e := (r j:ℝ)-v*(j:ℝ)^2
    leading v*lowerFactor A v*(e^2/(j:ℝ)^4) ≤ phaseLoss (π/√v) r j*infiniteWeight r j ∧
    phaseLoss (π/√v) r j*infiniteWeight r j ≤ leading v*upperFactor A v*(e^2/(j:ℝ)^4) := by
  dsimp only
  have hv0 := zero_lt_one.trans hv
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj2 : 1 ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-1)]
  have hK0 : 0 ≤ phaseConstant := by unfold phaseConstant; positivity
  have he := endpoint_pos hv0
  obtain ⟨q,hq,hphase,herr⟩ := hr.phase_factor hv hj
  have herr' : |q-1| ≤ phaseConstant/v := herr.trans (div_le_div_of_nonneg_left hK0 hv0
    (le_mul_of_one_le_right hv0.le hj2))
  have hminus : 0 ≤ 1-phaseConstant/v := sub_nonneg.mpr ((div_le_one hv0).2 hK)
  let x := (j:ℝ)^2
  have hx : 0 < x := by dsimp [x]; positivity
  let ratio := v*x/(1+v*x)
  have hratlo : 1/(1+1/v) ≤ ratio := by
    dsimp [ratio]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : v*x*(1+1/v) = v*x+x := by field_simp
    rw [h]; change 1 ≤ (j:ℝ)^2 at hj2; dsimp [x]; linarith
  have hrathi : ratio ≤ 1 := by dsimp [ratio]; rw [div_le_one (by positivity)]; linarith
  have hrat0 : 0 ≤ ratio := by dsimp [ratio]; positivity
  let P := π^2/(8*v^2)*((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^2
  let D := leading v*(((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^4)*endpoint v
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hD : 0 ≤ D := by dsimp [D,leading]; positivity
  have hid (u b : ℝ) :
      (P*u)*(2*endpoint v/(1+v*(j:ℝ)^2)*Real.exp b) = D*(u*ratio)*Real.exp b := by
    dsimp [P,D,leading,ratio,x]; field_simp; ring
  change phaseLoss (π/√v) r j = P*q at hphase
  rw [hphase]
  constructor
  · have hm := mul_le_mul (show P*(1-phaseConstant/v) ≤ P*q from
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp herr').1]) hP) hW.1
        (by positivity) (mul_nonneg hP hq)
    rw [hid] at hm
    apply le_trans _ hm
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hratlo hminus) hD) (Real.exp_pos (-A/v)).le
    apply le_trans _ hh
    dsimp [D,lowerFactor]; apply le_of_eq; ring
  · have hm := mul_le_mul (show P*q ≤ P*(1+phaseConstant/v) from
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp herr').2]) hP) hW.2
        (Real.exp_pos _).le (by positivity)
    rw [hid] at hm
    apply hm.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrathi (by positivity : 0 ≤ 1+phaseConstant/v)) hD) (Real.exp_pos (A/v)).le
    apply hh.trans
    dsimp [D,upperFactor]; apply le_of_eq; ring

private theorem gap_bounds :
    ∃ A ≥ 0, ∀ {v : ℝ}, 1 < v → phaseConstant ≤ v →
      leading v*lowerFactor A v*profile v ≤ entireMax (π/√v)-Real.cosh (π/√v) ∧
      entireMax (π/√v)-Real.cosh (π/√v) ≤ leading v*upperFactor A v*profile v := by
  obtain ⟨A,hA,hW⟩ := quadratic_weight_bounds
  refine ⟨A,hA,?_⟩
  intro v hv hK
  have hv0 := zero_lt_one.trans hv
  have hlead : 0 ≤ leading v := by dsimp [leading]; positivity
  have hK0 : 0 ≤ phaseConstant := by dsimp [phaseConstant]; positivity
  have he := endpoint_pos hv0
  have hlow : 0 ≤ lowerFactor A v := by
    have hh := sub_nonneg.mpr ((div_le_one hv0).2 hK)
    dsimp [lowerFactor]; positivity
  have hupp : 0 ≤ upperFactor A v := by dsimp [upperFactor]; positivity
  have hb {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) (hj : 0 < j) :=
    phase_weight_bounds hv hK hr j hj (hW hv hr j hj)
  let F := fun (r : ℕ → ℕ) (j : ℕ) => phaseLoss (π/√v) r j*infiniteWeight r j
  have hs {r : ℕ → ℕ} (hr : QuadraticRounding v r) : Summable (F r) := by
    apply (hasSum_zeta_four.summable.mul_left (leading v*upperFactor A v)).of_nonneg_of_le
      (fun j => mul_nonneg (phaseLoss_bounds ..).1 (Real.exp_pos _).le)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [F,phaseLoss,hr.zero]
    · apply (hb hr j hj).2.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlead hupp)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (sq_le_one_iff_abs_le_one _).2 (hr j).le
  have hmin := phase_minimum_spacing hv
  obtain ⟨r,hr,heq⟩ := hmin.1
  constructor
  · rw [← heq,profile,← tsum_mul_left]
    apply ((profile_summable v).mul_left _).tsum_le_tsum _ (hs hr)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [profileTerm,F,phaseLoss,hr.zero]
    · apply le_trans _ (hb hr j hj).1
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hlead hlow)
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hn := round_le (v*(j:ℝ)^2) (r j : ℤ)
      change integerDistance (v*(j:ℝ)^2)^2 ≤ _
      rw [integerDistance_eq]
      simpa [abs_sub_comm,Int.cast_natCast] using pow_le_pow_left₀ (abs_nonneg _) hn 2
  · let z := nearestQuadratic v
    have hz := nearestQuadratic_rounding hv0.le
    apply (hmin.2 ⟨z,hz,rfl⟩).trans
    rw [profile,← tsum_mul_left]
    apply (hs hz).tsum_le_tsum _ ((profile_summable v).mul_left _)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [F,phaseLoss,hz.zero,profileTerm]
    · apply (hb hz j hj).2.trans_eq
      simp only [profileTerm,integerDistance_eq,nearestQuadratic_cast hv0.le,sq_abs]
      ring

private theorem lower_unit (A : ℝ) : OnePlusInv (lowerFactor A) := by
  have hh := (((onePlusInv_linear (-phaseConstant)).mul onePlusInv_sinh).mul
    (onePlusInv_exp (-A))).mul (onePlusInv_linear 1).inv
  change OnePlusInv (fun v => (1-phaseConstant/v)*endpoint v*Real.exp (-A/v)/(1+1/v))
  simpa only [endpoint,sub_eq_add_neg,neg_div,div_eq_mul_inv,neg_mul] using hh

private theorem upper_unit (A : ℝ) : OnePlusInv (upperFactor A) :=
  ((onePlusInv_linear phaseConstant).mul onePlusInv_sinh).mul (onePlusInv_exp A)

private def gap (v : ℝ) := entireMax (π/√v)-Real.cosh (π/√v)
private def relativeGap (v : ℝ) := if profile v = 0 then 1 else gap v/(leading v*profile v)

private theorem relative_gap_estimate : OnePlusInv relativeGap ∧
    (∀ᶠ v in atTop, gap v = leading v*profile v*relativeGap v) ∧
    OnePlusInv (fun v => entireMax (π/√v)) := by
  obtain ⟨A,_,hA⟩ := gap_bounds
  have hb : ∀ᶠ v in atTop, leading v*lowerFactor A v*profile v ≤ gap v ∧
      gap v ≤ leading v*upperFactor A v*profile v := by
    filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop phaseConstant] with v hv hK
    exact hA hv hK
  obtain ⟨L,hL,hlo⟩ := lower_unit A
  obtain ⟨U,hU,hup⟩ := upper_unit A
  refine ⟨⟨max L U,le_trans hL (le_max_left ..),?_⟩,?_,?_⟩
  · filter_upwards [hb,hlo,hup,eventually_gt_atTop (0:ℝ)] with v hv h₁ h₂ hv0
    have hlead : 0 < leading v := by dsimp [leading]; positivity
    by_cases hz : profile v = 0
    · simp only [relativeGap,if_pos hz,sub_self,abs_zero]
      exact div_nonneg (hL.trans (le_max_left ..)) hv0.le
    · have hden := mul_pos hlead (lt_of_le_of_ne (profile_nonneg v) (Ne.symm hz))
      have hl : lowerFactor A v ≤ gap v/(leading v*profile v) := (le_div_iff₀ hden).2
        (by linarith only [hv.1])
      have hu : gap v/(leading v*profile v) ≤ upperFactor A v := (div_le_iff₀ hden).2
        (by linarith only [hv.2])
      rw [relativeGap,if_neg hz,abs_le]
      constructor
      · linarith [(abs_le.mp h₁).1,div_le_div_of_nonneg_right (le_max_left L U) hv0.le]
      · linarith [(abs_le.mp h₂).2,div_le_div_of_nonneg_right (le_max_right L U) hv0.le]
  · filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with v hv hv0
    by_cases hz : profile v = 0
    · simp [hz] at hv ⊢; exact le_antisymm hv.2 hv.1
    · have hl : 0 < leading v := by dsimp [leading]; positivity
      rw [relativeGap,if_neg hz]; field_simp
  · obtain ⟨K,hK,hcosh⟩ := onePlusInv_cosh
    have hnear := (upper_unit A).tendsto.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
    let C := π^2/4*2*(π^4/384)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨K+C,by positivity,?_⟩
    filter_upwards [hb,hcosh,hnear,eventually_gt_atTop (1:ℝ)] with v hv hc hu hv1
    have hv0 := zero_lt_one.trans hv1
    have ht : 0 ≤ π/√v := by positivity
    have hM := (entireMax_attained ht).2 (cosh_mem_entireValues ht)
    have hMc := (Real.one_le_cosh _).trans hM
    have hlead : 0 ≤ leading v := by dsimp [leading]; positivity
    have hh : gap v ≤ C/v^3 := by
      apply hv.2.trans
      apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hu.le hlead) (profile_max_iff v).1
        (profile_nonneg _) (by positivity))
      dsimp [leading,C]; apply le_of_eq; ring
    have hg : gap v ≤ C/v := hh.trans (div_le_div_of_nonneg_left hC hv0 (by
      calc v = v*1 := (mul_one _).symm
           _ ≤ v*v^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hv1.le) hv0.le
           _ = _ := by ring))
    rw [abs_of_nonneg (sub_nonneg.mpr hMc),add_div]
    dsimp [gap] at hg
    linarith [(abs_le.mp hc).2]

/-- The relative error factor in the leading arithmetic correction is 1+O(1/v),
including when the arithmetic profile vanishes. Here γ = π/(2√v). -/
theorem small_scale_correction :
    ∃ Q : ℝ → ℝ, OnePlusInv Q ∧ ∀ᶠ v in atTop,
      1/Real.cosh (π/(2*√v))^2-criticalError (π/(2*√v)) =
        π^2/(8*v^3)*profile v*Q v := by
  obtain ⟨hq,he,hM⟩ := relative_gap_estimate
  let Q := fun v => relativeGap v*((1+entireMax (π/√v))/2)⁻¹*((1+Real.cosh (π/√v))/2)⁻¹
  refine ⟨Q,(hq.mul hM.mean_one.inv).mul onePlusInv_cosh.mean_one.inv,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with v hv hv0
  let γ := π/(2*√v)
  have ht : 2*γ = π/√v := by dsimp [γ]; ring
  have hcosh : 1+Real.cosh (π/√v) = 2*Real.cosh γ^2 := by
    rw [← ht,Real.cosh_two_mul]; linarith [Real.cosh_sq γ]
  have hpos : 0 ≤ π/√v := by positivity
  have hm := (entireMax_attained hpos).2 (cosh_mem_entireValues hpos)
  have hden : 0 < 1+entireMax (π/√v) := by linarith [Real.cosh_pos (π/√v)]
  have hcden : 0 < 1+Real.cosh (π/√v) := by linarith [Real.cosh_pos (π/√v)]
  change 1/Real.cosh γ^2-2/(1+entireMax (2*γ)) = _
  rw [ht,show 1/Real.cosh γ^2 = 2/(1+Real.cosh (π/√v)) by rw [hcosh]; ring]
  dsimp only [Q]
  have hg : 2/(1+Real.cosh (π/√v))-2/(1+entireMax (π/√v)) =
      2*gap v/((1+entireMax (π/√v))*(1+Real.cosh (π/√v))) := by
    dsimp [gap]; field_simp; ring
  rw [hg,hv]; dsimp [leading]; field_simp; ring

end
end ApproxDegOr.Scaling
