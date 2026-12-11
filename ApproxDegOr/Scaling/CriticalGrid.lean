import ApproxDegOr.Scaling.Finite
import ApproxDegOr.Upper
import ApproxDegOr.Rounding.SeparatedGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Limits of the finite Chebyshev benchmark and of each fixed endpoint node. -/

namespace ApproxDegOr.Scaling

open Real Filter Topology

noncomputable section

structure CriticalSequence (n d : ℕ → ℕ) (γ : ℝ) : Prop where
  positive : 0 < γ
  sizes : Tendsto n atTop atTop
  scale : Tendsto (fun i => (d i : ℝ) / √(n i)) atTop (𝓝 γ)

namespace CriticalSequence
variable {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ)
include h

theorem root_top : Tendsto (fun i => √(n i : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp h.sizes)

theorem degrees : Tendsto d atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (h.scale.pos_mul_atTop h.positive h.root_top).congr'
  filter_upwards [h.root_top.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem degrees_lt : ∀ᶠ i in atTop, d i < n i := by
  filter_upwards [h.scale.eventually_lt_const (lt_add_one γ),
    h.root_top.eventually_gt_atTop (γ+1)] with i h₁ h₂
  have hp : 0 < √(n i : ℝ) := by linarith [h.positive]
  have h₃ := (div_lt_iff₀ hp).mp h₁
  have h₄ := mul_lt_mul_of_pos_right h₂ hp
  exact_mod_cast (show (d i : ℝ) < (n i : ℝ) by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (n i))])

theorem width_ratio : Tendsto (fun i => ((n i : ℝ)-1)/(d i : ℝ)^2) atTop (𝓝 (1/γ^2)) := by
  have hn : Tendsto (fun i => (n i : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.sizes)
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hn
  simp only [sub_zero] at ht
  apply (ht.div (h.scale.pow 2) (pow_ne_zero _ h.positive.ne')).congr'
  filter_upwards [h.sizes.eventually_gt_atTop 0, h.degrees.eventually_gt_atTop 0] with i hn hd
  have hn' : (n i : ℝ) ≠ 0 := by positivity
  have hd' : (d i : ℝ) ≠ 0 := by positivity
  have hs : √(n i : ℝ) ≠ 0 := by positivity
  dsimp
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- In reflected coordinates the limiting endpoint nodes are quadratic. -/
theorem node_limit (j : ℕ) : Tendsto (fun i => sNode (n i) (d i) j) atTop
    (𝓝 ((π/(2*γ))^2 * j^2)) := by
  let a : ℝ := j*π/2
  have hd : Tendsto (fun i => ((d i : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.degrees)
  have harg : Tendsto (fun i => a / (d i : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := a)).mul hd
  have hs : Tendsto (fun i => Real.sinc (a / d i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using! Real.continuous_sinc.continuousAt.tendsto.comp harg
  have hlim := h.width_ratio.mul (((tendsto_const_nhds (x := a)).mul hs).pow 2)
  have hid : (1/γ^2)*(a*1)^2 = (π/(2*γ))^2*(j : ℝ)^2 := by dsimp [a]; ring
  rw [← hid]
  apply hlim.congr'
  filter_upwards [h.degrees.eventually_gt_atTop 0] with i hi
  have hd' : (d i : ℝ) ≠ 0 := by positivity
  rw [PairedMoments.sNode_sine]
  have hang : (j : ℝ)*π/(2*d i) = a/(d i : ℝ) := by dsimp [a]; ring
  rw [hang]
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.sinc_of_ne_zero (div_ne_zero ha hd')]
    field_simp

omit h in
private theorem logRatio_slope :
    Tendsto (fun x : ℝ => x⁻¹*Real.log ((1+x)/(1-x))) (𝓝[≠] 0) (𝓝 2) := by
  let f := fun x : ℝ => Real.log ((1+x)/(1-x))
  have hq : HasDerivAt (fun x : ℝ => (1+x)/(1-x)) 2 0 := by
    convert! ((hasDerivAt_id (0:ℝ)).const_add 1).div
      ((hasDerivAt_id (0:ℝ)).const_sub 1) (by norm_num) using 1 <;> norm_num
  have hf : HasDerivAt f 2 0 := by
    convert! hq.log (by norm_num) using 1 <;> norm_num
  simpa [f] using hf.tendsto_slope_zero

theorem benchmark : Tendsto (fun i => (Tch (n i) (d i)).eval (n i : ℝ)) atTop
    (𝓝 (Real.cosh (2*γ))) := by
  have hx : Tendsto (fun i => (√(n i : ℝ))⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp h.root_top,
      (h.root_top.eventually_gt_atTop 0).mono fun i hi => inv_ne_zero hi.ne'⟩
  have ht := h.scale.mul (logRatio_slope.comp hx)
  rw [mul_comm (2:ℝ) γ]
  apply (Real.continuous_cosh.continuousAt.tendsto.comp ht).congr'
  filter_upwards [h.sizes.eventually_gt_atTop 1, h.root_top.eventually_gt_atTop 1] with i hi hr
  have hn : (1:ℝ) < n i := by exact_mod_cast hi
  have hs : √(n i : ℝ) ≠ 0 := by linarith
  have hd : √(n i : ℝ)-1 ≠ 0 := by linarith
  rw [Tch_eval_n_eq_cosh _ _ hn]
  change Real.cosh ((d i : ℝ) / √(n i) * ((√(n i))⁻¹⁻¹ *
    Real.log ((1+(√(n i))⁻¹)/(1-(√(n i))⁻¹)))) = _
  congr 1
  rw [inv_inv]
  rw [ show (1+(√(n i : ℝ))⁻¹)/(1-(√(n i : ℝ))⁻¹) =
    (√(n i : ℝ)+1)/(√(n i : ℝ)-1) by field_simp [hs]]
  field_simp

theorem chebyshev_upper {ε : ℝ} (hε : 2/(1+Real.cosh (2*γ)) < ε) :
    ∀ᶠ i in atTop, orMinimaxError (n i) (d i) < ε := by
  have ht := (tendsto_const_nhds (x := (2:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add h.benchmark) (by linarith [Real.cosh_pos (2*γ)])
  filter_upwards [ht.eventually_lt_const hε, h.degrees_lt, h.sizes.eventually_gt_atTop 1] with i hh hd hn
  obtain ⟨q,hq,hgrid⟩ := cheb_upper_bound' (n i) (d i) (by exact_mod_cast hn)
  exact lt_of_le_of_lt ((exists_best_error hd).2.2 ⟨q, hq, fun z hz => hgrid z (by simpa using hz)⟩) hh

end CriticalSequence

end

end ApproxDegOr.Scaling
