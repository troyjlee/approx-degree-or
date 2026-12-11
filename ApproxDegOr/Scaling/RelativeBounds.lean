import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Relative factors of the form 1 + O(1/v), for positive v tending to infinity. -/

namespace ApproxDegOr.Scaling
open Real Filter Topology
noncomputable section

def OnePlusInv (f : ℝ → ℝ) : Prop := ∃ C ≥ 0, ∀ᶠ v in atTop, |f v-1| ≤ C/v

theorem OnePlusInv.tendsto {f : ℝ → ℝ} (hf : OnePlusInv f) : Tendsto f atTop (𝓝 1) := by
  obtain ⟨C,_,hC⟩ := hf
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun v : ℝ => C/v) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hC,hlim.eventually_lt_const hε] with v hv he
  exact hv.trans_lt he

theorem OnePlusInv.mul {f g : ℝ → ℝ} (hf : OnePlusInv f) (hg : OnePlusInv g) :
    OnePlusInv (fun v => f v*g v) := by
  have hnear := (Metric.tendsto_nhds.1 hf.tendsto) 1 zero_lt_one
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨2*B+A,by positivity,?_⟩
  filter_upwards [hf,hg,hnear] with v h₁ h₂ hn
  rw [Real.dist_eq] at hn
  have habs : |f v| ≤ 2 := by rw [abs_le]; constructor <;> linarith [(abs_lt.mp hn).1,(abs_lt.mp hn).2]
  calc
    _ = |f v*(g v-1)+(f v-1)| := by congr 1; ring
    _ ≤ |f v| * |g v-1|+|f v-1| := by simpa [abs_mul] using abs_add_le (f v*(g v-1)) (f v-1)
    _ ≤ 2*(B/v)+A/v := add_le_add (mul_le_mul habs h₂ (abs_nonneg _) (by norm_num)) h₁
    _ = _ := by ring

theorem OnePlusInv.inv {f : ℝ → ℝ} (hf : OnePlusInv f) : OnePlusInv (fun v => (f v)⁻¹) := by
  have hnear := hf.tendsto.eventually_const_lt (show (1/2:ℝ) < 1 by norm_num)
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hf,hnear] with v hv hn
  have hp : 0 < f v := by linarith
  have hi : (f v)⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ hp]; linarith
  calc
    _ = |1-f v| * (f v)⁻¹ := by
      rw [show (f v)⁻¹-1 = (1-f v)*(f v)⁻¹ by field_simp,abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le)]
    _ ≤ A/v*2 := by rw [abs_sub_comm]; exact mul_le_mul hv hi (inv_nonneg.mpr hp.le) ((abs_nonneg _).trans hv)
    _ = _ := by ring

theorem onePlusInv_linear (a : ℝ) : OnePlusInv (fun v => 1+a/v) := by
  refine ⟨|a|,abs_nonneg _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  simp [abs_div,abs_of_pos hv]

theorem onePlusInv_exp (a : ℝ) : OnePlusInv (fun v => Real.exp (a/v)) := by
  refine ⟨2*|a|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop |a|,eventually_gt_atTop (0:ℝ)] with v h₁ hv
  have hh : |a/v| ≤ 1 := by rw [abs_div,abs_of_pos hv,div_le_one hv]; exact h₁
  apply (Real.abs_exp_sub_one_le hh).trans_eq
  rw [abs_div,abs_of_pos hv]; ring

private theorem cosh_remainder {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x-1 ≤ x^2 := by
  have hp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  have hm := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (show |-x| ≤ 1 by simpa using hx))).2
  rw [Real.cosh_eq]; linarith [neg_sq x]

private theorem hyp_bounds {v : ℝ} (hv : 0 < v) (hπ : π^2 ≤ v) :
    |Real.cosh (π/√v)-1| ≤ π^2/v ∧ |Real.sinh (π/√v)/(π/√v)-1| ≤ π^2/v := by
  let x := π/√v
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : x^2 = π^2/v := by dsimp [x]; rw [div_pow,Real.sq_sqrt hv.le]
  have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (hs ▸ (div_le_one hv).mpr hπ)
  have hc := (cosh_remainder hx1).trans_eq hs
  have hRatio : 1 ≤ Real.sinh x/x := (one_le_div hx).2 (Real.self_le_sinh_iff.2 hx.le)
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
    Real.continuous_sinh.continuousOn (fun t _ => Real.hasDerivAt_sinh t)
  simp only [Real.sinh_zero,sub_zero] at he
  have hh : Real.cosh c ≤ Real.cosh x := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos hc'.1,abs_of_pos hx]; exact hc'.2.le)
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]; exact hc
  · change |Real.sinh x/x-1| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr hRatio),← he]; linarith

theorem onePlusInv_cosh : OnePlusInv (fun v => Real.cosh (π/√v)) :=
  ⟨π^2,sq_nonneg _, by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (π^2)] with v hv hπ
    exact (hyp_bounds hv hπ).1⟩

theorem onePlusInv_sinh : OnePlusInv (fun v => Real.sinh (π/√v)/(π/√v)) :=
  ⟨π^2,sq_nonneg _, by
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (π^2)] with v hv hπ
    exact (hyp_bounds hv hπ).2⟩

theorem OnePlusInv.mean_one {f : ℝ → ℝ} (hf : OnePlusInv f) : OnePlusInv (fun v => (1+f v)/2) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨A/2,by positivity,?_⟩
  filter_upwards [hf] with v hv
  rw [show (1+f v)/2-1 = (f v-1)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end ApproxDegOr.Scaling
