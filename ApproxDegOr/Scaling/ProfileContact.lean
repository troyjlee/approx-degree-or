import ApproxDegOr.Scaling.Profile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-! The arithmetic profile at a resonance. A dominated Riemann sum identifies
the coefficient of the three-halves power with a positive integral. -/

namespace ApproxDegOr.Scaling
open Real Filter Set Topology MeasureTheory Function
noncomputable section

def contactIntegrand (x : ℝ) : ℝ := integerDistance (x^2)^2/x^4
def contactIntegral : ℝ := ∫ x in Ioi (0:ℝ), contactIntegrand x

private theorem contact_measurable : Measurable contactIntegrand :=
  (((continuous_integerDistance.comp (continuous_id.pow 2)).pow 2).measurable).div (measurable_id.pow_const _)

private theorem contact_bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖contactIntegrand y‖ ≤ 2*(1+x^2)⁻¹ := by
  have hy := hx.trans hxy
  have hsq := mul_self_le_mul_self hx hxy
  rw [contactIntegrand,Real.norm_eq_abs,abs_of_nonneg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  by_cases h : y = 0
  · simp [h]
  have hy4 : 0 < y^4 := pow_pos (lt_of_le_of_ne hy (Ne.symm h)) _
  rw [div_mul_eq_mul_div,div_le_iff₀ hy4]
  by_cases h1 : y ≤ 1
  · have hD : integerDistance (y^2) ≤ y^2 := (integerDistance_le_abs _).trans_eq (abs_of_nonneg (by positivity))
    have hdd := mul_self_le_mul_self (integerDistance_nonneg _) hD
    have hy2 := mul_self_le_mul_self hy h1
    have hxx : 1+x^2 ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxx (sq_nonneg (integerDistance (y^2)))]
  · have hD := integerDistance_le_half (y^2)
    have hdd := mul_self_le_mul_self (integerDistance_nonneg _) hD
    have h1y : 1 ≤ y^2 := by nlinarith [sq_nonneg (y-1)]
    have hy' : y^2 ≤ y^4 := by nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (1:ℝ)) h1y,sq_nonneg (y^2-1)]
    nlinarith [mul_le_mul_of_nonneg_right (show integerDistance (y^2)^2 ≤ 1 by nlinarith) (by positivity : 0 ≤ 1+x^2)]

private def stepPoint (h x : ℝ) : ℝ := h*((⌊x/h⌋₊:ℝ)+1)

private theorem step_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) :
    x ≤ stepPoint h x ∧ stepPoint h x ≤ x+h := by
  have h₁ := Nat.floor_le (div_nonneg hx hh.le)
  have h₂ := Nat.lt_floor_add_one (x/h)
  dsimp [stepPoint]
  constructor
  · linarith [(div_lt_iff₀ hh).mp h₂]
  · linarith [(le_div_iff₀ hh).mp h₁]

private theorem step_measurable (h : ℝ) : Measurable (fun x => contactIntegrand (stepPoint h x)) := by
  apply contact_measurable.comp
  unfold stepPoint
  fun_prop

private theorem contact_integrable : IntegrableOn contactIntegrand (Ioi (0:ℝ)) := by
  apply (integrable_inv_one_add_sq.const_mul 2).integrableOn.mono' contact_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact contact_bound (le_of_lt hx) le_rfl

/-- The integral giving the resonance coefficient is strictly positive. -/
theorem contactIntegral_pos : 0 < contactIntegral := by
  let s := Ioc (0:ℝ) (1/2)
  have hsmall (x : ℝ) (hx : x ∈ s) : contactIntegrand x = 1 := by
    have hx2 : x^2 ≤ 1/2 := by nlinarith [mul_self_le_mul_self hx.1.le hx.2]
    have hD : integerDistance (x^2) = x^2 := by
      rw [integerDistance,(AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2
        (by simpa [abs_of_nonneg (sq_nonneg x)] using hx2),abs_of_nonneg (sq_nonneg x)]
    rw [contactIntegrand,hD]
    field_simp [ne_of_gt hx.1]
    <;> ring
  have hs : s ⊆ Ioi (0:ℝ) := fun _ h => h.1
  have hlow := setIntegral_mono_set contact_integrable
    (ae_of_all _ (fun x => by dsimp [contactIntegrand]; positivity)) (Eventually.of_forall hs)
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioc hsmall
  change (∫ x in Ioc (0:ℝ) (1/2), contactIntegrand x) ≤ contactIntegral at hlow
  rw [he] at hlow
  simp [s, volume_real_Ioc] at hlow
  exact (by norm_num : (0:ℝ)<2⁻¹).trans_le hlow

private theorem step_integral {h : ℝ} (hh : 0 < h) :
    (∫ x in Ici (0:ℝ), contactIntegrand (stepPoint h x)) =
      ∑' j : ℕ, h*contactIntegrand (h*((j:ℝ)+1)) := by
  let cell := fun n : ℕ => Ico ((n:ℝ)*h) (((n:ℝ)+1)*h)
  have hmem {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ∈ cell n ↔ ⌊x/h⌋₊ = n := by
    rw [Nat.floor_eq_iff (div_nonneg hx hh.le)]
    exact and_congr (le_div_iff₀ hh).symm (div_lt_iff₀ hh).symm
  have hun : ⋃ n, cell n = Ici (0:ℝ) := by
    ext x
    constructor
    · rintro ⟨_,⟨n,rfl⟩,hn⟩
      exact (mul_nonneg (Nat.cast_nonneg n) hh.le).trans hn.1
    · intro hx
      exact mem_iUnion.2 ⟨_,(hmem hx _).2 rfl⟩
  have hdis : Pairwise (Disjoint on cell) := by
    intro i j hij
    refine Set.disjoint_left.2 (fun {x} hi hj => ?_)
    have hx := (mul_nonneg (Nat.cast_nonneg i) hh.le).trans hi.1
    exact hij (((hmem hx i).1 hi).symm.trans ((hmem hx j).1 hj))
  have hint : IntegrableOn (fun x => contactIntegrand (stepPoint h x)) (Ici (0:ℝ)) := by
    apply (integrable_inv_one_add_sq.const_mul 2).integrableOn.mono' (step_measurable h).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
    exact contact_bound hx (step_bounds hh hx).1
  rw [← hun, integral_iUnion (fun _ => measurableSet_Ico) hdis (hun ▸ hint)]
  apply tsum_congr
  intro n
  have hc : Set.EqOn (fun x => contactIntegrand (stepPoint h x))
      (fun _ => contactIntegrand (h*((n:ℝ)+1))) (cell n) := by
    intro x hx
    have hx0 := (mul_nonneg (Nat.cast_nonneg n) hh.le).trans hx.1
    simp [stepPoint,(hmem hx0 n).1 hx]
  rw [setIntegral_congr_fun measurableSet_Ico hc,setIntegral_const,smul_eq_mul]
  simp [cell,volume_real_Ico,add_mul,hh.le]

private theorem step_limit : Tendsto (fun h : ℝ => ∫ x in Ioi (0:ℝ), contactIntegrand (stepPoint h x))
    (𝓝[>] 0) (𝓝 contactIntegral) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => 2*(1+x^2)⁻¹)
    (Eventually.of_forall fun h => (step_measurable h).aestronglyMeasurable)
    ?_ (integrable_inv_one_add_sq.const_mul 2).integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact contact_bound (le_of_lt hx) (step_bounds hh (le_of_lt hx)).1
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hl : Tendsto (fun h => stepPoint h x) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have hc : Tendsto (fun h : ℝ => x+h) (𝓝[>] 0) (𝓝 x) := by
        simpa using (continuous_const.add continuous_id).continuousWithinAt.tendsto
          (s := Ioi (0:ℝ)) (x := 0) (f := fun t : ℝ => x+t)
      have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
        (hh.mono fun _ ht => (step_bounds ht (le_of_lt hx)).1)
        (hh.mono fun _ ht => (step_bounds ht (le_of_lt hx)).2)
    exact (((continuous_integerDistance.comp (continuous_id.pow 2)).pow 2).continuousAt.div
      ((continuous_id.pow 4).continuousAt) (pow_ne_zero _ (ne_of_gt hx))).tendsto.comp hl

private theorem contact_step_eq {h : ℝ} (hh : 0 < h) :
    (∫ x in Ioi (0:ℝ), contactIntegrand (stepPoint h x)) = profile (h^2)/h^3 := by
  rw [← integral_Ici_eq_integral_Ioi,step_integral hh]
  have hsum := (profile_summable (h^2)).sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,profileTerm, Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_pow (by decide : 4 ≠ 0),div_zero,zero_add] at hsum
  change (∑' n : ℕ, profileTerm (h^2) (n+1)) = profile (h^2) at hsum
  rw [← hsum,← tsum_div_const]
  apply tsum_congr
  intro n
  rw [profileTerm,contactIntegrand,mul_pow]
  push_cast
  field_simp [hh.ne']
  <;> ring

/-- The two-sided three-halves contact law of the arithmetic coefficient,
with the same integral as in the manuscript. -/
theorem profile_contact :
    Tendsto (fun t : ℝ => profile t / (|t| * √|t|)) (𝓝[≠] 0) (𝓝 contactIntegral) := by
  have harg : Tendsto (fun t : ℝ => √|t|) (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    refine ⟨?_,he.mono (fun t ht => Real.sqrt_pos.2 (abs_pos.2 ht))⟩
    simpa [Function.comp_def] using! (Real.continuous_sqrt.comp continuous_abs).continuousWithinAt.tendsto (s := ({0}ᶜ : Set ℝ)) (x := 0)
  apply (step_limit.comp harg).congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ))] with t ht
  have hroot := Real.sqrt_pos.2 (abs_pos.2 ht)
  rw [Function.comp_apply,contact_step_eq hroot,Real.sq_sqrt (abs_nonneg t),
    show √|t|^3 = |t| *√|t| by rw [pow_succ,Real.sq_sqrt (abs_nonneg t)]]
  congr 1
  rcases abs_choice t with ha | ha
  · rw [ha]
  · rw [ha,profile,profile]
    apply tsum_congr
    intro j
    simp [profileTerm,integerDistance,neg_mul]
end
end ApproxDegOr.Scaling
