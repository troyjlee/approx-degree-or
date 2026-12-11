import ApproxDegOr.Scaling.ContactEstimate
import ApproxDegOr.Scaling.WeightedProfile
import ApproxDegOr.Scaling.SmallScaleExtrema

/-! Contact of the critical OR approximation error with the Chebyshev value
at each positive integer spacing. -/
namespace ApproxDegOr.Scaling
open Real Filter Set Topology
noncomputable section

private theorem near_optimal {v : ℝ} (hv : 1 < v) :
    ∃ r : ℕ → ℕ, QuadraticRounding v r ∧ (∀ j : ℕ, |(r j:ℝ)-v*(j:ℝ)^2| ≤ 47/50) ∧
      (∑' j, phaseLoss (π/√v) r j*infiniteWeight r j) = entireMax (π/√v)-Real.cosh (π/√v) := by
  have hv0 := zero_lt_one.trans hv
  let γ := spacingScale v
  have hg : 0 < γ := by dsimp [γ,spacingScale]; positivity
  have he : (π/(2*γ))^2 = v := quadraticSpacing_scale hv0
  have ht : 2*γ = π/√v := by dsimp [γ,spacingScale]; ring
  obtain ⟨r,hr,hc,hM⟩ := (floor_critical hg).optimal_supports_close (he ▸ hv)
  have hi := separated_phase_identity hg (he ▸ hv) hr
  rw [he] at hr hc
  refine ⟨r,hr,hc,?_⟩
  rw [← ht,hi,hM]

private theorem stable_rounding {m : ℕ} {v : ℕ → ℝ} {r : ℕ → ℕ → ℕ}
    (hv : Tendsto v atTop (𝓝 (m:ℝ))) (hr : ∀ i j, |(r i j:ℝ)-v i*(j:ℝ)^2| ≤ 47/50) (j : ℕ) :
    ∀ᶠ i in atTop, r i j = m*j^2 := by
  have hl := (Metric.tendsto_nhds.1 (hv.mul_const ((j:ℝ)^2))) (1/20) (by norm_num)
  filter_upwards [hl] with i hi
  rw [Real.dist_eq] at hi
  have hh := abs_sub_le (r i j:ℝ) (v i*(j:ℝ)^2) ((m:ℝ)*(j:ℝ)^2)
  have hlt : |(r i j:ℝ)-((m*j^2:ℕ):ℝ)| < 1 := by push_cast; linarith [hr i j]
  by_contra he
  rcases lt_or_gt_of_ne he with h | h
  · have hf : (r i j:ℝ)+1 ≤ ((m*j^2:ℕ):ℝ) := by exact_mod_cast h
    linarith [(abs_lt.mp hlt).1]
  · have hf : ((m*j^2:ℕ):ℝ)+1 ≤ (r i j:ℝ) := by exact_mod_cast h
    linarith [(abs_lt.mp hlt).2]

private theorem lower_term (v : ℝ) (r : ℕ → ℕ) (j : ℕ) :
    profileTerm v j ≤ ((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^4 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [integerDistance_eq]
  simpa [abs_sub_comm,Int.cast_natCast] using pow_le_pow_left₀ (abs_nonneg _)
    (round_le (v*(j:ℝ)^2) (r j:ℤ)) 2

private theorem near_term {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    ((nearestQuadratic v j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^4 = profileTerm v j := by
  rw [profileTerm,integerDistance_eq,nearestQuadratic_cast hv,sq_abs]; ring

private theorem entire_contact {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ}
    (hv : ∀ i, 1 < v i) (hne : ∀ i, v i ≠ m) (hl : Tendsto v atTop (𝓝 (m:ℝ))) :
    Tendsto (fun i => (entireMax (π/√(v i))-Real.cosh (π/√(v i)))/
        (|v i-m| * √|v i-m|)) atTop (𝓝 (contactPrefactor m*contactIntegral)) := by
  let t := fun i => v i-(m:ℝ)
  let h := fun i => |t i| * √|t i|
  have ht : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [t] using hl.sub_const (m:ℝ),Eventually.of_forall (fun i => sub_ne_zero.mpr (hne i))⟩
  have hpos (i) : 0 < h i := by
    have hh := abs_pos.mpr (sub_ne_zero.mpr (hne i)); exact mul_pos hh (Real.sqrt_pos.mpr hh)
  have hw {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 1)) :
      Tendsto (fun i => weightedProfile a (v i)/h i) atTop (𝓝 contactIntegral) := by
    apply ((weighted_profile_contact ha).comp ht).congr
    intro i; change weightedProfile a (t i)/h i = _
    rw [← weightedProfile_add_int a (t i) (m:ℤ)]
    simp [t]
  choose r hr hc hopt using fun i => near_optimal (hv i)
  let z := fun i => nearestQuadratic (v i)
  have hv0 (i) := zero_lt_one.trans (hv i)
  have hz (i) := nearestQuadratic_rounding (hv0 i).le
  have hzc (i j : ℕ) : |(z i j:ℝ)-v i*(j:ℝ)^2| ≤ 47/50 := by
    dsimp [z]; rw [nearestQuadratic_cast (hv0 i).le,abs_sub_comm]; linarith [abs_sub_round (v i*(j:ℝ)^2)]
  have hNL := numeratorDeviation_limit hv hr hl (stable_rounding hl hc)
  have hNU := numeratorDeviation_limit hv hz hl (stable_rounding hl hzc)
  have hpref := (contactPrefactor_continuousAt (show (0:ℝ) < m by exact_mod_cast hm)).tendsto.comp hl
  have hL := (hpref.mul (Real.continuous_exp.continuousAt.tendsto.comp hNL.neg)).mul (hw contactWeight_limits.1)
  have hU := (hpref.mul (Real.continuous_exp.continuousAt.tendsto.comp hNU)).mul (hw contactWeight_limits.2)
  simp only [neg_zero,Real.exp_zero,mul_one] at hL hU
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU
  · intro i; dsimp only [Function.comp_apply]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (hpos i),← hopt i,weightedProfile,← tsum_mul_left]
    apply ((weightedProfile_summable contactWeight_limits.1 _).mul_left _).tsum_le_tsum _
      (phase_series_summable (hv i) (hr i))
    intro j
    apply le_trans _ (contact_term_bounds (hv i) (hr i) j).1
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (contactPrefactor_pos (hv0 i)).le (Real.exp_pos _).le)
    apply mul_le_mul_of_nonneg_left (lower_term ..)
    dsimp [lowerContactWeight]; positivity
  · intro i; dsimp only [Function.comp_apply]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (hpos i)]
    have hmin := (phase_minimum_spacing (hv i)).2 ⟨z i,hz i,rfl⟩
    apply hmin.trans
    rw [weightedProfile,← tsum_mul_left]
    apply (phase_series_summable (hv i) (hz i)).tsum_le_tsum _
      ((weightedProfile_summable contactWeight_limits.2 _).mul_left _)
    intro j
    have hh := (contact_term_bounds (hv i) (hz i) j).2
    rw [near_term (hv0 i).le] at hh
    exact hh

private theorem entire_integer {m : ℕ} (hm : 0 < m) :
    entireMax (π/√(m:ℝ)) = Real.cosh (π/√(m:ℝ)) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h := floor_critical (show 0 < spacingScale (m:ℝ) by dsimp [spacingScale]; positivity)
  have hh := tendsto_nhds_unique h.exterior_limit (h.exterior_at_resonance (quadraticSpacing_scale hp))
  rwa [show 2*spacingScale (m:ℝ) = π/√(m:ℝ) by dsimp [spacingScale]; ring] at hh

private theorem conversion {v : ℝ} (hv : 0 < v) :
    1/Real.cosh (spacingScale v)^2-criticalError (spacingScale v) =
      (entireMax (π/√v)-Real.cosh (π/√v))*(2/((1+entireMax (π/√v))*(1+Real.cosh (π/√v)))) := by
  have ht : 2*spacingScale v = π/√v := by dsimp [spacingScale]; ring
  have hid : 1+Real.cosh (π/√v) = 2*Real.cosh (spacingScale v)^2 := by
    rw [← ht,Real.cosh_two_mul]; linarith [Real.cosh_sq (spacingScale v)]
  have hp : 0 ≤ π/√v := by positivity
  have hM := (entireMax_attained hp).2 (cosh_mem_entireValues hp)
  have hden : 0 < 1+entireMax (π/√v) := by linarith [Real.cosh_pos (π/√v)]
  have hcden : 0 < 1+Real.cosh (π/√v) := by linarith [Real.cosh_pos (π/√v)]
  rw [criticalError,ht,show 1/Real.cosh (spacingScale v)^2 = 2/(1+Real.cosh (π/√v)) by rw [hid]; ring]
  field_simp; ring

/-- The three-halves contact law of the actual minimax error along every sequence
of separated spacings approaching a positive integer. The case m = 1 is one-sided. -/
theorem criticalError_contact {m : ℕ} (hm : 0 < m) {v : ℕ → ℝ}
    (hv : ∀ i, 1 < v i) (hne : ∀ i, v i ≠ m) (hl : Tendsto v atTop (𝓝 (m:ℝ))) :
    let τ := π/√(m:ℝ)
    Tendsto (fun i => (1/Real.cosh (spacingScale (v i))^2-criticalError (spacingScale (v i)))/
        (|v i-m| * √|v i-m|)) atTop (𝓝 (π^2*Real.sinh τ/(2*(m:ℝ)^3*τ*(1+Real.cosh τ)^2)*contactIntegral)) := by
  dsimp only
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hτ : 0 < π/√(m:ℝ) := by positivity
  have ht := (tendsto_const_nhds (x := π)).div (Real.continuous_sqrt.continuousAt.tendsto.comp hl)
    (Real.sqrt_pos.mpr hp).ne'
  have hM := (continuousAt_entireMax hτ).tendsto.comp ht
  rw [entire_integer hm] at hM
  have hc := Real.continuous_cosh.continuousAt.tendsto.comp ht
  have hden : 0 < 1+Real.cosh (π/√(m:ℝ)) := by linarith [Real.cosh_pos (π/√(m:ℝ))]
  have hfactor := (tendsto_const_nhds (x := (2:ℝ))).div
    (((tendsto_const_nhds (x := (1:ℝ))).add hM).mul ((tendsto_const_nhds (x := (1:ℝ))).add hc)) (mul_ne_zero hden.ne' hden.ne')
  have hlim := (entire_contact hm hv hne hl).mul hfactor
  have he : contactPrefactor (m:ℝ)*contactIntegral*(2/((1+Real.cosh (π/√(m:ℝ)))*(1+Real.cosh (π/√(m:ℝ))))) =
      π^2*Real.sinh (π/√(m:ℝ))/(2*(m:ℝ)^3*(π/√(m:ℝ))*(1+Real.cosh (π/√(m:ℝ)))^2)*contactIntegral := by
    dsimp [contactPrefactor]; field_simp; ring
  rw [he] at hlim
  apply hlim.congr
  intro i
  rw [conversion (zero_lt_one.trans (hv i))]
  simp only [Pi.div_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply]; ring

/-- The contact limit as λ tends to m through λ > 1 and λ ≠ m. -/
theorem criticalError_contact_limit {m : ℕ} (hm : 0 < m) :
    let τ := π/√(m:ℝ)
    Tendsto (fun v : ℝ => (1/Real.cosh (spacingScale v)^2-criticalError (spacingScale v))/
        (|v-m| * √|v-m|)) (𝓝[{v : ℝ | 1 < v ∧ v ≠ m}] (m:ℝ))
      (𝓝 (π^2*Real.sinh τ/(2*(m:ℝ)^3*τ*(1+Real.cosh τ)^2)*contactIntegral)) := by
  apply Filter.tendsto_iff_seq_tendsto.2
  intro u hu
  let s := {v : ℝ | 1 < v ∧ v ≠ m}
  let v := fun i => if u i ∈ s then u i else (m:ℝ)+1
  have hmem : ∀ᶠ i in atTop, u i ∈ s := hu.eventually self_mem_nhdsWithin
  have he : u =ᶠ[atTop] v := hmem.mono (fun i hi => (if_pos hi).symm)
  have hv (i) : v i ∈ s := by
    dsimp only [v]; split
    · assumption
    · have hp : 0 < (m:ℝ) := by exact_mod_cast hm
      exact ⟨by linarith,by linarith⟩
  have hh := criticalError_contact hm (fun i => (hv i).1) (fun i => (hv i).2)
    ((hu.mono_right nhdsWithin_le_nhds).congr' he)
  apply hh.congr'
  filter_upwards [he] with i hi
  dsimp only [Function.comp_apply]; rw [hi]

end
end ApproxDegOr.Scaling
