import ApproxDegOr.Scaling.SmallScale

namespace ApproxDegOr.Scaling
open Filter Real Topology
noncomputable section

def quadraticSpacing (γ : ℝ) : ℝ := (π/(2*γ))^2
def spacingScale (v : ℝ) : ℝ := π/(2*√v)

theorem quadraticSpacing_scale {v : ℝ} (hv : 0 < v) : quadraticSpacing (spacingScale v) = v := by
  unfold quadraticSpacing spacingScale
  rw [show 2*(π/(2*√v)) = π/√v by ring,div_div_eq_mul_div,mul_comm π,mul_div_cancel_right₀ _ Real.pi_ne_zero,
    Real.sq_sqrt hv.le]

theorem spacingScale_spacing {γ : ℝ} (hγ : 0 < γ) : spacingScale (quadraticSpacing γ) = γ := by
  unfold quadraticSpacing spacingScale
  rw [Real.sqrt_sq (by positivity)]; field_simp

theorem quadraticSpacing_at_zero : Tendsto quadraticSpacing (𝓝[>] 0) atTop := by
  have hi := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < π/2 by positivity)
  apply ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hi).congr
  intro γ; dsimp [quadraticSpacing]; ring

theorem spacingScale_at_infty : Tendsto spacingScale atTop (𝓝[>] 0) := by
  have hl : Tendsto (fun v : ℝ => (π/2)/√v) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply hl.congr; intro v; dsimp [spacingScale]; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    change 0 < π/(2*√v); positivity

def normalizedCorrection (γ : ℝ) : ℝ := (1/Real.cosh γ^2-criticalError γ)/γ^6

private theorem normalized_formula : ∃ Q : ℝ → ℝ, OnePlusInv Q ∧
    ∀ᶠ γ in 𝓝[>] 0, normalizedCorrection γ = 8/π^4*profile (quadraticSpacing γ)*Q (quadraticSpacing γ) := by
  obtain ⟨Q,hQ,hE⟩ := small_scale_correction
  refine ⟨Q,hQ,?_⟩
  filter_upwards [quadraticSpacing_at_zero.eventually hE,self_mem_nhdsWithin] with γ he hp
  have hγ : 0 < γ := hp
  change 1/Real.cosh (spacingScale (quadraticSpacing γ))^2-criticalError (spacingScale (quadraticSpacing γ)) = _ at he
  rw [spacingScale_spacing hγ] at he
  rw [normalizedCorrection,he]
  have hid : π^2/(8*(quadraticSpacing γ)^3)/γ^6 = 8/π^4 := by
    dsimp [quadraticSpacing]; field_simp <;> norm_num
  calc
    _ = (π^2/(8*(quadraticSpacing γ)^3)/γ^6)*profile (quadraticSpacing γ)*Q (quadraticSpacing γ) := by ring
    _ = _ := by rw [hid]

/-- The uniform relative expansion in the paper's degree parameter γ. -/
theorem small_scale_error_expansion : ∃ Q : ℝ → ℝ, ∃ C ≥ 0, ∀ᶠ γ in 𝓝[>] 0,
    |Q γ-1| ≤ C*γ^2 ∧ 1/Real.cosh γ^2-criticalError γ =
      8*γ^6/π^4*profile (quadraticSpacing γ)*Q γ := by
  obtain ⟨q,⟨A,hA,he⟩,hf⟩ := normalized_formula
  refine ⟨fun γ => q (quadraticSpacing γ),4*A/π^2,by positivity,?_⟩
  filter_upwards [quadraticSpacing_at_zero.eventually he,hf,self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))]
    with γ hq hnorm hp
  have hγ : 0 < γ := hp
  constructor
  · apply hq.trans_eq; dsimp [quadraticSpacing]; field_simp; ring
  · change (1/Real.cosh γ^2-criticalError γ)/γ^6 = _ at hnorm
    exact ((div_eq_iff (pow_ne_zero 6 hγ.ne')).1 hnorm).trans (by ring)

/-- The normalized correction attains its sharp upper limit on half-integer spacings. -/
theorem correction_half_limit :
    Tendsto (fun n : ℕ => normalizedCorrection (spacingScale (1/2+(n:ℝ)))) atTop (𝓝 (1/48)) := by
  obtain ⟨Q,hQ,hf⟩ := normalized_formula
  have hn : Tendsto (fun n : ℕ => 1/2+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change (n:ℝ) ≤ 1/2+n; linarith) tendsto_natCast_atTop_atTop
  have hl := (hQ.tendsto.comp hn).const_mul (8/π^4*(π^4/384))
  have hval : 8/π^4*(π^4/384)*1 = 1/48 := by field_simp <;> norm_num
  rw [hval] at hl
  apply hl.congr'
  filter_upwards [(spacingScale_at_infty.comp hn).eventually hf] with n he
  simp only [Function.comp_apply] at he
  rw [he,quadraticSpacing_scale (by positivity)]
  have hp : profile (1/2+(n:ℝ)) = π^4/384 := (profile_max_iff _).2.2 ⟨(n:ℤ),by simp⟩
  rw [hp]; rfl

private theorem correction_integer_limit :
    Tendsto (fun n : ℕ => normalizedCorrection (spacingScale n)) atTop (𝓝 0) := by
  obtain ⟨Q,_,hf⟩ := normalized_formula
  apply tendsto_const_nhds.congr'
  filter_upwards [(spacingScale_at_infty.comp tendsto_natCast_atTop_atTop).eventually hf,eventually_gt_atTop 0]
    with n he hn
  simp only [Function.comp_apply] at he
  rw [he,quadraticSpacing_scale (by positivity), (profile_zero_iff _).2 ⟨(n:ℤ),by simp⟩]; ring

/-- Sharp lower and upper limits in the one-sided limit γ ↓ 0. -/
theorem small_scale_extrema :
    liminf normalizedCorrection (𝓝[>] 0) = 0 ∧ limsup normalizedCorrection (𝓝[>] 0) = 1/48 := by
  obtain ⟨Q,hQ,hf⟩ := normalized_formula
  let l := 𝓝[>] (0:ℝ)
  have hpos : ∀ᶠ γ in l, 0 ≤ normalizedCorrection γ := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with γ hγ
    have hγ' : 0 < γ := hγ
    exact div_nonneg (sub_nonneg.mpr (criticalError_le_chebyshev hγ')) (by positivity)
  have hlow : l.IsBoundedUnder (· ≥ ·) normalizedCorrection := ⟨0,hpos⟩
  have hlim : Tendsto (fun γ => 1/48*Q (quadraticSpacing γ)) l (𝓝 (1/48)) := by
    simpa only [Function.comp_apply,mul_one,l] using (hQ.tendsto.comp quadraticSpacing_at_zero).const_mul (1/48:ℝ)
  have hu : ∀ᶠ γ in l, normalizedCorrection γ ≤ 1/48*Q (quadraticSpacing γ) := by
    filter_upwards [hf,(hQ.tendsto.comp quadraticSpacing_at_zero).eventually_const_lt zero_lt_one] with γ he hp
    rw [he]
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply (mul_le_mul_of_nonneg_left (profile_max_iff _).1 (by positivity : 0 ≤ 8/π^4)).trans_eq
    field_simp <;> norm_num
  have hub : l.IsBoundedUnder (· ≤ ·) normalizedCorrection := by
    obtain ⟨b,hb⟩ := hlim.isBoundedUnder_le
    refine ⟨b,?_⟩
    change ∀ᶠ γ in l, 1/48*Q (quadraticSpacing γ) ≤ b at hb
    change ∀ᶠ γ in l, normalizedCorrection γ ≤ b
    filter_upwards [hu,hb] with γ h h'
    exact h.trans h'
  have si := spacingScale_at_infty.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have gh : Tendsto (fun n : ℕ => 1/2+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change (n:ℝ) ≤ 1/2+n; linarith) tendsto_natCast_atTop_atTop
  have sh := spacingScale_at_infty.comp gh
  constructor
  · apply le_antisymm _ (le_liminf_of_le hub.isCobounded_flip hpos)
    rw [← correction_integer_limit.liminf_eq]
    exact si.liminf_le_liminf_comp (u := normalizedCorrection) (by
      change (map _ atTop).IsCobounded (· ≥ ·)
      simpa only [Filter.IsCoboundedUnder,Filter.map_map,Function.comp_def] using correction_integer_limit.isCoboundedUnder_ge) hlow
  · exact le_antisymm ((limsup_le_limsup hu hlow.isCobounded_flip hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq)
      (correction_half_limit.limsup_eq ▸ sh.limsup_comp_le_limsup (u := normalizedCorrection) (by
        change (map _ atTop).IsCobounded (· ≤ ·)
        simpa only [Filter.IsCoboundedUnder,Filter.map_map,Function.comp_def] using correction_half_limit.isCoboundedUnder_le) hub)

end
end ApproxDegOr.Scaling
