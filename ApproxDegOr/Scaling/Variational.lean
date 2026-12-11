import ApproxDegOr.Scaling.SamplingNorm
import ApproxDegOr.Scaling.Nonresonance

/-! Existence of variational extremizers, continuity of the optimal value, and
strict monotonicity of the critical error. -/

namespace ApproxDegOr.Scaling

open Complex Real Filter Set Topology

noncomputable section

theorem OfType.mono {s t : ℝ} {F : ℂ → ℂ} (h : OfType s F) (hst : s ≤ t) : OfType t F := by
  obtain ⟨C,hC,hg⟩ := h.growth
  exact ⟨h.holomorphic,h.even,h.conjugate,⟨C,hC,fun z => (hg z).trans (by gcongr)⟩⟩

theorem entireValues_mono {s t : ℝ} (hst : s ≤ t) : entireValues s ⊆ entireValues t := by
  rintro v ⟨F, hF, hs, hv⟩
  exact ⟨F, hF.mono hst, hs, hv⟩

theorem entireValues_bddAbove {τ : ℝ} (ht : 0 ≤ τ) : BddAbove (entireValues τ) := by
  obtain ⟨C,_,hc⟩ := uniform_sampling_bound ht
  refine ⟨C*Real.exp τ,fun v ⟨F,hF,hf,hv⟩ => ?_⟩
  have hh := hc F hF hf I
  rw [hv] at hh
  exact (le_abs_self v).trans (by simpa using hh)

theorem entireMax_attained {τ : ℝ} (ht : 0 ≤ τ) : IsGreatest (entireValues τ) (entireMax τ) := by
  have hb := entireValues_bddAbove ht
  obtain ⟨v,_,hv,hm⟩ := exists_seq_tendsto_sSup ⟨_, cosh_mem_entireValues ht⟩ hb
  choose F hF hsample hI using hm
  obtain ⟨C,hC,hbound⟩ := uniform_sampling_bound ht
  obtain ⟨G,hG,φ,hφ,hl⟩ := exists_entire_subsequence (s := fun _ => τ) tendsto_const_nhds hC hF
    (fun k => hbound _ (hF k) (hsample k))
  have hp (z : ℂ) : Tendsto (fun k => F (φ k) z) atTop (𝓝 (G z)) :=
    hl.tendsto_comp hG.holomorphic.continuous.continuousAt tendsto_const_nhds
  refine ⟨⟨G,hG,fun k => ?_, ?_⟩,fun _ hx => le_csSup hb hx⟩
  · exact le_of_tendsto_of_tendsto (hp _).norm tendsto_const_nhds (Eventually.of_forall fun j => hsample (φ j) k)
  · exact tendsto_nhds_unique (hp I)
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hv.comp hφ.tendsto_atTop)).congr
        (fun k => (hI (φ k)).symm))

theorem entireMax_strictMonoOn : StrictMonoOn entireMax (Ici 0) := by
  intro a ha b _ hab
  have h := entireMax_mul_cosh_le ha (sub_nonneg.mpr hab.le)
    (τ := a) (σ := b-a) (by rw [add_sub_cancel]; exact entireValues_bddAbove (ha.trans hab.le))
  rw [add_sub_cancel] at h
  have hc := Real.one_lt_cosh.mpr (sub_ne_zero.mpr hab.ne')
  have hpos := (Real.cosh_pos a).trans_le ((entireMax_attained ha).2 (cosh_mem_entireValues ha))
  exact (lt_mul_of_one_lt_right hpos hc).trans_le h

/-- Compactness gives upper semicontinuity, while dilation supplies the lower bound. -/
theorem continuousAt_entireMax {τ : ℝ} (ht : 0 < τ) : ContinuousAt entireMax τ := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro t hseq
  let s := fun k => max 0 (t k)
  have hs : Tendsto s atTop (𝓝 τ) := by simpa [s, max_eq_right ht.le] using (tendsto_const_nhds (x := (0:ℝ))).max hseq
  have hzero (k : ℕ) : 0 ≤ s k := le_max_left _ _
  suffices hh : Tendsto (fun k => entireMax (s k)) atTop (𝓝 (entireMax τ)) by
    exact hh.congr' ((hseq.eventually_const_lt ht).mono fun k hk => by simp [s, hk.le])
  obtain ⟨T,hT⟩ := hs.bddAbove_range
  have hmax (i : ℕ) := hT (mem_range_self i)
  have hT0 : 0 ≤ T := (hzero 0).trans (hmax 0)
  obtain ⟨C,hC,hbound⟩ := uniform_sampling_bound hT0
  choose F hf hg hv using fun k => (entireMax_attained (hzero k)).1
  have hdom (k : ℕ) (z : ℂ) : ‖F k z‖ ≤ C*Real.exp (s k * |z.im|) := by
    apply (hf k).vertical_bound_of_real _ z
    intro x
    simpa using hbound (F k) ((hf k).mono (hmax k)) (hg k) (x : ℂ)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨G,hG,φ,hφ,hl⟩ := exists_entire_subsequence (hs.comp hns) hC
    (fun i => hf (ns i)) (fun i => hdom (ns i))
  have hp (z : ℂ) : Tendsto (fun k => F (ns (φ k)) z) atTop (𝓝 (G z)) :=
    hl.tendsto_comp hG.holomorphic.continuous.continuousAt tendsto_const_nhds
  have hsamp : sampled G := fun j => le_of_tendsto_of_tendsto (hp _).norm tendsto_const_nhds
    (Eventually.of_forall fun k => hg _ j)
  have hmember : (G I).re ∈ entireValues τ := ⟨G,hG,hsamp,by apply Complex.ext <;> simp [hG.real_at_I]⟩
  have hval : Tendsto (fun k => entireMax (s (ns (φ k)))) atTop (𝓝 (G I).re) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp (hp I)).congr
    intro k
    simp only [Function.comp_apply, hv, Complex.ofReal_re]
  refine ⟨φ, ?_⟩
  suffices h_eq : (G I).re = entireMax τ by rwa [← h_eq]
  apply le_antisymm ((entireMax_attained ht.le).2 hmember)
  apply le_of_forall_lt
  intro a ha
  obtain ⟨u,hu,_,w,hw,haw⟩ := lower_types_dense ht (entireMax_attained ht.le).1 ha
  apply haw.trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hval
  filter_upwards [((hs.comp hns).comp hφ.tendsto_atTop).eventually_const_lt hu] with k hk
  exact (entireMax_attained (hzero _)).2 (entireValues_mono hk.le hw)

theorem criticalError_continuousOn : ContinuousOn criticalError (Ioi 0) := by
  intro γ hγ
  have h2 : 0 < 2*γ := by change 0 < γ at hγ; positivity
  have hm := continuousAt_entireMax h2
  have hp := (Real.cosh_pos _).trans_le ((entireMax_attained h2.le).2 (cosh_mem_entireValues h2.le))
  exact (continuousAt_const.div (continuousAt_const.add (hm.comp (continuousAt_const.mul continuousAt_id)))
    (by linarith : 1+entireMax (2*γ) ≠ 0)).continuousWithinAt

theorem criticalError_strictAntiOn : StrictAntiOn criticalError (Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  have hpos : 0 < 2*a := by positivity
  have hstrict := entireMax_strictMonoOn (a := 2*a) (b := 2*b) hpos.le
    (show 0 ≤ 2*b by linarith) (by linarith)
  have hp := (Real.cosh_pos _).trans_le ((entireMax_attained hpos.le).2 (cosh_mem_entireValues hpos.le))
  exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)

theorem nonresonant_entireMax_lower {τ L : ℝ} (hτ : 0 < τ) (hL : 0 < L)
    (hn : ∀ k : ℕ, (k : ℝ) ≠ (π/τ)^2) (hb : ∀ k : ℕ, |√k / ((k : ℝ)-(π/τ)^2)| ≤ L) :
    √(Real.cosh τ ^ 2 + (Real.sinh τ / (1+(π/τ)^2) / L)^2) ≤ entireMax τ :=
  (entireMax_attained hτ.le).2 (nonresonant_value_mem hτ hL hn hb)

/-- The optimal sampling constant in the quantitative nonresonance bound is
a positive maximum at a finite sample. -/
theorem nonresonant_sampling_max {v : ℝ} (hv : 0 < v) (hn : ∀ k : ℕ, (k:ℝ) ≠ v) :
    ∃ L > 0, IsGreatest (Set.range (fun k : ℕ => |√(k:ℝ)/((k:ℝ)-v)|)) L := by
  let b := fun k : ℕ => |√(k:ℝ)/((k:ℝ)-v)|
  have h1 : 0 < b 1 := abs_pos.mpr (div_ne_zero (by simp) (sub_ne_zero.mpr (hn 1)))
  have hzero : Tendsto b atTop (𝓝 0) := by
    have hhi : Tendsto (fun k : ℕ => (2:ℝ)/√(k:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*v)] with k hk
    have hp : 0 < (k:ℝ)-v := by linarith
    have hkp : 0 < (k:ℝ) := by linarith
    change |√(k:ℝ)/((k:ℝ)-v)| ≤ 2/√(k:ℝ)
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le),div_le_div_iff₀ hp (Real.sqrt_pos.mpr hkp)]
    nlinarith [Real.sq_sqrt hkp.le]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hzero.eventually_lt_const h1)
  have hmem : 1 ∈ Finset.range (N+2) := by simp
  obtain ⟨k,_,hmax⟩ := (Finset.range (N+2)).exists_max_image b ⟨1,hmem⟩
  refine ⟨b k,h1.trans_le (hmax _ hmem),⟨⟨k,rfl⟩,?_⟩⟩
  rintro _ ⟨j,rfl⟩
  by_cases hj : j < N+2
  · exact hmax _ (Finset.mem_range.mpr hj)
  · exact (hN j (by omega)).le.trans (hmax _ hmem)

/-- The bound from the manuscript, with the maximum taken over the square-root grid. -/
theorem nonresonant_entireMax_sharp_bound {τ : ℝ} (hτ : 0 < τ)
    (hn : ∀ k : ℕ, (k:ℝ) ≠ (π/τ)^2) :
    ∃ L > 0, IsGreatest (Set.range (fun k : ℕ => |√(k:ℝ)/((k:ℝ)-(π/τ)^2)|)) L ∧
      Real.cosh τ < √(Real.cosh τ^2+(Real.sinh τ/(1+(π/τ)^2)/L)^2) ∧
      √(Real.cosh τ^2+(Real.sinh τ/(1+(π/τ)^2)/L)^2) ≤ entireMax τ := by
  obtain ⟨L,hL,hmax⟩ := nonresonant_sampling_max (by positivity) hn
  refine ⟨L,hL,hmax,?_,nonresonant_entireMax_lower hτ hL hn (fun k => hmax.2 ⟨k,rfl⟩)⟩
  have hp := Real.sinh_pos_iff.mpr hτ
  have hx : 0 < (Real.sinh τ/(1+(π/τ)^2)/L)^2 := by positivity
  exact (Real.lt_sqrt (Real.cosh_pos _).le).mpr (by linarith)

end

end ApproxDegOr.Scaling
