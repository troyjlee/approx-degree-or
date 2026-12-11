import ApproxDegOr.Scaling.Recovery
import ApproxDegOr.Scaling.NonresonantGrid

/-! The critical OR error on every degree sequence, its variational
characterization, and equality with the continuous Chebyshev benchmark. -/

namespace ApproxDegOr.Scaling
open Real Filter Set Topology
noncomputable section

/-- Finite exterior maxima converge to the square-root sampling extremum. -/
theorem CriticalSequence.exterior_limit {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ) :
    Tendsto (fun i => exteriorMax (n i) (d i)) atTop (𝓝 (entireMax (2*γ))) := by
  have hτ : 0 < 2*γ := by linarith [h.positive]
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨v,hv,φ,hφ,hl⟩ := (h.subsequence hf).exterior_subsequence
  refine ⟨φ,?_⟩
  suffices he : v = entireMax (2*γ) by rwa [← he]
  refine le_antisymm ((entireMax_attained hτ.le).2 hv) (le_of_forall_lt fun b hb => ?_)
  obtain ⟨σ,hσ,hs,w,hw,hbw⟩ := lower_types_dense hτ (entireMax_attained hτ.le).1 hb
  obtain ⟨c,hbc,hcw⟩ := exists_between hbw
  apply hbc.trans_le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl
    ((hφ.tendsto_atTop.eventually ((h.subsequence hf).eventually_exterior_gt hs hσ hw hcw)).mono
      fun _ hh => hh.le)

/-- For the sign-valued OR function, all critical sequences with the same
positive degree-to-square-root ratio have the same minimax error limit. -/
theorem CriticalSequence.orError_limit {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ) :
    Tendsto (fun i => orMinimaxError (n i) (d i)) atTop (𝓝 (criticalError γ)) :=
  tendsto_orError_of_exterior h.degrees_lt h.exterior_limit

theorem floor_critical {γ : ℝ} (hγ : 0 < γ) :
    CriticalSequence id (fun n : ℕ => ⌊γ*√(n:ℝ)⌋₊) γ :=
  ⟨hγ,tendsto_id,(tendsto_nat_floor_mul_div_atTop hγ.le).comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)⟩

/-- The limiting error attains the Chebyshev value exactly at the positive
integral values of the squared endpoint spacing. -/
theorem criticalError_eq_chebyshev_iff {γ : ℝ} (hγ : 0 < γ) :
    criticalError γ = 1/Real.cosh γ^2 ↔ ∃ m : ℕ, 0 < m ∧ (π/(2*γ))^2 = m := by
  have h := floor_critical hγ
  constructor
  · intro he
    obtain ⟨m,hm⟩ := h.orError_tendsto_chebyshev_iff.mp (he ▸ h.orError_limit)
    exact ⟨m,by exact_mod_cast (hm ▸ (by positivity : 0 < (π/(2*γ))^2)),hm⟩
  · rintro ⟨m,_,hm⟩
    exact tendsto_nhds_unique h.orError_limit (h.orError_at_resonance hm)

theorem criticalError_le_chebyshev {γ : ℝ} (hγ : 0 < γ) :
    criticalError γ ≤ 1/Real.cosh γ^2 := by
  have hτ : 0 ≤ 2*γ := by linarith
  have hh := (entireMax_attained hτ).2 (cosh_mem_entireValues hτ)
  rw [criticalError, show 1/Real.cosh γ^2 = 2/(1+Real.cosh (2*γ)) by
    rw [Real.cosh_two_mul]; field_simp; linarith [Real.cosh_sq γ]]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith [Real.cosh_pos (2*γ)]) (by linarith)

end
end ApproxDegOr.Scaling
