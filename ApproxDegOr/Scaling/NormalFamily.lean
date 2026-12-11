import ApproxDegOr.Scaling.Entire
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Compactness for entire functions of bounded vertical exponential type,
including passage to the limiting type when the type varies with the degree. -/

namespace ApproxDegOr.Scaling

open Complex Filter Set Metric Topology
open scoped UniformConvergence ComplexConjugate

noncomputable section

private theorem abs_im_le_add_dist (x z : ℂ) : |z.im| ≤ |x.im| + dist z x := by
  calc
    _ ≤ |x.im| + |(z-x).im| := by
      simpa only [sub_im, add_sub_cancel] using (abs_add_le x.im (z.im-x.im))
    _ ≤ _ := by rw [dist_eq_norm]; gcongr; exact Complex.abs_im_le_norm _

theorem vertical_deriv_bound {F : ℂ → ℂ} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hf : Differentiable ℂ F) (hg : ∀ z : ℂ, ‖F z‖ ≤ C*Real.exp (T*|z.im|)) (x : ℂ) :
    ‖deriv F x‖ ≤ C * Real.exp (T*(|x.im|+1)) := by
  apply le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1)
    (C := C*Real.exp (T*(|x.im|+1))) (by norm_num) hf.diffContOnCl ?_) (by simp)
  intro z hz
  apply (hg z).trans
  have hh := abs_im_le_add_dist x z
  rw [show dist z x = 1 from hz] at hh
  gcongr

private theorem family_equicontinuous {F : ℕ → C(ℂ,ℂ)} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hf : ∀ i, Differentiable ℂ (F i))
    (hg : ∀ i (z : ℂ), ‖F i z‖ ≤ C*Real.exp (T*|z.im|)) :
    Equicontinuous (fun (f : range F) => (f.val : ℂ → ℂ)) := by
  intro x
  apply Metric.equicontinuousAt_iff.2
  intro ε hε
  let D := C*Real.exp (T*(|x.im|+2))+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 (ε/D), lt_min zero_lt_one (div_pos hε hD), fun y hy f => ?_⟩
  obtain ⟨i,hi⟩ := f.property
  have hyx : y ∈ ball x 1 := hy.trans_le (min_le_left _ _)
  have hd (w : ℂ) (hw : w ∈ ball x 1) : ‖deriv (F i) w‖ ≤ D := by
    apply (vertical_deriv_bound hC hT (hf i) (hg i) w).trans
    have hh := abs_im_le_add_dist x w
    have hsmall : dist w x < 1 := hw
    have hbound : |w.im|+1 ≤ |x.im|+2 := by linarith
    dsimp [D]
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    gcongr
  have hm := (convex_ball x (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => ((hf i w).hasDerivAt).hasDerivWithinAt) hd (mem_ball_self zero_lt_one) hyx
  change dist (f.val x) (f.val y) < ε
  rw [← hi, dist_comm, dist_eq_norm]
  apply hm.trans_lt
  have hsmall := (lt_div_iff₀ hD).mp (hy.trans_le (min_le_right _ _))
  simpa only [dist_eq_norm, mul_comm] using hsmall

/-- A locally uniform limit with exactly the limiting vertical type. -/
theorem exists_entire_subsequence {F : ℕ → ℂ → ℂ} {s : ℕ → ℝ} {τ C : ℝ}
    (hs : Tendsto s atTop (𝓝 τ)) (hC : 0 ≤ C)
    (hf : ∀ i, OfType (s i) (F i)) (hg : ∀ i z, ‖F i z‖ ≤ C*Real.exp (s i * |z.im|)) :
    ∃ G : ℂ → ℂ, OfType τ G ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun i => F (φ i)) G atTop := by
  let f : ℕ → C(ℂ,ℂ) := fun i => ⟨F i, (hf i).holomorphic.continuous⟩
  obtain ⟨t,ht⟩ := hs.bddAbove_range
  let T := max 0 t
  have hT : 0 ≤ T := le_max_left _ _
  have hdom (i : ℕ) (z : ℂ) : ‖f i z‖ ≤ C*Real.exp (T*|z.im|) := by
    apply (hg i z).trans
    have hh : s i ≤ T := (ht (mem_range_self i)).trans (le_max_right _ _)
    gcongr
  let K := {k : Set ℂ | IsCompact k}
  letI : T2Space (ℂ →ᵤ[K] ℂ) := UniformOnFun.t2Space_of_covering (by
    exact eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc : IsCompact (closure (range f)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun f : C(ℂ,ℂ) => (f : ℂ → ℂ))
      (𝔖 := K) (fun k hk => hk) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro k _
      exact (family_equicontinuous hC hT (fun i => (hf i).holomorphic) hdom).equicontinuousOn k
    · intro _ _ x _
      refine ⟨closedBall 0 (C*Real.exp (T*|x.im|)), isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨i,rfl⟩
      simpa only [mem_closedBall, dist_zero_right] using hdom i x
  obtain ⟨G, _, φ, hφ, hu⟩ := hc.tendsto_subseq fun i => subset_closure (mem_range_self i)
  have hl : TendstoLocallyUniformly (fun i => F (φ i)) G atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hu
  have hp (z : ℂ) : Tendsto (fun i => F (φ i) z) atTop (𝓝 (G z)) :=
    hl.tendsto_comp G.continuous.continuousAt tendsto_const_nhds
  refine ⟨G, ⟨?_, ?_, ?_, ⟨C, hC, ?_⟩⟩, φ, hφ, hl⟩
  · exact differentiableOn_univ.mp (hl.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun i => (hf (φ i)).holomorphic.differentiableOn) isOpen_univ)
  · intro z
    exact tendsto_nhds_unique (hp (-z)) ((hp z).congr (fun i => ((hf (φ i)).even z).symm))
  · intro z
    exact tendsto_nhds_unique (hp (conj z))
      ((Complex.continuous_conj.continuousAt.tendsto.comp (hp z)).congr (fun i => ((hf (φ i)).conjugate z).symm))
  · intro z
    apply le_of_tendsto_of_tendsto (hp z).norm
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
        ((hs.comp hφ.tendsto_atTop).mul_const |z.im|)))
    exact Eventually.of_forall fun i => hg (φ i) z

end

end ApproxDegOr.Scaling
