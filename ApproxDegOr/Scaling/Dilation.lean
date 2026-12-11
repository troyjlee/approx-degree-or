import ApproxDegOr.Scaling.NormalFamily
import Mathlib.Analysis.Complex.RealDeriv

/-! Dilation of the sampled Bernstein class. The square-root mesh controls
the unbounded real tail uniformly as the dilation factor approaches one. -/

namespace ApproxDegOr.Scaling

open Real Complex Filter Set Topology

noncomputable section

theorem OfType.real_lipschitz {τ : ℝ} {F : ℂ → ℂ} (hτ : 0 ≤ τ) (h : OfType τ F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, ‖F (x : ℂ)-F (y : ℂ)‖ ≤ L*|x-y| := by
  obtain ⟨C,hC,hg⟩ := h.growth
  refine ⟨C*Real.exp τ, by positivity, fun x y => ?_⟩
  have hd (t : ℝ) : ‖deriv F (t : ℂ)‖ ≤ C*Real.exp τ := by
    simpa using vertical_deriv_bound hC hτ h.holomorphic hg (t : ℂ)
  have hbound := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun (t : ℝ) _ => (h.holomorphic t).hasDerivAt.comp_ofReal.hasDerivWithinAt)
    (fun t _ => hd t) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using hbound

theorem sqrt_mesh {x : ℝ} (hx : 0 < x) :
    ∃ k : ℕ, |x-√(k : ℝ)| ≤ 1/x := by
  let k := ⌊x^2⌋₊
  have hk : (k : ℝ) ≤ x^2 := Nat.floor_le (sq_nonneg x)
  have hnext : x^2 < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hs : √(k : ℝ) ≤ x := (Real.sqrt_le_left hx.le).2 hk
  refine ⟨k, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs), le_div_iff₀ hx]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg k),
    mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (k : ℝ))]

theorem sqrt_grid_tail {F : ℂ → ℂ} {L : ℝ} (hL : 0 ≤ L) (hF : sampled F)
    (hlip : ∀ x y : ℝ, ‖F (x : ℂ)-F (y : ℂ)‖ ≤ L*|x-y|) {x : ℝ} (hx : 0 < x) :
    ‖F (x : ℂ)‖ ≤ 1+L/x := by
  obtain ⟨k,hk⟩ := sqrt_mesh hx
  have h := norm_sub_norm_le (F (x : ℂ)) (F (Real.sqrt k))
  have hb := (hlip x (Real.sqrt k)).trans (mul_le_mul_of_nonneg_left hk hL)
  rw [mul_one_div] at hb
  linarith [hF k]

/-- For factors sufficiently close to one, dilation increases the sample norm
by at most any prescribed positive tolerance. -/
theorem eventually_dilated_samples {τ : ℝ} {F : ℂ → ℂ} (hτ : 0 ≤ τ)
    (h : OfType τ F) (hf : sampled F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∀ k : ℕ, ‖F ((r*√k : ℝ) : ℂ)‖ ≤ 1+ε := by
  obtain ⟨L,hL,hlip⟩ := h.real_lipschitz hτ
  have hroot : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hroot.eventually_gt_atTop (2*(L+1)/ε))
  have hfinite := (eventually_all_finset (Finset.range J)).2 (fun k _ => by
    have ht : Tendsto (fun r : ℝ => ‖F ((r*√k : ℝ) : ℂ)‖) (𝓝 1) (𝓝 ‖F (Real.sqrt k)‖) := by
      have hc : Continuous (fun r : ℝ => ‖F ((r*√k : ℝ) : ℂ)‖) :=
        h.holomorphic.continuous.norm.comp
          (Complex.continuous_ofReal.comp (continuous_id.mul (continuous_const (y := √(k : ℝ)))))
      simpa only [one_mul] using hc.tendsto 1
    exact (ht.eventually_lt_const (by linarith [hf k] : ‖F (Real.sqrt k)‖ < 1+ε)).mono fun _ hu => hu.le)
  filter_upwards [hfinite, lt_mem_nhds (show 1/2 < (1:ℝ) by norm_num)] with r hsmall hr
  intro k
  by_cases hk : k < J
  · exact hsmall k (Finset.mem_range.mpr hk)
  · have hrootk := hJ k (Nat.le_of_not_gt hk)
    have hp : 0 < r*√(k:ℝ) := by
      have : 0 < 2*(L+1)/ε := by positivity
      positivity [(this.trans hrootk)]
    apply (sqrt_grid_tail hL hf hlip hp).trans
    apply add_le_add_right
    apply (div_le_iff₀ hp).2
    have h1 := (div_lt_iff₀ he).mp hrootk
    have h2 := mul_le_mul_of_nonneg_right hr.le (Real.sqrt_nonneg (k : ℝ))
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr h2)]

/-- Every attainable value can be approached from smaller positive types. -/
theorem lower_types_dense {τ v a : ℝ} (hτ : 0 < τ) (hv : v ∈ entireValues τ) (ha : a < v) :
    ∃ σ < τ, 0 < σ ∧ ∃ w ∈ entireValues σ, a < w := by
  obtain ⟨F, hF, hf, hval⟩ := hv
  have hn : Tendsto (fun u : ℝ => v/(1+u)) (𝓝 0) (𝓝 v) := by
    simpa using! (tendsto_const_nhds (x := v)).div (tendsto_const_nhds.add (tendsto_id (α := ℝ)))
      (by norm_num : (1:ℝ)+0 ≠ 0)
  have hevent : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ a < v/(1+u) :=
    Filter.Eventually.and self_mem_nhdsWithin ((hn.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε, hav⟩ := hevent.exists
  change 0 < ε at hε
  have hden : 0 < 1+ε := by linarith
  have heval : Tendsto (fun r : ℝ => (F ((r:ℂ)*I)).re / (1+ε)) (𝓝 1) (𝓝 (v/(1+ε))) := by
    have hh : Continuous (fun r : ℝ => (F ((r:ℂ)*I)).re / (1+ε)) :=
      (Complex.continuous_re.comp (hF.holomorphic.continuous.comp (Complex.continuous_ofReal.mul continuous_const))).div_const _
    simpa [hval] using hh.tendsto 1
  have hsample := eventually_dilated_samples hτ.le hF hf hε
  have hrevent : ∀ᶠ r in 𝓝[<] (1:ℝ), r < 1 ∧ 0 < r ∧
      (∀ k : ℕ, ‖F ((r*√k : ℝ) : ℂ)‖ ≤ 1+ε) ∧ a < (F ((r:ℂ)*I)).re / (1+ε) :=
    Filter.Eventually.and self_mem_nhdsWithin ((Filter.Eventually.and (lt_mem_nhds (by norm_num : (0:ℝ)<1))
      (hsample.and (heval.eventually_const_lt hav))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, hlt, hpos, hs, hobj⟩ := hrevent.exists
  change r < 1 at hlt
  change 0 < r at hpos
  let G := fun z : ℂ => F ((r:ℂ)*z) / ((1+ε : ℝ) : ℂ)
  have hG : OfType (r*τ) G := by
    refine ⟨(hF.holomorphic.comp (differentiable_id.const_mul _)).div_const _, ?_, ?_, ?_⟩
    · intro z; dsimp only [G]; rw [mul_neg, hF.even]
    · intro z; simp [G, ← hF.conjugate]
    · obtain ⟨C,hC,hg⟩ := hF.growth
      refine ⟨C/(1+ε), by positivity, fun z => ?_⟩
      rw [show ‖G z‖ = ‖F ((r:ℂ)*z)‖/(1+ε) by simp only [G, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hden]]
      have hh := hg ((r:ℂ)*z)
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hpos] at hh
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden]
      rw [show (r*τ)*|z.im| = τ*(r*|z.im|) by ring]
      exact hh
  have hreal : G I = ((G I).re : ℂ) := by
    apply Complex.ext <;> simp [hG.real_at_I]
  refine ⟨r*τ, by nlinarith [mul_pos (sub_pos.mpr hlt) hτ], mul_pos hpos hτ, (G I).re,
    ⟨G,hG, fun k => ?_, hreal⟩, ?_⟩
  · simp only [G, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, div_le_one hden]
    simpa only [Complex.ofReal_mul] using hs k
  · simpa only [G, Complex.div_ofReal_re] using hobj

end

end ApproxDegOr.Scaling
