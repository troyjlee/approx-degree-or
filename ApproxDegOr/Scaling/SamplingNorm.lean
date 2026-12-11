import ApproxDegOr.Scaling.SamplingUniqueness
import ApproxDegOr.Scaling.Dilation
import Mathlib.Analysis.Complex.PhragmenLindelof

/-! Uniform sampling bounds, existence of an optimizer, and regularity of the
variational critical error for the full range of positive types. -/

namespace ApproxDegOr.Scaling

open Complex Filter Set Topology Metric Asymptotics Bornology
open scoped ComplexConjugate

noncomputable section

/-- Bernstein's vertical bound with the actual real-axis supremum constant. -/
theorem OfType.vertical_bound_of_real {τ C : ℝ} {F : ℂ → ℂ} (h : OfType τ F)
    (hr : ∀ x : ℝ, ‖F (x : ℂ)‖ ≤ C) (z : ℂ) : ‖F z‖ ≤ C*Real.exp (τ*|z.im|) := by
  obtain ⟨K,hK,hg⟩ := h.growth
  let g := fun w : ℂ => Complex.exp (-(τ:ℂ)*w)*F (I*w)
  have hd : Differentiable ℂ g :=
    ((differentiable_id.const_mul _).cexp).mul (h.holomorphic.comp (differentiable_id.const_mul _))
  have hb (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ K := by
    have hh := hg (I*w)
    simp only [Complex.I_mul_im, abs_of_nonneg hw] at hh
    rw [show ‖g w‖ = Real.exp (-(τ*w.re)) * ‖F (I*w)‖ by
      simp [g, Complex.norm_exp, Complex.re_ofReal_mul]]
    calc
      _ ≤ Real.exp (-(τ*w.re))*(K*Real.exp (τ*w.re)) := by gcongr
      _ = K := by rw [Real.exp_neg]; field_simp
  have hplane (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ C := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd.diffContOnCl _ _ _ hw
    · refine ⟨1,by norm_num,0, isBigO_iff.2 ⟨K, ?_⟩⟩
      have he : ∀ᶠ w : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 < z.re}, 0 < w.re :=
        (eventually_principal.2 (fun _ h => h)).filter_mono inf_le_right
      filter_upwards [he] with u hu
      simpa using hb u hu.le
    · exact isBoundedUnder_of_eventually_le ((eventually_ge_atTop (0:ℝ)).mono fun x hx => hb x (by simpa using hx))
    · intro x
      have hi : I*((x:ℂ)*I) = -x := by linear_combination (x:ℂ)*Complex.I_mul_I
      simpa [g, Complex.norm_exp, Complex.re_ofReal_mul, hi, ← Complex.ofReal_neg] using hr (-x)
  have up (u : ℂ) (hu : 0 ≤ u.im) : ‖F u‖ ≤ C*Real.exp (τ*u.im) := by
    have hw : 0 ≤ (-I*u).re := by simpa using hu
    have hH := hplane (-I*u) hw
    have hid : I*(-I*u) = u := by linear_combination -u*Complex.I_mul_I
    have ha : (-(τ:ℂ)*(-I*u)).re = -(τ*u.im) := by simp [Complex.re_ofReal_mul]
    dsimp only [g] at hH
    rw [norm_mul, Complex.norm_exp, ha, hid, Real.exp_neg] at hH
    rwa [← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)] at hH
  rcases le_or_gt 0 z.im with hz | hz
  · simpa only [abs_of_nonneg hz] using up z hz
  · have hh := up (-z) (by simp [hz.le])
    simpa [h.even z, abs_of_neg hz] using hh

private def axisNorm (F : ℂ → ℂ) : ℝ := ⨆ x : ℝ, ‖F (x : ℂ)‖

private theorem axis_bdd {F : ℂ → ℂ} {τ : ℝ} (h : OfType τ F) :
    BddAbove (range fun x : ℝ => ‖F (x : ℂ)‖) := by
  obtain ⟨C,_,hg⟩ := h.growth
  exact ⟨C,fun _ ⟨x,hx⟩ => hx ▸ (by simpa using hg (x : ℂ))⟩

private theorem axis_le {F : ℂ → ℂ} {τ : ℝ} (h : OfType τ F) (x : ℝ) :
    ‖F (x : ℂ)‖ ≤ axisNorm F := le_ciSup (axis_bdd h) x

private theorem unit_type {τ : ℝ} {F : ℂ → ℂ} (h : OfType τ F) {B : ℝ} (hp : 0 < B)
    (hg : ∀ z, ‖F z‖ ≤ B*Real.exp (τ*|z.im|)) :
    OfType τ (fun z => F z/(B:ℂ)) := by
  refine ⟨h.holomorphic.div_const _, fun z => by rw [h.even],
    fun z => by simp [h.conjugate], ⟨1,zero_le_one,fun z => ?_⟩⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, one_mul, div_le_iff₀ hp]
  exact (hg z).trans_eq (mul_comm _ _)

/-- The sample norm controls the entire function at a fixed type, uniformly
over the admissible class. -/
theorem uniform_sampling_bound {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F, OfType τ F → sampled F → ∀ z : ℂ, ‖F z‖ ≤ C*Real.exp (τ*|z.im|) := by
  suffices h : BddAbove {v : ℝ | ∃ F, OfType τ F ∧ sampled F ∧ v = axisNorm F} by
    obtain ⟨C,hC⟩ := h
    refine ⟨max 0 C,le_max_left _ _,fun F hf hs z => hf.vertical_bound_of_real (fun x =>
      (axis_le hf x).trans ((hC ⟨F,hf,hs,rfl⟩).trans (le_max_right _ _))) z⟩
  by_contra hb
  have hchoose (k : ℕ) : ∃ F, OfType τ F ∧ sampled F ∧ k+4 < axisNorm F := by
    obtain ⟨v, ⟨F,hf,hs,rfl⟩,hv⟩ := not_bddAbove_iff.mp hb ((k:ℝ)+4)
    exact ⟨F,hf,hs,hv⟩
  choose F hf hs hbig using hchoose
  let B := fun k => axisNorm (F k)
  let G := fun k (z : ℂ) => F k z/(B k : ℂ)
  have hB (k : ℕ) : 0 < B k := by linarith [hbig k, Nat.cast_nonneg (α := ℝ) k]
  have hG (k : ℕ) : OfType τ (G k) :=
    unit_type (hf k) (hB k) ((hf k).vertical_bound_of_real (axis_le (hf k)))
  have hdom (k : ℕ) (z : ℂ) : ‖G k z‖ ≤ 1*Real.exp (τ*|z.im|) := by
    dsimp only [G]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB k), one_mul, div_le_iff₀ (hB k)]
    exact ((hf k).vertical_bound_of_real (axis_le (hf k)) z).trans_eq (mul_comm _ _)
  have hsample (k j : ℕ) : ‖G k (Real.sqrt j)‖ ≤ 1/B k := by
    dsimp only [G]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB k)]
    exact div_le_div_of_nonneg_right (hs k j) (hB k).le
  have hL (k : ℕ) (x y : ℝ) : ‖G k x-G k y‖ ≤ Real.exp τ*|x-y| := by
    apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (t : ℝ) _ => ((hG k).holomorphic t).hasDerivAt.comp_ofReal.hasDerivWithinAt)
      (fun t _ => ?_) (mem_univ y) (mem_univ x)
    simpa using vertical_deriv_bound zero_le_one ht (hG k).holomorphic (hdom k) (t : ℂ)
  have htail (k : ℕ) (x : ℝ) (hx : 0 < x) : ‖G k x‖ ≤ 1/B k+Real.exp τ/x := by
    obtain ⟨j,hj⟩ := sqrt_mesh hx
    have hdiff := (hL k x (Real.sqrt j)).trans (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
    rw [mul_one_div] at hdiff
    linarith [norm_sub_norm_le (G k x) (G k (Real.sqrt j)), hsample k j]
  have hwitness (k : ℕ) : ∃ x : ℝ, |x| ≤ 4*Real.exp τ ∧ 1/2 < ‖G k x‖ := by
    have hw : B k/2 < axisNorm (F k) := by change B k/2 < B k; linarith [hB k]
    obtain ⟨x,hx⟩ := (lt_ciSup_iff (axis_bdd (hf k))).mp hw
    have hnorm : 1/2 < ‖G k x‖ := by
      dsimp only [G]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB k), lt_div_iff₀ (hB k)]
      linarith
    refine ⟨x, ?_, hnorm⟩
    by_contra! hh
    have hxpos : 0 < |x| := (by positivity : 0 < 4*Real.exp τ).trans hh
    have hsmall : Real.exp τ/|x| < 1/4 := (div_lt_iff₀ hxpos).2 (by linarith)
    have hsmallB : 1/B k < 1/4 := (div_lt_iff₀ (hB k)).2 (by linarith [hbig k, Nat.cast_nonneg (α := ℝ) k])
    have ha := htail k |x| hxpos
    have heq : G k (|x| : ℝ) = G k x := by
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, Complex.ofReal_neg, (hG k).even]
    rw [heq] at ha
    linarith
  choose x hx hnorm using hwitness
  obtain ⟨H,hH,φ,hφ,hl⟩ := exists_entire_subsequence (s := fun _ => τ) tendsto_const_nhds zero_le_one hG hdom
  have hBtop : Tendsto B atTop atTop := tendsto_atTop_mono (fun k => by
    have h := hbig k
    change (k:ℝ) ≤ axisNorm (F k); linarith) tendsto_natCast_atTop_atTop
  have hBlim : Tendsto (fun k => 1/B (φ k)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_apply] using! tendsto_inv_atTop_zero.comp (hBtop.comp hφ.tendsto_atTop)
  have hHz (j : ℕ) : H (Real.sqrt j) = 0 := by
    have hp := hl.tendsto_comp (hH.holomorphic.continuous.continuousAt (x := (Real.sqrt j:ℂ))) tendsto_const_nhds
    apply norm_eq_zero.mp
    exact le_antisymm (le_of_tendsto_of_tendsto hp.norm hBlim (Eventually.of_forall fun k => hsample _ j))
      (norm_nonneg _)
  have hzall := sqrt_samples_unique ht hH hHz
  obtain ⟨y,_,ψ,hψ,hy⟩ := (isCompact_closedBall (0:ℝ) (4*Real.exp τ)).tendsto_subseq
    (x := fun k => x (φ k)) (fun k => by simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hx (φ k))
  have hsub : TendstoLocallyUniformly (fun i => G (φ (ψ i))) H atTop := by
    intro U hU a
    obtain ⟨V, hV, hUV⟩ := hl U hU a
    exact ⟨V, hV, hψ.tendsto_atTop.eventually hUV⟩
  have heval := hsub.tendsto_comp
    (hH.holomorphic.continuous.continuousAt (x := (y:ℂ))) (Complex.continuous_ofReal.continuousAt.tendsto.comp hy)
  have hfinal : 1/2 ≤ ‖H (y:ℂ)‖ := le_of_tendsto_of_tendsto tendsto_const_nhds heval.norm
    (Eventually.of_forall fun i => (hnorm _).le)
  rw [hzall, norm_zero] at hfinal
  norm_num at hfinal

end

end ApproxDegOr.Scaling
