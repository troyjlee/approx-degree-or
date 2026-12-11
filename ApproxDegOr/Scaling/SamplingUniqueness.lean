import ApproxDegOr.Scaling.NormalFamily
import Mathlib.Analysis.Complex.AbsMax

/-! A function of finite exponential type is determined by its values at the
square roots of the nonnegative integers. A disk of radius 4q contains q²
prescribed zeros, while the allowed growth is exponential only in q. -/

namespace ApproxDegOr.Scaling

open Complex Real Finset Set Metric Filter Topology

noncomputable section

private theorem factor_at_zeros {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    {x : ℕ → ℂ} (hinj : Function.Injective x) (hzero : ∀ j, F (x j) = 0) (m : ℕ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ j ≥ m, g (x j) = 0) ∧
      ∀ z, F z = (∏ j ∈ range m, (z-x j))*g z := by
  induction m with
  | zero => exact ⟨F,hf, fun j _ => hzero j, by simp⟩
  | succ m ih =>
    obtain ⟨g,hg,hz,hfac⟩ := ih
    let H := dslope g (x m)
    have hH : Differentiable ℂ H := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (s := univ) (c := x m) Filter.univ_mem).2 hg.differentiableOn)
    have hr (z : ℂ) : (z-x m)*H z = g z := sub_smul_dslope_of_zero (hz _ le_rfl) _
    refine ⟨H,hH, ?_, fun z => ?_⟩
    · intro j hj
      have hh := hr (x j)
      rw [hz j (by omega)] at hh
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr fun h => (by omega : j ≠ m) (hinj h))
    · rw [hfac, prod_range_succ, mul_assoc, hr]

theorem sqrt_samples_unique {τ : ℝ} (ht : 0 ≤ τ) {F : ℂ → ℂ} (hf : OfType τ F)
    (hzero : ∀ j : ℕ, F (√(j : ℝ)) = 0) : ∀ z, F z = 0 := by
  let x := fun j : ℕ => ((√(j : ℝ) : ℝ) : ℂ)
  have hi : Function.Injective x := by
    intro j k hh
    have he := Complex.ofReal_inj.mp hh
    exact_mod_cast (Real.sqrt_inj (Nat.cast_nonneg j) (Nat.cast_nonneg k)).mp he
  obtain ⟨C,hC,hg⟩ := hf.growth
  intro z
  have est (q : ℕ) (hq : 0 < q) (hz : ‖z‖ ≤ q) :
      ‖F z‖ ≤ C * (Real.exp (4*τ) * (2/3 : ℝ)^q)^q := by
    obtain ⟨g,hgd,_,hfac⟩ := factor_at_zeros hf.holomorphic hi hzero (q^2)
    let R := 4*(q:ℝ)
    have hq' : 0 < (q:ℝ) := by positivity
    have hR : 0 < R := by dsimp [R]; positivity
    have hx (j : ℕ) (hj : j ∈ range (q^2)) : ‖x j‖ ≤ q := by
      simp only [x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply (Real.sqrt_le_left (Nat.cast_nonneg q)).2
      exact_mod_cast (mem_range.mp hj).le
    have hb : ∀ w ∈ frontier (ball (0:ℂ) R), ‖g w‖ ≤ C*Real.exp (τ*R)/(3*(q:ℝ))^(q^2) := by
      intro w hw
      have hwR : ‖w‖ = R := by
        simpa only [frontier_ball (0:ℂ) hR.ne', mem_sphere, dist_zero_right] using hw
      have hp : (3*(q:ℝ))^(q^2) ≤ ∏ j ∈ range (q^2), ‖w-x j‖ := by
        calc
          _ = ∏ _j ∈ range (q^2), (3*(q:ℝ)) := by simp
          _ ≤ _ := prod_le_prod (fun _ _ => by positivity) (fun j hj => by
            have hh := norm_sub_norm_le w (x j)
            rw [hwR] at hh
            dsimp [R] at hh
            linarith [hx j hj])
      have hFz := hg w
      rw [hfac, norm_mul, norm_prod] at hFz
      apply (le_div_iff₀ (by positivity)).2
      have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans_eq hwR
      calc
        _ ≤ (∏ j ∈ range (q^2), ‖w-x j‖)*‖g w‖ := by
          rw [mul_comm]; gcongr
        _ ≤ _ := hFz.trans (by gcongr)
    have hzg := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hgd.diffContOnCl hb
      (z := z) (by rw [closure_ball _ hR.ne', mem_closedBall, dist_zero_right]; dsimp [R]; linarith)
    have hp : (∏ j ∈ range (q^2), ‖z-x j‖) ≤ (2*(q:ℝ))^(q^2) := by
      calc
        _ ≤ ∏ _j ∈ range (q^2), (2*(q:ℝ)) := prod_le_prod (fun _ _ => norm_nonneg _)
          fun j hj => (norm_sub_le z (x j)).trans (by linarith [hx j hj])
        _ = _ := by simp
    rw [hfac, norm_mul, norm_prod]
    apply (mul_le_mul hp hzg (norm_nonneg _) (by positivity)).trans_eq
    dsimp [R]
    have hratio : (2/3 : ℝ) = (2*(q:ℝ))/(3*(q:ℝ)) := by field_simp
    rw [show τ*(4*(q:ℝ)) = (q:ℝ)*(4*τ) by ring, Real.exp_nat_mul,
      mul_pow (Real.exp (4*τ)) ((2/3 : ℝ)^q), ← pow_mul, ← sq, hratio, div_pow]
    ring
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have hsmall : ∀ᶠ q : ℕ in atTop, Real.exp (4*τ)*(2/3 : ℝ)^q ≤ 1/2 := by
    have h := hgeo.const_mul (Real.exp (4*τ))
    rw [mul_zero] at h
    exact (h.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono fun _ hq => hq.le
  have hzlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul C
  rw [mul_zero] at hzlim
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hzlim
  filter_upwards [hsmall, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖z‖] with q hq hp hz
  exact (est q hp hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq q) hC)

end

end ApproxDegOr.Scaling
