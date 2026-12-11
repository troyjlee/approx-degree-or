import ApproxDegOr.Rounding.ThreeComplete
import ApproxDegOr.Univariate.Chebyshev

/-! # Gaps and the box of centers in the separated regime -/

namespace ApproxDegOr.PairedMoments

open Real

theorem sNode_sine (n d k : ℕ) :
    sNode n d k = ((n : ℝ) - 1) * sin (k * π / (2 * d)) ^ 2 := by
  rw [sin_sq_eq, sNode]
  rw [show (2 : ℝ) * (k * π / (2 * d)) = k * π / d by ring]
  ring

theorem sNode_step (n d k : ℕ) :
    sNode n d (k + 1) - sNode n d k =
    ((n : ℝ) - 1) * sin ((2 * (k : ℝ) + 1) * π / (2 * d)) * sin (π / (2 * d)) := by
  rw [sNode_sine, sNode_sine, ← mul_sub, sin_sq_sub_sin_sq]
  push_cast
  rw [show ((k : ℝ) + 1) * π / (2 * d) - k * π / (2 * d) = π / (2 * d) by ring,
    show ((k : ℝ) + 1) * π / (2 * d) + k * π / (2 * d) = (2 * k + 1) * π / (2 * d) by ring]
  ring

/-- Every gap is at least the first gap. -/
theorem first_le_step {n d k : ℕ} (hn : 1 ≤ n) (hk : k < d) :
    sNode n d 1 ≤ sNode n d (k + 1) - sNode n d k := by
  have h := sin_endpoint_ge (a := 1) (q := 2 * k + 1) (d := d) (by omega) (by omega) (by omega)
  push_cast at h
  rw [sNode_step, sNode_sine]
  simp only [Nat.cast_one, one_mul] at h ⊢
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hs : 0 ≤ sin (π / (2 * d)) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]; nlinarith [pi_pos])
  nlinarith [mul_nonneg hn' (mul_nonneg hs (sub_nonneg.mpr h))]

/-- An interior gap is at least twice the first gap for `d ≥ 3`. -/
theorem two_first_le_interior_step {n d k : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hk : 0 < k) (hkd : k + 1 < d) :
    2 * sNode n d 1 ≤ sNode n d (k + 1) - sNode n d k := by
  have h := sin_endpoint_ge (a := 3) (q := 2 * k + 1) (d := d) (by omega) (by omega) (by omega)
  push_cast at h
  let θ := π / (2 * (d : ℝ))
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ : θ ≤ π / 6 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pi_pos]
  have hs0 := sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [pi_pos])
  have hs1 : sin θ ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact strictMonoOn_sin.monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hθ
  have h3 : 2 * sin θ ≤ sin (3 * θ) := by
    rw [sin_three_mul]
    nlinarith [mul_nonneg hs0 (mul_nonneg (sub_nonneg.mpr hs1) (by linarith : 0 ≤ 1 / 2 + sin θ))]
  have h3' : 2 * sin θ ≤ sin ((2 * (k : ℝ) + 1) * π / (2 * d)) := by
    apply h3.trans
    simpa only [θ, mul_div_assoc] using h
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  rw [sNode_step, sNode_sine]
  simp only [Nat.cast_one, one_mul]
  change 2 * (((n : ℝ) - 1) * sin θ ^ 2) ≤ _ * sin θ
  nlinarith [mul_nonneg hn' (mul_nonneg hs0 (sub_nonneg.mpr h3'))]

/-- Radii of the box in grid units, indexed from the nearer end. -/
noncomputable def radius (m : ℕ) : ℝ :=
  if m ≤ 1 then 17 / 100 else if m = 2 then 32 / 100 else if m = 3 then 41 / 100 else 44 / 100

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius; split_ifs <;> norm_num

theorem radius_le (m : ℕ) : radius m ≤ 44 / 100 := by unfold radius; split_ifs <;> norm_num

end ApproxDegOr.PairedMoments
