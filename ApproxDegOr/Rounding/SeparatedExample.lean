import ApproxDegOr.Rounding.SeparatedRounding

set_option linter.style.header false

/-! # A certified support with endpoint gaps of one, at degree seven -/

namespace ApproxDegOr.PairedMoments

open Polynomial Real
noncomputable section

private def t : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 11 | 4 => 18 | 5 => 23 | 6 => 28 | _ => 29

private def D : ℝ[X] :=
  C (1 / 589344525 : ℝ) * (((((((296 * X - 30044) * X + 1198608) * X - 23731570)
      * X + 241513384) * X
    -1172357016) * X + 2132095392) * X - 589344525)

private lemma cos_seven_bounds : 897 / 1000 ≤ cos (π / 7) ∧ cos (π / 7) ≤ 902 / 1000 := by
  have hl : 448 / 1000 ≤ π / 7 := by linarith [pi_gt_d6]
  have hu : π / 7 ≤ 449 / 1000 := by linarith [pi_lt_d6]
  have h := abs_le.mp (cos_bound (x := π / 7) (abs_le.mpr ⟨by linarith, by linarith⟩))
  rw [abs_of_nonneg (by positivity : 0 ≤ π / 7)] at h
  have h2l := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 448 / 1000) hl 2
  have h2u := pow_le_pow_left₀ (by positivity : 0 ≤ π / 7) hu 2
  have h4u := pow_le_pow_left₀ (by positivity : 0 ≤ π / 7) hu 4
  constructor <;> linarith [h.1, h.2]

private lemma node_distance {k : ℕ} (hk : k ≤ 7) : |(t k : ℝ) - sNode 30 7 k| ≤ 94 / 100 := by
  let x := cos (π / 7)
  have hl : 897 / 1000 ≤ x := cos_seven_bounds.1
  have hu : x ≤ 902 / 1000 := cos_seven_bounds.2
  have hx0 : 0 ≤ x := by linarith
  have h2l := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 897 / 1000) hl 2
  have h2u := pow_le_pow_left₀ hx0 hu 2
  have h3l := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 897 / 1000) hl 3
  have h3u := pow_le_pow_left₀ hx0 hu 3
  have h2 : cos (2 * π / 7) = 2 * x ^ 2 - 1 := by rw [mul_div_assoc, cos_two_mul]
  have h3 : cos (3 * π / 7) = 4 * x ^ 3 - 3 * x := by rw [mul_div_assoc, cos_three_mul]
  have h4 : cos (4 * π / 7) = -(4 * x ^ 3 - 3 * x) := by
    rw [show 4 * π / 7 = π - 3 * π / 7 by ring, cos_pi_sub, h3]
  have h5 : cos (5 * π / 7) = -(2 * x ^ 2 - 1) := by
    rw [show 5 * π / 7 = π - 2 * π / 7 by ring, cos_pi_sub, h2]
  have h6 : cos (6 * π / 7) = -x := by rw [show 6 * π / 7 = π - π / 7 by ring, cos_pi_sub]
  interval_cases k <;> rw [abs_le] <;> constructor <;>
    norm_num [t, sNode, h2, h3, h4, h5, h6, show 7 * π / 7 = π by ring] <;>
    dsimp [x] at * <;> linarith

/-- An instance in the previously uncovered band, with the support displayed explicitly. -/
theorem degree_seven_thirty : CloseCertificate 30 7 := by
  have ha (k : ℕ) (hk : k < 7) : t k < t (k + 1) := by interval_cases k <;> decide
  have he : DP 7 (fun k ↦ (t k : ℝ)) = D := by
    apply DP_eq_of_natDegree_of_eval (fun k hk ↦ by exact_mod_cast ha k hk)
    · unfold D; compute_degree
    · intro k hk
      interval_cases k <;> norm_num [D, t]
  refine ⟨t, rfl, rfl, ha, fun _ ↦ node_distance, ?_⟩
  intro z hz0 hz
  norm_num at hz
  rw [he]
  interval_cases z <;> norm_num [D]

end
end ApproxDegOr.PairedMoments
