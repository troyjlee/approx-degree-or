import ApproxDegOr.Rounding.SeparatedSupports
import ApproxDegOr.Rounding.SeparatedWeights

/-! # One-sided interaction of the candidate integers around Chebyshev extrema -/

namespace ApproxDegOr.Forced
open Finset Real PairedMoments
noncomputable section

variable {n d : ℕ}

lemma size_real (h : d ^ 2 ≤ n - 1) (hn : 1 ≤ n) :
    (d : ℝ) ^ 2 ≤ (n : ℝ) - 1 := by
  have a : (d : ℝ) ^ 2 + 1 ≤ n := by exact_mod_cast (show d ^ 2 + 1 ≤ n by omega)
  linarith

/-- The chord of sine from zero to π/6 gives the first spacing in grid units. -/
theorem first_gap (hd : 3 ≤ d) (h : d ^ 2 ≤ n - 1) : 9 / 4 ≤ sNode n d 1 := by
  have hdpos : 0 < d ^ 2 := pow_pos (by omega) _
  have hn : 1 ≤ n := by omega
  have hN := size_real h hn
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let a := 3 / (d : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by dsimp [a]; rw [div_le_iff₀ hd0]; linarith
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show π / 6 ∈ Set.Icc 0 π from ⟨by positivity, by linarith [pi_pos]⟩)
    (sub_nonneg.mpr ha') ha (show 1 - a + a = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_six] at hc
  have e : a * (π / 6) = π / (2 * d) := by dsimp [a]; ring
  rw [e] at hc
  have hh := mul_le_mul_of_nonneg_left hc hd0.le
  have ha_id : (d : ℝ) * (a * (1 / 2)) = 3 / 2 := by dsimp [a]; field_simp
  rw [ha_id] at hh
  have sq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hh 2
  rw [sNode_sine]; simp only [Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg (sin (π / (2 * d))))]

lemma size_nat (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) : d < n := by
  have hh : d ≤ d ^ 2 := by nlinarith [Nat.mul_le_mul_right d hd]
  omega

lemma two_first (hd : 2 ≤ d) (h : d ^ 2 ≤ n - 1) : 2 ≤ sNode n d 1 := by
  rcases eq_or_lt_of_le hd with rfl | h3
  · have hh := size_real h (by have := size_nat (by decide : 1 ≤ 2) h; omega)
    norm_num [sNode, Real.cos_pi_div_two] at hh ⊢
    linarith
  · linarith [first_gap h3 h]

lemma reflect_node (hd : 0 < d) {i : ℕ} (hi : i ≤ d) :
    sNode n d (d - i) = ((n : ℝ) - 1) - sNode n d i := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp only [sNode, Nat.cast_sub hi]
  rw [show ((d : ℝ) - i) * π / d = π - i * π / d by field_simp, cos_pi_sub]
  ring

lemma monotone_nodes (hd : 2 ≤ d) (h : d ^ 2 ≤ n - 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) :
    sNode n d i ≤ sNode n d j := by
  apply chain_le (w := sNode n d) _ hij hj
  intro p hp
  linarith [first_le_step (n := n) (by have := size_nat (by omega) h; omega) hp, two_first hd h]

lemma interior_gap (hd : 3 ≤ d) (h : d ^ 2 ≤ n - 1) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) (hj : j < d) : 9 / 2 ≤ sNode n d j - sNode n d i := by
  have := two_first_le_interior_step (n := n) hd (by have := size_nat (by omega) h; omega)
    hi (show i + 1 < d by omega)
  linarith [first_gap hd h, monotone_nodes (by omega) h (show i + 1 ≤ j by omega) hj.le]

private lemma ideal_right (hd : 3 ≤ d) (h : d ^ 2 ≤ n - 1) {k : ℕ} (hk : 0 < k) (hkd : k < d)
    (J : Finset ℕ) (hJ : J ⊆ Ico (k + 1) d) :
    ∑ j ∈ J, 1 / (sNode n d j - sNode n d k) ≤ 1 / 3 := by
  have hn := size_nat (by omega) h
  have N : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  calc
    _ ≤ ∑ j ∈ Ico (k + 1) d, 1 / (sNode n d j - sNode n d k) := by
      apply sum_le_sum_of_subset_of_nonneg hJ
      intro j hj _
      have bounds := mem_Ico.mp hj
      exact div_nonneg zero_le_one (sub_nonneg.mpr
        (monotone_nodes (by omega) h (by omega) bounds.2.le))
    _ = (∑ j ∈ Ico (k + 1) d, 1 / (sin (j * π / (2 * d)) ^ 2 - sin (k * π / (2 * d)) ^ 2))
        / ((n : ℝ) - 1) := by
      rw [sum_div]; apply sum_congr rfl; intro j _
      rw [sNode_sine, sNode_sine, ← mul_sub, div_div, mul_comm ((n : ℝ) - 1)]
    _ ≤ 1 / 3 := (div_le_iff₀ N).mpr (by linarith [tk_plus_sharp hd hk hkd, size_real h (by omega)])

lemma ideal_left (hd : 3 ≤ d) (h : d ^ 2 ≤ n - 1) {k : ℕ} (hk : 0 < k) (hkd : k < d)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 0 < j ∧ j < k) :
    ∑ j ∈ J, 1 / (sNode n d k - sNode n d j) ≤ 1 / 3 := by
  let f := fun j : ℕ => d - j
  have sub : J.image f ⊆ Ico (d - k + 1) d := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have := hJ j hj; simp only [f, mem_Ico]; omega
  have H := ideal_right hd h (by omega : 0 < d - k) (by omega) (J.image f) sub
  rw [sum_image] at H
  · convert H using 1
    apply sum_congr rfl; intro j hj
    have h₁ := hJ j hj
    simp only [f, reflect_node (n := n) (by omega : 0 < d) (show j ≤ d by omega),
      reflect_node (n := n) (by omega : 0 < d) hkd.le]
    ring
  · intro a ha b hb eq
    have := hJ a ha; have := hJ b hb; dsimp [f] at eq; omega

/-- Each side of an active index has total inverse distance strictly below one half. -/
theorem one_side (h : d ^ 2 ≤ n - 1) {k : ℕ} (hk : 0 < k) (hkd : k < d)
    {a : ℝ} (ha : |a - sNode n d k| < 1) {t : ℕ → ℝ}
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 0 < j ∧ j < d ∧ |t j - sNode n d j| ≤ 1 / 2)
    (side : (∀ j ∈ J, j < k) ∨ (∀ j ∈ J, k < j)) :
    ∑ j ∈ J, 1 / |a - t j| < 1 / 2 := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  have hd : 3 ≤ d := by have := hJ j₀ hj₀; rcases side with hs|hs <;> have := hs j₀ hj₀ <;> omega
  have ideal : (∑ j ∈ J, 1 / |sNode n d k - sNode n d j|) ≤ 1 / 3 := by
    rcases side with left|right
    · convert ideal_left hd h hk hkd J (fun j hj => ⟨(hJ j hj).1, left j hj⟩) using 1
      apply sum_congr rfl; intro j hj
      rw [abs_of_nonneg (sub_nonneg.mpr (monotone_nodes (by omega) h (left j hj).le hkd.le))]
    · have sub : J ⊆ Ico (k + 1) d := fun j hj => mem_Ico.mpr ⟨right j hj, (hJ j hj).2.1⟩
      convert ideal_right hd h hk hkd J sub using 1
      apply sum_congr rfl; intro j hj
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (monotone_nodes (by omega) h (right j hj).le (hJ j hj).2.1.le))]
  have ltterm (j : ℕ) (hj : j ∈ J) :
      1 / |a - t j| < (3 / 2) * (1 / |sNode n d k - sNode n d j|) := by
    obtain ⟨hj0, hjd, ht⟩ := hJ j hj
    have g : 9 / 2 ≤ |sNode n d k - sNode n d j| := by
      rcases side with left|right
      · exact (interior_gap hd h hj0 (left j hj) hkd).trans (le_abs_self _)
      · rw [abs_sub_comm]; exact (interior_gap hd h hk (right j hj) hjd).trans (le_abs_self _)
    have tr := abs_sub_le (sNode n d k) a (t j)
    have tr' := abs_sub_le (sNode n d k) (t j) (sNode n d j)
    rw [abs_sub_comm (sNode n d k) a] at tr
    have hg : 0 < |sNode n d k - sNode n d j| := by linarith
    have hp : 0 < |a - t j| := by linarith
    rw [mul_one_div, div_lt_div_iff₀ hp hg]; linarith
  calc
    _ < ∑ j ∈ J, (3 / 2) * (1 / |sNode n d k - sNode n d j|) :=
      sum_lt_sum_of_nonempty ⟨j₀, hj₀⟩ ltterm
    _ ≤ 1 / 2 := by rw [← mul_sum]; linarith

end
end ApproxDegOr.Forced
