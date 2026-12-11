import ApproxDegOr.Rounding.NearestSparsity

/-! # Reflection and nearest-rounding ties

Outside the quarter-node progression, nearest supports can differ only at the
center. The two center choices give reflected interpolation polynomials.
-/

namespace ApproxDegOr.Nearest
open Real Finset Filter Set
noncomputable section

lemma extremum_reflect {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    extremum d (d - j) = 1 - extremum d j := by
  have dr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold extremum
  rw [Nat.cast_sub hj, show ((d : ℝ) - j) * π / d = π - ((j : ℝ) * π / d) by field_simp, cos_pi_sub]
  ring

lemma distinct_nearest {a b : ℤ} {y : ℝ} (ha : |(a : ℝ) - y| ≤ 1 / 2)
    (hb : |(b : ℝ) - y| ≤ 1 / 2) (h : a ≠ b) :
    2 * y = (a : ℝ) + b ∧ (a + b) % 2 = 1 := by
  obtain ⟨al, au⟩ := abs_le.mp ha
  obtain ⟨bl, bu⟩ := abs_le.mp hb
  have lo : (a : ℝ) ≤ b + 1 := by linarith
  have hi : (b : ℝ) ≤ a + 1 := by linarith
  have il : a ≤ b + 1 := by exact_mod_cast lo
  have iu : b ≤ a + 1 := by exact_mod_cast hi
  rcases (show a = b + 1 ∨ b = a + 1 by omega) with eq|eq
  all_goals have r := congrArg (fun z : ℤ => (z : ℝ)) eq
  all_goals push_cast at r; exact ⟨by linarith, by omega⟩

private lemma central_tie {N d k : ℕ} {p : ℤ} (hn : 0 < N) (hd : 0 < d) (hk : k ≤ d)
    (off : ¬(3 ∣ d ∧ N % 4 = 2)) (odd : p % 2 = 1) (tie : 2 * (N : ℝ) * extremum d k = p) :
    2 * k = d ∧ extremum d k = 1 / 2 := by
  let r : ℚ := (k : ℚ) / d
  have dr : (0 : ℚ) < d := by exact_mod_cast hd
  have nr : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have angle : (k : ℝ) * π / d = (r : ℝ) * π := by dsimp [r]; push_cast; ring
  have cosq : cos ((r : ℝ) * π) = ((1 - (p : ℚ) / N : ℚ) : ℝ) := by
    rw [←angle]; unfold extremum at tie; push_cast; field_simp; nlinarith only [tie]
  have inI : r ∈ Set.Icc 0 1 := ⟨div_nonneg (by positivity) dr.le,
    (div_le_one dr).mpr (by exact_mod_cast hk)⟩
  have cases := niven_angle_div_pi_eq ⟨_, cosq⟩ inI
  have coords (q : ℚ) (h : r = q) : (k : ℚ) = q * d := (div_eq_iff dr.ne').mp h
  have val (q : ℚ) (h : r = q) : extremum d k = (1 - cos ((q : ℝ) * π)) / 2 := by
    unfold extremum; rw [angle, h]
  rcases cases with h|h|h|h|h
  · change r = 0 at h
    have e := val 0 h; norm_num at e; rw [e] at tie; norm_num at tie
    have pi : p = 0 := by exact_mod_cast tie.symm
    omega
  · change r = 1 / 3 at h
    have e := val _ h
    rw [show (((1 / 3 : ℚ) : ℝ)) * π = π / 3 by push_cast; ring, cos_pi_div_three] at e; norm_num at e
    have eq : (3 : ℚ) * k = d := by linarith [coords _ h]
    have eq' : 3 * k = d := by exact_mod_cast eq
    have np : (N : ℝ) = 2 * p := by rw [e] at tie; linarith
    have np' : (N : ℤ) = 2 * p := by exact_mod_cast np
    exact (off ⟨⟨k, eq'.symm⟩, by omega⟩).elim
  · change r = 1 / 2 at h
    have e := val _ h
    rw [show (((1 / 2 : ℚ) : ℝ)) * π = π / 2 by push_cast; ring, cos_pi_div_two] at e; norm_num at e
    have eq : (2 : ℚ) * k = d := by linarith [coords _ h]
    exact ⟨by exact_mod_cast eq, e⟩
  · change r = 2 / 3 at h
    have e := val _ h
    have ang : (((2 / 3 : ℚ) : ℝ)) * π = π - π / 3 := by push_cast; ring
    rw [ang, cos_pi_sub, cos_pi_div_three] at e; norm_num at e
    have eq : (3 : ℚ) * k = 2 * d := by linarith [coords _ h]
    have eq' : 3 * k = 2 * d := by exact_mod_cast eq
    have np : 3 * (N : ℝ) = 2 * p := by rw [e] at tie; linarith
    have np' : 3 * (N : ℤ) = 2 * p := by exact_mod_cast np
    exact (off ⟨⟨d - k, by omega⟩, by omega⟩).elim
  · change r = 1 at h
    have e := val 1 h; norm_num at e; rw [e] at tie
    have pi : 2 * (N : ℤ) = p := by exact_mod_cast (by linarith : 2 * (N : ℝ) = p)
    omega

/-- A failure for one tie resolution is a failure for every resolution away
from the progression with two quarter-node ties. -/
theorem unavoidable_off_progression {N d : ℕ} (hn : 0 < N) (hd : 0 < d)
    (off : ¬(3 ∣ d ∧ N % 4 = 2)) {t : ℕ → ℤ} (ht : NearestSupport N d t)
    (fail : GridFails N d t) : Unavoidable N d := by
  refine ⟨⟨t, ht⟩, ?_⟩
  intro u hu
  have unique (j : ℕ) (hj : j ≤ d) (a b : ℤ)
      (ha : |(a : ℝ) - N * extremum d j| ≤ 1 / 2) (hb : |(b : ℝ) - N * extremum d j| ≤ 1 / 2)
      (ne : a ≠ b) : 2 * j = d ∧ extremum d j = 1 / 2 ∧ (a : ℝ) + b = N := by
    obtain ⟨eq, odd⟩ := distinct_nearest ha hb ne
    have tie : 2 * (N : ℝ) * extremum d j = ((a + b : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨idx, val⟩ := central_tie hn hd hj off odd tie
    exact ⟨idx, val, by rw [val] at eq; linarith⟩
  obtain ⟨z, lo, hi, ov⟩ := fail
  by_cases agree : ∀ i, i ≤ d → t i = u i
  · refine ⟨z, lo, hi, ?_⟩
    rwa [←DP_congr (f := fun i => (t i : ℝ)) (g := fun i => (u i : ℝ))
      (fun i hi => by rw [agree i (by have := mem_range.mp hi; omega)])]
  push Not at agree
  obtain ⟨k, hk, ne⟩ := agree
  obtain ⟨idx, _, sum⟩ := unique k hk _ _ (ht.2.2.2 k hk) (hu.2.2.2 k hk) ne
  have ref (i : ℕ) (hi : i ≤ d) : (N : ℝ) - t (d - i) = (u i : ℝ) := by
    by_cases cen : i = k
    · subst i; rw [show d - k = k by omega]; linarith
    let a : ℤ := N - t (d - i)
    have ha : |(a : ℝ) - N * extremum d i| ≤ 1 / 2 := by
      have A := ht.2.2.2 (d - i) (by omega)
      rw [extremum_reflect hd hi] at A
      have E : (a : ℝ) - N * extremum d i = -((t (d - i) : ℝ) - N * (1 - extremum d i)) := by dsimp [a]; push_cast; ring
      rwa [E, abs_neg]
    have eq : a = u i := by
      by_contra h
      have := (unique i hi _ _ ha (hu.2.2.2 i hi) h).1; omega
    exact_mod_cast eq
  have pol := DP_congr (d := d) (f := fun i => (N : ℝ) - t (d - i)) (g := fun i => (u i : ℝ))
    (fun i hi => ref i (by have := mem_range.mp hi; omega))
  have E := DP_reflect (N := (N : ℝ)) (t := fun i => (t i : ℝ))
    (fun i hi => by exact_mod_cast ht.2.2.1 i hi) ((N : ℝ) - z)
  rw [sub_sub_cancel, pol] at E
  rw [E, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at ov
  exact ⟨N - z, by omega, by omega, by simpa only [Int.cast_sub, Int.cast_natCast] using ov⟩

/-- The odd-numerator witness in Theorem 40, with the same constant for
all sufficiently large sizes and all nearest conventions off the progression. -/
theorem off_progression_odd_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ¬(3 ∣ d ∧ N % 4 = 2) →
      ∀ t, NearestSupport N d t → GridFails N d t →
        ∃ k : ℕ, 0 < k ∧ k < d ∧ Irrational (extremum d k) ∧
          ∃ p : ℤ, p % 2 = 1 ∧ |extremum d k - (p : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
  obtain ⟨K, kp, E⟩ := unavoidable_odd_witness hd
  refine ⟨K, kp, ?_⟩
  filter_upwards [E, eventually_gt_atTop 0] with N h np
  exact fun off t ht fail => h (unavoidable_off_progression np hd off ht fail)

/-- Every fixed tie convention has a subpolynomial failure count off the
quarter-node progression, under the classical Roth bounds. -/
theorem off_progression_count {d : ℕ} (hd : 1 ≤ d)
    (R : ∀ k, 0 < k → k < d → Irrational (extremum d k) → RothBound (2 * extremum d k))
    {ε : ℝ} (ep : 0 < ε) :
    let P (N : ℕ) := ¬(3 ∣ d ∧ N % 4 = 2) ∧ ∃ t, NearestSupport N d t ∧ GridFails N d t
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X →
      (@Finset.filter ℕ P (Classical.decPred _) (range (X + 1))).card ≤ B * (X : ℝ) ^ ε := by
  classical
  dsimp only
  apply @count_from_witnesses d _ R _ ε ep (Classical.decPred _)
  obtain ⟨K, hK, W⟩ := unavoidable_witness hd
  refine ⟨K, hK, ?_⟩
  filter_upwards [W, eventually_gt_atTop 0] with N w hn
  rintro ⟨off, t, ht, hf⟩
  exact w (unavoidable_off_progression hn hd off ht hf)

end
end ApproxDegOr.Nearest
