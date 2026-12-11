import ApproxDegOr.Rounding.CscSum
import ApproxDegOr.Rounding.MirrorTrig

set_option linter.style.header false

/-!
# The `Q_k^+` bound (Step 3 of `thm:inwardexp` of [Lee])

The adverse one-sided sum
`Q_k^+ = ∑_{i=k+1}^{d-1} (λ_k/λ_i)²/(ξ_i − ξ_k)` (with `ξ_i = sin²(iπ/2d)`,
`(λ_k/λ_i)² = ξ_k(1−ξ_k)/(ξ_i(1−ξ_i))`) is bounded by `(5/3) d²`.

The summand splits by `partial_fraction`; dropping the nonpositive middle term
leaves `1/(ξ_i − ξ_k) + ξ_k/(1 − ξ_i)`.  The first block is `T_k^+ ≤ d²` (taken
as a hypothesis here — it is Step 3's other sum bound), and the second is
`ξ_k · ∑ 1/(1 − ξ_i) ≤ (2/3)(d² − 1)`, where `1 − ξ_i = ξ_{d−i}` reflects the
sum onto the cosecant-squared sum `sum_csc_sq_half`.  Then
`Q_k^+ ≤ d² + (2/3)(d² − 1) < (5/3) d²`.
-/

namespace ApproxDegOr

open Finset

lemma one_sub_sin_sq {d i : ℕ} (hd0 : 0 < d) (hi : i ≤ d) :
    Real.sin ((d - i : ℕ) * Real.pi / (2 * d)) ^ 2 = 1 - Real.sin (i * Real.pi / (2 * d)) ^ 2 := by
  have hharg : ((d - i : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi / 2 - i * Real.pi / (2 * d) := by
    rw [Nat.cast_sub hi]; field_simp
  rw [hharg, Real.sin_pi_div_two_sub]
  nlinarith [Real.sin_sq_add_cos_sq (i * Real.pi / (2 * d))]

-- the reflection sum bound (uses sum_csc_sq_half)
lemma sum_inv_one_sub_le {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hkd : k < d) :
    ∑ i ∈ Ico (k + 1) d, 1 / (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
      ≤ 2 * ((d : ℝ) ^ 2 - 1) / 3 := by
  have step : ∑ i ∈ Ico (k + 1) d, 1 / (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
      = ∑ i ∈ Ico (k + 1) d, 1 / Real.sin ((d - i : ℕ) * Real.pi / (2 * d)) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_Ico] at hi
    rw [one_sub_sin_sq (by omega : 0 < d) (by omega : i ≤ d)]
  rw [step]
  have reindex : ∑ i ∈ Ico (k + 1) d, 1 / Real.sin ((d - i : ℕ) * Real.pi / (2 * d)) ^ 2
      = ∑ j ∈ Ico 1 (d - k), 1 / Real.sin (j * Real.pi / (2 * d)) ^ 2 := by
    apply Finset.sum_nbij' (fun i => d - i) (fun j => d - j)
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro j hj; simp only [mem_Ico] at hj ⊢; omega
    · intro i hi; simp only [mem_Ico] at hi; omega
    · intro j hj; simp only [mem_Ico] at hj; omega
    · intro i hi; rfl
  rw [reindex]
  calc ∑ j ∈ Ico 1 (d - k), 1 / Real.sin (j * Real.pi / (2 * d)) ^ 2
      ≤ ∑ j ∈ Ico 1 d, 1 / Real.sin (j * Real.pi / (2 * d)) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx; simp only [mem_Ico] at hx ⊢; omega
        · intro i _ _; positivity
    _ = 2 * ((d : ℝ) ^ 2 - 1) / 3 := sum_csc_sq_half (by omega)

lemma sin_sq_bounds {d i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    0 < Real.sin (i * Real.pi / (2 * d)) ^ 2 ∧ Real.sin (i * Real.pi / (2 * d)) ^ 2 < 1 := by
  have hd0 : (0 : ℝ) < 2 * d := by have h : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); linarith
  have hpos : 0 < (i : ℝ) * Real.pi / (2 * d) :=
    div_pos (mul_pos (by exact_mod_cast hi0) Real.pi_pos) hd0
  have hlt : (i : ℝ) * Real.pi / (2 * d) < Real.pi / 2 := by
    rw [div_lt_iff₀ hd0]; nlinarith [Real.pi_pos, (by exact_mod_cast hid : (i : ℝ) < d)]
  have hsin : 0 < Real.sin (i * Real.pi / (2 * d)) :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by nlinarith [Real.pi_pos])
  have hcos : 0 < Real.cos (i * Real.pi / (2 * d)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], hlt⟩
  exact ⟨by positivity, by nlinarith [Real.sin_sq_add_cos_sq (i * Real.pi / (2 * d))]⟩

lemma sin_sq_mono {d i j : ℕ} (hij : i < j) (hjd : j ≤ d) :
    Real.sin (i * Real.pi / (2 * d)) ^ 2 < Real.sin (j * Real.pi / (2 * d)) ^ 2 := by
  have hd0 : (0 : ℝ) < 2 * d := by have h : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); linarith
  have mem : ∀ m : ℕ, m ≤ d →
      (m : ℝ) * Real.pi / (2 * d) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    intro m hm
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (m : ℝ) * Real.pi / (2 * d) := by positivity
      nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hd0]; nlinarith [Real.pi_pos, (by exact_mod_cast hm : (m : ℝ) ≤ d)]
  have hlt : (i : ℝ) * Real.pi / (2 * d) < (j : ℝ) * Real.pi / (2 * d) := by
    rw [div_lt_div_iff_of_pos_right hd0]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
  have hsinlt : Real.sin (i * Real.pi / (2 * d)) < Real.sin (j * Real.pi / (2 * d)) :=
    Real.strictMonoOn_sin (mem i (by omega)) (mem j hjd) hlt
  have hnn : 0 ≤ Real.sin (i * Real.pi / (2 * d)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have := (mem i (by omega)).2; nlinarith [Real.pi_pos]
  nlinarith [hsinlt, hnn]

theorem Qk_plus_lt {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hT : ∑ i ∈ Ico (k + 1) d,
            1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          ≤ (d : ℝ) ^ 2) :
    ∑ i ∈ Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      < (5 / 3) * (d : ℝ) ^ 2 := by
  set ξ : ℕ → ℝ := fun i => Real.sin (i * Real.pi / (2 * d)) ^ 2 with hξ
  obtain ⟨hξk0, hξk1⟩ := sin_sq_bounds hk0 hkd
  have hred : ∀ i ∈ Ico (k + 1) d,
      ξ k * (1 - ξ k) / (ξ i * (1 - ξ i) * (ξ i - ξ k)) ≤ 1 / (ξ i - ξ k) + ξ k / (1 - ξ i) := by
    intro i hi; simp only [mem_Ico] at hi
    obtain ⟨hξi0, hξi1⟩ := sin_sq_bounds (d := d) (i := i) (by omega) (by omega)
    have hlt : ξ k < ξ i := sin_sq_mono (d := d) (i := k) (j := i) (by omega) (by omega)
    rw [partial_fraction (x := ξ i) (y := ξ k) hξi0.ne' hξi1.ne hlt.ne']
    have hmid : 0 ≤ (1 - ξ k) / ξ i := div_nonneg (by linarith) (le_of_lt hξi0)
    linarith
  have hmulsum : ∑ i ∈ Ico (k + 1) d, ξ k / (1 - ξ i)
      = ξ k * ∑ i ∈ Ico (k + 1) d, 1 / (1 - ξ i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_one_div]
  have hrefl : ∑ i ∈ Ico (k + 1) d, 1 / (1 - ξ i) ≤ 2 * ((d : ℝ) ^ 2 - 1) / 3 :=
    sum_inv_one_sub_le hd hkd
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc ∑ i ∈ Ico (k + 1) d, ξ k * (1 - ξ k) / (ξ i * (1 - ξ i) * (ξ i - ξ k))
      ≤ ∑ i ∈ Ico (k + 1) d, (1 / (ξ i - ξ k) + ξ k / (1 - ξ i)) := Finset.sum_le_sum hred
    _ = (∑ i ∈ Ico (k + 1) d, 1 / (ξ i - ξ k)) + ξ k * ∑ i ∈ Ico (k + 1) d, 1 / (1 - ξ i) := by
        rw [Finset.sum_add_distrib, hmulsum]
    _ ≤ (d : ℝ) ^ 2 + ξ k * (2 * ((d : ℝ) ^ 2 - 1) / 3) :=
        add_le_add hT (mul_le_mul_of_nonneg_left hrefl (le_of_lt hξk0))
    _ < (5 / 3) * (d : ℝ) ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hξk1) (show (0 : ℝ) < (d : ℝ) ^ 2 - 1 by nlinarith [hd2])]

/-! ### The `T_k^+` bound (Step 3, second sum)

The one-sided sum `T_k^+ = ∑_{i=k+1}^{d} 1/(ξ_i − ξ_k)` reduces, via Jordan's
inequality `sin(rπ/2d) ≥ min(r, 2d−r)/d` and the `sin²`-difference
factorization, to `T_k^+ ≤ d² · S` with `S = ∑ 1/(m·min(2k+m, 2ℓ−m))`.  For
`k ≥ ℓ` (i.e. `d ≤ 2k`) each factor `(i−k)·min ≥ ℓ`, so `S ≤ 1` and
`T_k^+ ≤ d²` outright.  (The complementary `k < ℓ` case of `S ≤ 1` is the
paper's harmonic-number case analysis, not formalized here.) -/

lemma sin_ge_lin {d s : ℕ} (hd : 0 < d) (hs : s ≤ d) :
    (s : ℝ) / d ≤ Real.sin (s * Real.pi / (2 * d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : 0 ≤ (s : ℝ) * Real.pi / (2 * d) := by positivity
  have h2 : (s : ℝ) * Real.pi / (2 * d) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (by exact_mod_cast hs : (s : ℝ) ≤ d)]
  have hj := Real.mul_le_sin h1 h2
  rwa [show 2 / Real.pi * ((s : ℝ) * Real.pi / (2 * d)) = (s : ℝ) / d from by field_simp] at hj

lemma sin_ge_min {d r : ℕ} (hd : 0 < d) (hr : r ≤ 2 * d) :
    ((min r (2 * d - r) : ℕ) : ℝ) / d ≤ Real.sin (r * Real.pi / (2 * d)) := by
  rcases le_or_gt r d with hrd | hrd
  · rw [show min r (2 * d - r) = r from by omega]; exact sin_ge_lin hd hrd
  · rw [show min r (2 * d - r) = 2 * d - r from by omega]
    have harg : (r : ℝ) * Real.pi / (2 * d)
        = Real.pi - ((2 * d - r : ℕ) : ℝ) * Real.pi / (2 * d) := by
      rw [Nat.cast_sub hr]; push_cast; field_simp; ring
    rw [harg, Real.sin_pi_sub]; exact sin_ge_lin hd (by omega)

lemma Tk_plus_le_mul {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (d : ℝ) ^ 2 * ∑ i ∈ Ico (k + 1) (d + 1),
          1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [mem_Ico] at hi
  have hp : (0 : ℝ) < ((i - k : ℕ) : ℝ) / d := div_pos (by exact_mod_cast (by omega : 0 < i - k)) hd0
  have hmp : (0 : ℝ) < ((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ) / d :=
    div_pos (by exact_mod_cast (by omega : 0 < min (i + k) (2 * d - (i + k)))) hd0
  have hs1 := sin_ge_lin (show 0 < d by omega) (by omega : i - k ≤ d)
  have hs2 := sin_ge_min (show 0 < d by omega) (by omega : i + k ≤ 2 * d)
  have hp1 : 0 < Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) := lt_of_lt_of_le hp hs1
  have hfac : Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2
      = Real.sin ((i - k : ℕ) * Real.pi / (2 * d)) * Real.sin ((i + k : ℕ) * Real.pi / (2 * d)) := by
    rw [sin_sq_sub_sin_sq]
    congr 2 <;> [rw [Nat.cast_sub (by omega)]; skip] <;> push_cast <;> ring
  have hge : ((i - k : ℕ) : ℝ) / d * (((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ) / d)
      ≤ Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2 := by
    rw [hfac]; exact mul_le_mul hs1 hs2 (le_of_lt hmp) (le_of_lt hp1)
  have hpos : (0 : ℝ) < ((i - k : ℕ) : ℝ) / d * (((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ) / d) :=
    mul_pos hp hmp
  have hinv := one_div_le_one_div_of_le hpos hge
  rw [show ((min (k + i) (2 * d - k - i) : ℕ) : ℝ) = ((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ)
      from by congr 1; omega]
  have hane : ((i - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : i - k ≠ 0)
  have hbne : ((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : min (i + k) (2 * d - (i + k)) ≠ 0)
  rw [show (d : ℝ) ^ 2 * (1 / (((i - k : ℕ) : ℝ) * ((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ)))
      = 1 / (((i - k : ℕ) : ℝ) / d * (((min (i + k) (2 * d - (i + k)) : ℕ) : ℝ) / d))
      from by field_simp]
  exact hinv

lemma near_tel (R : ℕ) : ∑ m ∈ Ico 1 (R + 1), (1 : ℝ) / (m * (m + 2)) ≤ 3 / 4 := by
  have hexact : ∀ N : ℕ, ∑ m ∈ Ico 1 (N + 1), (1 : ℝ) / (m * (m + 2))
      = 3 / 4 - 1 / (2 * ((N : ℝ) + 1)) - 1 / (2 * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num [show Ico 1 1 = (∅ : Finset ℕ) from Finset.Ico_self 1]
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (show (1 : ℕ) ≤ n + 1 by omega), ih]
      push_cast; field_simp; ring
  rw [hexact]
  have : 0 ≤ 1 / (2 * ((R : ℝ) + 1)) + 1 / (2 * ((R : ℝ) + 2)) := by positivity
  linarith

lemma comb_sum_le_one_lt {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) (hlt : 2 * k < d) :
    ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ)) ≤ 1 := by
  rw [← Finset.sum_Ico_consecutive _ (show k + 1 ≤ d - k + 1 by omega)
      (show d - k + 1 ≤ d + 1 by omega)]
  have hnear : ∑ i ∈ Ico (k + 1) (d - k + 1),
      1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ)) ≤ 3 / 4 := by
    have hstep : ∑ i ∈ Ico (k + 1) (d - k + 1),
        1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ))
        ≤ ∑ i ∈ Ico (k + 1) (d - k + 1), 1 / (((i - k : ℕ) : ℝ) * (((i - k : ℕ) : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [mem_Ico] at hi
      rw [show min (k + i) (2 * d - k - i) = k + i from by omega]
      have hik : (0 : ℝ) < ((i - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i - k)
      apply one_div_le_one_div_of_le (mul_pos hik (by positivity))
      have hik2 : ((i - k : ℕ) : ℝ) = (i : ℝ) - k := by rw [Nat.cast_sub (by omega)]
      have hki : ((k + i : ℕ) : ℝ) = (k : ℝ) + i := by push_cast; ring
      rw [hik2, hki]
      nlinarith [(by exact_mod_cast hk0 : (1 : ℝ) ≤ k),
        (by exact_mod_cast (show k ≤ i by omega) : (k : ℝ) ≤ i)]
    refine le_trans hstep ?_
    rw [show ∑ i ∈ Ico (k + 1) (d - k + 1), 1 / (((i - k : ℕ) : ℝ) * (((i - k : ℕ) : ℝ) + 2))
        = ∑ m ∈ Ico 1 (d - 2 * k + 1), 1 / ((m : ℝ) * ((m : ℝ) + 2)) from by
      refine Finset.sum_nbij' (fun i => i - k) (fun m => m + k) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico] at hi ⊢; omega
      · intro m hm; simp only [mem_Ico] at hm ⊢; omega
      · intro i hi; simp only [mem_Ico] at hi; omega
      · intro m hm; simp only [mem_Ico] at hm; omega
      · intro i _; rfl]
    exact near_tel _
  have hfar : ∑ i ∈ Ico (d - k + 1) (d + 1),
      1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ)) ≤ 1 / 4 := by
    have hden : (0 : ℝ) < ((d - k : ℕ) : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ) ^ 2 := by
      have e3 : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := by rw [Nat.cast_sub (by omega)]
      have e4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [e3, e4]
      nlinarith [(by exact_mod_cast (show 2 * k + 1 ≤ d by omega) : (2 * (k : ℝ) + 1) ≤ d),
        (by exact_mod_cast hk0 : (1 : ℝ) ≤ k)]
    have hstep : ∑ i ∈ Ico (d - k + 1) (d + 1),
        1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ))
        ≤ ∑ _i ∈ Ico (d - k + 1) (d + 1),
            (1 / (((d - k : ℕ) : ℝ) ^ 2 - ((k - 1 : ℕ) : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [mem_Ico] at hi
      rw [show min (k + i) (2 * d - k - i) = 2 * d - k - i from by omega]
      apply one_div_le_one_div_of_le hden
      have e1 : ((i - k : ℕ) : ℝ) = (i : ℝ) - k := by rw [Nat.cast_sub (by omega)]
      have e2 : ((2 * d - k - i : ℕ) : ℝ) = 2 * (d : ℝ) - k - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have e3 : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := by rw [Nat.cast_sub (by omega)]
      have e4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [e1, e2, e3, e4]
      have hdi1 : (d : ℝ) - i ≤ (k : ℝ) - 1 := by
        have : (d : ℝ) ≤ i + ((k : ℝ) - 1) := by
          have := (by exact_mod_cast (show d ≤ i + (k - 1) by omega) :
            (d : ℝ) ≤ (i : ℝ) + ((k - 1 : ℕ) : ℝ))
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        linarith
      have hdi2 : (0 : ℝ) ≤ (d : ℝ) - i := by
        have : (i : ℝ) ≤ d := by exact_mod_cast (by omega : i ≤ d)
        linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1 - ((d : ℝ) - i))
        (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1 + ((d : ℝ) - i))]
    refine le_trans hstep ?_
    rw [Finset.sum_const, Nat.card_Ico, show d + 1 - (d - k + 1) = k from by omega,
      nsmul_eq_mul, mul_one_div, div_le_iff₀ hden]
    have e3 : ((d - k : ℕ) : ℝ) = (d : ℝ) - k := by rw [Nat.cast_sub (by omega)]
    have e4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [e3, e4]
    nlinarith [mul_nonneg (by
        have : (2 * (k : ℝ) + 1) ≤ d := by exact_mod_cast (show 2 * k + 1 ≤ d by omega)
        linarith : (0 : ℝ) ≤ (d : ℝ) - 2 * k - 1)
      (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)]
  linarith

/-- The complementary range `k < ℓ` (i.e. `d ≤ 2k`): each term `(i-k)·min ≥ ℓ`. -/
lemma comb_sum_le_one_ge {d k : ℕ} (hkd : k < d) (hkl : d ≤ 2 * k) :
    ∑ i ∈ Ico (k + 1) (d + 1), 1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ))
      ≤ 1 := by
  have hℓ : (0 : ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - k)
  calc ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ))
      ≤ ∑ _i ∈ Ico (k + 1) (d + 1), (1 / ((d - k : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [mem_Ico] at hi
        apply one_div_le_one_div_of_le hℓ
        have hle : d - k ≤ (i - k) * min (k + i) (2 * d - k - i) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
        rw [← Nat.cast_mul]; exact_mod_cast hle
    _ = 1 := by
        rw [Finset.sum_const, Nat.card_Ico, show d + 1 - (k + 1) = d - k from by omega,
          nsmul_eq_mul]
        field_simp

/-- The combinatorial bound `S ≤ 1` in full: both ranges combined. -/
lemma comb_sum_le_one {d k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (((i - k : ℕ) : ℝ) * ((min (k + i) (2 * d - k - i) : ℕ) : ℝ)) ≤ 1 := by
  rcases le_or_gt d (2 * k) with h | h
  · exact comb_sum_le_one_ge hkd h
  · exact comb_sum_le_one_lt hk0 hkd h

lemma Tk_plus_le {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (d : ℝ) ^ 2 := by
  calc ∑ i ∈ Ico (k + 1) (d + 1),
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (d : ℝ) ^ 2 * _ := Tk_plus_le_mul hd hk0 hkd
    _ ≤ (d : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (comb_sum_le_one hk0 hkd) (by positivity)
    _ = (d : ℝ) ^ 2 := mul_one _

/-- The `Q_k^+` bound in full, unconditional: `Tk_plus_le` discharges the
`T_k^+ ≤ d²` hypothesis of `Qk_plus_lt` (the `i = d` tail term is positive, so
dropping it only decreases the sum). -/
theorem Qk_plus_lt' {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      < (5 / 3) * (d : ℝ) ^ 2 := by
  refine Qk_plus_lt hd hk0 hkd (le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (Tk_plus_le hd hk0 hkd))
  · intro i hi; simp only [mem_Ico] at hi ⊢; omega
  · intro i hi _
    simp only [mem_Ico] at hi
    have hlt : Real.sin (k * Real.pi / (2 * d)) ^ 2 < Real.sin (i * Real.pi / (2 * d)) ^ 2 :=
      sin_sq_mono (d := d) (i := k) (j := i) (by omega) (by omega)
    exact le_of_lt (div_pos one_pos (sub_pos.mpr hlt))

end ApproxDegOr
