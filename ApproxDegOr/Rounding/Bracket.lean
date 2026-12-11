import ApproxDegOr.Rounding.QkHigh
import ApproxDegOr.Rounding.FiniteBounds

set_option linter.style.header false
set_option maxHeartbeats 2000000

/-!
# Part (ii), `k > d/2`: the sin-concavity `z`-bracket (b)

The reflected mirror sum (`Qk_reflect_le`) is bounded, via concavity of `sin` on
`[0,π]`, by `(4 d²/π²) (A_m φ(z) + B_m ψ(z))` with `z = (d-k)π/(2d)`,
`φ = (z cot z)²`, `ψ = (2z/sin 2z)²`.  The single input is `sinc_mul`
(sinc antitone), whence `sin_ratio`.
-/

namespace ApproxDegOr

open Real

/-- `z = (d-k)·π/(2d)`, the mirror half-angle for `k > d/2` (`m = d-k`). -/
noncomputable def z_ (d k : ℕ) : ℝ := ((d - k : ℕ) : ℝ) * Real.pi / (2 * d)

/-- sinc antitone (concavity of `sin` on `[0,π]`): `t sin s ≤ s sin t` for `0≤t≤s≤π`. -/
lemma sinc_mul {s t : ℝ} (ht0 : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ Real.pi) :
    t * Real.sin s ≤ s * Real.sin t := by
  rcases eq_or_lt_of_le ht0 with h | htpos
  · simp [← h]
  · have hs0 : 0 < s := lt_of_lt_of_le htpos hts
    have hconc := strictConcaveOn_sin_Icc.concaveOn
    have hmem_s : s ∈ Set.Icc (0:ℝ) Real.pi := ⟨hs0.le, hs⟩
    have hmem_0 : (0:ℝ) ∈ Set.Icc (0:ℝ) Real.pi := ⟨le_refl 0, Real.pi_pos.le⟩
    have ha : (0:ℝ) ≤ t/s := by positivity
    have hb : (0:ℝ) ≤ 1 - t/s := by rw [sub_nonneg]; exact (div_le_one hs0).mpr hts
    have hab : t/s + (1 - t/s) = 1 := by ring
    have hk := hconc.2 hmem_s hmem_0 ha hb hab
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at hk
    rw [show t/s * s = t from by field_simp] at hk
    have h2 := mul_le_mul_of_nonneg_left hk hs0.le
    rw [show s * (t/s * Real.sin s) = t * Real.sin s from by field_simp] at h2
    exact h2

/-- `sin²A - sin²B = sin(A+B)·sin(A-B)`. -/
lemma sin_sq_sub (A B : ℝ) :
    Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  nlinarith [Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq B]

/-- `a sin(bh) ≤ b sin(ah)` for `a ≤ b ≤ d`, `h = π/(2d)`. -/
lemma sin_ratio {d a b : ℕ} (hab : a ≤ b) (hbd : b ≤ d) (hd0 : 0 < d) :
    (a:ℝ) * Real.sin ((b:ℝ)*Real.pi/(2*d)) ≤ (b:ℝ) * Real.sin ((a:ℝ)*Real.pi/(2*d)) := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
  have hc : (0:ℝ) < Real.pi/(2*(d:ℝ)) := by positivity
  have hbπ : (b:ℝ)*Real.pi/(2*d) ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (by exact_mod_cast hbd : (b:ℝ) ≤ d), hdR]
  have ht0 : 0 ≤ (a:ℝ)*Real.pi/(2*d) := by positivity
  have hts : (a:ℝ)*Real.pi/(2*d) ≤ (b:ℝ)*Real.pi/(2*d) :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos, (by exact_mod_cast hab : (a:ℝ) ≤ b)])
      (by positivity)
  have hsinc := sinc_mul ht0 hts hbπ
  simp only [mul_div_assoc] at hsinc ⊢
  nlinarith [hsinc, hc]

/-- `0 ≤ sin(a·π/2d)` for `a ≤ d`. -/
lemma sin_arg_nonneg {d a : ℕ} (had : a ≤ d) (hd0 : 0 < d) :
    0 ≤ Real.sin ((a:ℝ) * Real.pi / (2 * d)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos, (by exact_mod_cast had : (a:ℝ) ≤ d), hdR]

/-- Per-term bound for the `1/(ξ_m-ξ_r)` (adverse) part. -/
lemma keyA {d k r : ℕ} (hd0 : 0 < d) (hkd : k < d) (hhalf : d < 2 * k) (hr2 : r < d - k) :
    Real.sin (2 * (((d - k : ℕ) : ℝ) * Real.pi / (2 * d))) ^ 2 * (((d - k : ℕ) : ℝ) ^ 2 - (r:ℝ) ^ 2)
      ≤ 4 * ((d - k : ℕ) : ℝ) ^ 2
          * (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
             - Real.sin ((r:ℝ) * Real.pi / (2 * d)) ^ 2) := by
  have hsplit := sin_sq_sub (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ((r:ℝ) * Real.pi / (2 * d))
  have hadd : ((d - k : ℕ) : ℝ) * Real.pi / (2 * d) + (r:ℝ) * Real.pi / (2 * d)
      = ((d - k + r : ℕ) : ℝ) * Real.pi / (2 * d) := by rw [Nat.cast_add]; ring
  have hsub : ((d - k : ℕ) : ℝ) * Real.pi / (2 * d) - (r:ℝ) * Real.pi / (2 * d)
      = ((d - k - r : ℕ) : ℝ) * Real.pi / (2 * d) := by
    rw [Nat.cast_sub (by omega : r ≤ d - k)]; ring
  have h2z : 2 * (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) = ((2 * (d - k) : ℕ) : ℝ) * Real.pi / (2 * d) := by
    push_cast; ring
  rw [hsplit, hadd, hsub, h2z]
  have hA1 := sin_ratio (d := d) (a := d - k + r) (b := 2 * (d - k)) (by omega) (by omega) hd0
  have hA2 := sin_ratio (d := d) (a := d - k - r) (b := 2 * (d - k)) (by omega) (by omega) hd0
  have hnn2 := sin_arg_nonneg (d := d) (a := 2 * (d - k)) (by omega) hd0
  have hnnp := sin_arg_nonneg (d := d) (a := d - k + r) (by omega) hd0
  have hnnm := sin_arg_nonneg (d := d) (a := d - k - r) (by omega) hd0
  have hc1 : ((d - k + r : ℕ) : ℝ) * ((d - k - r : ℕ) : ℝ) = ((d - k : ℕ) : ℝ) ^ 2 - (r:ℝ) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ d - k)]; ring
  have hc2sq : ((2 * (d - k) : ℕ) : ℝ) ^ 2 = 4 * ((d - k : ℕ) : ℝ) ^ 2 := by push_cast; ring
  have hprod := mul_le_mul hA1 hA2 (mul_nonneg (Nat.cast_nonneg _) hnn2)
    (mul_nonneg (Nat.cast_nonneg _) hnnp)
  nlinarith [hprod, hc1, hc2sq, mul_nonneg hnn2 hnn2, mul_nonneg hnnp hnnm]

/-- Per-term bound for the `(1-ξ_m)/ξ_r` (cotangent) part. -/
lemma keyB {d k r : ℕ} (hd0 : 0 < d) (hkd : k < d) (hr2 : r < d - k) :
    (r:ℝ) ^ 2 * Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
      ≤ ((d - k : ℕ) : ℝ) ^ 2 * Real.sin ((r:ℝ) * Real.pi / (2 * d)) ^ 2 := by
  have h := sin_ratio (d := d) (a := r) (b := d - k) (by omega) (by omega) hd0
  have hs1 := sin_arg_nonneg (d := d) (a := d - k) (by omega) hd0
  have hs2 := sin_arg_nonneg (d := d) (a := r) (by omega) hd0
  nlinarith [h, hs1, hs2, mul_nonneg (Nat.cast_nonneg r) hs1,
    mul_nonneg (Nat.cast_nonneg (d - k)) hs2]

/-- **(b) The sin-concavity `z`-bracket.** The reflected mirror sum is bounded by
`(4 d²/π²)(A_m φ(z) + B_m ψ(z))`, `z = (d-k)π/(2d)`, `φ = (z cot z)²`, `ψ = (2z/sin 2z)²`. -/
lemma Qk_bracket {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) (hhalf : d < 2 * k) :
    ∑ r ∈ Finset.Ico 1 (d - k),
        (1 / (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
              - Real.sin (r * Real.pi / (2 * d)) ^ 2)
         + (1 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2)
              / Real.sin (r * Real.pi / (2 * d)) ^ 2)
      ≤ (4 * (d:ℝ) ^ 2 / Real.pi ^ 2) *
          (Am (d - k) * (z_ d k * Real.cot (z_ d k)) ^ 2
           + Bm (d - k) * (2 * z_ d k / Real.sin (2 * z_ d k)) ^ 2) := by
  have hd0 : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hMpos : (0:ℝ) < ((d - k : ℕ) : ℝ) := by
    have : 0 < d - k := by omega
    exact_mod_cast this
  -- z facts
  have hzeq : z_ d k = ((d - k : ℕ) : ℝ) * Real.pi / (2 * d) := rfl
  have hzpos : 0 < z_ d k := by rw [hzeq]; positivity
  have hz_le : z_ d k ≤ Real.pi / 4 := by
    rw [hzeq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM2 : ((d - k : ℕ) : ℝ) ≤ (d:ℝ) / 2 := by
      have : 2 * (d - k) ≤ d := by omega
      have := (by exact_mod_cast this : 2 * ((d - k : ℕ) : ℝ) ≤ (d:ℝ)); linarith
    nlinarith [Real.pi_pos, hdR, hM2]
  have hz_lt2 : z_ d k < Real.pi / 2 := by nlinarith [Real.pi_pos, hz_le]
  have hsz : 0 < Real.sin (z_ d k) := Real.sin_pos_of_pos_of_lt_pi hzpos (by nlinarith [Real.pi_pos])
  have hcz : 0 < Real.cos (z_ d k) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hzpos], hz_lt2⟩
  have hs2z : 0 < Real.sin (2 * z_ d k) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by nlinarith [Real.pi_pos, hz_le])
  have hs2ze : 0 < Real.sin (2 * (((d - k : ℕ) : ℝ) * Real.pi / (2 * d))) := by
    rw [← hzeq]; exact hs2z
  -- constant identity (4d²/π²) z² = M²
  have hz2 : (4 * (d:ℝ) ^ 2 / Real.pi ^ 2) * z_ d k ^ 2 = ((d - k : ℕ) : ℝ) ^ 2 := by
    rw [hzeq]; field_simp; ring
  rw [Finset.sum_add_distrib]
  -- Bound sumA and sumB
  have hsumA : ∑ r ∈ Finset.Ico 1 (d - k),
        1 / (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 - Real.sin (r * Real.pi / (2 * d)) ^ 2)
      ≤ (4 * ((d - k : ℕ) : ℝ) ^ 2 / Real.sin (2 * z_ d k) ^ 2) * Bm (d - k) := by
    rw [Bm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hXpos : 0 < Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
        - Real.sin ((r:ℝ) * Real.pi / (2 * d)) ^ 2 := by
      have := sin_sq_mono (d := d) (i := r) (j := d - k) (by omega) (by omega); linarith
    have hMr : (r:ℝ) ^ 2 < ((d - k : ℕ) : ℝ) ^ 2 := by
      have : (r:ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : r < d - k)
      nlinarith [this, (Nat.cast_nonneg r : (0:ℝ) ≤ (r:ℝ))]
    have hkey := keyA (d := d) (k := k) (r := r) hd0 hkd hhalf (by omega)
    have hMr2 : (0:ℝ) < ((d - k : ℕ) : ℝ) ^ 2 - (r:ℝ) ^ 2 := by nlinarith [hMr]
    rw [hzeq, div_mul_div_comm, mul_one, div_le_div_iff₀ hXpos (mul_pos (pow_pos hs2ze 2) hMr2)]
    nlinarith [hkey]
  have hsumB : ∑ r ∈ Finset.Ico 1 (d - k),
        (1 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2) / Real.sin (r * Real.pi / (2 * d)) ^ 2
      ≤ (((d - k : ℕ) : ℝ) ^ 2 * (1 - Real.sin (z_ d k) ^ 2) / Real.sin (z_ d k) ^ 2) * Am (d - k) := by
    rw [Am, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    simp only [Finset.mem_Ico] at hr
    obtain ⟨hr1, hr2'⟩ := hr
    obtain ⟨hsr2pos, hsr2lt⟩ := sin_sq_bounds (d := d) (i := r) (by omega) (by omega)
    obtain ⟨hszpos, hszlt⟩ := sin_sq_bounds (d := d) (i := d - k) (by omega) (by omega)
    have hkey := keyB (d := d) (k := k) (r := r) hd0 hkd (by omega)
    have hrpos : (0:ℝ) < (r:ℝ) ^ 2 := by
      have hrr : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr1
      positivity
    rw [hzeq, div_mul_div_comm, mul_one, div_le_div_iff₀ hsr2pos (mul_pos hszpos hrpos)]
    nlinarith [mul_le_mul_of_nonneg_left hkey
      (by linarith [hszlt] : (0:ℝ) ≤ 1 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2)]
  refine le_trans (add_le_add hsumA hsumB) ?_
  -- constant conversion: C_A Bm + C_B Am = (4d²/π²)(Am φ + Bm ψ)
  have hcz2 : 1 - Real.sin (z_ d k) ^ 2 = Real.cos (z_ d k) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (z_ d k)]
  have hsz0 : Real.sin (z_ d k) ≠ 0 := ne_of_gt hsz
  have hcz0 : Real.cos (z_ d k) ≠ 0 := ne_of_gt hcz
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  simp only [Real.cot_eq_cos_div_sin, Real.sin_two_mul]
  rw [hcz2, ← hz2]
  apply le_of_eq
  field_simp
  ring

/-- **Part (ii), `k > d/2` closed.** The adverse sum `Q_k^+ < 0.7 d²`. -/
lemma Qkplus_high {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) (hhalf : d < 2 * k) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      < 7 / 10 * (d:ℝ) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hMpos : (0:ℝ) < ((d - k : ℕ) : ℝ) := by
    have : 0 < d - k := by omega
    exact_mod_cast this
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
  have hd2 : (0:ℝ) < (d:ℝ) ^ 2 := by positivity
  have hzpos : 0 < z_ d k := by rw [z_]; positivity
  have hz_le : z_ d k ≤ Real.pi / 4 := by
    rw [z_, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hM2 : ((d - k : ℕ) : ℝ) ≤ (d:ℝ) / 2 := by
      have : 2 * (d - k) ≤ d := by omega
      have := (by exact_mod_cast this : 2 * ((d - k : ℕ) : ℝ) ≤ (d:ℝ)); linarith
    nlinarith [Real.pi_pos, hdR, hM2]
  have hAm : 0 ≤ Am (d - k) := Finset.sum_nonneg (fun r _ => by positivity)
  have hBm : 0 ≤ Bm (d - k) := Finset.sum_nonneg (fun r hr => by
    simp only [Finset.mem_Ico] at hr
    have hlt : (r:ℝ) < ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : r < d - k)
    have hpos : (0:ℝ) < ((d - k : ℕ) : ℝ) ^ 2 - (r:ℝ) ^ 2 := by
      nlinarith [hlt, (Nat.cast_nonneg r : (0:ℝ) ≤ (r:ℝ))]
    exact le_of_lt (div_pos one_pos hpos))
  have hg := g_unimodal hzpos hz_le hAm hBm
  have hfac : (0:ℝ) ≤ 4 * (d:ℝ) ^ 2 / Real.pi ^ 2 := by positivity
  have hmaxlt : 4 * (d:ℝ) ^ 2 / Real.pi ^ 2 * max (Am (d - k) + Bm (d - k))
        (Real.pi ^ 2 / 16 * Am (d - k) + Real.pi ^ 2 / 4 * Bm (d - k)) < 7 / 10 * (d:ℝ) ^ 2 := by
    have hpi_lo : (9.8:ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]
    have hπ2 : (0:ℝ) < Real.pi ^ 2 := by positivity
    rcases le_total (Am (d - k) + Bm (d - k))
        (Real.pi ^ 2 / 16 * Am (d - k) + Real.pi ^ 2 / 4 * Bm (d - k)) with h | h
    · rw [max_eq_right h,
        show 4 * (d:ℝ) ^ 2 / Real.pi ^ 2 * (Real.pi ^ 2 / 16 * Am (d - k) + Real.pi ^ 2 / 4 * Bm (d - k))
          = (d:ℝ) ^ 2 * (Am (d - k) + 4 * Bm (d - k)) / 4 from by field_simp; ring]
      nlinarith [AB2 (d - k), hd2]
    · rw [max_eq_left h, div_mul_eq_mul_div, div_lt_iff₀ hπ2]
      nlinarith [AB1 (d - k), hpi_lo, hd2, hAm, hBm]
  calc _ ≤ _ := Qk_reflect_le hd hk0 hkd hhalf
    _ ≤ _ := Qk_bracket hd hk0 hkd hhalf
    _ ≤ 4 * (d:ℝ) ^ 2 / Real.pi ^ 2 * max (Am (d - k) + Bm (d - k))
          (Real.pi ^ 2 / 16 * Am (d - k) + Real.pi ^ 2 / 4 * Bm (d - k)) :=
        mul_le_mul_of_nonneg_left hg hfac
    _ < 7 / 10 * (d:ℝ) ^ 2 := hmaxlt

end ApproxDegOr
