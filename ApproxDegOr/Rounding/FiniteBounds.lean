/-
Finite cardinal-ratio bounds A_m + B_m ≤ 12/7 and A_m + 4 B_m ≤ 51/20
(part (c) of the k > d/2 case of prop:sharpthreshold).
A_m = ∑_{r=1}^{m-1} 1/r²,  B_m = ∑_{r=1}^{m-1} 1/(m²-r²).
Small m checked explicitly; large m via B_m = (H_{2m-1} - 1/m)/(2m),
the harmonic log bound, and antitonicity of log x / x.
-/
import Mathlib
open Real

namespace ApproxDegOr

noncomputable def Am (m : ℕ) : ℝ := ∑ r ∈ Finset.Ico 1 m, 1 / ((r:ℝ)^2)
noncomputable def Bm (m : ℕ) : ℝ := ∑ r ∈ Finset.Ico 1 m, 1 / ((m:ℝ)^2 - (r:ℝ)^2)

lemma Am_le (m : ℕ) : Am m ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  calc Am m = ∑ r ∈ Finset.Ico 1 m, (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2) r := rfl
    _ ≤ ∑' n, (fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2) n :=
        Summable.sum_le_tsum _ (fun i _ => by positivity) h.summable
    _ = Real.pi ^ 2 / 6 := h.tsum_eq

lemma Bm_eq {m : ℕ} (hm : 1 ≤ m) :
    Bm m = ((∑ j ∈ Finset.Ico 1 (2*m), 1/(j:ℝ)) - 1/(m:ℝ)) / (2*m) := by
  have hm0 : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ r ∈ Finset.Ico 1 m,
      1/((m:ℝ)^2 - (r:ℝ)^2) = (1/(2*(m:ℝ))) * (1/((m:ℝ)-(r:ℝ)) + 1/((m:ℝ)+(r:ℝ))) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hlt : (r:ℝ) < (m:ℝ) := by exact_mod_cast hr.2
    have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr.1
    have h1 : (m:ℝ) - (r:ℝ) ≠ 0 := by linarith
    have h2 : (m:ℝ) + (r:ℝ) ≠ 0 := by linarith
    rw [show (m:ℝ)^2 - (r:ℝ)^2 = ((m:ℝ)-(r:ℝ))*((m:ℝ)+(r:ℝ)) from by ring]
    field_simp
    ring
  rw [Bm, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hS1 : (∑ r ∈ Finset.Ico 1 m, 1/((m:ℝ)-(r:ℝ))) = ∑ j ∈ Finset.Ico 1 m, 1/(j:ℝ) := by
    have e1 : (∑ r ∈ Finset.Ico 1 m, 1/((m:ℝ)-(r:ℝ)))
        = ∑ r ∈ Finset.Ico 1 m, 1/(((m-r:ℕ)):ℝ) := by
      apply Finset.sum_congr rfl; intro r hr
      rw [Nat.cast_sub (Finset.mem_Ico.mp hr).2.le]
    rw [e1]
    have h := Finset.sum_Ico_reflect (fun j => 1/(j:ℝ)) 1 (m := m) (n := m) (Nat.le_succ m)
    simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at h
    exact h
  have hS2 : (∑ r ∈ Finset.Ico 1 m, 1/((m:ℝ)+(r:ℝ)))
      = ∑ j ∈ Finset.Ico (m+1) (2*m), 1/(j:ℝ) := by
    have e2 : (∑ r ∈ Finset.Ico 1 m, 1/((m:ℝ)+(r:ℝ)))
        = ∑ r ∈ Finset.Ico 1 m, 1/(((m+r:ℕ)):ℝ) := by
      apply Finset.sum_congr rfl; intro r _; rw [Nat.cast_add]
    rw [e2, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
        show 2*m - (m+1) = m - 1 from by omega]
    apply Finset.sum_congr rfl; intro i _
    congr 2; omega
  rw [hS1, hS2]
  have hsplit : (∑ j ∈ Finset.Ico 1 (2*m), 1/(j:ℝ))
      = (∑ j ∈ Finset.Ico 1 m, 1/(j:ℝ)) + 1/(m:ℝ)
        + ∑ j ∈ Finset.Ico (m+1) (2*m), 1/(j:ℝ) := by
    rw [← Finset.sum_Ico_consecutive (fun j => 1/(j:ℝ)) (show 1 ≤ m+1 by omega)
        (show m+1 ≤ 2*m by omega), Finset.sum_Ico_succ_top (show 1 ≤ m by omega)]
  rw [hsplit]; ring

lemma Bm_le_log {m : ℕ} (hm : 1 ≤ m) : Bm m ≤ (1 + Real.log (2*(m:ℝ)-1)) / (2*m) := by
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have h2m : (0:ℝ) < 2*(m:ℝ) := by linarith
  have hcast : ((2*m-1 : ℕ):ℝ) = 2*(m:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]; push_cast; ring
  have hharm : (∑ j ∈ Finset.Ico 1 (2*m), 1/(j:ℝ)) = (harmonic (2*m-1) : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    rw [show Finset.Icc 1 (2*m-1) = Finset.Ico 1 (2*m) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    apply Finset.sum_congr rfl; intro j _; rw [one_div]
  rw [Bm_eq hm, hharm]
  have hstep1 : ((harmonic (2*m-1):ℝ) - 1/(m:ℝ))/(2*m) ≤ (harmonic (2*m-1):ℝ)/(2*m) := by
    gcongr
    · linarith [one_div_pos.mpr hm0]
  have hstep2 : (harmonic (2*m-1):ℝ)/(2*m) ≤ (1 + Real.log (2*(m:ℝ)-1))/(2*m) := by
    gcongr
    have := harmonic_le_one_add_log (2*m-1)
    rwa [hcast] at this
  linarith [hstep1, hstep2]


/-- Tail bound: for `m ≥ 40`, `B_m ≤ 1/80 + log 79 / 79`. -/
lemma Bm_tail {m : ℕ} (hm : 40 ≤ m) : Bm m ≤ 1/80 + Real.log 79 / 79 := by
  have hmR : (40:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hB := Bm_le_log (by omega : 1 ≤ m)
  have h2m1 : (0:ℝ) < 2*(m:ℝ)-1 := by linarith
  have hLnn : 0 ≤ Real.log (2*(m:ℝ)-1) := Real.log_nonneg (by linarith)
  have hexp : Real.exp 1 ≤ 79 := by have := Real.exp_one_lt_d9; linarith
  have hanti := log_div_self_antitoneOn (a := (79:ℝ)) (b := 2*(m:ℝ)-1)
      (Set.mem_Ici.mpr hexp) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have e1 : (1 + Real.log (2*(m:ℝ)-1))/(2*(m:ℝ))
      ≤ 1/80 + Real.log (2*(m:ℝ)-1)/(2*(m:ℝ)-1) := by
    rw [add_div]
    have ha : (1:ℝ)/(2*(m:ℝ)) ≤ 1/80 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have hb : Real.log (2*(m:ℝ)-1)/(2*(m:ℝ)) ≤ Real.log (2*(m:ℝ)-1)/(2*(m:ℝ)-1) := by
      apply div_le_div_of_nonneg_left hLnn h2m1; linarith
    linarith
  have : Real.log (2*(m:ℝ)-1)/(2*(m:ℝ)-1) ≤ Real.log 79 / 79 := hanti
  linarith [hB, e1, this]

lemma log79_bound : Real.log 79 ≤ 6*Real.log 2 + 15/64 := by
  have he : Real.log 79 = Real.log 64 + Real.log (79/64) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 from by norm_num, Real.log_pow]; push_cast; ring
  have hsub := Real.log_le_sub_one_of_pos (show (0:ℝ) < 79/64 by norm_num)
  rw [he, h64]; linarith

/-- numeric core: π²/6 + tail ≤ 12/7. -/
lemma tail_num : Real.pi ^ 2 / 6 + (1/80 + Real.log 79 / 79) ≤ 12/7 := by
  have hpi : Real.pi ^ 2 ≤ 987/100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog79 : Real.log 79 ≤ 6*Real.log 2 + 15/64 := log79_bound
  have : Real.log 79 ≤ 4.4 := by nlinarith [hlog2, hlog79]
  nlinarith [hpi, this]

lemma tail_num2 : Real.pi ^ 2 / 6 + 4*(1/80 + Real.log 79 / 79) ≤ 51/20 := by
  have hpi : Real.pi ^ 2 ≤ 987/100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hl : Real.log 79 ≤ 4.4 := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    nlinarith [hlog2, log79_bound]
  nlinarith [hpi, hl]

set_option maxHeartbeats 4000000 in
/-- **Finite bound 1.** `A_m + B_m ≤ 12/7` for all `m`. -/
lemma AB1 (m : ℕ) : Am m + Bm m ≤ 12/7 := by
  rcases le_or_gt 40 m with h | h
  · have hA := Am_le m
    have hB := Bm_tail h
    linarith [tail_num]
  · interval_cases m <;> simp only [Am, Bm] <;> norm_num [Finset.sum_Ico_succ_top]

set_option maxHeartbeats 4000000 in
/-- **Finite bound 2.** `A_m + 4 B_m ≤ 51/20` for all `m`. -/
lemma AB2 (m : ℕ) : Am m + 4 * Bm m ≤ 51/20 := by
  rcases le_or_gt 40 m with h | h
  · have hA := Am_le m
    have hB := Bm_tail h
    linarith [tail_num2]
  · interval_cases m <;> simp only [Am, Bm] <;> norm_num [Finset.sum_Ico_succ_top]


end ApproxDegOr
