import ApproxDegOr.Rounding.Exchange
import Mathlib.Analysis.Convex.Function

set_option linter.style.header false

/-!
# Coordinatewise convexity and the ray corollary (`lem:convex`, `cor:ray`)

As a function of the `k`-th node alone, `u ↦ B_{P(t_k → u)}` is strictly
convex on the open interval `(t (k-1), t (k+1))`.  Rather than the paper's
`exp`/`log` decomposition we use the exchange identity and partial fractions:

  `B(u) = B_P + Q_k(n)·γ + ∑_{j ≠ k} Q_k(n)·c_j·(u − t_j)⁻¹`,

where `c_j = ((-1)^{d+k} − (-1)^{d+j}) / Q_{k,j}(t_j)` with
`Q_{k,j} = Q_k/(X − t_j)`.  Only the `j` of parity opposite to `k` survive,
with `Q_k(n)·c_j > 0` for `j < k` and `< 0` for `j > k`, so every term is a
convex shifted reciprocal on its side, and the `j = k-1` term is strictly
convex.  `cor:ray` follows: if the unit move `t_k ↦ t_k ± 1` does not
decrease `B_P`, every longer move on that side strictly increases it, and in
`D_P` form `σ_k D_P(t_k ± 1) ≤ 1` forces `σ_k D_P(v) < 1` on the whole ray.
-/

namespace ApproxDegOr

open Polynomial Finset

variable {d : ℕ} {t : ℕ → ℝ}

/-- `Q_{k,j}(z) = ∏_{i ≠ k, i ≠ j}(z − t_i) = Q_k(z)/(z − t_j)`. -/
noncomputable def Qminor (d k j : ℕ) (t : ℕ → ℝ) : ℝ[X] :=
  ∏ i ∈ ((range (d + 1)).erase k).erase j, (X - C (t i))

/-- The partial-fraction coefficient at the pole `t_j`. -/
noncomputable def pfCoef (d k j : ℕ) (t : ℕ → ℝ) : ℝ :=
  ((-1 : ℝ) ^ (d + k) - (-1 : ℝ) ^ (d + j)) / (Qminor d k j t).eval (t j)

/-- The constant term of the partial-fraction expansion, pinned by the
vanishing of `σ_k − D_P` at `t_k`. -/
noncomputable def pfConst (d k : ℕ) (t : ℕ → ℝ) : ℝ :=
  -(∑ j ∈ (range (d + 1)).erase k, pfCoef d k j t * (Qminor d k j t).eval (t k))
    / (Qpoly d k t).eval (t k)

lemma Qminor_mul {k j : ℕ} (hj : j ∈ (range (d + 1)).erase k) :
    (X - C (t j)) * Qminor d k j t = Qpoly d k t := by
  rw [Qminor, Qpoly]
  exact Finset.mul_prod_erase _ (fun i => X - C (t i)) hj

lemma Qminor_natDegree_le {k j : ℕ} (hk : k ≤ d) : (Qminor d k j t).natDegree ≤ d := by
  rw [Qminor, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  have h1 : ∑ i ∈ ((range (d + 1)).erase k).erase j, (X - C (t i)).natDegree
      = (((range (d + 1)).erase k).erase j).card := by
    rw [sum_congr rfl fun i _ => natDegree_X_sub_C (t i), sum_const, smul_eq_mul, mul_one]
  rw [h1]
  calc (((range (d + 1)).erase k).erase j).card
      ≤ ((range (d + 1)).erase k).card := card_erase_le
    _ = d := by rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]; omega

lemma Qminor_eval_self_ne_zero (hinj : Set.InjOn t ↑(range (d + 1))) {k j : ℕ}
    (hj : j ≤ d) : (Qminor d k j t).eval (t j) ≠ 0 := by
  rw [Qminor, eval_prod]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  have h1 := mem_erase.mp hi
  have hij : i ≠ j := h1.1
  have hir : i ∈ range (d + 1) := (mem_erase.mp h1.2).2
  have hid : i ≤ d := by have := mem_range.mp hir; omega
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro h
  have hmi : i ∈ (↑(range (d + 1)) : Set ℕ) := by
    simp only [coe_range, Set.mem_Iio]; omega
  have hmj : j ∈ (↑(range (d + 1)) : Set ℕ) := by
    simp only [coe_range, Set.mem_Iio]; omega
  exact hij (hinj hmj hmi h).symm

lemma Qpoly_eval_self_ne_zero (hinj : Set.InjOn t ↑(range (d + 1))) {k : ℕ}
    (hk : k ≤ d) : (Qpoly d k t).eval (t k) ≠ 0 := by
  rw [Qpoly, eval_prod]
  refine prod_ne_zero_iff.mpr fun i hi => ?_
  obtain ⟨hik, hir⟩ := mem_erase.mp hi
  have hid : i ≤ d := by have := mem_range.mp hir; omega
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  intro h
  have hmi : i ∈ (↑(range (d + 1)) : Set ℕ) := by
    simp only [coe_range, Set.mem_Iio]; omega
  have hmk : k ∈ (↑(range (d + 1)) : Set ℕ) := by
    simp only [coe_range, Set.mem_Iio]; omega
  exact hik (hinj hmk hmi h).symm

lemma Qpoly_eval_pos {k : ℕ} {n : ℝ} (hn : ∀ i, i ≤ d → t i < n) :
    0 < (Qpoly d k t).eval n := by
  rw [Qpoly, eval_prod]
  refine prod_pos fun i hi => ?_
  have hid : i ≤ d := by have := mem_range.mp (mem_erase.mp hi).2; omega
  have := hn i hid
  simp only [eval_sub, eval_X, eval_C]; linarith

/-- Sign of `Q_{k,j}(t_j)` for `j < k`: there are `d − j − 1` nodes above `t_j`
in the index set, so the sign is `(-1)^(d+j+1)`. -/
lemma Qminor_eval_sign_lt (hadj : ∀ i, i < d → t i < t (i + 1)) {j k : ℕ}
    (hjk : j < k) (hkd : k ≤ d) :
    0 < (-1 : ℝ) ^ (d + j + 1) * (Qminor d k j t).eval (t j) := by
  have hsplit : ((range (d + 1)).erase k).erase j
      = range j ∪ ((Ico (j + 1) (d + 1)).erase k) := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j) ((Ico (j + 1) (d + 1)).erase k) := by
    simp only [disjoint_left, mem_range, mem_erase, mem_Ico]
    omega
  have hlow : 0 < ∏ i ∈ range j, (t j - t i) := by
    refine prod_pos fun i hi => ?_
    have : t i < t j := chain_lt hadj (mem_range.mp hi) (by omega)
    linarith
  have hhigh : 0 < ∏ i ∈ (Ico (j + 1) (d + 1)).erase k, (t i - t j) := by
    refine prod_pos fun i hi => ?_
    have h1 := mem_erase.mp hi
    have hi1 : j + 1 ≤ i := (mem_Ico.mp h1.2).1
    have hi2 : i < d + 1 := (mem_Ico.mp h1.2).2
    have : t j < t i := chain_lt hadj (by omega) (by omega)
    linarith
  have hcast : ∀ i ∈ (Ico (j + 1) (d + 1)).erase k, (t j - t i) = (-1) * (t i - t j) :=
    fun i _ => by ring
  have hcard : ((Ico (j + 1) (d + 1)).erase k).card = d - j - 1 := by
    rw [card_erase_of_mem (mem_Ico.mpr (by omega)), Nat.card_Ico]
    omega
  have hval : (Qminor d k j t).eval (t j) = (-1 : ℝ) ^ (d - j - 1)
      * ((∏ i ∈ range j, (t j - t i))
        * ∏ i ∈ (Ico (j + 1) (d + 1)).erase k, (t i - t j)) := by
    rw [Qminor, eval_prod]
    have h1 : ∀ i ∈ ((range (d + 1)).erase k).erase j,
        (X - C (t i)).eval (t j) = t j - t i := fun i _ => by simp
    rw [prod_congr rfl h1, hsplit, prod_union hdisj, prod_congr rfl hcast,
      prod_mul_distrib, prod_const, hcard]
    ring
  rw [hval, ← mul_assoc, ← pow_add,
    show d + j + 1 + (d - j - 1) = 2 * d from by omega, pow_mul]
  norm_num
  exact mul_pos hlow hhigh

/-- Sign of `Q_{k,j}(t_j)` for `k < j ≤ d`: there are `d − j` nodes above
`t_j`, so the sign is `(-1)^(d+j)`. -/
lemma Qminor_eval_sign_gt (hadj : ∀ i, i < d → t i < t (i + 1)) {j k : ℕ}
    (hkj : k < j) (hjd : j ≤ d) :
    0 < (-1 : ℝ) ^ (d + j) * (Qminor d k j t).eval (t j) := by
  have hsplit : ((range (d + 1)).erase k).erase j
      = ((range j).erase k) ∪ Ico (j + 1) (d + 1) := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint ((range j).erase k) (Ico (j + 1) (d + 1)) := by
    simp only [disjoint_left, mem_erase, mem_range, mem_Ico]
    omega
  have hlow : 0 < ∏ i ∈ (range j).erase k, (t j - t i) := by
    refine prod_pos fun i hi => ?_
    obtain ⟨hik, hir⟩ := mem_erase.mp hi
    have : t i < t j := chain_lt hadj (mem_range.mp hir) (by omega)
    linarith
  have hhigh : 0 < ∏ i ∈ Ico (j + 1) (d + 1), (t i - t j) := by
    refine prod_pos fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    have : t j < t i := chain_lt hadj (by omega) (by omega)
    linarith
  have hcast : ∀ i ∈ Ico (j + 1) (d + 1), (t j - t i) = (-1) * (t i - t j) :=
    fun i _ => by ring
  have hval : (Qminor d k j t).eval (t j) = (-1 : ℝ) ^ (d - j)
      * ((∏ i ∈ (range j).erase k, (t j - t i))
        * ∏ i ∈ Ico (j + 1) (d + 1), (t i - t j)) := by
    rw [Qminor, eval_prod]
    have h1 : ∀ i ∈ ((range (d + 1)).erase k).erase j,
        (X - C (t i)).eval (t j) = t j - t i := fun i _ => by simp
    rw [prod_congr rfl h1, hsplit, prod_union hdisj, prod_congr rfl hcast,
      prod_mul_distrib, prod_const, Nat.card_Ico,
      show d + 1 - (j + 1) = d - j from by omega]
    ring
  rw [hval, ← mul_assoc, ← pow_add,
    show d + j + (d - j) = 2 * d from by omega, pow_mul]
  norm_num
  exact mul_pos hlow hhigh

/-- The oscillation numerator vanishes at even offset. -/
lemma osc_num_eq_zero {j k : ℕ} (h : Even (j + k)) :
    ((-1 : ℝ) ^ (d + k) - (-1 : ℝ) ^ (d + j)) = 0 := by
  have h1 : (-1 : ℝ) ^ (d + j) * (-1 : ℝ) ^ (j + k) = (-1 : ℝ) ^ (d + k) := by
    rw [← pow_add, show d + j + (j + k) = d + k + 2 * j from by ring, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rw [← h1, Even.neg_one_pow h, mul_one, sub_self]

/-- The oscillation numerator at odd offset is `2·(-1)^(d+j+1)`. -/
lemma osc_num_eq_of_odd {j k : ℕ} (h : Odd (j + k)) :
    ((-1 : ℝ) ^ (d + k) - (-1 : ℝ) ^ (d + j)) = 2 * (-1 : ℝ) ^ (d + j + 1) := by
  have h1 : (-1 : ℝ) ^ (d + j) * (-1 : ℝ) ^ (j + k) = (-1 : ℝ) ^ (d + k) := by
    rw [← pow_add, show d + j + (j + k) = d + k + 2 * j from by ring, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  rw [← h1, Odd.neg_one_pow h, pow_succ]
  ring

lemma pfCoef_eq_zero_of_even {k j : ℕ} (h : Even (j + k)) : pfCoef d k j t = 0 := by
  rw [pfCoef, osc_num_eq_zero h, zero_div]

lemma pfCoef_pos (hadj : ∀ i, i < d → t i < t (i + 1)) {j k : ℕ}
    (hjk : j < k) (hkd : k ≤ d) (hodd : Odd (j + k)) : 0 < pfCoef d k j t := by
  have hs := Qminor_eval_sign_lt hadj hjk hkd
  set Qm := (Qminor d k j t).eval (t j) with hQm
  have hne : Qm ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have key : pfCoef d k j t = (2 * (-1 : ℝ) ^ (d + j + 1) * Qm) / (Qm * Qm) := by
    rw [pfCoef, osc_num_eq_of_odd hodd, ← hQm, mul_div_mul_right _ _ hne]
  rw [key]
  exact div_pos (by nlinarith [hs]) (mul_self_pos.mpr hne)

lemma pfCoef_neg (hadj : ∀ i, i < d → t i < t (i + 1)) {j k : ℕ}
    (hkj : k < j) (hjd : j ≤ d) (hodd : Odd (j + k)) : pfCoef d k j t < 0 := by
  have hs := Qminor_eval_sign_gt hadj hkj hjd
  set Qm := (Qminor d k j t).eval (t j) with hQm
  have hne : Qm ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
  have key : pfCoef d k j t = (2 * (-1 : ℝ) ^ (d + j + 1) * Qm) / (Qm * Qm) := by
    rw [pfCoef, osc_num_eq_of_odd hodd, ← hQm, mul_div_mul_right _ _ hne]
  have hnum : 2 * (-1 : ℝ) ^ (d + j + 1) * Qm = -(2 * ((-1 : ℝ) ^ (d + j) * Qm)) := by
    rw [pow_succ]; ring
  rw [key]
  exact div_neg_of_neg_of_pos (by rw [hnum]; linarith) (mul_self_pos.mpr hne)

/-- Secant inequality for the reciprocal: for `A, B > 0` and a convex
combination, `(aA + bB)⁻¹ ≤ a·A⁻¹ + b·B⁻¹`. -/
lemma inv_secant_le {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * A + b * B)⁻¹ ≤ a * A⁻¹ + b * B⁻¹ := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hden : 0 < a * A + (1 - a) * B := by nlinarith
  have hsum : a * A⁻¹ + (1 - a) * B⁻¹ = (a * B + (1 - a) * A) / (A * B) := by
    field_simp
  rw [hsum, inv_eq_one_div, div_le_div_iff₀ hden (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - a))
    (sq_nonneg (A - B))]

/-- Strict secant inequality for the reciprocal when `A ≠ B`. -/
lemma inv_secant_lt {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A ≠ B)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * A + b * B)⁻¹ < a * A⁻¹ + b * B⁻¹ := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hden : 0 < a * A + (1 - a) * B := by nlinarith
  have hsum : a * A⁻¹ + (1 - a) * B⁻¹ = (a * B + (1 - a) * A) / (A * B) := by
    field_simp
  have hsq : 0 < (A - B) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hAB)))
  rw [hsum, inv_eq_one_div, div_lt_div_iff₀ hden (by positivity)]
  nlinarith [mul_pos (mul_pos ha (by linarith : (0 : ℝ) < 1 - a)) hsq]

/-- **Partial fractions**: `σ_k − D_P = γ·Q_k + ∑_{j ≠ k} c_j·Q_{k,j}` as
polynomials.  Both sides have degree at most `d` and agree at the `d + 1`
nodes, the values at `t_j` pinning `c_j` and the value at `t_k` pinning `γ`. -/
lemma DP_partial_fraction (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) :
    C ((-1 : ℝ) ^ (d + k)) - DP d t
      = C (pfConst d k t) * Qpoly d k t
        + ∑ j ∈ (range (d + 1)).erase k, C (pfCoef d k j t) * Qminor d k j t := by
  have hinj := injOn_of_adj hadj
  set R : ℝ[X] := C (pfConst d k t) * Qpoly d k t
    + ∑ j ∈ (range (d + 1)).erase k, C (pfCoef d k j t) * Qminor d k j t with hR
  have hg : C ((-1 : ℝ) ^ (d + k)) - DP d t - R = 0 := by
    set S : Finset ℝ := (range (d + 1)).image t with hS
    have hScard : S.card = d + 1 := by
      rw [hS, card_image_of_injOn hinj, card_range]
    have hd1 : (C ((-1 : ℝ) ^ (d + k)) - DP d t).natDegree ≤ d :=
      le_trans (natDegree_sub_le _ _)
        (max_le ((natDegree_C _).le.trans (Nat.zero_le d)) (DP_natDegree_le hinj))
    have hd2 : R.natDegree ≤ d := by
      rw [hR]
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_le _ _) (Qpoly_natDegree_le (by omega))
      · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
          le_trans (natDegree_C_mul_le _ _) (Qminor_natDegree_le (by omega))
    have hdeg : (C ((-1 : ℝ) ^ (d + k)) - DP d t - R).natDegree < S.card := by
      rw [hScard]
      exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le hd1 hd2))
    refine eq_zero_of_forall_eval_zero _ S hdeg ?_
    intro x hx
    obtain ⟨i, hir, rfl⟩ := mem_image.mp hx
    have hid : i ≤ d := by have := mem_range.mp hir; omega
    have hRval : R.eval (t i) = pfConst d k t * (Qpoly d k t).eval (t i)
        + ∑ j ∈ (range (d + 1)).erase k, pfCoef d k j t * (Qminor d k j t).eval (t i) := by
      rw [hR, eval_add, eval_mul, eval_C, eval_finsetSum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [eval_mul, eval_C]
    rcases eq_or_ne i k with rfl | hik
    · -- at `t_k`: the numerator vanishes and `γ` was chosen to cancel the sum
      rw [eval_sub, eval_sub, eval_C, DP_eval_node hinj hid, sub_self, zero_sub, hRval,
        neg_eq_zero]
      simp only [pfConst]
      rw [div_mul_cancel₀ _ (Qpoly_eval_self_ne_zero hinj hid)]
      ring
    · -- at `t_i`, `i ≠ k`: only the `j = i` summand survives and equals the numerator
      have hsum : ∑ j ∈ (range (d + 1)).erase k, pfCoef d k j t * (Qminor d k j t).eval (t i)
          = (-1 : ℝ) ^ (d + k) - (-1 : ℝ) ^ (d + i) := by
        rw [Finset.sum_eq_single i]
        · rw [pfCoef, div_mul_cancel₀ _ (Qminor_eval_self_ne_zero hinj hid)]
        · intro j hj hji
          have hzero : (Qminor d k j t).eval (t i) = 0 := by
            rw [Qminor, eval_prod]
            refine prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji,
              mem_erase.mpr ⟨hik, mem_range.mpr (by omega)⟩⟩) (by simp)
          rw [hzero, mul_zero]
        · intro hnot
          exact absurd (mem_erase.mpr ⟨hik, hir⟩) hnot
      rw [eval_sub, eval_sub, eval_C, DP_eval_node hinj hid, hRval,
        Qpoly_eval_node hik hid, mul_zero, zero_add, hsum]
      ring
  linear_combination hg

/-- Moving `t_k` inside the open interval keeps the nodes strictly sorted. -/
lemma update_adj (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {u : ℝ}
    (hu1 : t (k - 1) < u) (hu2 : u < t (k + 1)) :
    ∀ i, i < d → Function.update t k u i < Function.update t k u (i + 1) := by
  intro i hi
  rcases eq_or_ne i k with rfl | hik
  · rw [Function.update_self, Function.update_of_ne (by omega)]
    exact hu2
  · rcases eq_or_ne (i + 1) k with hik1 | hik1
    · rw [Function.update_of_ne hik, hik1, Function.update_self,
        show i = k - 1 from by omega]
      exact hu1
    · rw [Function.update_of_ne hik, Function.update_of_ne hik1]
      exact hadj i hi

/-- **The pointwise partial-fraction formula**: for `u` in the open interval,

  `B_{P(t_k → u)} = B_P + Q_k(n)·γ + ∑_{j ≠ k} Q_k(n)·c_j·(u − t_j)⁻¹`. -/
lemma Bval_update_eq (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    {u : ℝ} (hu1 : t (k - 1) < u) (hu2 : u < t (k + 1)) :
    Bval d (Function.update t k u) n
      = Bval d t n + (Qpoly d k t).eval n * pfConst d k t
        + ∑ j ∈ (range (d + 1)).erase k,
            (Qpoly d k t).eval n * pfCoef d k j t * (u - t j)⁻¹ := by
  have hadj' := update_adj hadj hk0 hkd hu1 hu2
  have hagree : ∀ i, i ≤ d → i ≠ k → Function.update t k u i = t i :=
    fun i _ hik => Function.update_of_ne hik u t
  have hid := exchange_identity hadj hadj' hk0 hkd hagree hn
    (by rw [Function.update_self]; exact hu1) (by rw [Function.update_self]; exact hu2)
  rw [Function.update_self] at hid
  set σ : ℝ := (-1 : ℝ) ^ (d + k) with hσdef
  set Qu := (Qpoly d k t).eval u with hQu
  set Qn := (Qpoly d k t).eval n with hQn
  set A := (DP d t).eval u with hA
  have hσQu : 0 < σ * Qu := sigma_mul_Qpoly_pos hadj hk0 hkd hu1 hu2
  have hQune : Qu ≠ 0 := by
    intro h; rw [h, mul_zero] at hσQu; exact lt_irrefl 0 hσQu
  have hσsq : σ * σ = 1 := by
    rw [hσdef, ← pow_add]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hσabs : |σ| = 1 := by rw [hσdef, abs_pow, abs_neg, abs_one, one_pow]
  have habs : |Qu| = σ * Qu := by
    rw [← abs_of_pos hσQu, abs_mul, hσabs, one_mul]
  -- the exchange identity in the form `B(u) − B = Q_k(n)·(σ − D_P(u))/Q_k(u)`
  have key : Qn / |Qu| * (1 - σ * A) = Qn * (σ - A) / Qu := by
    rw [habs, div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hσQu) hQune]
    linear_combination (-(Qn * Qu)) * hσsq
  rw [key] at hid
  -- nonvanishing of `u − t_j` for `j ≠ k`
  have hune : ∀ j ∈ (range (d + 1)).erase k, u - t j ≠ 0 := by
    intro j hj
    obtain ⟨hjk, hjr⟩ := mem_erase.mp hj
    have hjd : j ≤ d := by have := mem_range.mp hjr; omega
    rcases lt_or_gt_of_ne hjk with h | h
    · have : t j ≤ t (k - 1) := chain_le hadj (by omega) (by omega)
      intro h0; linarith [sub_eq_zero.mp h0]
    · have : t (k + 1) ≤ t j := chain_le hadj (by omega) (by omega)
      intro h0; linarith [sub_eq_zero.mp h0]
  -- evaluate the partial-fraction identity at `u`
  have hkey := congrArg (eval u) (DP_partial_fraction hadj hk0 hkd (t := t))
  rw [eval_sub, eval_add, eval_mul, eval_C, eval_C, eval_finsetSum] at hkey
  have hkey' : σ - A = pfConst d k t * Qu
      + ∑ j ∈ (range (d + 1)).erase k, pfCoef d k j t * (Qminor d k j t).eval u := by
    rw [hσdef, hA, hQu, hkey]
    congr 1
    exact sum_congr rfl fun j _ => by rw [eval_mul, eval_C]
  -- divide through by `Q_k(u)`
  have hfrac : (σ - A) / Qu = pfConst d k t
      + ∑ j ∈ (range (d + 1)).erase k, pfCoef d k j t * (u - t j)⁻¹ := by
    rw [hkey', add_div, mul_div_cancel_right₀ _ hQune, Finset.sum_div]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hmul : (u - t j) * (Qminor d k j t).eval u = Qu := by
      rw [hQu, ← Qminor_mul hj]
      simp [eval_mul]
    have hinv : (Qminor d k j t).eval u / Qu = (u - t j)⁻¹ := by
      rw [eq_comm, eq_div_iff hQune, ← hmul, ← mul_assoc,
        inv_mul_cancel₀ (hune j hj), one_mul]
    rw [mul_div_assoc, hinv]
  rw [mul_div_assoc, hfrac] at hid
  rw [mul_add, Finset.mul_sum] at hid
  rw [sub_eq_iff_eq_add] at hid
  rw [hid, show (∑ j ∈ (range (d + 1)).erase k, Qn * (pfCoef d k j t * (u - t j)⁻¹))
      = ∑ j ∈ (range (d + 1)).erase k, Qn * pfCoef d k j t * (u - t j)⁻¹
    from sum_congr rfl fun j _ => by ring]
  ring

/-- **`lem:convex` (coordinatewise convexity of the dual objective)**: as a
function of the `k`-th node alone, `u ↦ B_{P(t_k → u)}` is strictly convex on
the real interval `(t (k-1), t (k+1))`. -/
theorem Bval_strictConvexOn (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n) :
    StrictConvexOn ℝ (Set.Ioo (t (k - 1)) (t (k + 1)))
      (fun u => Bval d (Function.update t k u) n) := by
  constructor
  · exact convex_Ioo _ _
  intro x hx y hy hxy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [smul_eq_mul]
  have hm1 : t (k - 1) < a * x + b * y := by
    have h1 := mul_lt_mul_of_pos_left hx1 ha
    have h2 := mul_lt_mul_of_pos_left hy1 hb
    have h3 : a * t (k - 1) + b * t (k - 1) = t (k - 1) := by
      linear_combination (t (k - 1)) * hab
    linarith
  have hm2 : a * x + b * y < t (k + 1) := by
    have h1 := mul_lt_mul_of_pos_left hx2 ha
    have h2 := mul_lt_mul_of_pos_left hy2 hb
    have h3 : a * t (k + 1) + b * t (k + 1) = t (k + 1) := by
      linear_combination (t (k + 1)) * hab
    linarith
  rw [Bval_update_eq hadj hk0 hkd hn hm1 hm2, Bval_update_eq hadj hk0 hkd hn hx1 hx2,
    Bval_update_eq hadj hk0 hkd hn hy1 hy2]
  set Qn := (Qpoly d k t).eval n with hQndef
  have hQnpos : 0 < Qn := Qpoly_eval_pos hn
  -- termwise comparison of the partial-fraction sums
  have hterm : ∀ j ∈ (range (d + 1)).erase k,
      Qn * pfCoef d k j t * (a * x + b * y - t j)⁻¹
        ≤ a * (Qn * pfCoef d k j t * (x - t j)⁻¹)
          + b * (Qn * pfCoef d k j t * (y - t j)⁻¹) := by
    intro j hj
    obtain ⟨hjk, hjr⟩ := mem_erase.mp hj
    have hjd : j ≤ d := by have := mem_range.mp hjr; omega
    set K := Qn * pfCoef d k j t with hK
    rcases lt_or_gt_of_ne hjk with hjlt | hjgt
    · -- pole to the left: `K ≥ 0` and the reciprocal is convex on this side
      have hKnn : 0 ≤ K := by
        rcases Nat.even_or_odd (j + k) with he | ho
        · rw [hK, pfCoef_eq_zero_of_even he, mul_zero]
        · exact le_of_lt (mul_pos hQnpos (pfCoef_pos hadj hjlt (by omega) ho))
      have htj : t j ≤ t (k - 1) := chain_le hadj (by omega) (by omega)
      have hA : 0 < x - t j := by linarith
      have hB : 0 < y - t j := by linarith
      have hcombo : a * x + b * y - t j = a * (x - t j) + b * (y - t j) := by
        linear_combination (t j) * hab
      calc K * (a * x + b * y - t j)⁻¹
          = K * (a * (x - t j) + b * (y - t j))⁻¹ := by rw [hcombo]
        _ ≤ K * (a * (x - t j)⁻¹ + b * (y - t j)⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_secant_le hA hB ha hb hab) hKnn
        _ = a * (K * (x - t j)⁻¹) + b * (K * (y - t j)⁻¹) := by ring
    · -- pole to the right: `K ≤ 0` and we reflect
      have hKnp : K ≤ 0 := by
        rcases Nat.even_or_odd (j + k) with he | ho
        · rw [hK, pfCoef_eq_zero_of_even he, mul_zero]
        · exact le_of_lt (mul_neg_of_pos_of_neg hQnpos (pfCoef_neg hadj hjgt hjd ho))
      have htj : t (k + 1) ≤ t j := chain_le hadj (by omega) (by omega)
      have hA : 0 < t j - x := by linarith
      have hB : 0 < t j - y := by linarith
      have e0 : (a * x + b * y - t j)⁻¹ = -(a * (t j - x) + b * (t j - y))⁻¹ := by
        rw [show a * x + b * y - t j = -(a * (t j - x) + b * (t j - y)) from by
          linear_combination (t j) * hab, inv_neg]
      have ex : (x - t j)⁻¹ = -(t j - x)⁻¹ := by
        rw [show x - t j = -(t j - x) from by ring, inv_neg]
      have ey : (y - t j)⁻¹ = -(t j - y)⁻¹ := by
        rw [show y - t j = -(t j - y) from by ring, inv_neg]
      have h2 := mul_le_mul_of_nonneg_left (inv_secant_le hA hB ha hb hab)
        (neg_nonneg.mpr hKnp)
      calc K * (a * x + b * y - t j)⁻¹
          = -K * (a * (t j - x) + b * (t j - y))⁻¹ := by rw [e0]; ring
        _ ≤ -K * (a * (t j - x)⁻¹ + b * (t j - y)⁻¹) := h2
        _ = a * (K * (x - t j)⁻¹) + b * (K * (y - t j)⁻¹) := by rw [ex, ey]; ring
  -- the `j = k − 1` term is strictly convex
  have hmem : k - 1 ∈ (range (d + 1)).erase k :=
    mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hstrict : Qn * pfCoef d k (k - 1) t * (a * x + b * y - t (k - 1))⁻¹
      < a * (Qn * pfCoef d k (k - 1) t * (x - t (k - 1))⁻¹)
        + b * (Qn * pfCoef d k (k - 1) t * (y - t (k - 1))⁻¹) := by
    have hKpos : 0 < Qn * pfCoef d k (k - 1) t :=
      mul_pos hQnpos (pfCoef_pos hadj (by omega) (by omega) ⟨k - 1, by omega⟩)
    have hA : 0 < x - t (k - 1) := by linarith
    have hB : 0 < y - t (k - 1) := by linarith
    have hAB : x - t (k - 1) ≠ y - t (k - 1) := fun h => hxy (by linarith)
    have hcombo : a * x + b * y - t (k - 1)
        = a * (x - t (k - 1)) + b * (y - t (k - 1)) := by
      linear_combination (t (k - 1)) * hab
    calc Qn * pfCoef d k (k - 1) t * (a * x + b * y - t (k - 1))⁻¹
        = Qn * pfCoef d k (k - 1) t
            * (a * (x - t (k - 1)) + b * (y - t (k - 1)))⁻¹ := by rw [hcombo]
      _ < Qn * pfCoef d k (k - 1) t
            * (a * (x - t (k - 1))⁻¹ + b * (y - t (k - 1))⁻¹) :=
          mul_lt_mul_of_pos_left (inv_secant_lt hA hB hAB ha hb hab) hKpos
      _ = a * (Qn * pfCoef d k (k - 1) t * (x - t (k - 1))⁻¹)
          + b * (Qn * pfCoef d k (k - 1) t * (y - t (k - 1))⁻¹) := by ring
  have hsum := Finset.sum_lt_sum hterm ⟨k - 1, hmem, hstrict⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  set Sm := ∑ j ∈ (range (d + 1)).erase k,
    Qn * pfCoef d k j t * (a * x + b * y - t j)⁻¹ with hSm
  set Sx := ∑ j ∈ (range (d + 1)).erase k,
    Qn * pfCoef d k j t * (x - t j)⁻¹ with hSx
  set Sy := ∑ j ∈ (range (d + 1)).erase k,
    Qn * pfCoef d k j t * (y - t j)⁻¹ with hSy
  have expand : a * (Bval d t n + Qn * pfConst d k t + Sx)
      + b * (Bval d t n + Qn * pfConst d k t + Sy)
      = (Bval d t n + Qn * pfConst d k t) + (a * Sx + b * Sy) := by
    linear_combination (Bval d t n + Qn * pfConst d k t) * hab
  linarith [hsum, expand]

/-- **`cor:ray`** (one flip controls the whole ray, `B`-form, right side): if
the unit move `t_k ↦ t_k + 1` does not decrease `B_P`, then every move to `v`
with `t_k + 1 < v < t_{k+1}` strictly increases it. -/
theorem Bval_ray_right (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hflip : Bval d t n ≤ Bval d (Function.update t k (t k + 1)) n)
    {v : ℝ} (hv1 : t k + 1 < v) (hv2 : v < t (k + 1)) :
    Bval d t n < Bval d (Function.update t k v) n := by
  have htk : t (k - 1) < t k := by
    have h := hadj (k - 1) (by omega)
    rwa [show k - 1 + 1 = k from by omega] at h
  have hconv := Bval_strictConvexOn hadj hk0 hkd hn (t := t)
  set a : ℝ := (v - t k - 1) / (v - t k) with hadef
  set b : ℝ := 1 / (v - t k) with hbdef
  have hvtk : 0 < v - t k := by linarith
  have hne : v - t k ≠ 0 := ne_of_gt hvtk
  have ha : 0 < a := div_pos (by linarith) hvtk
  have hb : 0 < b := div_pos one_pos hvtk
  have hab : a + b = 1 := by
    rw [hadef, hbdef, ← add_div, show v - t k - 1 + 1 = v - t k from by ring]
    exact div_self hne
  have hxmem : t k ∈ Set.Ioo (t (k - 1)) (t (k + 1)) := ⟨htk, by linarith⟩
  have hymem : v ∈ Set.Ioo (t (k - 1)) (t (k + 1)) := ⟨by linarith, hv2⟩
  have hxy : t k ≠ v := ne_of_lt (by linarith)
  have hlt := hconv.2 hxmem hymem hxy ha hb hab
  simp only [smul_eq_mul] at hlt
  have hcomb : a * t k + b * v = t k + 1 := by
    rw [hadef, hbdef, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hne]
    ring
  rw [hcomb, Function.update_eq_self] at hlt
  have hpB : a * Bval d t n + b * Bval d t n = Bval d t n := by
    linear_combination (Bval d t n) * hab
  have h1 : b * Bval d t n < b * Bval d (Function.update t k v) n := by linarith
  exact lt_of_mul_lt_mul_left h1 hb.le

/-- **`cor:ray`**, left side: if `t_k ↦ t_k − 1` does not decrease `B_P`,
every move to `v` with `t_{k-1} < v < t_k − 1` strictly increases it. -/
theorem Bval_ray_left (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hflip : Bval d t n ≤ Bval d (Function.update t k (t k - 1)) n)
    {v : ℝ} (hv1 : t (k - 1) < v) (hv2 : v < t k - 1) :
    Bval d t n < Bval d (Function.update t k v) n := by
  have htk1 : t k < t (k + 1) := hadj k hkd
  have hconv := Bval_strictConvexOn hadj hk0 hkd hn (t := t)
  set a : ℝ := (t k - v - 1) / (t k - v) with hadef
  set b : ℝ := 1 / (t k - v) with hbdef
  have hvtk : 0 < t k - v := by linarith
  have hne : t k - v ≠ 0 := ne_of_gt hvtk
  have ha : 0 < a := div_pos (by linarith) hvtk
  have hb : 0 < b := div_pos one_pos hvtk
  have hab : a + b = 1 := by
    rw [hadef, hbdef, ← add_div, show t k - v - 1 + 1 = t k - v from by ring]
    exact div_self hne
  have hxmem : t k ∈ Set.Ioo (t (k - 1)) (t (k + 1)) := ⟨by linarith, htk1⟩
  have hymem : v ∈ Set.Ioo (t (k - 1)) (t (k + 1)) := ⟨hv1, by linarith⟩
  have hxy : t k ≠ v := ne_of_gt (by linarith)
  have hlt := hconv.2 hxmem hymem hxy ha hb hab
  simp only [smul_eq_mul] at hlt
  have hcomb : a * t k + b * v = t k - 1 := by
    rw [hadef, hbdef, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hne]
    ring
  rw [hcomb, Function.update_eq_self] at hlt
  have hpB : a * Bval d t n + b * Bval d t n = Bval d t n := by
    linear_combination (Bval d t n) * hab
  have h1 : b * Bval d t n < b * Bval d (Function.update t k v) n := by linarith
  exact lt_of_mul_lt_mul_left h1 hb.le

/-- **`cor:ray`** in `D_P` form (right): `σ_k D_P(t_k + 1) ≤ 1` forces
`σ_k D_P(v) < 1` at every real `t_k + 1 < v < t_{k+1}`. -/
theorem DP_ray_right (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hflip : (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + 1) ≤ 1)
    {v : ℝ} (hv1 : t k + 1 < v) (hv2 : v < t (k + 1)) :
    (-1 : ℝ) ^ (d + k) * (DP d t).eval v < 1 := by
  have htk : t (k - 1) < t k := by
    have h := hadj (k - 1) (by omega)
    rwa [show k - 1 + 1 = k from by omega] at h
  have hagree : ∀ u : ℝ, ∀ i, i ≤ d → i ≠ k → Function.update t k u i = t i :=
    fun u i _ hik => Function.update_of_ne hik u t
  have hB1 : Bval d t n ≤ Bval d (Function.update t k (t k + 1)) n := by
    by_contra hcon
    rw [not_le] at hcon
    have h2 := (Bval_lt_iff hadj
      (update_adj hadj hk0 hkd (show t (k - 1) < t k + 1 by linarith)
        (show t k + 1 < t (k + 1) by linarith))
      hk0 hkd (hagree _) hn (by rw [Function.update_self]; linarith)
      (by rw [Function.update_self]; linarith)).mp hcon
    rw [Function.update_self] at h2
    linarith
  have hray := Bval_ray_right hadj hk0 hkd hn hB1 hv1 hv2
  have hid := exchange_identity hadj
    (update_adj hadj hk0 hkd (show t (k - 1) < v by linarith) hv2)
    hk0 hkd (hagree v) hn (by rw [Function.update_self]; linarith)
    (by rw [Function.update_self]; exact hv2)
  rw [Function.update_self] at hid
  have hQn : 0 < (Qpoly d k t).eval n := Qpoly_eval_pos hn
  have hσQv := sigma_mul_Qpoly_pos hadj hk0 hkd (show t (k - 1) < v by linarith) hv2
  have hQvne : (Qpoly d k t).eval v ≠ 0 := by
    intro h; rw [h, mul_zero] at hσQv; exact lt_irrefl 0 hσQv
  have hpre : 0 < (Qpoly d k t).eval n / |(Qpoly d k t).eval v| :=
    div_pos hQn (abs_pos.mpr hQvne)
  by_contra hcon
  rw [not_lt] at hcon
  have h0 : (Qpoly d k t).eval n / |(Qpoly d k t).eval v|
      * (1 - (-1 : ℝ) ^ (d + k) * (DP d t).eval v) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inl ⟨hpre.le, by linarith⟩)
  rw [← hid] at h0
  linarith

/-- **`cor:ray`** in `D_P` form (left): `σ_k D_P(t_k − 1) ≤ 1` forces
`σ_k D_P(v) < 1` at every real `t_{k-1} < v < t_k − 1`. -/
theorem DP_ray_left (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hflip : (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k - 1) ≤ 1)
    {v : ℝ} (hv1 : t (k - 1) < v) (hv2 : v < t k - 1) :
    (-1 : ℝ) ^ (d + k) * (DP d t).eval v < 1 := by
  have htk1 : t k < t (k + 1) := hadj k hkd
  have hagree : ∀ u : ℝ, ∀ i, i ≤ d → i ≠ k → Function.update t k u i = t i :=
    fun u i _ hik => Function.update_of_ne hik u t
  have hB1 : Bval d t n ≤ Bval d (Function.update t k (t k - 1)) n := by
    by_contra hcon
    rw [not_le] at hcon
    have h2 := (Bval_lt_iff hadj
      (update_adj hadj hk0 hkd (show t (k - 1) < t k - 1 by linarith)
        (show t k - 1 < t (k + 1) by linarith))
      hk0 hkd (hagree _) hn (by rw [Function.update_self]; linarith)
      (by rw [Function.update_self]; linarith)).mp hcon
    rw [Function.update_self] at h2
    linarith
  have hray := Bval_ray_left hadj hk0 hkd hn hB1 hv1 hv2
  have hid := exchange_identity hadj
    (update_adj hadj hk0 hkd hv1 (show v < t (k + 1) by linarith))
    hk0 hkd (hagree v) hn (by rw [Function.update_self]; exact hv1)
    (by rw [Function.update_self]; linarith)
  rw [Function.update_self] at hid
  have hQn : 0 < (Qpoly d k t).eval n := Qpoly_eval_pos hn
  have hσQv := sigma_mul_Qpoly_pos hadj hk0 hkd hv1 (show v < t (k + 1) by linarith)
  have hQvne : (Qpoly d k t).eval v ≠ 0 := by
    intro h; rw [h, mul_zero] at hσQv; exact lt_irrefl 0 hσQv
  have hpre : 0 < (Qpoly d k t).eval n / |(Qpoly d k t).eval v| :=
    div_pos hQn (abs_pos.mpr hQvne)
  by_contra hcon
  rw [not_lt] at hcon
  have h0 : (Qpoly d k t).eval n / |(Qpoly d k t).eval v|
      * (1 - (-1 : ℝ) ^ (d + k) * (DP d t).eval v) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inl ⟨hpre.le, by linarith⟩)
  rw [← hid] at h0
  linarith

end ApproxDegOr
