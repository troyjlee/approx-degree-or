import Mathlib

/-!
# Power sums and the two monic level polynomials

Newton's identities turn equality of the power sums of orders strictly
below the common degree into a constant difference of root products.
The two roots at each interior extremum are assigned to the same level.
-/

namespace ApproxDegOr.PairedMoments

open Polynomial Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def rootProduct (v : ι → ℝ) : ℝ[X] := ∏ i, (X - C (v i))

private def elementary (v : ι → ℝ) (k : ℕ) : ℝ := (univ.val.map v).esymm k

private lemma newton (v : ι → ℝ) (k : ℕ) :
    (k : ℝ) * elementary v k = (-1) ^ (k + 1) *
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a : ℕ × ℕ ↦ a.1 < k),
        (-1 : ℝ) ^ a.1 * elementary v a.1 * ∑ i, (v i) ^ a.2 := by
  classical
  have h := congrArg (MvPolynomial.aeval v : MvPolynomial ι ℝ →ₐ[ℝ] ℝ)
    (MvPolynomial.mul_esymm_eq_sum ι ℝ k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X, elementary] using h

/-- The constant term is the only coefficient not fixed by the first
`card ι - 1` power sums. Multiplicities are allowed. -/
theorem rootProduct_sub_eq_C {v w : ι → ℝ}
    (h : ∀ k : ℕ, 0 < k → k < Fintype.card ι → (∑ i, (v i) ^ k) = ∑ i, (w i) ^ k) :
    rootProduct v - rootProduct w = C ((rootProduct v - rootProduct w).coeff 0) := by
  classical
  have he (k : ℕ) (hk : k < Fintype.card ι) : elementary v k = elementary w k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k.eq_zero_or_pos with rfl | hpos
      · simp [elementary, Multiset.esymm]
      apply mul_left_cancel₀ (a := (k : ℝ)) (by positivity)
      rw [newton, newton]
      congr 1
      apply sum_congr rfl
      intro a ha
      obtain ⟨has, halt⟩ := mem_filter.mp ha
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp has
      rw [ih a.1 halt (by omega), h a.2 (by omega) (by omega)]
  have hcoeff (f : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
      (rootProduct f).coeff k = (-1) ^ (Fintype.card ι - k) *
        elementary f (Fintype.card ι - k) := by
    have h' := Multiset.prod_X_sub_C_coeff (univ.val.map f) (k := k) (by simpa using hk)
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod_map_val,
      Multiset.card_map, Finset.card_val, card_univ, elementary, rootProduct] using h'
  ext k
  rcases k.eq_zero_or_pos with rfl | hpos
  · simp
  rw [coeff_C_of_ne_zero hpos.ne', coeff_sub, sub_eq_zero]
  by_cases hk : k ≤ Fintype.card ι
  · rw [hcoeff v hk, hcoeff w hk, he _ (by omega)]
  · have hdeg (f : ι → ℝ) : (rootProduct f).natDegree ≤ Fintype.card ι := by
      unfold rootProduct
      exact (natDegree_prod_le _ _).trans (by simp)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg v) (by omega)),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg w) (by omega))]

/-- Read the roots, one per interval. At the last node the upper level
has the left endpoint. Stepping back one interval reverses the levels. -/
def levelRoots (l r : ℕ → ℝ) : (m : ℕ) → Bool → Fin m → ℝ
  | 0, _ => Fin.elim0
  | m + 1, upper => Fin.cases (if upper then l (m + 1) else r m)
      (levelRoots l r m (!upper))

def level (l r : ℕ → ℝ) (m : ℕ) (upper : Bool) : ℝ[X] :=
  rootProduct (levelRoots l r m upper)

@[simp] theorem level_zero (l r : ℕ → ℝ) (b : Bool) : level l r 0 b = 1 := by
  simp [level, rootProduct]

theorem level_succ (l r : ℕ → ℝ) (m : ℕ) (b : Bool) :
    level l r (m + 1) b = (X - C (if b then l (m + 1) else r m)) * level l r m (!b) := by
  unfold level rootProduct
  rw [Fin.prod_univ_succ]
  rfl

theorem level_degree (l r : ℕ → ℝ) (m : ℕ) (b : Bool) : (level l r m b).natDegree ≤ m := by
  unfold level rootProduct
  exact (natDegree_prod_le _ _).trans (by simp)

/-- Each interior pair has nonnegative product on the integer grid. Only
the endpoint factor at 0 can occur in the lower level. -/
theorem lower_nonneg (l r : ℕ → ℝ) (z : ℝ) (m : ℕ) (h0 : r 0 ≤ z)
    (hp : ∀ j, 0 < j → j < m → 0 ≤ (z - l j) * (z - r j)) :
    0 ≤ (level l r m false).eval z := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [level_succ] using sub_nonneg.mpr h0
  | more k ih _ =>
    rw [level_succ, level_succ]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true, eval_mul,
      eval_sub, eval_X, eval_C]
    simpa only [mul_assoc, mul_left_comm] using
      mul_nonneg (hp (k + 1) (by omega) (by omega)) (ih (fun j hj hk ↦ hp j hj (by omega)))

theorem upper_nonpos (l r : ℕ → ℝ) (z : ℝ) {m : ℕ} (hm : 0 < m) (h0 : r 0 ≤ z)
    (hend : z ≤ l m) (hp : ∀ j, 0 < j → j < m → 0 ≤ (z - l j) * (z - r j)) :
    (level l r m true).eval z ≤ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [level_succ]
  simp only [if_true, Bool.not_true, eval_mul, eval_sub, eval_C, eval_X]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hend)
    (lower_nonneg l r z k h0 (fun j hj h ↦ hp j hj (by omega)))

theorem lower_pos (l r : ℕ → ℝ) (z : ℝ) (m : ℕ) (h0 : r 0 < z)
    (hp : ∀ j, 0 < j → j < m → l j < z ∧ r j < z) :
    0 < (level l r m false).eval z := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [level_succ] using sub_pos.mpr h0
  | more k ih _ =>
    rw [level_succ, level_succ]
    obtain ⟨hl, hr⟩ := hp (k + 1) (by omega) (by omega)
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr hr) (mul_pos (sub_pos.mpr hl) (ih fun j hj hk ↦ hp j hj (by omega)))

private lemma flip_level (m k : ℕ) :
    (!decide (Even (m + 1 + k))) = decide (Even (m + k)) := by
  by_cases h : Even (m + k) <;>
    simp [show m + 1 + k = m + k + 1 by omega, Nat.even_add_one, ← Nat.not_even_iff_odd, h]

theorem hits_left (l r : ℕ → ℝ) {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (level l r m (decide (Even (m + k)))).eval (l k) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [level_succ, eval_mul, flip_level]
    rcases eq_or_lt_of_le hkm with rfl | h
    · simp [← two_mul]
    · rw [ih (by omega), mul_zero]

theorem hits_right (l r : ℕ → ℝ) {k m : ℕ} (hk : k < m) :
    (level l r m (decide (Even (m + k)))).eval (r k) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [level_succ, eval_mul, flip_level]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | h
    · have hodd : ¬Even (k + 1 + k) := by rw [show k + 1 + k = 2 * k + 1 by omega]; simp
      simp [hodd]
    · rw [ih h, mul_zero]

/-- Difference of the two level sums. Appending an interval reverses all previous signs. -/
def delta (L R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => L (m + 1) - R m - delta L R m

theorem sum_levelRoots (l r : ℕ → ℝ) (m : ℕ) (f : ℝ → ℝ) :
    (∑ i, f (levelRoots l r m true i)) - (∑ i, f (levelRoots l r m false i)) =
    delta (f ∘ l) (f ∘ r) m := by
  induction m with
  | zero => simp [delta]
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, delta]
    simp only [levelRoots, Fin.cases_zero, Fin.cases_succ, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false, Function.comp_apply]
    linarith only [ih]

theorem delta_formula (L R : ℕ → ℝ) (m : ℕ) :
    delta L R (m + 1) = L (m + 1) + (-1 : ℝ) ^ (m + 1) * R 0 +
      ∑ i : Fin m, (-1 : ℝ) ^ (m + i.val) * (L (i.val + 1) + R (i.val + 1)) := by
  induction m with
  | zero => simp [delta]; ring
  | succ m ih =>
    rw [delta, ih, Fin.sum_univ_castSucc]
    have hz : (-1 : ℝ) ^ (m + 1 + m) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
    simp only [Fin.val_last, Fin.val_castSucc, hz]
    simp_rw [show ∀ j : ℕ, m + 1 + j = (m + j) + 1 by intro; omega, pow_succ,
      mul_neg_one, neg_mul, sum_neg_distrib]
    ring

end
end ApproxDegOr.PairedMoments
