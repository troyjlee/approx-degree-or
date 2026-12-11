import ApproxDegOr.Rounding.SeparatedContributions
import ApproxDegOr.Rounding.SeparatedWeights

/-! # Combining the one-sided comparisons on the indexed grid -/

namespace ApproxDegOr.PairedMoments
open Finset Real
noncomputable section

theorem weight_le_unit {n m : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1) (k j : Fin m) :
    weight n m k j ≤ unitWeight (m + 1) (k.val + 1) (j.val + 1) := by
  let N := (n : ℝ) - 1
  let x := unitNode (m + 1)
  let K := k.val + 1
  let J := j.val + 1
  have hN : 0 < N := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hx (i : Fin m) : targets n m i = N * x (i.val + 1) := sNode_sine ..
  have hv (i : Fin m) : nodeProduct n m i = N ^ 2 * (x (i.val + 1) * (1 - x (i.val + 1))) := by
    unfold nodeProduct; rw [hx]; dsimp only [N]; ring
  have hh : 1 ≤ N * x 1 := by simpa only [N, x, unitNode, sNode_sine] using hs
  have hnon := unitWeight_nonneg (d := m + 1) (j := J) (k := K)
    (by dsimp [J]; omega) (by dsimp [J]; have := j.isLt; omega)
    (by dsimp [K]; omega) (by dsimp [K]; have := k.isLt; omega)
  by_cases h : k = j
  · subst k; simp [weight, unitWeight]
  have hdiff : x J - x K ≠ 0 := by
    intro he
    have eq := congrArg (N * ·) (sub_eq_zero.mp he)
    apply h
    exact (targets_strictMono hn hs).injective (by simpa only [hx] using eq.symm)
  have hxj : 0 < x J ∧ x J < 1 := sin_sq_bounds (by dsimp [J]; omega)
    (by dsimp [J]; have := j.isLt; omega)
  have hi : 0 < x 1 := (sin_sq_bounds (d := m + 1) (i := 1) (by omega) (by have := j.isLt; omega)).1
  calc
    weight n m k j = unitWeight (m + 1) K J / (N * x 1) := by
      unfold weight
      rw [hv, hv, hx, hx, ← mul_sub, abs_mul, abs_of_pos hN]
      change N ^ 2 * (x K * (1 - x K)) / (N ^ 2 * (x J * (1 - x J))) / (N * |x J - x K|) =
        (x 1 * (x K * (1 - x K) / (x J * (1 - x J) * |x J - x K|))) / (N * x 1)
      field_simp [hN.ne', hi.ne', hxj.1.ne', (sub_pos.mpr hxj.2).ne', abs_ne_zero.mpr hdiff]
    _ ≤ _ := div_le_self hnon hh

private theorem sum_below {m : ℕ} (k : Fin m) (f : ℕ → ℝ) :
    (∑ i ∈ univ.filter (· < k), f (i.val + 1)) = ∑ a ∈ Ico 1 (k.val + 1), f a := by
  apply sum_bij (fun i _ ↦ i.val + 1)
  · intro i hi
    have h : i.val < k.val := (mem_filter.mp hi).2; exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ j _ he; exact Fin.ext (by omega)
  · intro a ha; obtain ⟨hl, hu⟩ := mem_Ico.mp ha
    let i : Fin m := ⟨a - 1, by have := k.isLt; omega⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, show a - 1 < k.val by omega⟩, by dsimp [i]; omega⟩
  · intro i _; rfl

private theorem sum_above {m : ℕ} (k : Fin m) (f : ℕ → ℝ) :
    (∑ i ∈ univ.filter (k < ·), f (i.val + 1)) = ∑ a ∈ Ico (k.val + 1 + 1) (m + 1), f a := by
  apply sum_bij (fun i _ ↦ i.val + 1)
  · intro i hi; have h : k.val < i.val := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩
  · intro i _ j _ he; exact Fin.ext (by omega)
  · intro a ha; obtain ⟨hl, hu⟩ := mem_Ico.mp ha
    let i : Fin m := ⟨a - 1, by omega⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, show k.val < a - 1 by omega⟩, by dsimp [i]; omega⟩
  · intro i _; rfl

def charge {m : ℕ} (k j : Fin m) : ℝ :=
  crossBound (row j) * unitWeight (m + 1) (k.val + 1) (j.val + 1)

private theorem cross_row {m : ℕ} (i : Fin m) (h : 2 * (i.val + 1) ≤ m + 1) :
    crossBound (row i) = crossBound (i.val + 1) := by
  have hr : row i = min (i.val + 1) 4 := by
    unfold row; rw [min_eq_left (by omega : i.val + 1 ≤ m - i.val)]
  rw [hr]; unfold crossBound; split_ifs <;> first | rfl | omega

theorem rank_budgets {m : ℕ} (hd : 7 ≤ m + 1) (k : Fin m) (h : 2 * (k.val + 1) ≤ m + 1) :
    (∑ j ∈ univ.filter (· < k), charge k j) ≤ leftAllowance (k.val + 1) ∧
    (∑ j ∈ univ.filter (k < ·), charge k j) ≤ rightAllowance (k.val + 1) := by
  let K := k.val + 1
  constructor
  · have he : (∑ i ∈ univ.filter (· < k), charge k i) =
        ∑ i ∈ univ.filter (· < k), crossBound (i.val + 1) * unitWeight (m + 1) K (i.val + 1) := by
      apply sum_congr rfl
      intro i hi
      have h' : i.val < k.val := (mem_filter.mp hi).2
      rw [charge, cross_row i (by omega)]
    rw [he, sum_below k (fun a ↦ crossBound a * unitWeight (m + 1) K a)]
    exact left_comparison (k := k.val + 1) hd (by omega) h
  · apply le_trans (sum_le_sum
      (g := fun i : Fin m ↦ (261 / 1000) * unitWeight (m + 1) K (i.val + 1))
      (fun i _ ↦ ?_))
    · rw [← mul_sum, sum_above]
      exact (right_comparison (k := k.val + 1) hd (by omega) h).le
    · apply mul_le_mul_of_nonneg_right _
        (unitWeight_nonneg (d := m + 1) (j := i.val + 1) (k := k.val + 1)
        (by omega) (by have := i.isLt; omega) (by omega) (by have := k.isLt; omega))
      unfold crossBound; split_ifs <;> norm_num

private theorem reversed_rank {m : ℕ} (i : Fin m) : i.rev.val + 1 = m + 1 - (i.val + 1) := by
  change m - (i.val + 1) + 1 = _; have := i.isLt; omega

theorem row_rev {m : ℕ} (i : Fin m) : row i.rev = row i := by
  unfold row
  change min (min (m - (i.val + 1) + 1) (m - (m - (i.val + 1)))) 4 = _
  have := i.isLt
  omega

theorem charge_rev {m : ℕ} (k j : Fin m) : charge k.rev j.rev = charge k j := by
  unfold charge
  rw [row_rev, reversed_rank, reversed_rank, unitWeight_reflect (by omega)
    (by have := j.isLt; omega) (by have := k.isLt; omega)]

/-- The strict gaps between the two rational budgets and the relevant diagonal margin. -/
theorem budget_margins {m : ℕ} (k : Fin m) (h : 2 * (k.val + 1) ≤ m + 1) :
    leftAllowance (k.val + 1) < diagonalBound (row k) ∧
    rightAllowance (k.val + 1) < if k.val = 0 then radius (row k) else diagonalBound (row k) := by
  have hr : row k = min (k.val + 1) 4 := by
    unfold row; rw [min_eq_left (by omega : k.val + 1 ≤ m - k.val)]
  rw [hr]
  unfold leftAllowance rightAllowance radius diagonalBound
  split_ifs <;> norm_num <;> omega

/-- Sum a signed row whose off-diagonal entries have the sign of the rank difference. -/
theorem sum_charges {m : ℕ} (hd : 7 ≤ m + 1) (k : Fin m) (hhalf : 2 * (k.val + 1) ≤ m + 1)
    (F : Fin m → ℝ) (hF : ∀ j, j ≠ k → |F j| ≤ charge k j)
    (hlo : ∀ j, j < k → F j ≤ 0) (hhi : ∀ j, k < j → 0 ≤ F j) :
    F k - leftAllowance (k.val + 1) ≤ ∑ j, F j ∧
      (∑ j, F j) ≤ F k + rightAllowance (k.val + 1) := by
  let L := univ.filter (· < k)
  let U := univ.filter (k < ·)
  have hL (j : Fin m) (hj : j ∈ L) := (mem_filter.mp hj).2
  have hU (j : Fin m) (hj : j ∈ U) := (mem_filter.mp hj).2
  have he : (∑ j, F j) = F k + (∑ j ∈ L, F j) + ∑ j ∈ U, F j := by
    have hadd (j : Fin m) : F j = (if k = j then F k else 0) +
        (if j < k then F j else 0) + (if k < j then F j else 0) := by
      rcases lt_trichotomy j k with h | rfl | h
      · simp [h, h.ne', not_lt.mpr h.le]
      · simp
      · simp [h, h.ne, not_lt.mpr h.le]
    calc
      _ = _ := sum_congr rfl (fun i _ ↦ hadd i)
      _ = _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← sum_filter]; rfl
  obtain ⟨hleft, hright⟩ := rank_budgets hd k hhalf
  have hl := sum_le_sum (s := L) (fun j hj ↦ (abs_le.mp (hF j (hL j hj).ne)).1)
  have hu := sum_le_sum (s := U) (fun j hj ↦ (abs_le.mp (hF j (hU j hj).ne')).2)
  rw [sum_neg_distrib] at hl
  have hln := sum_nonpos (s := L) (fun j hj ↦ hlo j (hL j hj))
  have hup := sum_nonneg (s := U) (fun j hj ↦ hhi j (hU j hj))
  change (∑ j ∈ L, charge k j) ≤ _ at hleft
  change (∑ j ∈ U, charge k j) ≤ _ at hright
  rw [he]; constructor <;> linarith only [hleft, hright, hl, hu, hln, hup]

end
end ApproxDegOr.PairedMoments
