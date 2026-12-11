import ApproxDegOr.Rounding.ForcedRank

/-! # Binary search for the exact pair of integer roundings -/

namespace ApproxDegOr.Forced
open Finset

/-- The first component is the lower endpoint, the second counts comparisons. -/
def floorSearch (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, leftEnd, _ => (leftEnd, 0)
  | fuel + 1, leftEnd, rightEnd =>
    let mid := (leftEnd + rightEnd) / 2
    let r := if test mid then floorSearch test fuel mid rightEnd
      else floorSearch test fuel leftEnd mid
    (r.1, r.2 + 1)

theorem floorSearch_count (test : ℕ → Bool) (fuel lo hi : ℕ) :
    (floorSearch test fuel lo hi).2 = fuel := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih => simp only [floorSearch]; split <;> simp [ih]

theorem floorSearch_correct {test : ℕ → Bool} {a : ℕ} (ok : ∀ j, test j = true ↔ j ≤ a)
    (fuel lo hi : ℕ) (low : lo ≤ a) (high : a < hi) (width : hi - lo ≤ 2 ^ fuel) :
    (floorSearch test fuel lo hi).1 = a := by
  induction fuel generalizing lo hi with
  | zero => simp [floorSearch]; simp at width; omega
  | succ fuel ih =>
    rw [pow_succ] at width
    simp only [floorSearch]; split
    · rename_i yes
      exact ih _ _ ((ok _).mp yes) high (by omega)
    · rename_i no
      exact ih _ _ low (by have := mt (ok _).mpr no; omega) (by omega)

structure RoundingInfo where
  points : ℕ × ℕ
  comparisons : ℕ
  deriving Repr

/-- Binary search uses only the integer recurrence. An exact half is rounded up. -/
def roundingInfo (n d k : ℕ) : RoundingInfo :=
  if k = 0 then ⟨(0, 0), 0⟩ else if k = d then ⟨(n - 1, n - 1), 0⟩ else
    let cmp := halfCompare (n - 1) d k
    let r := floorSearch (fun j => decide (cmp (2 * j) ≠ .lt)) (Nat.log 2 n + 1) 0 n
    if cmp (2 * r.1) = .eq then ⟨(r.1, r.1), r.2 + 1⟩
    else if cmp (2 * r.1 + 1) = .lt then ⟨(r.1, r.1 + 1), r.2 + 2⟩
    else ⟨(r.1 + 1, r.1), r.2 + 2⟩

theorem roundingInfo_count (n d k : ℕ) :
    (roundingInfo n d k).comparisons ≤ Nat.log 2 n + 3 := by
  unfold roundingInfo
  dsimp only
  split_ifs <;> simp [floorSearch_count]

private lemma half_lt {n d k m : ℕ} (hn : 1 < n) (hk : 0 < k) (hd : k < d) :
    halfCompare (n - 1) d k m = .lt ↔ sNode n d k < (m : ℝ) / 2 := by
  rw [halfCompare_correct hn hk hd]
  split_ifs <;> simp_all

private lemma half_eq {n d k m : ℕ} (hn : 1 < n) (hk : 0 < k) (hd : k < d) :
    halfCompare (n - 1) d k m = .eq ↔ sNode n d k = (m : ℝ) / 2 := by
  rw [halfCompare_correct hn hk hd]
  split_ifs <;> simp_all
  linarith

private lemma round_low {x : ℝ} {a : ℕ} (lo : (a : ℝ) ≤ x) (hi : x < a + 1 / 2) :
    (round x).toNat = a := by
  have e : ⌊x + 1 / 2⌋ = (a : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [round_eq, e]; simp

private lemma round_high {x : ℝ} {a : ℕ} (lo : (a : ℝ) + 1 / 2 ≤ x) (hi : x < a + 1) :
    (round x).toNat = a + 1 := by
  have e : ⌊x + 1 / 2⌋ = ((a + 1 : ℕ) : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [round_eq, e]; simp

theorem roundingInfo_correct {n d k : ℕ} (hn : 1 < n) (hd : 1 ≤ d) (hk : k ≤ d) :
    let p := (roundingInfo n d k).points
    p.1 = tNode n d k ∧
      ((p.1 = ⌊sNode n d k⌋₊ ∧ p.2 = ⌈sNode n d k⌉₊) ∨
       (p.1 = ⌈sNode n d k⌉₊ ∧ p.2 = ⌊sNode n d k⌋₊)) := by
  by_cases zero : k = 0
  · subst k; simp [roundingInfo, tNode_zero, sNode_zero]
  by_cases last : k = d
  · subst k
    have ne : d ≠ 0 := by omega
    have e : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simp [roundingInfo, ne, tNode_last n d hd (by omega), sNode_last n d hd, e]
  have k0 : 0 < k := by omega
  have kd : k < d := by omega
  let x := sNode n d k
  let a := ⌊x⌋₊
  have hp : 0 < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hx := sNode_nonneg n d hp k
  have ha : (a : ℝ) ≤ x := Nat.floor_le hx
  have hb : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  have high : a < n := by
    have b := sNode_le n d hp k
    change x ≤ _ at b
    exact_mod_cast (show (a : ℝ) < n by linarith)
  have test (j : ℕ) : decide (halfCompare (n - 1) d k (2 * j) ≠ .lt) = true ↔ j ≤ a := by
    change decide (halfCompare (n - 1) d k (2 * j) ≠ .lt) = true ↔ j ≤ ⌊x⌋₊
    rw [decide_eq_true_eq, Nat.le_floor_iff hx, ne_eq, half_lt hn k0 kd]
    push_cast; change (¬ x < _) ↔ _ ≤ x
    rw [show 2 * (j : ℝ) / 2 = j by ring, not_lt]
  have search := floorSearch_correct test (Nat.log 2 n + 1) 0 n (Nat.zero_le _) high
    (by simpa using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  have integral : halfCompare (n - 1) d k (2 * a) = .eq ↔ x = a := by
    rw [half_eq hn k0 kd]; push_cast; rw [show 2 * (a : ℝ) / 2 = a by ring]
  have lower : halfCompare (n - 1) d k (2 * a + 1) = .lt ↔ x < (a : ℝ) + 1 / 2 := by
    rw [half_lt hn k0 kd]; push_cast; rw [show (2 * (a : ℝ) + 1) / 2 = a + 1 / 2 by ring]
  dsimp only
  simp only [roundingInfo, if_neg zero, if_neg last, search, integral, lower]
  by_cases e : x = (a : ℝ)
  · have ceil : ⌈x⌉₊ = a := by rw [e, Nat.ceil_natCast]
    have rd := round_low ha (show x < (a : ℝ) + 1 / 2 by linarith)
    change _ = (round x).toNat ∧ ((_ = a ∧ _ = ⌈x⌉₊) ∨ (_ = ⌈x⌉₊ ∧ _ = a))
    simp only [if_pos e, ceil, rd, and_self, or_self]
  · have ceil : ⌈x⌉₊ = a + 1 := by
      apply (Nat.ceil_eq_iff (by omega : a + 1 ≠ 0)).mpr
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      exact ⟨lt_of_le_of_ne ha (Ne.symm e), hb.le⟩
    change _ = (round x).toNat ∧ ((_ = a ∧ _ = ⌈x⌉₊) ∨ (_ = ⌈x⌉₊ ∧ _ = a))
    by_cases low : x < (a : ℝ) + 1 / 2
    · simp only [if_neg e, if_pos low, ceil, round_low ha low]; simp
    · simp only [if_neg e, if_neg low, ceil, round_high (le_of_not_gt low) hb]; simp

/-- The two integers for each index are computed once and then read from an array. -/
def integerCells (n d : ℕ) : Cells :=
  let table := Array.ofFn fun k : Fin (d + 1) => (roundingInfo n d k).points
  ⟨fun k => (table[k]?.getD (0, 0)).1, fun k => (table[k]?.getD (0, 0)).2⟩

theorem integerCells_valid {n d : ℕ} (hn : 1 < n) (hd : 1 ≤ d) :
    (integerCells n d).Valid n d := by
  constructor <;> intro k hk
  · simpa [integerCells, Array.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hk :
      k < (Array.ofFn fun j : Fin (d + 1) => (roundingInfo n d j).points).size)]
      using (roundingInfo_correct hn hd hk).1
  · simpa [integerCells, Array.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hk :
      k < (Array.ofFn fun j : Fin (d + 1) => (roundingInfo n d j).points).size)]
      using (roundingInfo_correct hn hd hk).2

end ApproxDegOr.Forced
