import ApproxDegOr.Rounding.ForcedDecision
import Mathlib.Data.List.MinMax

/-! # Exact rational exchanges with cached scores -/

namespace ApproxDegOr.Forced
open Polynomial Finset

abbrev Row := ℕ × ℚ
def indices (rows : List Row) : Finset ℕ := (rows.map Prod.fst).toFinset

def rationalWeight (d : ℕ) (c : Cells) (j : ℕ) : ℚ :=
  |∏ i ∈ (range (d + 1)).erase j, ((c.near j : ℚ) - c.near i)⁻¹|

def initialRows (d : ℕ) (c : Cells) : List Row :=
  let weights := Array.ofFn fun j : Fin (d + 1) => rationalWeight d c j
  ((List.range (d + 1)).filter (fun k => 0 < k ∧ k < d ∧ c.near k ≠ c.other k)).map fun k =>
    (k, 2 * ((c.other k : ℚ) - c.near k) * ∑ j ∈ (range (d + 1)).filter (fun j => Odd (j + k)),
      weights[j]?.getD 0 / ((c.other k : ℚ) - c.near j))

def updateRows (c : Cells) (p : Row) (rows : List Row) : List Row :=
  (rows.filter (fun r => r.1 ≠ p.1)).map fun r =>
    (r.1, (((c.other r.1 : ℚ) - c.near p.1) * r.2 - ((c.other r.1 : ℚ) - c.near r.1) * p.2) /
      ((c.other r.1 : ℚ) - c.other p.1))

structure Outcome where
  remaining : List Row
  changes : List ℕ
  visits : ℕ
  deriving Repr

/-- Rows stay in increasing original order. List.argmax keeps the first maximum.
Visits count rows examined in a maximum scan and in the following update pass. -/
def run (c : Cells) : ℕ → List Row → Outcome
  | 0, rows => ⟨rows, [], 0⟩
  | fuel + 1, rows =>
    match rows.argmax Prod.snd with
    | none => ⟨rows, [], rows.length⟩
    | some p =>
      if 0 < p.2 then
        let r := run c fuel (updateRows c p rows)
        ⟨r.remaining, p.1 :: r.changes, 2 * rows.length + r.visits⟩
      else ⟨rows, [], rows.length⟩

lemma update_indices (c : Cells) (p : Row) (rows : List Row) :
    indices (updateRows c p rows) = (indices rows).erase p.1 := by
  ext j; simp [indices, updateRows]; aesop

lemma update_length (c : Cells) (p : Row) (rows : List Row) :
    (updateRows c p rows).length ≤ rows.length := by
  simpa [updateRows] using (List.length_filter_le (fun r : Row => decide (r.1 ≠ p.1)) rows)

theorem run_cost (c : Cells) (fuel : ℕ) (rows : List Row) :
    (run c fuel rows).changes.length ≤ fuel ∧
      (run c fuel rows).visits ≤ 2 * fuel * rows.length := by
  induction fuel generalizing rows with
  | zero => simp [run]
  | succ a ih =>
    rw [run]; split
    · simp; nlinarith
    · rename_i p eq; split
      · obtain ⟨h, l⟩ := ih (updateRows c p rows)
        have m := Nat.mul_le_mul_left (2 * a) (update_length c p rows)
        simp only [List.length_cons]; constructor <;> nlinarith
      · simp; nlinarith

lemma initial_indices (c : Cells) (d : ℕ) : indices (initialRows d c) = c.active d := by
  ext k; simp [indices, initialRows, Cells.active]; omega

lemma initial_length (c : Cells) (d : ℕ) : (initialRows d c).length ≤ d - 1 := by
  have nodup : ((initialRows d c).map Prod.fst).Nodup := by
    simpa [initialRows, Function.comp_def] using (List.nodup_range (n := d + 1)).filter
      (fun k => decide (0 < k ∧ k < d ∧ c.near k ≠ c.other k))
  have card := List.toFinset_card_of_nodup nodup
  change (indices (initialRows d c)).card = _ at card
  rw [initial_indices, List.length_map] at card
  rw [← card]; exact (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Ico])

def Consistent (c : Cells) (d : ℕ) (rows : List Row) := ∀ r ∈ rows,
  (r.2 : ℝ) = score d r.1 (c.realAt (indices rows)) (c.other r.1)

variable {c : Cells} {n d : ℕ}

lemma initial_consistent (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    Consistent c d (initialRows d c) := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  obtain ⟨_, hb⟩ := List.mem_filter.mp hk
  have ha : 0 < k ∧ k < d ∧ c.near k ≠ c.other k := by simpa using hb
  have act : k ∈ c.active d := mem_filter.mpr ⟨mem_Ico.mpr ⟨ha.1, ha.2.1⟩, ha.2.2⟩
  have hn := size_nat hd h
  rw [initial_indices, score_eq_bary (adjacent hc hd h) ha.2.1.le
    (other_away hc hd h (fun _ hi => hi) act)]
  simp only [baryScore, Cells.realAt, hc.start hd (by omega) ha.2.1.le]
  push_cast
  congr 1
  apply sum_congr rfl; intro j hj
  have jd : j < d + 1 := mem_range.mp (mem_filter.mp hj).1
  rw [Array.getElem?_eq_getElem (by simpa using jd)]
  simp only [Option.getD_some, Array.getElem_ofFn]
  have eq (i : ℕ) (hi : i ≤ d) : c.atSet (c.active d) i = c.near i := hc.start hd (by omega) hi
  rw [eq j (by omega)]
  congr 1
  unfold rationalWeight Nearest.weight Lagrange.nodalWeight
  push_cast
  congr 1; apply prod_congr rfl; intro i hi
  simp only [Cells.realAt]
  rw [eq j (by omega), eq i (by have := mem_range.mp (mem_erase.mp hi).2; omega)]

lemma update_consistent (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    {rows : List Row} (hI : indices rows ⊆ c.active d) (ok : Consistent c d rows)
    {p : Row} (hp : p ∈ rows) : Consistent c d (updateRows c p rows) := by
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  obtain ⟨hr, ne⟩ := List.mem_filter.mp hr
  have ne : r.1 ≠ p.1 := by simpa using ne
  have rp : r.1 ∈ indices rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have pp : p.1 ∈ indices rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have pa := active_index hI pp
  have ra := active_index hI rp
  have away := other_away hc hd h hI pp
  have xx : (c.other r.1 : ℝ) ≠ c.other p.1 := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ne_of_lt (by exact_mod_cast hc.ordered hd h lt pa.2.1.le (Or.inr rfl) (Or.inr rfl))
    · exact ne_of_gt (by exact_mod_cast hc.ordered hd h lt ra.2.1.le (Or.inr rfl) (Or.inr rfl))
  rw [update_indices, c.erase_at]
  have adj' := adjacent (I := (indices rows).erase p.1) hc hd h
  rw [c.erase_at] at adj'
  rw [score_update (adjacent hc hd h) pa.2.1.le ra.2.1.le ne adj' (fun j hj _ => away j hj)
    (other_away hc hd h hI rp) xx]
  push_cast
  rw [ok p hp, ok r hr]
  simp [Cells.realAt, Cells.atSet, rp, pp]

end ApproxDegOr.Forced
