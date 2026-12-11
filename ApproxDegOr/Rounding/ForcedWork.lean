import ApproxDegOr.Rounding.ForcedAlgorithm
import ApproxDegOr.Rounding.ForcedExpansionSize

/-! # Counting the iterations of the construction -/

namespace ApproxDegOr.Forced
open Finset

def comparisons (n d : ℕ) := ∑ k ∈ range (d + 1), (roundingInfo n d k).comparisons

theorem comparisons_le (n d : ℕ) :
    comparisons n d ≤ (d + 1) * (Nat.log 2 n + 3) := by
  unfold comparisons
  exact (sum_le_sum (fun k (_ : k ∈ range (d + 1)) => roundingInfo_count n d k)).trans_eq (by simp)

private def weightTerms (d : ℕ) := ∑ j ∈ range (d + 1), ((range (d + 1)).erase j).card
private def scoreTerms (c : Cells) (d : ℕ) :=
  ∑ k ∈ c.active d, ((range (d + 1)).filter (fun j => Odd (j + k))).card

private def expansionTerms (t : ℕ → ℕ) (d : ℕ) :=
  ∑ r ∈ range (d + 1),
    ((expand t (weights d t) r).1.length + (expand t (weights d t) r).2.length + 1)

/-- Arithmetic work in units of bounded-cost scalar loop bodies. The two weight tables,
initial score sums, exchange rows, coefficient lists, and final normalization are counted.
An iteration over a coefficient position can do a fixed number of rational operations. -/
def rationalWork (c : Cells) (d : ℕ) :=
  2 * weightTerms d + scoreTerms c d + (outcome c d).visits +
    expansionTerms (support c d) d + (d + 2)

theorem rationalWork_le (c : Cells) (d : ℕ) : rationalWork c d ≤ 9 * (d + 1) ^ 2 := by
  let m := d + 1
  have card (s : Finset ℕ) (sub : s ⊆ range (d + 1)) : s.card ≤ m :=
    (card_le_card sub).trans_eq (card_range ..)
  have wt : weightTerms d ≤ m * m :=
    (sum_le_sum (fun j (_ : j ∈ range (d + 1)) => card _ (erase_subset j _))).trans_eq (by simp [m])
  have active : (c.active d).card ≤ m := by
    apply card; intro k hk
    exact mem_range.mpr (by have := (mem_Ico.mp (mem_filter.mp hk).1).2; omega)
  have sc : scoreTerms c d ≤ m * m := by
    apply (sum_le_sum (fun k (_ : k ∈ c.active d) => card _ (filter_subset ..))).trans
    simpa using Nat.mul_le_mul_right m active
  have vis := (run_cost c (d - 1) (initialRows d c)).2
  change (outcome c d).visits ≤ _ at vis
  have dv : d - 1 ≤ m := by dsimp [m]; omega
  have v := vis.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 dv) ((initial_length c d).trans dv))
  have ex (t : ℕ → ℕ) : expansionTerms t d ≤ m * (2 * m) := by
    unfold expansionTerms
    calc
      _ ≤ ∑ _r ∈ range (d + 1), 2 * m := by
        apply sum_le_sum; intro r hr
        rw [(expand_lengths ..).1, (expand_lengths ..).2]
        have := mem_range.mp hr
        dsimp [m]; omega
      _ = _ := by simp [m]
  unfold rationalWork; specialize ex (support c d)
  change _ ≤ 9 * m ^ 2
  have small : d + 2 ≤ 2 * m := by dsimp [m]; omega
  have pos : 1 ≤ m := by dsimp [m]; omega
  nlinarith [Nat.mul_le_mul_left m pos]

/-- Each half-grid comparison makes at most d-1 recurrence steps, so this count
also covers the comparisons at 0 or the right endpoint which return immediately. -/
def arithmeticWork (n d : ℕ) :=
  d * comparisons n d + rationalWork (integerCells n d) d

theorem arithmeticWork_le (n d : ℕ) :
    arithmeticWork n d ≤ (d + 1) ^ 2 * (Nat.log 2 n + 12) := by
  have a := Nat.mul_le_mul (Nat.le_succ d) (comparisons_le n d)
  have b := rationalWork_le (integerCells n d) d
  unfold arithmeticWork
  nlinarith

/-- The actual error and output coefficients have polynomial bit length. -/
theorem solve_output_fits {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    Fits (outputBound n d) (solve n d).polynomial.error ∧
      ∀ q ∈ (solve n d).polynomial.coefficients, Fits (outputBound n d) q := by
  let c := integerCells n d
  have hn := size_nat hd h
  have hc : c.Valid n d := integerCells_valid (by omega) hd
  have poly : (solve n d).polynomial = fromNodes n d (support c d) :=
    congrArg (fromNodes n d) (solve_nodes n d)
  rw [poly]
  exact output_fits (by omega) (fun _ hi => hc.grid (by omega) hi (c.at_mem _ _))

end ApproxDegOr.Forced
