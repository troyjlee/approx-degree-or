import ApproxDegOr.Rounding.ForcedInit
import ApproxDegOr.Rounding.ForcedCoefficients

/-! # Computing the exact minimax approximation of OR from n and d -/

namespace ApproxDegOr.Forced
open Finset Polynomial

structure Solution where
  nodes : Array ℕ
  changes : List ℕ
  visits : ℕ
  polynomial : PolynomialOutput
  deriving Repr

def lookupNode (a : Array ℕ) (k : ℕ) : ℕ := a[k]?.getD 0

/-- Exact rational output, with coefficients in increasing powers of z. -/
def solve (n d : ℕ) : Solution :=
  let c := integerCells n d
  let r := outcome c d
  let remaining := indices r.remaining
  let a := Array.ofFn fun j : Fin (d + 1) => c.atSet remaining j
  ⟨a, r.changes, r.visits, fromNodes n d (lookupNode a)⟩

lemma solve_nodes (n d : ℕ) :
    lookupNode (solve n d).nodes = support (integerCells n d) d := by
  funext k
  by_cases bound : k < d + 1
  · have hk : k < (solve n d).nodes.size := by simpa [solve] using bound
    rw [lookupNode, Array.getElem?_eq_getElem hk]; simp [solve, support]
  · have outside : (solve n d).nodes.size ≤ k := by simpa [solve] using Nat.le_of_not_gt bound
    rw [lookupNode, Array.getElem?_eq_none outside]
    simp [support, Cells.atSet, integerCells, Array.getElem?_eq_none (show
      (Array.ofFn fun j : Fin (d + 1) => (roundingInfo n d j).points).size ≤ k
        by simpa using Nat.le_of_not_gt bound)]

/-- From integer inputs to rational coefficients and the exact error, throughout the
range of Theorem 1. Uniqueness is among all real univariate polynomials of degree at most d. -/
theorem solve_correct {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let s := solve n d
    let g := asPoly s.polynomial.coefficients
    let e := (s.polynomial.error : ℝ)
    orMinimaxError n d = e ∧ g.natDegree ≤ d ∧
      (∀ z ∈ range (n + 1), |ORu n z - g.eval (z : ℝ)| ≤ e) ∧
      (∀ q : ℝ[X], q.natDegree ≤ d →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ e) → q = g) ∧
      s.changes.length ≤ d - 1 ∧ s.visits ≤ 2 * (d - 1) ^ 2 := by
  dsimp only
  let c := integerCells n d
  have hn := size_nat hd h
  have hc : c.Valid n d := integerCells_valid (by omega) hd
  have adj (i : ℕ) (hi : i < d) : support c d i < support c d (i + 1) :=
    hc.ordered hd h (Nat.lt_succ_self i) hi (c.at_mem _ _) (c.at_mem _ _)
  have below (i : ℕ) (hi : i ≤ d) : support c d i < n := hc.grid (by omega) hi (c.at_mem _ _)
  have poly : (solve n d).polynomial = fromNodes n d (support c d) :=
    congrArg (fromNodes n d) (solve_nodes n d)
  rw [poly, (fromNodes_correct adj below).1, (fromNodes_correct adj below).2]
  exact optimal_from_cells hc hd h

/-- The returned nodes are strictly ordered with the prescribed endpoints. -/
theorem solve_endpoints {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    t 0 = 0 ∧ t d = n - 1 ∧ ∀ i < d, t i < t (i + 1) := by
  dsimp only; rw [solve_nodes]
  let c := integerCells n d
  have hn := size_nat hd h
  have hc : c.Valid n d := integerCells_valid (by omega) hd
  have ends := hc.ends hd (by omega)
  exact ⟨ends.1 _ (c.at_mem _ _), ends.2 _ (c.at_mem _ _),
    fun i hi => hc.ordered hd h (Nat.lt_succ_self i) hi (c.at_mem _ _) (c.at_mem _ _)⟩

/-- The returned nodes give an alternating certificate bounded on the entire integer grid. -/
theorem solve_certificate {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := lookupNode (solve n d).nodes
    FloorCeilRounding n d t ∧ ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1 := by
  let c := integerCells n d
  have hn := size_nat hd h
  have hc : c.Valid n d := integerCells_valid (by omega) hd
  obtain ⟨f, w⟩ := exists_witness hc hd h
  have ends := solve_endpoints hd h
  dsimp only at ends ⊢
  rw [solve_nodes] at ends ⊢
  refine ⟨⟨ends.1, by rw [ends.2.1]; omega, ends.2.2,?_⟩,?_⟩
  · intro j _ hj
    have pos := sNode_nonneg n d (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))) j
    obtain a|b := (hc.choices hj.le).mp (c.at_mem (indices (outcome c d).remaining) j)
    · exact Or.inl ((congrArg Nat.cast a).trans (Int.natCast_floor_eq_floor pos))
    · exact Or.inr ((congrArg Nat.cast b).trans (Int.natCast_ceil_eq_ceil pos))
  · rw [(witness_output hc hd h w).1]; exact w.grid

/-- Each reported exchange is forced in every certifying floor/ceiling rounding. -/
theorem solve_forced {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {t : ℕ → ℕ}
    (ht : FloorCeilRounding n d t) (grid : ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1)
    {j : ℕ} (hj : j ∈ (solve n d).changes) :
    let f := DP d (fun i => (t i : ℝ))
    (f.eval ((integerCells n d).near j : ℝ) ≠ signAt d j) ∧
      f.eval ((integerCells n d).other j : ℝ) = signAt d j := by
  have hn := size_nat hd h
  have hc := integerCells_valid (n := n) (by omega) hd
  exact (witness_output hc hd h (witness_of_support hc hd h ht grid)).2 j hj

private lemma remaining_iff (c : Cells) (fuel j : ℕ) (rows : List Row) :
    j ∈ indices (run c fuel rows).remaining ↔
      j ∈ indices rows ∧ j ∉ (run c fuel rows).changes := by
  induction fuel generalizing rows with
  | zero => simp [run]
  | succ fuel ih =>
    rw [run]; split
    · simp
    · rename_i p _; split
      · simp only [ih, update_indices, mem_erase, List.mem_cons, not_or]; tauto
      · simp

/-- The list of exchanges identifies exactly the initial nodes missing their
prescribed level in the final certificate. -/
theorem changed_iff {n d j : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (hj : j ≤ d) :
    let t := lookupNode (solve n d).nodes
    j ∈ (solve n d).changes ↔
      (DP d (fun i => (t i : ℝ))).eval ((integerCells n d).near j : ℝ) ≠ signAt d j := by
  dsimp only
  let c := integerCells n d
  have hn := size_nat hd h
  have hc : c.Valid n d := integerCells_valid (by omega) hd
  obtain ⟨cert, grid⟩ := solve_certificate hd h
  constructor
  · exact fun mem => (solve_forced hd h cert grid mem).1
  · intro miss; by_contra no
    have relation := remaining_iff c (d - 1) j (initialRows d c)
    rw [initial_indices] at relation
    change j ∈ indices (outcome c d).remaining ↔
      j ∈ c.active d ∧ j ∉ (solve n d).changes at relation
    have keep : j ∈ indices (outcome c d).remaining ↔ j ∈ c.active d := by tauto
    have fixed : support c d j = c.near j := by
      simpa only [support, Cells.atSet, keep] using hc.start hd (by omega) hj
    have radj (i : ℕ) (hi : i < d) :
        (lookupNode (solve n d).nodes i : ℝ) < lookupNode (solve n d).nodes (i + 1) := by
      exact_mod_cast cert.2.2.1 i hi
    have contact := DP_eval_node (injOn_of_adj radj) hj
    rw [solve_nodes] at contact miss
    change support (integerCells n d) d j = (integerCells n d).near j at fixed
    exact miss (by simpa only [fixed] using contact)

/-- At degree zero the two OR values determine the unique best constant. -/
theorem solve_zero {n : ℕ} (hn : 0 < n) :
    (solve n 0).polynomial = ⟨[0], 1⟩ ∧ orMinimaxError n 0 = 1 ∧
      ∀ q : ℝ[X], q.natDegree ≤ 0 →
        (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ 1) → q = 0 := by
  have output : (solve n 0).polynomial = ⟨[0], 1⟩ := by
    simp [solve, fromNodes, expand, weights, rationalWeight, linearFactor, scale, coeffAdd, horner]
    norm_num
  have ends {a : ℝ} {q : ℝ[X]} (deg : q.natDegree ≤ 0)
      (bound : ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ a) :
      -1 - q.coeff 0 ≥ -a ∧ 1 - q.coeff 0 ≤ a := by
    have u := bound 0 (by simp)
    have v := bound n (by simp)
    rw [q.eq_C_of_natDegree_le_zero deg] at u v
    simp only [ORu, if_neg hn.ne, Nat.cast_zero, eval_C] at u v
    exact ⟨(abs_le.mp u).1, (abs_le.mp v).2⟩
  refine ⟨output,?_,?_⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨0, by simp,?_⟩,?_⟩
    · intro z _; simp [ORu]; split <;> norm_num
    · rintro a ⟨q, deg, b⟩; obtain ⟨u, v⟩ := ends deg b; linarith
  · intro q deg b
    obtain ⟨u, v⟩ := ends deg b
    have hq : q.coeff 0 = 0 := by linarith
    rw [q.eq_C_of_natDegree_le_zero deg, hq, map_zero]

/-- Kernel-checked execution of the worked example. -/
theorem example_ninety :
    (solve 90 5).nodes.toList = [0, 9, 31, 58, 80, 89] ∧
      (solve 90 5).changes = [1, 4] ∧ (solve 90 5).polynomial.error = 2015761 / 2635825 := by
  decide +kernel

end ApproxDegOr.Forced
