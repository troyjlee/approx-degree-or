import ApproxDegOr.Rounding.ForcedLoop

/-! # Correctness, forced choices, and the unique minimax polynomial -/

namespace ApproxDegOr.Forced
open Finset Polynomial
noncomputable section

variable {n d : ℕ} {c : Cells} {f : ℝ[X]}

lemma index_mem {r : Row} {rows : List Row} (hr : r ∈ rows) : r.1 ∈ indices rows :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem run_spec (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (w : Witness c n d f)
    (fuel : ℕ) (rows : List Row) (hI : indices rows ⊆ c.active d)
    (budget : (indices rows).card ≤ fuel) (ok : Consistent c d rows)
    (fixed : Fixed c d (indices rows) f) :
    DP d (c.realAt (indices (run c fuel rows).remaining)) = f ∧
    ∀ p ∈ (run c fuel rows).changes,
      f.eval (c.near p : ℝ) ≠ signAt d p ∧ f.eval (c.other p : ℝ) = signAt d p := by
  induction fuel generalizing rows with
  | zero =>
    have empty : indices rows = ∅ := card_eq_zero.mp (by omega)
    refine ⟨(decision hc hd h hI w fixed).2 ?_, by simp [run]⟩
    simp [empty]
  | succ fuel ih =>
    rw [run]; split
    · rename_i eq
      have empty : rows = [] := List.argmax_eq_none.mp eq
      refine ⟨(decision hc hd h hI w fixed).2 ?_, by simp⟩
      simp [empty, indices]
    · rename_i p eq
      have mem : p ∈ rows.argmax Prod.snd := eq
      have hp := List.argmax_mem mem
      have ip := index_mem hp
      have maxScore (j : ℕ) (hj : j ∈ indices rows) :
          score d j (c.realAt (indices rows)) (c.other j) ≤
            score d p.1 (c.realAt (indices rows)) (c.other p.1) := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
        rw [← ok p hp,← ok r hr]
        exact_mod_cast (List.le_of_mem_argmax hr mem : r.2 ≤ p.2)
      obtain ⟨go, stop⟩ := decision hc hd h hI w fixed
      split
      · rename_i pos
        have realpos : 0 < score d p.1 (c.realAt (indices rows)) (c.other p.1) := by
          rw [← ok p hp]; exact_mod_cast pos
        have forced := go p.1 ip maxScore realpos
        have sub := update_indices c p rows
        have fixed' : Fixed c d (indices (updateRows c p rows)) f := by
          rw [sub]; intro j jd hj
          by_cases e : j = p.1
          · subst j; simpa [Cells.realAt, Cells.atSet] using forced.2
          · have ji : j ∉ indices rows := fun mem => hj (mem_erase.mpr ⟨e, mem⟩)
            simpa [Cells.realAt, Cells.atSet, ji, e] using fixed j jd ji
        have smaller : (indices (updateRows c p rows)).card ≤ fuel := by
          rw [sub, card_erase_of_mem ip]; omega
        obtain ⟨endpoly, moves⟩ := ih (updateRows c p rows) (sub ▸ (erase_subset ..).trans hI)
          smaller (update_consistent hc hd h hI ok hp) fixed'
        refine ⟨endpoly,?_⟩
        intro j hj; rcases List.mem_cons.mp hj with e|later
        · simpa [e] using forced
        · exact moves j later
      · rename_i non
        refine ⟨stop (fun j hj => (maxScore j hj).trans ?_), by simp⟩
        rw [← ok p hp]; exact_mod_cast le_of_not_gt non

/-- The loop starts on the nearest integers and has enough fuel for every possible exchange. -/
def outcome (c : Cells) (d : ℕ) := run c (d - 1) (initialRows d c)

def support (c : Cells) (d : ℕ) := c.atSet (indices (outcome c d).remaining)

theorem witness_output (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (w : Witness c n d f) :
    DP d (fun j => (support c d j : ℝ)) = f ∧
    ∀ j ∈ (outcome c d).changes,
      f.eval (c.near j : ℝ) ≠ signAt d j ∧ f.eval (c.other j : ℝ) = signAt d j := by
  apply run_spec hc hd h w
  · rw [initial_indices]
  · rw [initial_indices]; exact (card_le_card (filter_subset ..)).trans (by rw [Nat.card_Ico])
  · exact initial_consistent hc hd h
  · rw [initial_indices]
    intro j jd hj
    have hn : 1 ≤ n := by have := size_nat hd h; omega
    have eq := hc.start hd hn jd
    rw [Cells.realAt, eq]
    rw [Cells.atSet, if_neg hj] at eq
    rcases w.contact j jd with q|q
    · exact q
    · rwa [eq] at q

lemma witness_of_support (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {t : ℕ → ℕ}
    (ht : FloorCeilRounding n d t) (hg : ∀ z < n, |(DP d (fun j => (t j : ℝ))).eval (z : ℝ)| ≤ 1) :
    Witness c n d (DP d (fun j => (t j : ℝ))) := by
  have adj : ∀ j < d, (t j : ℝ) < t (j + 1) := fun j hj => by exact_mod_cast ht.2.2.1 j hj
  have inj := injOn_of_adj adj
  refine ⟨DP_natDegree_le inj, hg,?_⟩
  intro j jd
  have node := DP_eval_node inj jd
  have hn := size_nat hd h
  have mem : c.Member j (t j) := by
    apply (hc.choices jd).mpr
    by_cases j0 : j = 0
    · subst j; simp [ht.1, sNode_zero]
    by_cases jD : j = d
    · subst j; have z := ht.2.1
      have he : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp [sNode_last n d hd, he]; omega
    rcases ht.2.2.2 j (by omega) (by omega) with H|H
    · left; simpa [Int.floor_toNat] using congrArg Int.toNat H
    · right; simpa [Int.ceil_toNat] using congrArg Int.toNat H
  rcases mem with e|e
  · left; rwa [e] at node
  · right; rwa [e] at node

lemma exists_witness (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    ∃ f, Witness c n d f := by
  have hn := size_nat hd h
  have sep : 1 ≤ sNode n d 1 := by
    rcases eq_or_lt_of_le hd with rfl|hd2
    · rw [sNode_last n 1 le_rfl]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · linarith [two_first hd2 h]
  obtain ⟨t, ht, _, hg⟩ := separated_support hd hn sep
  exact ⟨_, witness_of_support hc hd h ht hg⟩

/-- Unconditional certification and uniqueness of the symmetric minimax approximation. -/
theorem optimal_from_cells (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    let t := support c d
    let ε := 2 / (1 + BP n (nodesP d t))
    orMinimaxError n d = ε ∧ (gP n d t).natDegree ≤ d ∧
      (∀ z ∈ range (n + 1), |ORu n z - (gP n d t).eval (z : ℝ)| ≤ ε) ∧
      (∀ q : ℝ[X], q.natDegree ≤ d → (∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε) →
        q = gP n d t) ∧ (outcome c d).changes.length ≤ d - 1 ∧
      (outcome c d).visits ≤ 2 * (d - 1) ^ 2 := by
  dsimp only
  obtain ⟨f, w⟩ := exists_witness hc hd h
  obtain ⟨eq, _⟩ := witness_output hc hd h w
  have grid : ∀ z < n, |(DP d (fun j => (support c d j : ℝ))).eval (z : ℝ)| ≤ 1 := by
    rw [eq]; exact w.grid
  have hn := size_nat hd h
  have adj (i : ℕ) (hi : i < d) : support c d i < support c d (i + 1) :=
    hc.ordered hd h (Nat.lt_succ_self i) hi (c.at_mem _ _) (c.at_mem _ _)
  have below (i : ℕ) (hi : i ≤ d) : support c d i < n := hc.grid (by omega) hi (c.at_mem _ _)
  have deg := gP_natDegree_le (n := n) adj
  have err := gP_error_le adj below grid
  have mn : IsLeast {a : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ a}
      (2 / (1 + BP n (nodesP d (support c d)))) := by
    refine ⟨⟨_, deg, err⟩,?_⟩
    rintro a ⟨q, hq, b⟩
    obtain ⟨i, hi, low⟩ := (value_halves_of_certified adj below grid).1 q hq
    exact low.trans (b i hi)
  obtain ⟨len, cost⟩ := run_cost c (d - 1) (initialRows d c)
  exact ⟨mn.csInf_eq, deg, err, fun q dq b => gP_eq_of_error_le adj below grid dq b, len,
    cost.trans (by nlinarith [Nat.mul_le_mul_left (2 * (d - 1)) (initial_length c d)])⟩

end
end ApproxDegOr.Forced
