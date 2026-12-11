import ApproxDegOr.Rounding.ForcedGeometry

/-! # The two rounding choices and their ordering on the grid -/

namespace ApproxDegOr.Forced
open Finset Polynomial
noncomputable section

structure Cells where
  near : ℕ → ℕ
  other : ℕ → ℕ

structure Cells.Valid (c : Cells) (n d : ℕ) : Prop where
  nearest : ∀ k ≤ d, c.near k = tNode n d k
  pair : ∀ k ≤ d, (c.near k = ⌊sNode n d k⌋₊ ∧ c.other k = ⌈sNode n d k⌉₊) ∨
    (c.near k = ⌈sNode n d k⌉₊ ∧ c.other k = ⌊sNode n d k⌋₊)

def Cells.active (c : Cells) (d : ℕ) := (Ico 1 d).filter fun k => c.near k ≠ c.other k

/-- An active index still uses its nearest integer, an exchanged index its other integer. -/
def Cells.atSet (c : Cells) (I : Finset ℕ) (k : ℕ) := if k ∈ I then c.near k else c.other k

abbrev Cells.realAt (c : Cells) (I : Finset ℕ) (k : ℕ) : ℝ := c.atSet I k

def Cells.Member (c : Cells) (k v : ℕ) : Prop := v = c.near k ∨ v = c.other k

lemma Cells.at_mem (c : Cells) (I : Finset ℕ) (k : ℕ) : c.Member k (c.atSet I k) := by
  unfold atSet Member; split <;> simp_all

lemma Cells.erase_at (c : Cells) {I : Finset ℕ} {p : ℕ} :
    c.realAt (I.erase p) = Function.update (c.realAt I) p (c.other p : ℝ) := by
  funext j
  by_cases e : j = p
  · subst j; simp [realAt, atSet]
  · simp [realAt, atSet, e, Function.update_of_ne]

variable {n d : ℕ} {c : Cells}

lemma Cells.Valid.choices (hc : c.Valid n d) {k v : ℕ} (hk : k ≤ d) :
    c.Member k v ↔ v = ⌊sNode n d k⌋₊ ∨ v = ⌈sNode n d k⌉₊ := by
  unfold Cells.Member
  rcases hc.pair k hk with h|h
  · rw [h.1, h.2]
  · rw [h.1, h.2, or_comm]

lemma Cells.Valid.node_close (hc : c.Valid n d) (hn : 1 < n) {k v : ℕ} (hk : k ≤ d)
    (hv : c.Member k v) : |(v : ℝ) - sNode n d k| < 1 := by
  have hx := sNode_nonneg n d (sub_pos.mpr (show (1 : ℝ) < n by exact_mod_cast hn)) k
  rcases (hc.choices hk).mp hv with rfl|rfl
  · rw [abs_lt]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one (sNode n d k)]
  · rw [abs_lt]; constructor <;> linarith [Nat.le_ceil (sNode n d k), Nat.ceil_lt_add_one hx]

lemma Cells.Valid.near_close (hc : c.Valid n d) (hn : 1 < n) {k : ℕ} (hk : k ≤ d) :
    |(c.near k : ℝ) - sNode n d k| ≤ 1 / 2 := by
  rw [hc.nearest k hk]
  exact tNode_dist n d k (sNode_nonneg n d (sub_pos.mpr (by exact_mod_cast hn)) k)

lemma Cells.Valid.move_le_one (hc : c.Valid n d) {k : ℕ} (hk : k ≤ d) :
    |(c.other k : ℝ) - (c.near k : ℝ)| ≤ 1 := by
  have hi := Nat.ceil_le_floor_add_one (sNode n d k)
  have lo := Nat.floor_le_ceil (sNode n d k)
  have hi' : (⌈sNode n d k⌉₊ : ℝ) ≤ (⌊sNode n d k⌋₊ : ℝ) + 1 := by exact_mod_cast hi
  have lo' : (⌊sNode n d k⌋₊ : ℝ) ≤ (⌈sNode n d k⌉₊ : ℝ) := by exact_mod_cast lo
  rcases hc.pair k hk with H|H <;> rw [H.1, H.2, abs_le] <;> constructor <;> linarith

lemma Cells.Valid.grid (hc : c.Valid n d) (hn : 1 < n) {k v : ℕ} (hk : k ≤ d)
    (hv : c.Member k v) : v < n := by
  have a := (abs_lt.mp (hc.node_close hn hk hv)).2
  have b := sNode_le n d (sub_pos.mpr (show (1 : ℝ) < n by exact_mod_cast hn)) k
  exact_mod_cast (show (v : ℝ) < n by linarith)

lemma Cells.Valid.ends (hc : c.Valid n d) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (∀ v, c.Member 0 v → v = 0) ∧ (∀ v, c.Member d v → v = n - 1) := by
  constructor
  · intro v hv; have H := (hc.choices (Nat.zero_le d)).mp hv
    simpa [sNode_zero] using H
  · intro v hv; have H := (hc.choices (k := d) le_rfl).mp hv
    rw [sNode_last n d hd, show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by norm_cast] at H
    simpa using H

lemma Cells.Valid.ordered (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {i j u v : ℕ}
    (hij : i < j) (hj : j ≤ d) (hu : c.Member i u) (hv : c.Member j v) : u < v := by
  have hdn := size_nat hd h
  rcases eq_or_lt_of_le hd with rfl|hd2
  · have ei : i = 0 := by omega
    have ej : j = 1 := by omega
    subst i; subst j
    have ends := hc.ends (by decide) (by omega)
    rw [ends.1 _ hu, ends.2 _ hv]; omega
  · have g := PairedMoments.first_le_step (n := n) (by omega) (show i < d by omega)
    have g' := monotone_nodes hd2 h (show i + 1 ≤ j by omega) hj
    have gu := (abs_lt.mp (hc.node_close (by omega) (by omega) hu)).2
    have gv := (abs_lt.mp (hc.node_close (by omega) hj hv)).1
    exact_mod_cast (show (u : ℝ) < v by linarith [two_first hd2 h])

lemma Cells.Valid.start (hc : c.Valid n d) (hd : 1 ≤ d) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ d) :
    c.atSet (c.active d) k = c.near k := by
  unfold Cells.atSet Cells.active
  split_ifs with H
  · rfl
  · by_contra neq
    obtain ⟨hz, he⟩ := hc.ends hd hn
    have h0 : k ≠ 0 := by rintro rfl; exact neq ((hz _ (Or.inr rfl)).trans (hz _ (Or.inl rfl)).symm)
    have hD : k ≠ d := by rintro rfl; exact neq ((he _ (Or.inr rfl)).trans (he _ (Or.inl rfl)).symm)
    exact H (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, Ne.symm neq⟩)

end
end ApproxDegOr.Forced
