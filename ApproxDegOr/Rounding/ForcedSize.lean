import ApproxDegOr.Rounding.ForcedCoefficients
import ApproxDegOr.Rounding.ForcedInit

/-! # Sizes of the integer recurrence and of the reduced rational scores -/

namespace ApproxDegOr.Forced
open Finset

/-- Both entries of the reduced fraction fit within B in absolute value. -/
def Fits (B : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

lemma Fits.mono {a b : ℕ} {q : ℚ} (h : Fits a q) (ab : a ≤ b) : Fits b q :=
  ⟨h.1.trans ab, h.2.trans ab⟩

lemma fits_fraction {B : ℕ} {p q : ℤ} (hn : q ≠ 0)
    (hp : p.natAbs ≤ B) (hq : q.natAbs ≤ B) : Fits B ((p : ℚ) / q) := by
  obtain ⟨a, num, den⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den p hn
  have an : a ≠ 0 := by intro zero; apply hn; rw [den, zero, zero_mul]
  have pos : 0 < a.natAbs := Int.natAbs_pos.mpr an
  have n := congrArg Int.natAbs num
  have d := congrArg Int.natAbs den
  rw [Int.natAbs_mul] at n
  rw [Int.natAbs_mul, Int.natAbs_natCast] at d
  exact ⟨(Nat.le_mul_of_pos_left _ pos).trans (n ▸ hp),
    (Nat.le_mul_of_pos_left _ pos).trans (d ▸ hq)⟩

lemma fits_mul {a b : ℕ} {p q : ℚ} (hp : Fits a p) (hq : Fits b q) :
    Fits (a * b) (p * q) := by
  let u := p.num * q.num
  let v : ℤ := p.den * q.den
  have eq : p * q = (u : ℚ) / v := by
    dsimp [u, v]; push_cast; rw [← div_mul_div_comm, p.num_div_den, q.num_div_den]
  rw [eq]
  apply fits_fraction (by dsimp [v]; positivity)
  · simpa [u, Int.natAbs_mul] using Nat.mul_le_mul hp.1 hq.1
  · simpa [v, Int.natAbs_mul] using Nat.mul_le_mul hp.2 hq.2

lemma fits_add {a b : ℕ} {p q : ℚ} (hp : Fits a p) (hq : Fits b q) :
    Fits (2 * (a * b)) (p + q) := by
  let u : ℤ := p.num * q.den + q.num * p.den
  let v : ℤ := p.den * q.den
  have eq : p + q = (u : ℚ) / v := by
    rw [Rat.add_num_den, Rat.divInt_eq_div]; dsimp [u, v]; push_cast; ring
  rw [eq]
  apply fits_fraction (by dsimp [v]; positivity)
  · apply (Int.natAbs_add_le ..).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul hp.1 hq.2, Nat.mul_le_mul hq.1 hp.2]
  · dsimp [v]; rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    nlinarith [Nat.mul_le_mul hp.2 hq.2]

lemma fits_inv {b : ℕ} {q : ℚ} (h : Fits b q) : Fits b q⁻¹ := by
  by_cases zero : q = 0
  · simpa [zero] using h
  · have nz : q.num ≠ 0 := fun e => zero (Rat.zero_of_num_zero e)
    have ex : q⁻¹ = ((q.den : ℤ) : ℚ) / q.num := by
      nth_rw 1 [← q.num_div_den]; simp [inv_div]
    rw [ex]; exact fits_fraction nz (by simpa using h.2) h.1

private lemma fits_abs {b : ℕ} {q : ℚ} (h : Fits b q) : Fits b |q| := by
  rcases abs_choice q with e|e
  · rwa [e]
  · simpa [e, Fits] using h

private lemma fits_prod {s : Finset ℕ} {f : ℕ → ℚ} {b : ℕ} (h : ∀ j ∈ s, Fits b (f j)) :
    Fits (b ^ s.card) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | @insert j s out ih =>
    rw [card_insert_of_notMem out, prod_insert out, pow_succ']
    exact fits_mul (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma fits_sum {s : Finset ℕ} {f : ℕ → ℚ} {b : ℕ} (h : ∀ j ∈ s, Fits b (f j)) :
    Fits ((2 * b) ^ s.card) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | @insert j s out ih =>
    rw [card_insert_of_notMem out, sum_insert out, pow_succ', mul_assoc]
    exact fits_add (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma fits_diff {a b n : ℕ} (ha : a < n) (hb : b < n) : Fits n ((a : ℚ) - b) := by
  have e : (a : ℚ) - b = (((a : ℤ) - b : ℤ) : ℚ) := by push_cast; rfl
  rw [e]; simp only [Fits, Rat.num_intCast, Rat.den_intCast]
  omega

theorem weights_fit {n d : ℕ} {t : ℕ → ℕ} (hn : 0 < n) (grid : ∀ i ≤ d, t i < n)
    {j : ℕ} (hj : j ≤ d) : Fits (n ^ (d + 1)) (weights d t j) := by
  apply fits_abs
  apply (fits_prod (fun i (hi : i ∈ (range (d + 1)).erase j) =>
    fits_inv (fits_diff (grid j hj)
      (grid i (by have := mem_range.mp (mem_erase.mp hi).2; omega))))).mono
  exact Nat.pow_le_pow_right hn ((card_le_card (erase_subset ..)).trans (le_of_eq (card_range ..)))

/-- A bound uniform over all intermediate supports. Its logarithm is O(d² log(n+1)). -/
def scoreBound (n d : ℕ) := (2 * n) * (2 * (n ^ (d + 1) * n)) ^ (d + 1)

theorem score_fits {n d k u : ℕ} {t : ℕ → ℕ} (hn : 0 < n) (grid : ∀ i ≤ d, t i < n)
    (hu : u < n) (hk : k ≤ d) (adj : ∀ i < d, t i < t (i + 1))
    (away : ∀ j ∈ nodes d, (u : ℝ) ≠ t j) {q : ℚ}
    (hq : (q : ℝ) = score d k (fun i => (t i : ℝ)) u) : Fits (scoreBound n d) q := by
  let J := (nodes d).filter (fun j => Odd (j + k))
  let f := fun j => weights d t j / ((u : ℚ) - t j)
  have ra (i : ℕ) (hi : i < d) : (t i : ℝ) < t (i + 1) := by exact_mod_cast adj i hi
  have eq : q = 2 * ((u : ℚ) - t k) * ∑ j ∈ J, f j := by
    apply Rat.cast_injective (α := ℝ)
    rw [hq, score_eq_bary ra hk away]; simp [baryScore, J, f, weights_cast]
  rw [eq]
  apply fits_mul (fits_mul (by unfold Fits; decide : Fits 2 2) (fits_diff hu (grid k hk)))
  have terms (j : ℕ) (hj : j ∈ J) : Fits (n ^ (d + 1) * n) (f j) := by
    have jd : j ≤ d := by have := mem_range.mp (mem_filter.mp hj).1; omega
    rw [show f j = weights d t j * ((u : ℚ) - t j)⁻¹ by simp [f, div_eq_mul_inv]]
    exact fits_mul (weights_fit hn grid jd) (fits_inv (fits_diff hu (grid j jd)))
  apply (fits_sum terms).mono
  apply Nat.pow_le_pow_right (by positivity)
  exact (card_le_card (filter_subset ..)).trans (le_of_eq (card_range ..))

theorem row_fits {n d : ℕ} {c : Cells} (hc : c.Valid n d) (hd : 1 ≤ d)
    (h : d ^ 2 ≤ n - 1) {rows : List Row} (sub : indices rows ⊆ c.active d)
    (ok : Consistent c d rows) {r : Row} (mem : r ∈ rows) : Fits (scoreBound n d) r.2 := by
  have hn := size_nat hd h
  have hr := index_mem mem
  have idx := (active_index sub hr).2.1.le
  apply score_fits (t := c.atSet (indices rows)) (by omega : 0 < n)
    (fun i hi => hc.grid (by omega) hi (c.at_mem _ _)) (hc.grid (by omega) idx (Or.inr rfl)) idx
    (fun i hi => hc.ordered hd h (Nat.lt_succ_self i) hi (c.at_mem _ _) (c.at_mem _ _))
    (other_away hc hd h sub hr) (ok r mem)

/-- The integer recurrence also has polynomial bit length. The bound includes both
entries of the state and uses only the recurrence and the triangle inequality. -/
theorem rank_size (N m r : ℕ) (hm : m ≤ 2 * N) :
    (rankState N m r).prev.natAbs ≤ (1 + 2 * N + N ^ 2) ^ r ∧
    (rankState N m r).curr.natAbs ≤ (1 + 2 * N + N ^ 2) ^ r := by
  induction r with
  | zero => simp [rankState]
  | succ r ih =>
    let s := rankState N m r
    let B := (1 + 2 * N + N ^ 2) ^ r
    have a : s.prev.natAbs ≤ B := ih.1
    have b : s.curr.natAbs ≤ B := ih.2
    have hgap : ((N : ℤ) - m).natAbs ≤ N := by omega
    change s.curr.natAbs ≤ _ ∧ (2 * ((N : ℤ) - m) * s.curr - (N : ℤ) ^ 2 * s.prev).natAbs ≤ _
    rw [pow_succ]
    constructor
    · exact b.trans (Nat.le_mul_of_pos_right B (by positivity))
    · apply (Int.natAbs_sub_le ..).trans
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have e := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hgap) b
      have g := Nat.mul_le_mul_left (N ^ 2) a
      change 2 * ((N : ℤ) - m).natAbs * s.curr.natAbs + N ^ 2 * s.prev.natAbs
        ≤ B * (1 + 2 * N + N ^ 2)
      nlinarith

end ApproxDegOr.Forced
