import ApproxDegOr.Rounding.ForcedWork
import Mathlib.Data.Nat.Size

/-! # A common binary length bound for scores, recurrence entries and output -/

namespace ApproxDegOr.Forced

private def AtMost (b e v : ℕ) := v ≤ b ^ e

private lemma AtMost.mul {b e f x y : ℕ} (h : AtMost b e x) (g : AtMost b f y) :
    AtMost b (e + f) (x * y) := by
  unfold AtMost at *; rw [pow_add]; exact Nat.mul_le_mul h g

private lemma AtMost.pow {b e x : ℕ} (h : AtMost b e x) (m : ℕ) :
    AtMost b (e * m) (x ^ m) := by
  unfold AtMost at *; rw [pow_mul]; exact Nat.pow_le_pow_left h m

private lemma AtMost.widen {b e f x : ℕ} (h : AtMost b e x) (pos : 0 < b) (ef : e ≤ f) :
    AtMost b f x := h.trans (Nat.pow_le_pow_right pos ef)

private lemma AtMost.add {b e x y : ℕ} (h : AtMost b e x) (g : AtMost b e y) (hb : 2 ≤ b) :
    AtMost b (e + 1) (x + y) := by
  unfold AtMost at *; rw [pow_succ]
  have := Nat.mul_le_mul_left (b ^ e) hb; omega

/-- A common bound on the number of bits for a numerator magnitude or denominator. -/
def bitBound (n d : ℕ) := 10 * (d + 2) ^ 2 * (Nat.log 2 n + 1) + 1

private lemma bound_size {n d x : ℕ} (h : AtMost (n + 1) (10 * (d + 2) ^ 2) x) :
    x.size ≤ bitBound n d := by
  let r := 10 * (d + 2) ^ 2
  let L := Nat.log 2 n + 1
  have step : n + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have eq : (2 ^ L) ^ r = 2 ^ (r * L) := by rw [← pow_mul, Nat.mul_comm L r]
  have lim := h.trans ((Nat.pow_le_pow_left step r).trans_eq eq)
  apply Nat.size_le.mpr
  change x < 2 ^ (r * L + 1)
  rw [pow_succ]; have : 0 < 2 ^ (r * L) := by positivity
  omega

private theorem heights {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    AtMost (n + 1) (10 * (d + 2) ^ 2) (scoreBound n d) ∧
    AtMost (n + 1) (10 * (d + 2) ^ 2) (outputBound n d) := by
  let b := n + 1
  let m := d + 1
  have dn := size_nat hd h
  have pos : 0 < b := by dsimp [b]; omega
  have two : 2 ≤ b := by dsimp [b]; omega
  have n1 : AtMost b 1 n := by simp [AtMost, b]
  have m1 : AtMost b 1 m := by simpa [AtMost, b, m] using dn.le
  have t1 : AtMost b 1 2 := by simpa [AtMost] using two
  have W : AtMost b m (n ^ m) := by simpa using n1.pow m
  have K := W.pow m
  let E := 1 + (m + m * m) + m
  have large : AtMost b E (m * (n ^ m * (n ^ m) ^ m) * n ^ m) := (m1.mul (W.mul K)).mul W
  have k' := K.widen pos (show m * m ≤ E by dsimp [E]; omega)
  have M : AtMost b (E + 1) (expansionBound n d) := k'.add large two
  have base : AtMost b 1 b := by simp [AtMost]
  have bp : AtMost b m (b ^ m) := by simpa using base.pow m
  have H := M.mul bp
  constructor
  · apply (((t1.mul n1).mul ((t1.mul (W.mul n1)).pow m))).widen pos
    dsimp [m]; nlinarith
  · have four : AtMost b (1 + 1) 4 := t1.mul t1
    apply (t1.mul ((four.mul H).mul M)).widen pos
    dsimp [E, m]; nlinarith

theorem score_bits {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {q : ℚ}
    (fit : Fits (scoreBound n d) q) :
    q.num.natAbs.size ≤ bitBound n d ∧ q.den.size ≤ bitBound n d :=
  ⟨bound_size (fit.1.trans (heights hd h).1), bound_size (fit.2.trans (heights hd h).1)⟩

theorem output_bits {n d : ℕ} (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) {q : ℚ}
    (hq : q = (solve n d).polynomial.error ∨ q ∈ (solve n d).polynomial.coefficients) :
    q.num.natAbs.size ≤ bitBound n d ∧ q.den.size ≤ bitBound n d := by
  have v := solve_output_fits hd h
  have fit : Fits (outputBound n d) q := hq.elim (fun eq => eq ▸ v.1) (v.2 q)
  exact ⟨bound_size (fit.1.trans (heights hd h).2), bound_size (fit.2.trans (heights hd h).2)⟩

theorem recurrence_bits {n d m r : ℕ} (hm : m ≤ 2 * (n - 1)) (hr : r ≤ d) :
    let s := rankState (n - 1) m r
    s.prev.natAbs.size ≤ bitBound n d ∧ s.curr.natAbs.size ≤ bitBound n d := by
  have a := rank_size (n - 1) m r hm
  have e : 1 + 2 * (n - 1) + (n - 1) ^ 2 ≤ (n + 1) ^ 2 := by
    have := Nat.sub_le n 1
    nlinarith [Nat.pow_le_pow_left this 2]
  have more : 2 * r ≤ 10 * (d + 2) ^ 2 := by nlinarith
  have lim : (1 + 2 * (n - 1) + (n - 1) ^ 2) ^ r ≤ (n + 1) ^ (10 * (d + 2) ^ 2) :=
    (Nat.pow_le_pow_left e r).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) more)
  exact ⟨bound_size (a.1.trans lim), bound_size (a.2.trans lim)⟩

end ApproxDegOr.Forced
