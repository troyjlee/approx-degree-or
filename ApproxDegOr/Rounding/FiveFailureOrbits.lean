import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-!
# The three norm classes for nearest rounding in degree five

Descent by the unit (9-4√5) preserves the node congruence. Its only
positive reduced solutions are (2,2), (5,3), and (11,5).
-/

namespace ApproxDegOr.FiveFailure

/-- Positive solutions of the constrained norm equations in the failure law. -/
def NormPoint (x n : ℤ) : Prop :=
  0 < x ∧ 0 < n ∧ (x - 3 * n + 4) % 8 = 0 ∧
    ((n % 2 = 1 ∧ (x ^ 2 - 5 * n ^ 2 = -4 ∨ x ^ 2 - 5 * n ^ 2 = -20)) ∨
      (n % 4 = 2 ∧ x ^ 2 - 5 * n ^ 2 = -16))

instance (x n : ℤ) : Decidable (NormPoint x n) := by unfold NormPoint; infer_instance

/-- Multiplication of (x+n√5) by (9+4√5). -/
def step (p : ℤ × ℤ) : ℤ × ℤ := (9 * p.1 + 20 * p.2, 4 * p.1 + 9 * p.2)

def orbit (s : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => s
  | m + 1 => step (orbit s m)

private lemma norm_step (x n : ℤ) :
    (9 * x + 20 * n) ^ 2 - 5 * (4 * x + 9 * n) ^ 2 = x ^ 2 - 5 * n ^ 2 := by ring

private lemma norm_unstep (x n : ℤ) :
    (9 * x - 20 * n) ^ 2 - 5 * (9 * n - 4 * x) ^ 2 = x ^ 2 - 5 * n ^ 2 := by ring

lemma step_point {x n : ℤ} (h : NormPoint x n) : NormPoint (9 * x + 20 * n) (4 * x + 9 * n) := by
  obtain ⟨hx, hn, hc, h⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [norm_step]
  rcases h with ⟨hp, he⟩ | ⟨hp, he⟩
  · exact Or.inl ⟨by omega, he⟩
  · exact Or.inr ⟨by omega, he⟩

private lemma descend {x n : ℤ} (h : NormPoint x n) (hn : 20 ≤ n) :
    NormPoint (9 * x - 20 * n) (9 * n - 4 * x) ∧ 9 * n - 4 * x < n := by
  obtain ⟨hx, hn', hc, h⟩ := h
  have hnorm : -20 ≤ x ^ 2 - 5 * n ^ 2 ∧ x ^ 2 - 5 * n ^ 2 < 0 := by
    rcases h with ⟨_, h|h⟩ | ⟨_, h⟩ <;> omega
  have hnn : 400 ≤ n ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ n - 20 by omega) (show 0 ≤ n + 20 by omega)]
  have ha : 0 < 9 * x - 20 * n := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 9 * x + 20 * n by omega)]
  have hb : 0 < 9 * n - 4 * x := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (show 0 ≤ 9 * n + 4 * x by omega)]
  have hd : 2 * n < x := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (show 0 ≤ x + 2 * n by omega)]
  refine ⟨⟨ha, hb, by omega, ?_⟩, by omega⟩
  rw [norm_unstep]
  rcases h with ⟨hp, he⟩ | ⟨hp, he⟩
  · exact Or.inl ⟨by omega, he⟩
  · exact Or.inr ⟨by omega, he⟩

private theorem small_table : ∀ n : Fin 20, ∀ x : Fin 60,
    NormPoint x.val n.val → ((x.val : ℤ), (n.val : ℤ)) = (2, 2) ∨
      ((x.val : ℤ), (n.val : ℤ)) = (5, 3) ∨ ((x.val : ℤ), (n.val : ℤ)) = (11, 5) := by
  decide +kernel

private lemma small {x n : ℤ} (h : NormPoint x n) (hn : n < 20) :
    (x, n) = (2, 2) ∨ (x, n) = (5, 3) ∨ (x, n) = (11, 5) := by
  have hcopy := h
  obtain ⟨hx, hn', _, ht⟩ := hcopy
  have hlt : x ^ 2 < 5 * n ^ 2 := by rcases ht with ⟨_, h|h⟩ | ⟨_, h⟩ <;> omega
  have hx' : x < 60 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ x - 60 by omega) (show 0 ≤ x + 60 by omega),
      mul_nonneg (show 0 ≤ 20 - n by omega) (show 0 ≤ 20 + n by omega)]
  let a : Fin 20 := ⟨n.toNat, by omega⟩
  let b : Fin 60 := ⟨x.toNat, by omega⟩
  have ha : (a.val : ℤ) = n := Int.toNat_of_nonneg hn'.le
  have hb : (b.val : ℤ) = x := Int.toNat_of_nonneg hx.le
  simpa only [ha, hb] using small_table a b (by simpa only [ha, hb] using h)

theorem point_iff_orbit (x n : ℤ) : NormPoint x n ↔ ∃ m : ℕ,
    (x, n) = orbit (2, 2) m ∨ (x, n) = orbit (5, 3) m ∨ (x, n) = orbit (11, 5) m := by
  constructor
  · intro h
    generalize hm : n.toNat = m
    induction m using Nat.strong_induction_on generalizing x n with
    | h m ih =>
      by_cases hn : n < 20
      · exact ⟨0, small h hn⟩
      obtain ⟨hp, hlt⟩ := descend h (by omega)
      have hk : (9 * n - 4 * x).toNat < m := by have := hp.2.1; omega
      obtain ⟨k, h1|h2|h3⟩ := ih _ hk _ _ hp rfl
      all_goals refine ⟨k + 1, ?_⟩
      all_goals first | left; rw [orbit, ← h1]; simp only [step]; congr 1 <;> ring
                      | right; left; rw [orbit, ← h2]; simp only [step]; congr 1 <;> ring
                      | right; right; rw [orbit, ← h3]; simp only [step]; congr 1 <;> ring
  · rintro ⟨m, hs⟩
    revert hs
    have allm (s : ℤ × ℤ) (h : NormPoint s.1 s.2) :
        NormPoint (orbit s m).1 (orbit s m).2 := by
      induction m with
      | zero => exact h
      | succ m ih => exact step_point ih
    intro hs
    rcases hs with hs|hs|hs <;>
      first | simpa only [← hs] using allm (2, 2) (by decide)
            | simpa only [← hs] using allm (5, 3) (by decide)
            | simpa only [← hs] using allm (11, 5) (by decide)

/-- Lucas numbers in terms of the Fibonacci pair at the same index. -/
def lucas (j : ℕ) : ℤ := 2 * (Nat.fib (j + 1) : ℤ) - Nat.fib j

private lemma fib_six (j : ℕ) :
    (Nat.fib (j + 6) : ℤ) = 5 * Nat.fib j + 8 * Nat.fib (j + 1) ∧
    (Nat.fib (j + 7) : ℤ) = 8 * Nat.fib j + 13 * Nat.fib (j + 1) := by
  have fibRec (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
    rw [Nat.fib_add_two, Nat.cast_add]
  have h0 := fibRec j
  have h1 := fibRec (j + 1)
  have h2 := fibRec (j + 2)
  have h3 := fibRec (j + 3)
  have h4 := fibRec (j + 4)
  have h5 := fibRec (j + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  constructor <;> omega

private lemma lucas_fib_step (j : ℕ) :
    lucas (j + 6) = 9 * lucas j + 20 * Nat.fib j ∧
    (Nat.fib (j + 6) : ℤ) = 4 * lucas j + 9 * Nat.fib j := by
  obtain ⟨h, h'⟩ := fib_six j
  unfold lucas
  simp only [Nat.add_assoc, Nat.reduceAdd]
  constructor <;> omega

theorem orbit_fibonacci_lucas (m : ℕ) :
    orbit (2, 2) m = (2 * lucas (6 * m + 1), 2 * (Nat.fib (6 * m + 1) : ℤ)) ∧
    orbit (5, 3) m = (5 * (Nat.fib (6 * m + 2) : ℤ), lucas (6 * m + 2)) ∧
    orbit (11, 5) m = (lucas (6 * m + 5), (Nat.fib (6 * m + 5) : ℤ)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a, b⟩ := lucas_fib_step (6 * m + 1)
    obtain ⟨c, d⟩ := lucas_fib_step (6 * m + 2)
    obtain ⟨e, f⟩ := lucas_fib_step (6 * m + 5)
    simp only [orbit, h1, h2, h3, step, Prod.mk.injEq]
    rw [show 6 * (m + 1) + 1 = 6 * m + 1 + 6 by omega,
      show 6 * (m + 1) + 2 = 6 * m + 2 + 6 by omega, show 6 * (m + 1) + 5 = 6 * m + 5 + 6 by omega]
    repeat' apply And.intro
    all_goals omega

theorem orbit_recurrence (s : ℤ × ℤ) (m : ℕ) :
    (orbit s (m + 2)).2 = 18 * (orbit s (m + 1)).2 - (orbit s m).2 := by
  simp only [orbit, step]
  ring

end ApproxDegOr.FiveFailure
