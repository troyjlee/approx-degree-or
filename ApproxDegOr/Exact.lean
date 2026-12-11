import ApproxDegOr.Univariate.RoundedNodes
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases

set_option linter.style.header false

/-!
# Exact optimality by certificate (`lem:cert`, value part)

If the oscillating interpolant `D` on an alternation set `t 0 < ⋯ < t d < n`
satisfies `|D(z)| ≤ 1` at *every* integer `z < n`, then the optimal error is
exactly `ε_P = 2/(1 + D(n))`:

* lower half — the divided-difference certificate of `Certificate.lean`
  (`dual_certificate_bound`), with `B_P = D(n)` supplied by interpolation
  exactness (`eval_n_eq_interpolation` + the sign lemma `abs_nodeL`, i.e.
  `lem:bpos`);
* upper half — the primal guess `g_P = ε_P·D − 1` has error exactly
  `ε_P·|D(z)| ≤ ε_P` at `z < n` and exactly `ε_P` at `n`.

No alternation theorem and no strong LP duality are used; the parts of
`lem:cert` that need them (uniqueness of the best approximation, and the
converse direction) are not formalized here.

As an instance, `alpha_two_or_ten` certifies `α₂(OR₁₀) = 2/3` exactly (a row
of `thm:certified`): the alternation set is `{0, 4, 9}` (the rounded
Chebyshev points `0, 4.5, 9`, central tie rounded down) and the oscillating
quadratic is `D(z) = (z² − 9z + 10)/10`, with `|D(z)| ≤ 1` checked at the ten
grid points in exact rational arithmetic and `D(10) = 2`.
-/

namespace ApproxDegOr

open Polynomial Finset

variable {n d : ℕ} {t : ℕ → ℕ}

/-- **`lem:cert`, value part.**  If `D` has degree ≤ `d`, oscillates between
`∓1` along the nodes `t 0 < ⋯ < t d < n`, and satisfies `|D(z)| ≤ 1` at every
integer `z < n`, then the best degree-`d` approximation error of `OR_n` on
`{0,…,n}` is exactly `2/(1 + D(n))`: no polynomial does better (lower half),
and the primal guess `ε_P·D − 1` achieves it (upper half). -/
theorem exact_value_of_certificate
    (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    {D : ℝ[X]} (hdeg : D.natDegree ≤ d)
    (hval : ∀ k ≤ d, D.eval ((t k : ℕ) : ℝ) = (-1 : ℝ) ^ (d - k))
    (hosc : ∀ z : ℕ, z < n → |D.eval ((z : ℕ) : ℝ)| ≤ 1) :
    (∀ q : ℝ[X], q.natDegree ≤ d →
        ∃ z ∈ range (n + 1),
          2 / (1 + D.eval ((n : ℕ) : ℝ)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ d ∧
        ∀ z ∈ range (n + 1),
          |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + D.eval ((n : ℕ) : ℝ))) := by
  -- `B_P = D(n)`: interpolation exactness plus the sign of the Lagrange values
  have hBP : BP n (nodesP d t) = D.eval ((n : ℕ) : ℝ) := by
    rw [BP_eq_sum_abs_nodeL hadj, eval_n_eq_interpolation hadj hdeg]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by have := mem_range.mp hk; omega
    rw [hval k hk']
    exact abs_nodeL hadj htn hk'
  have hb0 : (0 : ℝ) ≤ D.eval ((n : ℕ) : ℝ) := by
    rw [← hBP, BP]
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : (0 : ℝ) < 1 + D.eval ((n : ℕ) : ℝ) := by linarith
  constructor
  · -- lower half: the dual certificate
    intro q hq
    have hcard : q.natDegree < (nodesP d t).card := by
      rw [card_nodesP hadj]
      omega
    obtain ⟨z, hz, hzb⟩ := dual_certificate_bound (nodesP_lt htn) q hcard
    rw [hBP] at hzb
    exact ⟨z, hz, hzb⟩
  · -- upper half: the primal guess `ε_P·D − 1`
    refine ⟨C (2 / (1 + D.eval ((n : ℕ) : ℝ))) * D - 1, ?_, ?_⟩
    · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
      · exact le_trans (natDegree_C_mul_le _ _) hdeg
      · simp
    · intro z hz
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
      rcases eq_or_ne z n with h | hzn
      · rw [h, ORu, if_pos rfl]
        have hkey : (1 : ℝ)
            - (2 / (1 + D.eval ((n : ℕ) : ℝ)) * D.eval ((n : ℕ) : ℝ) - 1)
            = 2 / (1 + D.eval ((n : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hb1]
          ring
        rw [hkey]
        exact le_of_eq (abs_of_pos (div_pos two_pos hb1))
      · have hzn' : z < n := by have := mem_range.mp hz; omega
        rw [ORu, if_neg hzn]
        have h1 : (-1 : ℝ)
            - (2 / (1 + D.eval ((n : ℕ) : ℝ)) * D.eval ((z : ℕ) : ℝ) - 1)
            = -(2 / (1 + D.eval ((n : ℕ) : ℝ)) * D.eval ((z : ℕ) : ℝ)) := by
          ring
        rw [h1, abs_neg, abs_mul, abs_of_pos (div_pos two_pos hb1)]
        calc 2 / (1 + D.eval ((n : ℕ) : ℝ)) * |D.eval ((z : ℕ) : ℝ)|
            ≤ 2 / (1 + D.eval ((n : ℕ) : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left (hosc z hzn')
                (le_of_lt (div_pos two_pos hb1))
          _ = 2 / (1 + D.eval ((n : ℕ) : ℝ)) := mul_one _

/-! ## A certified instance: `α₂(OR₁₀) = 2/3` -/

/-- The alternation set `{0, 4, 9}` for `(n, d) = (10, 2)` — the rounded
Chebyshev extremal points `0, 4.5, 9`, with the central tie rounded down. -/
def tTen : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | _ => 9

/-- The oscillating quadratic `D(z) = (z² − 9z + 10)/10` on `{0, 4, 9}`. -/
noncomputable def DTen : ℝ[X] := C (1/10) * (X ^ 2 - C 9 * X + C 10)

/-- **`α₂(OR₁₀) = 2/3` exactly** (a row of `thm:certified`): every quadratic
misses `OR₁₀` by at least `2/3` somewhere, and some quadratic achieves error
`2/3` everywhere on `{0,…,10}`. -/
theorem alpha_two_or_ten :
    (∀ q : ℝ[X], q.natDegree ≤ 2 →
        ∃ z ∈ range 11, (2 : ℝ) / 3 ≤ |ORu 10 z - q.eval (z : ℝ)|) ∧
    (∃ q : ℝ[X], q.natDegree ≤ 2 ∧
        ∀ z ∈ range 11, |ORu 10 z - q.eval (z : ℝ)| ≤ (2 : ℝ) / 3) := by
  have hdeg : DTen.natDegree ≤ 2 := by
    rw [DTen]
    compute_degree
  have hval : ∀ k ≤ 2, DTen.eval ((tTen k : ℕ) : ℝ) = (-1 : ℝ) ^ (2 - k) := by
    intro k hk
    interval_cases k <;>
      · simp only [tTen, DTen, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        norm_num
  have hosc : ∀ z : ℕ, z < 10 → |DTen.eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    interval_cases z <;>
      · simp only [DTen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        rw [abs_le]
        constructor <;> norm_num
  have heval10 : DTen.eval ((10 : ℕ) : ℝ) = 2 := by
    simp only [DTen, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have h := exact_value_of_certificate (n := 10) (d := 2) (t := tTen)
    (by decide) (by decide) hdeg hval hosc
  rw [heval10, show (2 : ℝ) / (1 + 2) = 2 / 3 from by norm_num] at h
  exact h

end ApproxDegOr
