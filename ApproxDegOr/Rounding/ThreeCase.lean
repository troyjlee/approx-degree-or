import ApproxDegOr.Rounding.SharpInward
import ApproxDegOr.Rounding.Variational

set_option linter.style.header false

/-!
# The `d = 3` case (`prop:sharpthreshold` (v))

For `d = 3` the targets are `s_1 = N/4`, `s_2 = 3N/4` (since
`sin²(π/6) = 1/4`, `sin²(π/3) = 3/4`) and no displacement machinery is
needed: by partition of unity, `σ_1 D_P(w) - 1 = -2(L_0(w) + L_2(w))` and
`σ_2 D_P(w) - 1 = -2(L_1(w) + L_3(w))`, so the inward bounds reduce to two
*integer* inequalities

* `A`: `(t_1-1)·t_1·N ≤ (t_2-t_1+1)(t_2-t_1)(N-t_2)`,
* `B`: `(t_2-t_1-1)·t_1·(t_2-t_1) ≤ (N-t_2+1)·N·(N-t_2)`,

valid for every rounding at every `N` (with node gaps `≥ 2`): `A` by staged
product bounds (`64·LHS ≤ 4N²(N-4) ≤ (2N+1)(2N-3)(N-3) ≤ 64·RHS`, margin
`9N+9`), `B` by the finite case split `N = 4q+r` (the paper's sixteen cases;
the roundings pin `t_2` and leave `t_1 ∈ {q, q+1}`).  Step 0's reflection
(`DP_reflect`) covers the outward orientations, and `three_certifies` wires
everything into `rounding_certifies`: **adjacency-minimal roundings certify
at `d = 3` for every `N`**.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- A rounding is within `1` of its target. -/
lemma round_window {a : ℤ} {x : ℝ} (h : a = ⌊x⌋ ∨ a = ⌈x⌉) :
    x - 1 < (a : ℝ) ∧ (a : ℝ) < x + 1 := by
  rcases h with rfl | rfl
  · exact ⟨Int.sub_one_lt_floor x, lt_of_le_of_lt (Int.floor_le x) (by linarith)⟩
  · exact ⟨by linarith [Int.le_ceil x], Int.ceil_lt_add_one x⟩

/-- Explicit four-term expansion of a `range 4` sum. -/
lemma sum_range_four (f : ℕ → ℝ) :
    ∑ i ∈ range (3 + 1), f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show range (3 + 1) = {0, 1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Integer inequality A** (the `k = 1` inward bound): from the rounding
windows and node gaps, `(t_1-1)·t_1·N ≤ (t_2-t_1+1)(t_2-t_1)(N-t_2)`.
Staged product bounds; the cleared margin is `9N+9`. -/
lemma int_ineq_A {N t1 t2 : ℤ} (h1 : 4 * t1 ≤ N) (h2 : N ≤ 4 * t1 + 3)
    (h3 : 3 * N - 3 ≤ 4 * t2) (h4 : 4 * t2 ≤ 3 * N + 3)
    (hg1 : 2 ≤ t1) (hg2 : t1 + 2 ≤ t2) (_hg3 : t2 + 2 ≤ N) :
    (t1 - 1) * (t1 * N) ≤ (t2 - (t1 - 1)) * ((t2 - t1) * (N - t2)) := by
  have hN6 : 6 ≤ N := by omega
  have e1 : 2 * N - 3 ≤ 4 * (t2 - t1) := by omega
  have e2 : N - 3 ≤ 4 * (N - t2) := by omega
  have e3 : 2 * N + 1 ≤ 4 * (t2 - (t1 - 1)) := by omega
  have p1 : (2 * N - 3) * (N - 3) ≤ (4 * (t2 - t1)) * (4 * (N - t2)) :=
    mul_le_mul e1 e2 (by omega) (by omega)
  have p2 : (2 * N + 1) * ((2 * N - 3) * (N - 3))
      ≤ (4 * (t2 - (t1 - 1))) * ((4 * (t2 - t1)) * (4 * (N - t2))) :=
    mul_le_mul e3 p1 (mul_nonneg (by omega) (by omega)) (by omega)
  have q0 : 4 * (t1 - 1) ≤ N - 4 := by omega
  have q1 : (4 * t1) * (4 * (t1 - 1)) ≤ N * (N - 4) :=
    mul_le_mul h1 q0 (by omega) (by omega)
  have q2 : ((4 * t1) * (4 * (t1 - 1))) * (4 * N) ≤ (N * (N - 4)) * (4 * N) :=
    mul_le_mul_of_nonneg_right q1 (by omega)
  have mid : (N * (N - 4)) * (4 * N) ≤ (2 * N + 1) * ((2 * N - 3) * (N - 3)) := by
    nlinarith [hN6]
  nlinarith [p2, q2, mid]

/-- **Integer inequality B** (the `k = 2` inward bound): from the rounding
windows and node gaps,
`(t_2-1-t_1)·t_1·(t_2-t_1) ≤ (N-t_2+1)·N·(N-t_2)`.  Case split `N = 4q+r`
(the roundings pin `t_2` exactly and leave `t_1 ∈ {q, q+1}`). -/
lemma int_ineq_B {N t1 t2 : ℤ} (h1 : 4 * t2 ≤ 3 * N) (h2 : 3 * N ≤ 4 * t2 + 3)
    (h3 : N - 3 ≤ 4 * t1) (h4 : 4 * t1 ≤ N + 3)
    (hg1 : 2 ≤ t1) (hg2 : t1 + 2 ≤ t2) (hg3 : t2 + 2 ≤ N) :
    (t2 - 1 - t1) * (t1 * (t2 - t1)) ≤ (N - (t2 - 1)) * (N * (N - t2)) := by
  obtain ⟨q, r, hN, hr0, hr4⟩ : ∃ q r, N = 4 * q + r ∧ 0 ≤ r ∧ r < 4 :=
    ⟨N / 4, N % 4, by omega, by omega, by omega⟩
  subst hN
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℤ) ≤ q := by omega
  have hqq : (0 : ℤ) ≤ q * q := mul_nonneg hq0 hq0
  interval_cases r
  · have ht2 : t2 = 3 * q := by omega
    have ht1 : t1 = q := by omega
    subst ht2; subst ht1
    nlinarith [hq1, hqq]
  · have ht2 : t2 = 3 * q := by omega
    subst ht2
    rcases (by omega : t1 = q ∨ t1 = q + 1) with rfl | rfl
    · nlinarith [hq1, hqq]
    · nlinarith [hq1, hqq]
  · have ht2 : t2 = 3 * q + 1 := by omega
    subst ht2
    rcases (by omega : t1 = q ∨ t1 = q + 1) with rfl | rfl
    · nlinarith [hq1, hqq]
    · nlinarith [hq1, hqq]
  · have ht2 : t2 = 3 * q + 2 := by omega
    subst ht2
    rcases (by omega : t1 = q ∨ t1 = q + 1) with rfl | rfl
    · nlinarith [hq1, hqq]
    · nlinarith [hq1, hqq]

/-- **Partition-of-unity reduction, `k = 1`**: for `w ∈ (0, t_1)`,
`σ_1 D_P(w) - 1 = -2(L_0(w) + L_2(w))`, and the cleared inequality
`w·t_1·t_3 ≤ (t_2-w)(t_2-t_1)(t_3-t_2)` makes the sum nonnegative. -/
lemma onesided_three_one {t : ℕ → ℝ} {w : ℝ}
    (h01 : t 0 < t 1) (h12 : t 1 < t 2) (h23 : t 2 < t 3)
    (ht0 : t 0 = 0) (_hw0 : 0 < w) (hw1 : w < t 1)
    (hineq : w * (t 1 * t 3) ≤ (t 2 - w) * ((t 2 - t 1) * (t 3 - t 2))) :
    (-1 : ℝ) ^ (3 + 1) * (DP 3 t).eval w ≤ 1 := by
  have hadj : ∀ i, i < 3 → t i < t (i + 1) := by
    intro i hi
    interval_cases i <;> assumption
  have hinj := injOn_of_adj hadj
  have ht1pos : 0 < t 1 := ht0 ▸ h01
  have ht2pos : 0 < t 2 := lt_trans ht1pos h12
  have ht3pos : 0 < t 3 := lt_trans ht2pos h23
  have hexp : (DP 3 t).eval w
      = ∑ i ∈ range (3 + 1), (-1 : ℝ) ^ (3 + i) * (Lagrange.basis (range (3 + 1)) t i).eval w := by
    rw [DP, Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]
  have hone : ∑ i ∈ range (3 + 1), (Lagrange.basis (range (3 + 1)) t i).eval w = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis hinj ⟨0, Finset.mem_range.mpr (by norm_num)⟩,
      eval_one]
  have hL : (-1 : ℝ) ^ (3 + 1) * (DP 3 t).eval w - 1
      = -2 * ((Lagrange.basis (range (3 + 1)) t 0).eval w
              + (Lagrange.basis (range (3 + 1)) t 2).eval w) := by
    rw [sum_range_four (fun i => (Lagrange.basis (range (3 + 1)) t i).eval w)] at hone
    rw [hexp, sum_range_four]
    linear_combination hone
  have hne1 : t 1 ≠ 0 := ne_of_gt ht1pos
  have hne2 : t 2 ≠ 0 := ne_of_gt ht2pos
  have hne3 : t 3 ≠ 0 := ne_of_gt ht3pos
  have hne21 : t 2 - t 1 ≠ 0 := ne_of_gt (by linarith)
  have hne32 : t 3 - t 2 ≠ 0 := ne_of_gt (by linarith)
  have hne23 : t 2 - t 3 ≠ 0 := ne_of_lt (by linarith)
  have hfrac : (Lagrange.basis (range (3 + 1)) t 0).eval w
        + (Lagrange.basis (range (3 + 1)) t 2).eval w
      = (t 1 - w) * (t 3 - w)
          * ((t 2 - w) * ((t 2 - t 1) * (t 3 - t 2)) - w * (t 1 * t 3))
          / (t 1 * (t 2 * (t 3 * ((t 2 - t 1) * (t 3 - t 2))))) := by
    rw [basis_eval, basis_eval,
      show (range (3 + 1)).erase 0 = {1, 2, 3} from by decide,
      show (range (3 + 1)).erase 2 = {0, 1, 3} from by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      ht0]
    field_simp
    ring
  have hsum : 0 ≤ (Lagrange.basis (range (3 + 1)) t 0).eval w
      + (Lagrange.basis (range (3 + 1)) t 2).eval w := by
    rw [hfrac]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hineq)
    · have : 0 < t 1 * (t 2 * (t 3 * ((t 2 - t 1) * (t 3 - t 2)))) :=
        mul_pos ht1pos (mul_pos ht2pos (mul_pos ht3pos
          (mul_pos (by linarith) (by linarith))))
      linarith
  linarith [hL, hsum]

/-- **Partition-of-unity reduction, `k = 2`**: for `w ∈ (t_1, t_2)`,
`σ_2 D_P(w) - 1 = -2(L_1(w) + L_3(w))`, and the cleared inequality
`(w-t_1)·t_1·(t_2-t_1) ≤ (t_3-w)·t_3·(t_3-t_2)` makes the sum nonnegative. -/
lemma onesided_three_two {t : ℕ → ℝ} {w : ℝ}
    (h01 : t 0 < t 1) (h12 : t 1 < t 2) (h23 : t 2 < t 3)
    (ht0 : t 0 = 0) (hw1 : t 1 < w) (hw2 : w < t 2)
    (hineq : (w - t 1) * (t 1 * (t 2 - t 1)) ≤ (t 3 - w) * (t 3 * (t 3 - t 2))) :
    (-1 : ℝ) ^ (3 + 2) * (DP 3 t).eval w ≤ 1 := by
  have hadj : ∀ i, i < 3 → t i < t (i + 1) := by
    intro i hi
    interval_cases i <;> assumption
  have hinj := injOn_of_adj hadj
  have ht1pos : 0 < t 1 := ht0 ▸ h01
  have ht2pos : 0 < t 2 := lt_trans ht1pos h12
  have ht3pos : 0 < t 3 := lt_trans ht2pos h23
  have hexp : (DP 3 t).eval w
      = ∑ i ∈ range (3 + 1), (-1 : ℝ) ^ (3 + i) * (Lagrange.basis (range (3 + 1)) t i).eval w := by
    rw [DP, Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]
  have hone : ∑ i ∈ range (3 + 1), (Lagrange.basis (range (3 + 1)) t i).eval w = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis hinj ⟨0, Finset.mem_range.mpr (by norm_num)⟩,
      eval_one]
  have hL : (-1 : ℝ) ^ (3 + 2) * (DP 3 t).eval w - 1
      = -2 * ((Lagrange.basis (range (3 + 1)) t 1).eval w
              + (Lagrange.basis (range (3 + 1)) t 3).eval w) := by
    rw [sum_range_four (fun i => (Lagrange.basis (range (3 + 1)) t i).eval w)] at hone
    rw [hexp, sum_range_four]
    linear_combination hone
  have hne1 : t 1 ≠ 0 := ne_of_gt ht1pos
  have hne3 : t 3 ≠ 0 := ne_of_gt ht3pos
  have hne21 : t 2 - t 1 ≠ 0 := ne_of_gt (by linarith)
  have hne32 : t 3 - t 2 ≠ 0 := ne_of_gt (by linarith)
  have hne31 : t 3 - t 1 ≠ 0 := ne_of_gt (by linarith)
  have hne12 : t 1 - t 2 ≠ 0 := ne_of_lt (by linarith)
  have hne13 : t 1 - t 3 ≠ 0 := ne_of_lt (by linarith)
  have hfrac : (Lagrange.basis (range (3 + 1)) t 1).eval w
        + (Lagrange.basis (range (3 + 1)) t 3).eval w
      = w * (t 2 - w)
          * ((t 3 - w) * (t 3 * (t 3 - t 2)) - (w - t 1) * (t 1 * (t 2 - t 1)))
          / (t 1 * (t 3 * ((t 3 - t 1) * ((t 2 - t 1) * (t 3 - t 2))))) := by
    rw [basis_eval, basis_eval,
      show (range (3 + 1)).erase 1 = {0, 2, 3} from by decide,
      show (range (3 + 1)).erase 3 = {0, 1, 2} from by decide,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      ht0]
    field_simp
    ring
  have hsum : 0 ≤ (Lagrange.basis (range (3 + 1)) t 1).eval w
      + (Lagrange.basis (range (3 + 1)) t 3).eval w := by
    rw [hfrac]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hineq)
    · have : 0 < t 1 * (t 3 * ((t 3 - t 1) * ((t 2 - t 1) * (t 3 - t 2)))) :=
        mul_pos ht1pos (mul_pos ht3pos (mul_pos (by linarith)
          (mul_pos (by linarith) (by linarith))))
      linarith
  linarith [hL, hsum]

set_option maxHeartbeats 1000000 in
-- The assembly dispatches four orientation cases, two through the reflection
-- identity; the accumulated context needs extra heartbeats.
/-- **Adjacency-minimal roundings certify at `d = 3`, for every `N`**
(`prop:sharpthreshold` (v), analytic-hypothesis-free).  Targets
`s_1 = N/4`, `s_2 = 3N/4` (`N = t_3`), gaps `≥ 2`, exact left endpoint,
one-flip `B`-minimality ⟹ `|D_P(z)| ≤ 1` on the integer grid `[0, t_3]`. -/
theorem three_certifies {t : ℕ → ℤ} {n : ℤ} {s : ℕ → ℝ}
    (hs1 : s 1 = (t 3 : ℝ) / 4) (hs2 : s 2 = 3 * (t 3 : ℝ) / 4)
    (hgap : ∀ i, i < 3 → t i + 2 ≤ t (i + 1)) (ht0 : t 0 = 0)
    (hround : ∀ k, 0 < k → k < 3 → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hn : t 3 < n)
    (hadjmin : ∀ k, 0 < k → k < 3 →
      Bval 3 (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval 3 (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t 3 → |(DP 3 (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  -- rounding windows in integer form
  have hwin1 := round_window (hround 1 (by omega) (by omega))
  have hwin2 := round_window (hround 2 (by omega) (by omega))
  rw [hs1] at hwin1
  rw [hs2] at hwin2
  have h1a : t 3 - 3 ≤ 4 * t 1 := by
    have hr : (t 3 : ℝ) - 4 < 4 * (t 1 : ℝ) := by linarith [hwin1.1]
    have h : (t 3 : ℤ) - 4 < 4 * t 1 := by exact_mod_cast hr
    omega
  have h1b : 4 * t 1 ≤ t 3 + 3 := by
    have hr : 4 * (t 1 : ℝ) < (t 3 : ℝ) + 4 := by linarith [hwin1.2]
    have h : 4 * t 1 < t 3 + 4 := by exact_mod_cast hr
    omega
  have h2a : 3 * t 3 - 3 ≤ 4 * t 2 := by
    have hr : 3 * (t 3 : ℝ) - 4 < 4 * (t 2 : ℝ) := by linarith [hwin2.1]
    have h : 3 * t 3 - 4 < 4 * t 2 := by exact_mod_cast hr
    omega
  have h2b : 4 * t 2 ≤ 3 * t 3 + 3 := by
    have hr : 4 * (t 2 : ℝ) < 3 * (t 3 : ℝ) + 4 := by linarith [hwin2.2]
    have h : 4 * t 2 < 3 * t 3 + 4 := by exact_mod_cast hr
    omega
  -- gaps
  have hg01 : t 0 + 2 ≤ t 1 := by simpa using hgap 0 (by omega)
  have hg12 : t 1 + 2 ≤ t 2 := by simpa using hgap 1 (by omega)
  have hg23 : t 2 + 2 ≤ t 3 := by simpa using hgap 2 (by omega)
  have hg1 : 2 ≤ t 1 := by omega
  have hg1R : (2 : ℝ) ≤ ((t 1 : ℤ) : ℝ) := by exact_mod_cast hg1
  have hg12R : ((t 1 : ℤ) : ℝ) + 2 ≤ ((t 2 : ℤ) : ℝ) := by exact_mod_cast hg12
  have hg23R : ((t 2 : ℤ) : ℝ) + 2 ≤ ((t 3 : ℤ) : ℝ) := by exact_mod_cast hg23
  -- real node facts
  have hR01 : ((t 0 : ℤ) : ℝ) < ((t 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : t 0 < t 1)
  have hR12 : ((t 1 : ℤ) : ℝ) < ((t 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : t 1 < t 2)
  have hR23 : ((t 2 : ℤ) : ℝ) < ((t 3 : ℤ) : ℝ) := by exact_mod_cast (by omega : t 2 < t 3)
  have ht0R : ((t 0 : ℤ) : ℝ) = 0 := by exact_mod_cast ht0
  have hadjR : ∀ i, i < 3 → ((t i : ℤ) : ℝ) < ((t (i + 1) : ℤ) : ℝ) := by
    intro i hi
    exact_mod_cast (show t i < t (i + 1) from by have := hgap i hi; omega)
  -- the reflected node system
  have hR01' : (t 3 : ℝ) - ((t (3 - 0) : ℤ) : ℝ) < (t 3 : ℝ) - ((t (3 - 1) : ℤ) : ℝ) := by
    norm_num
    linarith [hR23]
  have hR12' : (t 3 : ℝ) - ((t (3 - 1) : ℤ) : ℝ) < (t 3 : ℝ) - ((t (3 - 2) : ℤ) : ℝ) := by
    norm_num
    linarith [hR12]
  have hR23' : (t 3 : ℝ) - ((t (3 - 2) : ℤ) : ℝ) < (t 3 : ℝ) - ((t (3 - 3) : ℤ) : ℝ) := by
    norm_num
    linarith [hR01]
  -- `hinward` via the two reductions and their reflections
  have hinward : ∀ k, 0 < k → k < 3 →
      (((t k : ℤ) : ℝ) ≤ s k →
        (-1 : ℝ) ^ (3 + k) * (DP 3 (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1) ∧
      (s k ≤ ((t k : ℤ) : ℝ) →
        (-1 : ℝ) ^ (3 + k) * (DP 3 (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1) := by
    intro k hk0 hk3
    interval_cases k
    · -- k = 1
      constructor
      · -- inward side `w = t_1 - 1`, direct
        intro hts
        rw [hs1] at hts
        have hor : 4 * t 1 ≤ t 3 := by
          have h : 4 * (t 1 : ℝ) ≤ (t 3 : ℝ) := by linarith
          exact_mod_cast h
        have hA := int_ineq_A hor (by omega) h2a h2b hg1 (by omega) (by omega)
        have hAR : (((t 1 : ℤ) : ℝ) - 1) * (((t 1 : ℤ) : ℝ) * ((t 3 : ℤ) : ℝ))
            ≤ (((t 2 : ℤ) : ℝ) - (((t 1 : ℤ) : ℝ) - 1))
              * ((((t 2 : ℤ) : ℝ) - ((t 1 : ℤ) : ℝ)) * (((t 3 : ℤ) : ℝ) - ((t 2 : ℤ) : ℝ))) := by
          exact_mod_cast hA
        have hb := onesided_three_one (t := fun i => ((t i : ℤ) : ℝ))
          (w := ((t 1 : ℤ) : ℝ) - 1) hR01 hR12 hR23 ht0R
          (by linarith [hg1R]) (by linarith) hAR
        rw [show ((t 1 - 1 : ℤ) : ℝ) = ((t 1 : ℤ) : ℝ) - 1 from by push_cast; ring]
        exact hb
      · -- outward side `w = t_1 + 1`, via reflection to `k' = 2`
        intro hts
        rw [hs1] at hts
        have hor : t 3 ≤ 4 * t 1 := by
          have h : (t 3 : ℝ) ≤ 4 * (t 1 : ℝ) := by linarith
          exact_mod_cast h
        have hB := int_ineq_B (N := t 3) (t1 := t 3 - t 2) (t2 := t 3 - t 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hBR : ((((t 3 - t 1 : ℤ) : ℝ)) - 1 - ((t 3 - t 2 : ℤ) : ℝ))
            * (((t 3 - t 2 : ℤ) : ℝ) * (((t 3 - t 1 : ℤ) : ℝ) - ((t 3 - t 2 : ℤ) : ℝ)))
            ≤ (((t 3 : ℤ) : ℝ) - (((t 3 - t 1 : ℤ) : ℝ) - 1))
              * (((t 3 : ℤ) : ℝ) * (((t 3 : ℤ) : ℝ) - ((t 3 - t 1 : ℤ) : ℝ))) := by
          exact_mod_cast hB
        push_cast at hBR
        have hb := onesided_three_two (t := fun j => (t 3 : ℝ) - ((t (3 - j) : ℤ) : ℝ))
          (w := (t 3 : ℝ) - (((t 1 : ℤ) : ℝ) + 1)) hR01' hR12' hR23'
          (by norm_num)
          (by norm_num; linarith [hg12R])
          (by norm_num)
          (by norm_num; rw [ht0R]; linarith [hBR])
        have hre := DP_reflect (N := ((t 3 : ℤ) : ℝ)) (t := fun i => ((t i : ℤ) : ℝ)) hadjR
          ((t 3 : ℝ) - (((t 1 : ℤ) : ℝ) + 1))
        rw [show ((t 3 : ℤ) : ℝ) - (((t 3 : ℤ) : ℝ) - (((t 1 : ℤ) : ℝ) + 1))
            = ((t 1 : ℤ) : ℝ) + 1 from by ring] at hre
        rw [show ((t 1 + 1 : ℤ) : ℝ) = ((t 1 : ℤ) : ℝ) + 1 from by push_cast; ring, hre]
        norm_num at hb ⊢
        linarith [hb]
      -- k = 2
    · constructor
      · -- inward side `w = t_2 - 1`, direct
        intro hts
        rw [hs2] at hts
        have hor : 4 * t 2 ≤ 3 * t 3 := by
          have h : 4 * (t 2 : ℝ) ≤ 3 * (t 3 : ℝ) := by linarith
          exact_mod_cast h
        have hB := int_ineq_B hor (by omega) h1a h1b hg1 (by omega) (by omega)
        have hBR : (((t 2 : ℤ) : ℝ) - 1 - ((t 1 : ℤ) : ℝ))
            * (((t 1 : ℤ) : ℝ) * (((t 2 : ℤ) : ℝ) - ((t 1 : ℤ) : ℝ)))
            ≤ (((t 3 : ℤ) : ℝ) - (((t 2 : ℤ) : ℝ) - 1))
              * (((t 3 : ℤ) : ℝ) * (((t 3 : ℤ) : ℝ) - ((t 2 : ℤ) : ℝ))) := by
          exact_mod_cast hB
        have hb := onesided_three_two (t := fun i => ((t i : ℤ) : ℝ))
          (w := ((t 2 : ℤ) : ℝ) - 1) hR01 hR12 hR23 ht0R
          (by linarith [hg12R])
          (by linarith)
          (by linarith [hBR])
        rw [show ((t 2 - 1 : ℤ) : ℝ) = ((t 2 : ℤ) : ℝ) - 1 from by push_cast; ring]
        exact hb
      · -- outward side `w = t_2 + 1`, via reflection to `k' = 1`
        intro hts
        rw [hs2] at hts
        have hor : 3 * t 3 ≤ 4 * t 2 := by
          have h : 3 * (t 3 : ℝ) ≤ 4 * (t 2 : ℝ) := by linarith
          exact_mod_cast h
        have hA := int_ineq_A (N := t 3) (t1 := t 3 - t 2) (t2 := t 3 - t 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hAR : (((t 3 - t 2 : ℤ) : ℝ) - 1) * (((t 3 - t 2 : ℤ) : ℝ) * ((t 3 : ℤ) : ℝ))
            ≤ (((t 3 - t 1 : ℤ) : ℝ) - (((t 3 - t 2 : ℤ) : ℝ) - 1))
              * ((((t 3 - t 1 : ℤ) : ℝ) - ((t 3 - t 2 : ℤ) : ℝ))
                * (((t 3 : ℤ) : ℝ) - ((t 3 - t 1 : ℤ) : ℝ))) := by
          exact_mod_cast hA
        push_cast at hAR
        have hb := onesided_three_one (t := fun j => (t 3 : ℝ) - ((t (3 - j) : ℤ) : ℝ))
          (w := (t 3 : ℝ) - (((t 2 : ℤ) : ℝ) + 1)) hR01' hR12' hR23'
          (by norm_num)
          (by norm_num; linarith [hg23R])
          (by norm_num)
          (by norm_num; rw [ht0R]; linarith [hAR])
        have hre := DP_reflect (N := ((t 3 : ℤ) : ℝ)) (t := fun i => ((t i : ℤ) : ℝ)) hadjR
          ((t 3 : ℝ) - (((t 2 : ℤ) : ℝ) + 1))
        rw [show ((t 3 : ℤ) : ℝ) - (((t 3 : ℤ) : ℝ) - (((t 2 : ℤ) : ℝ) + 1))
            = ((t 2 : ℤ) : ℝ) + 1 from by ring] at hre
        rw [show ((t 2 + 1 : ℤ) : ℝ) = ((t 2 : ℤ) : ℝ) + 1 from by push_cast; ring, hre]
        norm_num at hb ⊢
        linarith [hb]
  exact rounding_certifies s (by omega) hgap ht0
    (fun i hi => by interval_cases i <;> omega) hround hadjmin hinward

end ApproxDegOr
