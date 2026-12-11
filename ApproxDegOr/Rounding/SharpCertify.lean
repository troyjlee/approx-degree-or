import ApproxDegOr.Rounding.SharpInward
import ApproxDegOr.Rounding.Variational

set_option linter.style.header false

/-!
# Adjacency-minimal roundings certify at the sharp threshold (`sharp_certifies`)

The grand wiring: `sharp_inward_le_one` (the fully-proven `conj:inward` at
`N ≥ (729/128)d²`) discharges the analytic hypothesis of
`rounding_certifies` (`prop:inwardred`, Variational.lean).  The result is
`thm:localmin` at the sharp threshold, with **no analytic hypotheses left**:

for integer nodes `t` rounding the Chebyshev targets
`s_k = t_d·sin²(kπ/2d)` (`t_0 = 0`, `d ≥ 4`, `t_d ≥ (729/128)d²`), if no
single flip to the other rounding decreases `B`, then `P` certifies:
`|D_P(z)| ≤ 1` for every integer `z ∈ [0, t_d]`.

The rounding hypothesis gives closeness `|t_j - s_j| ≤ 1` (floor/ceil), the
endpoints are exact because `s_0 = 0` and `s_d = t_d`, and the sharp trig
gaps give the integer node gaps `≥ 2` required downstream.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- **Adjacency-minimal roundings certify at the sharp threshold**
(`thm:localmin` for `N ≥ (729/128)d²`, analytic-hypothesis-free).  `s` is the
Chebyshev target system for `N = t_d` (`hs`); `t` rounds it (`hround`) with
exact left endpoint; `n` is any evaluation point beyond `t_d`; `hadjmin` is
the one-flip `B`-minimality.  Conclusion: `|D_P(z)| ≤ 1` on the integer grid
`[0, t_d]`. -/
theorem sharp_certifies {d : ℕ} {t : ℕ → ℤ} {n : ℤ} {s : ℕ → ℝ}
    (hs : ∀ k, s k = ((t d : ℤ) : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2)
    (hd : 4 ≤ d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ ((t d : ℤ) : ℝ))
    (ht0 : t 0 = 0)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hn : t d < n)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by
    have h : (0 : ℕ) < d := by omega
    exact_mod_cast h
  have hdne : (d : ℝ) ≠ 0 := hd0.ne'
  -- the grid endpoints are exact: `ξ_0 = 0`, `ξ_d = 1`
  have hξ0 : Real.sin (((0 : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 0 := by norm_num
  have hξd : Real.sin (((d : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 = 1 := by
    rw [show ((d : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi / 2 from by field_simp,
      Real.sin_pi_div_two]
    norm_num
  -- closeness of the rounded nodes to the targets
  have hclose : ∀ j ∈ Finset.range (d + 1),
      |((t j : ℤ) : ℝ) - ((t d : ℤ) : ℝ) * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1 := by
    intro j hj
    have hjd : j ≤ d := by have := Finset.mem_range.mp hj; omega
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [ht0, hξ0]
      norm_num
    rcases eq_or_lt_of_le hjd with heq | hjlt
    · subst heq
      rw [hξd]
      norm_num
    · rw [← hs j]
      rcases hround j hj0 hjlt with hf | hc
      · rw [hf, abs_le]
        constructor
        · linarith [Int.lt_floor_add_one (s j)]
        · linarith [Int.floor_le (s j)]
      · rw [hc, abs_le]
        constructor
        · linarith [Int.le_ceil (s j)]
        · linarith [Int.ceil_lt_add_one (s j)]
  -- sharp trig gaps give the integer node gaps `≥ 2`
  have hstep := close_step (t := fun i => ((t i : ℤ) : ℝ)) hd hNreg hclose
  have hgapZ : ∀ i, i < d → t i + 2 ≤ t (i + 1) := by
    intro i hi
    have h := hstep i hi
    have hr : ((t i + 2 : ℤ) : ℝ) ≤ ((t (i + 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  -- every node is below the evaluation point
  have hnlt : ∀ i, i ≤ d → t i < n := by
    intro i hi
    have key : ∀ j : ℕ, i + j ≤ d → t i ≤ t (i + j) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hij
        have h1 := ih (by omega)
        have h2 := hgapZ (i + m) (by omega)
        rw [show i + (m + 1) = i + m + 1 from by omega]
        omega
    have h := key (d - i) (by omega)
    rw [show i + (d - i) = d from by omega] at h
    omega
  -- `conj:inward` at the sharp threshold, from `sharp_inward_le_one`
  have hinward : ∀ k, 0 < k → k < d →
      (((t k : ℤ) : ℝ) ≤ s k →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1) ∧
      (s k ≤ ((t k : ℤ) : ℝ) →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1) := by
    intro k hk0 hkd
    obtain ⟨h1, h2⟩ := sharp_inward_le_one (t := fun i => ((t i : ℤ) : ℝ)) hd hk0 hkd hNreg
      hclose (by show ((t 0 : ℤ) : ℝ) = 0; rw [ht0]; norm_num) rfl
    constructor
    · intro hts
      have hb := h1 (by rw [hs k] at hts; exact hts)
      rw [show ((t k - 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) - 1 from by push_cast; ring]
      exact hb
    · intro hts
      have hb := h2 (by rw [hs k] at hts; exact hts)
      rw [show ((t k + 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) + 1 from by push_cast; ring]
      exact hb
  exact rounding_certifies s (by omega) hgapZ ht0 hnlt hround hadjmin hinward

end ApproxDegOr
