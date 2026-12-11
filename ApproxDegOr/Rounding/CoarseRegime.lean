import ApproxDegOr.Rounding.SharpCertify
import ApproxDegOr.Rounding.ThreeCase

set_option linter.style.header false
-- `show` is used below to reduce the index arithmetic `t (0 + 1)` to `t 1`
-- for `omega`; the linter flags this usage style.
set_option linter.style.show false

/-!
# The coarse regime (`thm:inwardexp`), as a corollary

`thm:inwardexp` asserts `conj:inward` for `d ≥ 3` and `N ≥ (27/4)d² = 6.75d²`.
Its coverage is *strictly subsumed* by the results already formalized:

* `d ≥ 4` is covered by `sharp_certifies` at the lower threshold
  `N ≥ (729/128)d² = 5.696…d²` (`prop:sharpthreshold`);
* `d = 3` is covered by `three_certifies` at **every** `N`.

Consequently none of the coarse-regime constants (`L_k ≤ 1.268`,
`|L_i| ≤ 3.434/(N|ξ_i-ξ_k|)`, `T_k ≤ 1.39d²`, margin `0.015`) require
separate derivations, and `inwardexp_certifies` below — the certification
form of `thm:inwardexp` — is a short case split.  The only content is the
`d = 3` bridge: the trig targets evaluate to `s_1 = N/4`, `s_2 = 3N/4`
(`sin²(π/6) = 1/4`, `sin²(π/3) = 3/4`), and the node gaps `≥ 2` follow from
the rounding windows once `N ≥ 60.75`.

(The abstract margin capstone for the coarse constants,
`inwardexp_headline`, remains available in `Assembly.lean`.)
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- **`thm:inwardexp`, certification form**: for `d ≥ 3` and
`N = t_d ≥ (27/4)d²`, adjacency-minimal roundings of the Chebyshev targets
certify.  A corollary of `sharp_certifies` (`d ≥ 4`, at the sharper
threshold) and `three_certifies` (`d = 3`, at every `N`). -/
theorem inwardexp_certifies {d : ℕ} {t : ℕ → ℤ} {n : ℤ} {s : ℕ → ℝ}
    (hs : ∀ k, s k = ((t d : ℤ) : ℝ) * Real.sin (k * Real.pi / (2 * d)) ^ 2)
    (hd : 3 ≤ d)
    (hNreg : 27 / 4 * (d : ℝ) ^ 2 ≤ ((t d : ℤ) : ℝ))
    (ht0 : t 0 = 0)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hn : t d < n)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  rcases eq_or_lt_of_le hd with heq | hd4
  · -- `d = 3`: bridge to the rational targets and derive the gaps
    subst heq
    have hs1 : s 1 = ((t 3 : ℤ) : ℝ) / 4 := by
      rw [hs 1,
        show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 from by
          push_cast; ring,
        Real.sin_pi_div_six]
      ring
    have hs2 : s 2 = 3 * ((t 3 : ℤ) : ℝ) / 4 := by
      rw [hs 2,
        show ((2 : ℕ) : ℝ) * Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 3 from by
          push_cast; ring,
        Real.sin_pi_div_three,
        show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 from by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    -- `N ≥ 60.75`, so the rounding windows force node gaps `≥ 2`
    have hN243 : 243 ≤ 4 * t 3 := by
      have hr : (243 : ℝ) ≤ 4 * ((t 3 : ℤ) : ℝ) := by
        have := hNreg
        norm_num at this
        linarith
      exact_mod_cast hr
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
    have hgap : ∀ i, i < 3 → t i + 2 ≤ t (i + 1) := by
      intro i hi
      interval_cases i
      · show t 0 + 2 ≤ t 1
        omega
      · show t 1 + 2 ≤ t 2
        omega
      · show t 2 + 2 ≤ t 3
        omega
    exact three_certifies hs1 hs2 hgap ht0 hround hn hadjmin
  · -- `d ≥ 4`: the sharp threshold is below the coarse one
    exact sharp_certifies hs (by omega)
      (by nlinarith [hNreg, sq_nonneg ((d : ℝ))]) ht0 hround hn hadjmin

end ApproxDegOr
