import ApproxDegOr.Rounding.Bracket
import ApproxDegOr.Rounding.SharperSums
import ApproxDegOr.Rounding.SignedSum

set_option linter.style.header false

/-!
# The three sharpened Step-3 sum bounds of `prop:sharpthreshold`, wired together

`prop:sharpthreshold` rests on three sums in the variable `ξ_i = sin²(iπ/2d)`:

* **(i)**  `T_k^+ = ∑_{i>k} 1/(ξ_i-ξ_k) ≤ d²/3`               (`tk_plus_sharp`);
* **(ii)** `Q_k^+ = ∑_{i>k} ξ_k(1-ξ_k)/(ξ_i(1-ξ_i)(ξ_i-ξ_k)) < 0.7 d²`, over the
  two subcases `k ≤ d/2` (`Qk_plus_sharp_half`, `≤ 2/3 d²`) and `k > d/2`
  (`Qkplus_high`, `< 7/10 d²`), here **merged** into `Qkplus_sharp`;
* **(iii)** `T_k = ∑_{j≠k} 1/|ξ_j-ξ_k| ≤ (5/6) d²`             (`Tk_sharp_all`).

`sharp_sum_bounds` bundles all three for every interior `k`.  These are exactly
the sum bounds consumed by the margin assembly `sharp_headline` (via its
`∑ q_i ≤ 0.7 d²` hypothesis and the `L_k ≤ 1.190`, `|L_i| ≤ 2.60/(N|ξ_i-ξ_k|)`
constants derived from (i)/(iii)).
-/

namespace ApproxDegOr

open Real

/-- **Part (ii), merged.**  `Q_k^+ < 0.7 d²` for *every* interior `k` (`0 < k < d`),
combining the `k ≤ d/2` bound (`Qk_plus_sharp_half`, `≤ 2/3 d²`) with the
`k > d/2` bound (`Qkplus_high`, `< 7/10 d²`). -/
theorem Qkplus_sharp {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      < 7 / 10 * (d : ℝ) ^ 2 := by
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rcases le_or_gt (2 * k) d with h | h
  · exact lt_of_le_of_lt (Qk_plus_sharp_half hd hk0 hkd h) (by nlinarith [hd0])
  · exact Qkplus_high hd hk0 hkd h

/-- **The three sharpened Step-3 sum bounds of `prop:sharpthreshold`.**  For every
`d ≥ 4` and interior `k`, `(i)` `T_k^+ ≤ d²/3`, `(ii)` `Q_k^+ < 0.7 d²`, and
`(iii)` `T_k ≤ (5/6) d²`, all sorry-free. -/
theorem sharp_sum_bounds {d k : ℕ} (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d) :
    (∑ i ∈ Finset.Ico (k + 1) d,
        1 / (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
      ≤ (d : ℝ) ^ 2 / 3)
    ∧ (∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      < 7 / 10 * (d : ℝ) ^ 2)
    ∧ ((∑ j ∈ Finset.Ico 0 k,
          1 / (Real.sin (k * Real.pi / (2 * d)) ^ 2 - Real.sin (j * Real.pi / (2 * d)) ^ 2))
      + (∑ j ∈ Finset.Ico (k + 1) (d + 1),
          1 / (Real.sin (j * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ (5 / 6) * (d : ℝ) ^ 2) :=
  ⟨tk_plus_sharp (by omega) hk0 hkd, Qkplus_sharp (by omega) hk0 hkd, Tk_sharp_all hd hk0 hkd⟩

end ApproxDegOr
