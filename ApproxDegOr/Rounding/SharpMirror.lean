import ApproxDegOr.Rounding.ChebBridge
import ApproxDegOr.Rounding.InteriorCardinal
import ApproxDegOr.Rounding.SharpThreshold
import ApproxDegOr.Rounding.SharpSumBounds

set_option linter.style.header false

/-!
# The sharp mirror capstone: `prop:sharpthreshold` from geometric data

Wires the Chebyshev bridge (`onesided_trig`), the two cardinal bounds
(`cardinal_bound_sharp`, `interior_cardinal_bound_sharp`), the penalty bound
(`penalty_bound`) and the sharpened adverse sum (`Qkplus_sharp`) into the
margin assembly `sharp_headline`:

`sharp_mirror` — for `d ≥ 4`, `N ≥ (729/128)d²`, an oscillating interpolant
`D` on rounded nodes `t_i = x(θ_i + φ_i)` within `1` of the Chebyshev targets,
and the mirror point `w = x(θ_k - Δ) ∈ (t_{k-1}, t_k)` with `|w - t_k| ≤ 1`,
the Step-4 displacement windows (`eq:psi` outputs, the sole remaining
hypotheses) imply

`σ_k D(w) ≤ 1 - 0.55·κ_k/N²`, `κ_k = 2d²/λ_k²` —

the conclusion of `prop:sharpthreshold`.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- `λ_m > 0` for interior `m`. -/
lemma lam_pos {d m : ℕ} (hm0 : 0 < m) (hmd : m < d) : 0 < Real.sin (m * Real.pi / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmd' : (m : ℝ) < d := by exact_mod_cast hmd
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hd0]
    nlinarith [Real.pi_pos]

/-- `λ_m² = 4 ξ_m (1-ξ_m)`: `sin²(mπ/d) = 4 sin²(mh)(1-sin²(mh))`, `h = π/2d`. -/
lemma lam_sq {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Real.sin (m * Real.pi / d) ^ 2
      = 4 * Real.sin (m * Real.pi / (2 * d)) ^ 2
          * (1 - Real.sin (m * Real.pi / (2 * d)) ^ 2) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (m : ℝ) * Real.pi / d = 2 * ((m : ℝ) * Real.pi / (2 * d)) from by field_simp,
    Real.sin_two_mul]
  linear_combination 4 * Real.sin ((m : ℝ) * Real.pi / (2 * d)) ^ 2
    * Real.sin_sq_add_cos_sq ((m : ℝ) * Real.pi / (2 * d))

/-- The cross-term algebra: with `λ_i² = 4a(1-a)`, `λ_k² = 4b(1-b)`
(`a = ξ_i`, `b = ξ_k`), the penalty × cardinal product equals the
`1.05·2.60·κ_k·q_i/N³` form of `sharp_headline`. -/
lemma cross_term_eq {dR N a b : ℝ} (ha : a ≠ 0) (ha1 : (1 : ℝ) - a ≠ 0)
    (hb : b ≠ 0) (hb1 : (1 : ℝ) - b ≠ 0) (hg : a - b ≠ 0) (hN : N ≠ 0) :
    1.05 * (2 * dR ^ 2 / (4 * a * (1 - a))) * 1 ^ 2 / N ^ 2 * (13 / 5 / (N * (a - b)))
      = 1.05 * 2.60 * (2 * dR ^ 2 / (4 * b * (1 - b)))
          * (b * (1 - b) / (a * (1 - a) * (a - b))) / N ^ 3 := by
  field_simp
  ring

/-- **The sharp mirror capstone** (`prop:sharpthreshold`, conditional on the
Step-4 displacement windows).  All certificate-side inputs of `sharp_headline`
are discharged from proven results: `honesided` via `onesided_trig`,
`L_k ≤ 1.190` via `cardinal_bound_sharp`, the cross terms via `penalty_bound`
+ `interior_cardinal_bound_sharp` with `λ² = 4ξ(1-ξ)`, and `∑ q_i ≤ 0.7d²`
via `Qkplus_sharp`. -/
theorem sharp_mirror {d k : ℕ} {N w Δ u : ℝ} {t φ : ℕ → ℝ} {D : ℝ[X]}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 729 / 128 * (d : ℝ) ^ 2 ≤ N)
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hDdeg : D.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht : ∀ i, i ≤ d → t i = xNode N (i * Real.pi / d + φ i)) (hφd : φ d = 0)
    (hw : w = xNode N (k * Real.pi / d - Δ))
    (hwlo : t (k - 1) < w) (hwhi : w < t k) (hwtk : |w - t k| ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hΔlo : 1.91 * (1 + u) / (N * Real.sin (k * Real.pi / d)) ≤ Δ)
    (hΔhi : (d : ℝ) * Δ / 2 ≤ 0.131)
    (hφk : |φ k| ≤ 2.049 * u / (N * Real.sin (k * Real.pi / d)))
    (hφi : ∀ i, k < i → i < d → |φ i| ≤ 2.049 / (N * Real.sin (i * Real.pi / d))) :
    (-1 : ℝ) ^ (d + k) * D.eval w
      ≤ 1 - 0.55 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2 := by
  have hdpos : 0 < d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hlamk : 0 < Real.sin (k * Real.pi / d) := lam_pos hk0 hkd
  have hσ : ((-1 : ℝ) ^ (d + k)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨d + k, by ring⟩
  -- `honesided` via the Chebyshev bridge
  have hone := onesided_trig hdpos hN0.ne' hadj hDdeg hDval ht hφd hk0 hkd hw hwlo hwhi
  have honesided : (-1 : ℝ) ^ (d + k) * (D.eval w - (-1 : ℝ) ^ (d + k))
      ≤ -(1 - Real.cos (d * Δ))
        + (1 - Real.cos (d * φ k)) * (Lagrange.basis (range (d + 1)) t k).eval w
        + ∑ i ∈ Ico (k + 1) d,
            (1 - Real.cos (d * φ i)) * |(Lagrange.basis (range (d + 1)) t i).eval w| := by
    have heq : (-1 : ℝ) ^ (d + k) * (D.eval w - (-1 : ℝ) ^ (d + k))
        = (-1 : ℝ) ^ (d + k) * D.eval w - 1 := by linear_combination (-1 : ℝ) * hσ
    rw [heq]
    exact hone
  -- `L_k` bounds
  have hLk0 : 0 ≤ (Lagrange.basis (range (d + 1)) t k).eval w :=
    (basis_pos_center hadj hk0 hkd hwlo hwhi).le
  have hLk : (Lagrange.basis (range (d + 1)) t k).eval w ≤ 1.190 :=
    le_trans (le_abs_self _)
      (le_trans (cardinal_bound_sharp hd hk0 hkd hNreg hclose hwtk) (by norm_num))
  -- the cross terms
  have hterm : ∀ i ∈ Ico (k + 1) d,
      (1 - Real.cos (d * φ i)) * |(Lagrange.basis (range (d + 1)) t i).eval w|
        ≤ 1.05 * 2.60 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2)
          * (Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
              / (Real.sin (i * Real.pi / (2 * d)) ^ 2
                  * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
                * (Real.sin (i * Real.pi / (2 * d)) ^ 2
                  - Real.sin (k * Real.pi / (2 * d)) ^ 2))) / N ^ 3 := by
    intro i hi
    have hik : k < i := (mem_Ico.mp hi).1
    have hid : i < d := (mem_Ico.mp hi).2
    have hi0 : 0 < i := by omega
    have hlami : 0 < Real.sin (i * Real.pi / d) := lam_pos hi0 hid
    -- penalty (with `δ = 1`)
    have habs : 1 - Real.cos ((d : ℝ) * φ i) = 1 - Real.cos ((d : ℝ) * |φ i|) := by
      rcases abs_cases (φ i) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, Real.cos_neg]
    have hpen : 1 - Real.cos ((d : ℝ) * φ i)
        ≤ 1.05 * (2 * (d : ℝ) ^ 2 / Real.sin (i * Real.pi / d) ^ 2) * 1 ^ 2 / N ^ 2 := by
      rw [habs]
      refine penalty_bound hN0 hlami hd0 (abs_nonneg _) ?_
      calc |φ i| ≤ 2.049 / (N * Real.sin (i * Real.pi / d)) := hφi i hik hid
        _ = 2.049 * |(1 : ℝ)| / (N * Real.sin (i * Real.pi / d)) := by norm_num
    -- interior cardinal
    have hξik : 0 < Real.sin (i * Real.pi / (2 * d)) ^ 2
        - Real.sin (k * Real.pi / (2 * d)) ^ 2 :=
      sub_pos.mpr (sin_sq_mono (d := d) (i := k) (j := i) hik hid.le)
    have hLi : |(Lagrange.basis (range (d + 1)) t i).eval w|
        ≤ 13 / 5 / (N * (Real.sin (i * Real.pi / (2 * d)) ^ 2
            - Real.sin (k * Real.pi / (2 * d)) ^ 2)) := by
      have h := interior_cardinal_bound_sharp hd hi0 hid hk0 hkd (by omega) hNreg hclose hwtk
      rwa [abs_of_pos hξik] at h
    -- combine, then close by the exact identity `λ² = 4ξ(1-ξ)`
    have hmul := mul_le_mul hpen hLi (abs_nonneg _) (by positivity)
    refine le_trans hmul (le_of_eq ?_)
    have hξi := sin_sq_bounds (d := d) (i := i) hi0 hid
    have hξk := sin_sq_bounds (d := d) (i := k) hk0 hkd
    have h1 : Real.sin (i * Real.pi / (2 * d)) ^ 2 ≠ 0 := hξi.1.ne'
    have h2 : (1 : ℝ) - Real.sin (i * Real.pi / (2 * d)) ^ 2 ≠ 0 := by
      have := hξi.2; intro h; nlinarith
    have h3 : Real.sin (k * Real.pi / (2 * d)) ^ 2 ≠ 0 := hξk.1.ne'
    have h4 : (1 : ℝ) - Real.sin (k * Real.pi / (2 * d)) ^ 2 ≠ 0 := by
      have := hξk.2; intro h; nlinarith
    rw [lam_sq hdpos k, lam_sq hdpos i]
    exact cross_term_eq h1 h2 h3 h4 hξik.ne' hN0.ne'
  -- the sharpened adverse sum
  have hq : ∑ i ∈ Ico (k + 1) d,
      (Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
        / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
          * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2)))
      ≤ 0.7 * (d : ℝ) ^ 2 :=
    le_trans (Qkplus_sharp (by omega) hk0 hkd).le (by norm_num)
  have habsk : (1 : ℝ) - Real.cos (d * φ k) = 1 - Real.cos (d * |φ k|) := by
    rcases abs_cases (φ k) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cos_neg]
  rw [habsk] at honesided
  exact sharp_headline hN0 hd0 hlamk hu0 hu1 hσ hNreg hΔlo hΔhi (abs_nonneg _) hφk hLk0 hLk
    hterm hq honesided

end ApproxDegOr
