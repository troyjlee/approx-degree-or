import ApproxDegOr.Rounding.SignedSum
import ApproxDegOr.Rounding.Unimodality

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# Part (ii), the case `k > d/2` (in progress)

For `k > d/2` the crude `Q_k^+ ≤ T_k^+ + ξ_k Σ 1/(1-ξ_i)` bound is too lossy; the
paper's tight `Q_k^+ < 0.7 d²` needs the reflected mirror form, the `sin`-concavity
`z`-bracket, the unimodality (`E_pos` in `Unimodality.lean`), and finite `A_m/B_m`
bounds.  This file holds those pieces.

* `Qk_reflect_le` — **(a)** reflection `i ↦ d-r` to the mirror form plus the
  partial-fraction drop of the nonpositive term;
* `g_le_max` — **(b')**, the derivative-free core: the endpoint bound
  `A φ + B ψ ≤ max{A+B, (π²/16)A + (π²/4)B}` follows, for all `A,B ≥ 0`, from the
  single chord inequality `(π²/4-1)φ + (1-π²/16)ψ ≤ 3π²/16` — replacing the paper's
  derivative/unimodality argument by pure algebra (the remaining transcendental
  content is exactly that one chord inequality).
-/

namespace ApproxDegOr


/-- **(a) Reflection + partial fraction.** For `k > d/2` (`m = d-k`), the adverse sum
`Q_k^+` reflects to the mirror form over `r ∈ [1,m-1]` and, dropping the nonpositive
partial-fraction term, is bounded by `∑ [1/(ξ_m-ξ_r) + (1-ξ_m)/ξ_r]`. -/
lemma Qk_reflect_le {d k : ℕ} (hd : 3 ≤ d) (hk0 : 0 < k) (hkd : k < d) (hhalf : d < 2 * k) :
    ∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      ≤ ∑ r ∈ Finset.Ico 1 (d - k),
          (1 / (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
                - Real.sin (r * Real.pi / (2 * d)) ^ 2)
           + (1 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2)
                / Real.sin (r * Real.pi / (2 * d)) ^ 2) := by
  -- Step 1: reflect i ↦ d - i to the mirror form
  have hreflect : ∑ i ∈ Finset.Ico (k + 1) d,
        Real.sin (k * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (k * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (i * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (i * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (i * Real.pi / (2 * d)) ^ 2 - Real.sin (k * Real.pi / (2 * d)) ^ 2))
      = ∑ r ∈ Finset.Ico 1 (d - k),
          Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
            * (1 - Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2)
          / (Real.sin (r * Real.pi / (2 * d)) ^ 2 * (1 - Real.sin (r * Real.pi / (2 * d)) ^ 2)
             * (Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2
                - Real.sin (r * Real.pi / (2 * d)) ^ 2)) := by
    refine Finset.sum_nbij' (fun i => d - i) (fun r => d - r) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro r hr; simp only [Finset.mem_Ico] at hr; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi
      rw [one_sub_sin_sq (d := d) (i := i) (by omega) (by omega),
        one_sub_sin_sq (d := d) (i := k) (by omega) (by omega)]
      ring
  rw [hreflect]
  -- Step 2: drop the nonpositive partial-fraction term
  apply Finset.sum_le_sum
  intro r hr; simp only [Finset.mem_Ico] at hr
  obtain ⟨hξr0, hξr1⟩ := sin_sq_bounds (d := d) (i := r) (by omega) (by omega)
  obtain ⟨hξm0, hξm1⟩ := sin_sq_bounds (d := d) (i := d - k) (by omega) (by omega)
  have hlt : Real.sin (r * Real.pi / (2 * d)) ^ 2 < Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 :=
    sin_sq_mono (d := d) (i := r) (j := d - k) (by omega) (by omega)
  set a := Real.sin (((d - k : ℕ) : ℝ) * Real.pi / (2 * d)) ^ 2 with ha
  set b := Real.sin (r * Real.pi / (2 * d)) ^ 2 with hb
  have hne_r : b ≠ 0 := ne_of_gt hξr0
  have hne_1r : (1:ℝ) - b ≠ 0 := ne_of_gt (by linarith)
  have hne_mr : a - b ≠ 0 := ne_of_gt (by linarith)
  rw [show a * (1 - a) / (b * (1 - b) * (a - b))
      = 1 / (a - b) + (1 - a) / b - a / (1 - b) from by field_simp; ring]
  have hneg : 0 ≤ a / (1 - b) := div_nonneg (le_of_lt hξm0) (by linarith)
  linarith

/-- **The derivative-free unimodality reduction.** If `φ ∈ [π²/16, 1]`, `ψ ∈ [1, π²/4]`
satisfy the single chord inequality `(π²/4-1)φ + (1-π²/16)ψ ≤ 3π²/16` (which holds
along the curve `(φ(z), ψ(z))`), then for every `A, B ≥ 0`,
`A φ + B ψ ≤ max{A+B, (π²/16)A + (π²/4)B}` — i.e. `g` is bounded by its endpoint
values.  Pure algebra; no derivatives, limits, or `E>0`. -/
lemma g_le_max {A B φ ψ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ1 : φ ≤ 1) (hψ0 : 1 ≤ ψ) (hψ1 : ψ ≤ Real.pi ^ 2 / 4)
    (hstar : (Real.pi ^ 2 / 4 - 1) * φ + (1 - Real.pi ^ 2 / 16) * ψ ≤ 3 * Real.pi ^ 2 / 16) :
    A * φ + B * ψ ≤ max (A + B) (Real.pi ^ 2 / 16 * A + Real.pi ^ 2 / 4 * B) := by
  rcases le_or_gt (A * φ + B * ψ) (A + B) with h | h
  · exact le_trans h (le_max_left _ _)
  · refine le_trans (le_of_not_gt fun hc => ?_) (le_max_right _ _)
    -- h : A+B < Aφ+Bψ ;  hc : (π²/16)A+(π²/4)B < Aφ+Bψ ;  contradiction with hstar
    -- (π²/4-ψ)·h + (ψ-1)·hc = A(bq-ap) ≤ 0 (hstar), but the sum is > 0
    have hp1 : (0:ℝ) ≤ (Real.pi ^ 2 / 4 - ψ) * (A * φ + B * ψ - (A + B)) :=
      mul_nonneg (by linarith) (by linarith)
    have hp2 : (0:ℝ) ≤ (ψ - 1) * (A * φ + B * ψ - (Real.pi ^ 2 / 16 * A + Real.pi ^ 2 / 4 * B)) :=
      mul_nonneg (by linarith) (by linarith)
    have hp3 : (0:ℝ) ≤ A * (3 * Real.pi ^ 2 / 16
        - ((Real.pi ^ 2 / 4 - 1) * φ + (1 - Real.pi ^ 2 / 16) * ψ)) :=
      mul_nonneg hA (by linarith)
    -- strictness: at least one of (π²/4-ψ), (ψ-1) is positive
    rcases eq_or_lt_of_le hψ0 with hq | hq
    · -- ψ = 1 : then π²/4 - ψ > 0
      nlinarith [hp1, hp3, h, mul_pos (by nlinarith [Real.pi_gt_three, Real.pi_pos] : (0:ℝ) < Real.pi ^ 2 / 4 - ψ)
        (by linarith : (0:ℝ) < A * φ + B * ψ - (A + B))]
    · -- ψ > 1
      nlinarith [hp1, hp3, hc, mul_pos (by linarith : (0:ℝ) < ψ - 1)
        (by linarith : (0:ℝ) < A * φ + B * ψ - (Real.pi ^ 2 / 16 * A + Real.pi ^ 2 / 4 * B))]

set_option maxHeartbeats 1000000

/-- `M(z) ≥ 0` on the left part `[0, 7/10]` (Taylor at 0). -/
lemma M_ge_left {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 7 / 10) :
    0 ≤ 3 * Real.pi ^ 2 / 64 * Real.sin (2 * z) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * Real.cos z ^ 4 + (1 - Real.pi ^ 2 / 16)) := by
  have hpi2 : (986 : ℝ) / 100 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hpi2' : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  have hv : z ^ 2 ≤ 49 / 100 := by nlinarith [hz0, hz1]
  have hsin := sin_ge_taylor7 (show (0:ℝ) ≤ 2 * z by linarith)
  have hcos := cos_le_taylor4 hz0
  have hcosz : 0 ≤ Real.cos z :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩
  have hsinlo0 : 0 ≤ 2 * z - (2 * z) ^ 3 / 6 + (2 * z) ^ 5 / 120 - (2 * z) ^ 7 / 5040 := by
    nlinarith [mul_nonneg hz0 (show (0:ℝ) ≤ 1 - (2*z)^2/6 + (2*z)^4/120 - (2*z)^6/5040 by
      nlinarith [hv, sq_nonneg z, mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg z)])]
  have h3 : (2 * z - (2 * z) ^ 3 / 6 + (2 * z) ^ 5 / 120 - (2 * z) ^ 7 / 5040) ^ 2
      ≤ Real.sin (2 * z) ^ 2 := by nlinarith [hsin, hsinlo0]
  have h4 : Real.cos z ^ 4 ≤ (1 - z ^ 2 / 2 + z ^ 4 / 24) ^ 4 := by
    have h := pow_le_pow_left₀ hcosz hcos 4; linarith
  -- M ≥ Mlow0
  have hMlow : 3 * Real.pi ^ 2 / 64 * (2 * z - (2 * z) ^ 3 / 6 + (2 * z) ^ 5 / 120 - (2 * z) ^ 7 / 5040) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * (1 - z ^ 2 / 2 + z ^ 4 / 24) ^ 4 + (1 - Real.pi ^ 2 / 16))
      ≤ 3 * Real.pi ^ 2 / 64 * Real.sin (2 * z) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * Real.cos z ^ 4 + (1 - Real.pi ^ 2 / 16)) := by
    nlinarith [h3, h4, hpi2, sq_nonneg z,
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ Real.pi ^ 2 / 4 - 1) (sq_nonneg z))
        (by linarith : (0:ℝ) ≤ (1 - z ^ 2 / 2 + z ^ 4 / 24) ^ 4 - Real.cos z ^ 4)]
  -- Q(w) ≥ 0 for w ∈ [0,49/100]
  have hQw : ∀ w : ℝ, 0 ≤ w → w ≤ 49 / 100 →
      0 ≤ ((1:ℝ)/4*Real.pi^2 + (-2:ℝ)) + ((-17:ℝ)/60*Real.pi^2 + (5:ℝ)/3)*w + ((251:ℝ)/1680*Real.pi^2 + (-3:ℝ)/4)*w^2 + ((-8663:ℝ)/201600*Real.pi^2 + (19:ℝ)/96)*w^3 + ((1447:ℝ)/201600*Real.pi^2 + (-1:ℝ)/32)*w^4 + ((-5869:ℝ)/8467200*Real.pi^2 + (5:ℝ)/1728)*w^5 + ((1:ℝ)/27648*Real.pi^2 + (-1:ℝ)/6912)*w^6 + ((-1:ℝ)/1327104*Real.pi^2 + (1:ℝ)/331776)*w^7 := by
    intro w hw0 hw1
    nlinarith [hw0, hw1, hpi2, hpi2', mul_nonneg (sub_nonneg.mpr hw1) hw0,
      mul_nonneg (sub_nonneg.mpr hw1) (mul_nonneg hw0 hw0),
      mul_nonneg (sub_nonneg.mpr hw1) (mul_nonneg (mul_nonneg hw0 hw0) hw0),
      mul_nonneg (sub_nonneg.mpr hw1) (sq_nonneg (w^2)),
      mul_nonneg (sub_nonneg.mpr hw1) (mul_nonneg (sq_nonneg (w^2)) hw0),
      mul_nonneg (sub_nonneg.mpr hw1) (sq_nonneg (w^3)), mul_nonneg hw0 hw0,
      mul_nonneg (mul_nonneg hw0 hw0) hw0]
  have hfac : 3 * Real.pi ^ 2 / 64 * (2 * z - (2 * z) ^ 3 / 6 + (2 * z) ^ 5 / 120 - (2 * z) ^ 7 / 5040) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * (1 - z ^ 2 / 2 + z ^ 4 / 24) ^ 4 + (1 - Real.pi ^ 2 / 16))
      = z ^ 4 * (((1:ℝ)/4*Real.pi^2 + (-2:ℝ)) + ((-17:ℝ)/60*Real.pi^2 + (5:ℝ)/3)*(z^2) + ((251:ℝ)/1680*Real.pi^2 + (-3:ℝ)/4)*(z^2)^2 + ((-8663:ℝ)/201600*Real.pi^2 + (19:ℝ)/96)*(z^2)^3 + ((1447:ℝ)/201600*Real.pi^2 + (-1:ℝ)/32)*(z^2)^4 + ((-5869:ℝ)/8467200*Real.pi^2 + (5:ℝ)/1728)*(z^2)^5 + ((1:ℝ)/27648*Real.pi^2 + (-1:ℝ)/6912)*(z^2)^6 + ((-1:ℝ)/1327104*Real.pi^2 + (1:ℝ)/331776)*(z^2)^7) := by
    ring
  rw [hfac] at hMlow
  have hzq : 0 ≤ z ^ 4 * (((1:ℝ)/4*Real.pi^2 + (-2:ℝ)) + ((-17:ℝ)/60*Real.pi^2 + (5:ℝ)/3)*(z^2) + ((251:ℝ)/1680*Real.pi^2 + (-3:ℝ)/4)*(z^2)^2 + ((-8663:ℝ)/201600*Real.pi^2 + (19:ℝ)/96)*(z^2)^3 + ((1447:ℝ)/201600*Real.pi^2 + (-1:ℝ)/32)*(z^2)^4 + ((-5869:ℝ)/8467200*Real.pi^2 + (5:ℝ)/1728)*(z^2)^5 + ((1:ℝ)/27648*Real.pi^2 + (-1:ℝ)/6912)*(z^2)^6 + ((-1:ℝ)/1327104*Real.pi^2 + (1:ℝ)/331776)*(z^2)^7) :=
    mul_nonneg (by positivity) (hQw (z^2) (sq_nonneg z) hv)
  linarith [hMlow, hzq]

set_option maxHeartbeats 1000000

/-- `M(z) ≥ 0` on the right part `[7/10, π/4]` (Taylor at π/4, via `w = π/4 - z`). -/
lemma M_ge_right {z : ℝ} (hz1 : 7 / 10 ≤ z) (hz2 : z ≤ Real.pi / 4) :
    0 ≤ 3 * Real.pi ^ 2 / 64 * Real.sin (2 * z) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * Real.cos z ^ 4 + (1 - Real.pi ^ 2 / 16)) := by
  have hpi_lo : (3.1415:ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416:ℝ) := Real.pi_lt_d4
  have hpisq : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [hpi_hi, Real.pi_pos]
  have hpisq' : (986:ℝ) / 100 ≤ Real.pi ^ 2 := by nlinarith [hpi_lo, Real.pi_pos]
  have hp3 : Real.pi ^ 3 ≤ 3102 / 100 := by nlinarith [hpi_hi, Real.pi_pos, hpisq]
  have hp3' : (3100:ℝ) / 100 ≤ Real.pi ^ 3 := by nlinarith [hpi_lo, Real.pi_pos, hpisq']
  have hp4 : Real.pi ^ 4 ≤ 975 / 10 := by nlinarith [hpisq, hpisq']
  have hp4' : (972:ℝ) / 10 ≤ Real.pi ^ 4 := by nlinarith [hpisq, hpisq']
  set w := Real.pi / 4 - z with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hw1 : w ≤ 9 / 100 := by rw [hw]; nlinarith [hpi_hi, hz1]
  have hw2 : w ^ 2 ≤ 81 / 10000 := by nlinarith [hw0, hw1]
  have hz_wrel : z = Real.pi / 4 - w := by rw [hw]; ring
  have hsin2z : Real.sin (2 * z) = Real.cos (2 * w) := by
    rw [show 2 * z = Real.pi / 2 - 2 * w from by rw [hw]; ring, Real.sin_pi_div_two_sub]
  have hcos2z : Real.cos (2 * z) = Real.sin (2 * w) := by
    rw [show 2 * z = Real.pi / 2 - 2 * w from by rw [hw]; ring, Real.cos_pi_div_two_sub]
  have hcossq : Real.cos z ^ 2 = (1 + Real.sin (2 * w)) / 2 := by rw [Real.cos_sq, hcos2z]; ring
  rw [hsin2z, show Real.cos z ^ 4 = (Real.cos z ^ 2) ^ 2 from by ring, hcossq, hz_wrel]
  have hw0' : (0:ℝ) ≤ 2 * w := by linarith
  have hcos2w : 1 - (2 * w) ^ 2 / 2 ≤ Real.cos (2 * w) := Real.one_sub_sq_div_two_le_cos
  have hsin2w : Real.sin (2 * w) ≤ 2 * w := Real.sin_le hw0'
  have hcoslo0 : 0 ≤ 1 - (2 * w) ^ 2 / 2 := by nlinarith [hw2]
  have hcossq2 : (1 - (2 * w) ^ 2 / 2) ^ 2 ≤ Real.cos (2 * w) ^ 2 := by nlinarith [hcos2w, hcoslo0]
  have hsinbnd : ((1 + Real.sin (2 * w)) / 2) ^ 2 ≤ ((1 + 2 * w) / 2) ^ 2 := by
    have h1 : 0 ≤ (1 + Real.sin (2 * w)) / 2 := by nlinarith [Real.neg_one_le_sin (2 * w)]
    nlinarith [hsin2w, h1]
  have hMlow : 0 ≤ 3*Real.pi^2/64*(1 - (2*w)^2/2)^2 - (Real.pi/4-w)^2*((Real.pi^2/4-1)*((1 + 2*w)/2)^2 + (1-Real.pi^2/16)) := by
    have hfacw : 3*Real.pi^2/64*(1 - (2*w)^2/2)^2 - (Real.pi/4-w)^2*((Real.pi^2/4-1)*((1 + 2*w)/2)^2 + (1-Real.pi^2/16)) = w * (((-1:ℝ)/64*Real.pi^4 + (1:ℝ)/16*Real.pi^2 + (3:ℝ)/8*Real.pi^1) + ((-1:ℝ)/64*Real.pi^4 + (1:ℝ)/8*Real.pi^3 + (-1:ℝ)/8*Real.pi^2 + (-1:ℝ)/2*Real.pi^1 + (-3:ℝ)/4)*w^1 + ((1:ℝ)/8*Real.pi^3 + (-1:ℝ)/4*Real.pi^2 + (-1:ℝ)/2*Real.pi^1 + (1:ℝ))*w^2 + ((-1:ℝ)/16*Real.pi^2 + (1:ℝ))*w^3) := by ring
    rw [hfacw]
    refine mul_nonneg hw0 ?_
    nlinarith [hw0, hw1, hw2, hpisq, hpisq', hp3, hp3', hp4, hp4', hpi_lo, hpi_hi,
      mul_nonneg (sub_nonneg.mpr hw1) hw0, mul_nonneg (sub_nonneg.mpr hw1) (mul_nonneg hw0 hw0),
      mul_nonneg hw0 hw0, mul_nonneg (mul_nonneg hw0 hw0) hw0]
  have hMge : 3*Real.pi^2/64*(1 - (2*w)^2/2)^2 - (Real.pi/4-w)^2*((Real.pi^2/4-1)*((1 + 2*w)/2)^2 + (1-Real.pi^2/16)) ≤ 3 * Real.pi ^ 2 / 64 * Real.cos (2 * w) ^ 2 - (Real.pi / 4 - w) ^ 2 * ((Real.pi ^ 2 / 4 - 1) * ((1 + Real.sin (2 * w)) / 2) ^ 2 + (1 - Real.pi ^ 2 / 16)) := by
    nlinarith [hcossq2, hsinbnd, hpisq', sq_nonneg (Real.pi / 4 - w),
      mul_nonneg (mul_nonneg (sq_nonneg (Real.pi / 4 - w)) (by linarith [hpisq'] : (0:ℝ) ≤ Real.pi ^ 2 / 4 - 1))
        (by linarith [hsinbnd] : (0:ℝ) ≤ ((1 + 2 * w) / 2) ^ 2 - ((1 + Real.sin (2 * w)) / 2) ^ 2)]
  linarith [hMge, hMlow]

/-- `M(z) ≥ 0` on all of `[0, π/4]` — the chord inequality `(★)` in cleared form. -/
lemma M_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ Real.pi / 4) :
    0 ≤ 3 * Real.pi ^ 2 / 64 * Real.sin (2 * z) ^ 2
        - z ^ 2 * ((Real.pi ^ 2 / 4 - 1) * Real.cos z ^ 4 + (1 - Real.pi ^ 2 / 16)) := by
  rcases le_or_gt z (7 / 10) with h | h
  · exact M_ge_left hz0 h
  · exact M_ge_right (le_of_lt h) hz2

set_option maxHeartbeats 1000000

/-- **(b'), assembled.** For `z ∈ (0, π/4]` and `A,B ≥ 0`,
`g(z) = A(z cot z)² + B(2z/sin 2z)² ≤ max{A+B, (π²/16)A + (π²/4)B}`. Combines the
elementary `φ,ψ` ranges with `M_nonneg` (the chord inequality) and `g_le_max`. -/
lemma g_unimodal {z : ℝ} (hz0 : 0 < z) (hz2 : z ≤ Real.pi / 4) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * (z * Real.cot z) ^ 2 + B * (2 * z / Real.sin (2 * z)) ^ 2
      ≤ max (A + B) (Real.pi ^ 2 / 16 * A + Real.pi ^ 2 / 4 * B) := by
  have hpi := Real.pi_pos
  have hz_lt : z < Real.pi / 2 := by nlinarith [Real.pi_gt_three]
  have hsinz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz0 (by linarith)
  have hcosz : 0 < Real.cos z := Real.cos_pos_of_mem_Ioo ⟨by linarith, hz_lt⟩
  have h2z0 : (0:ℝ) < 2 * z := by linarith
  have hsin2 : 0 < Real.sin (2 * z) := Real.sin_pos_of_pos_of_lt_pi h2z0 (by linarith)
  have hsin2sq : 0 < Real.sin (2 * z) ^ 2 := by positivity
  have hzsq : z ^ 2 ≤ 1 := by nlinarith [hz2, Real.pi_lt_four, hz0]
  -- φ ≤ 1
  have hzcot : z * Real.cot z ≤ 1 := by
    rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_le_one hsinz]
    nlinarith [Real.sin_ge_sub_cube hz0.le, mul_nonneg hz0.le
      (by linarith [cos_le_taylor4 hz0.le] : (0:ℝ) ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z),
      mul_nonneg (mul_nonneg (mul_nonneg hz0.le hz0.le) hz0.le)
        (by nlinarith [hzsq] : (0:ℝ) ≤ 1 / 3 - z ^ 2 / 24)]
  have hzcot0 : 0 ≤ z * Real.cot z := by
    rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc]; positivity
  have hphi1 : (z * Real.cot z) ^ 2 ≤ 1 := by nlinarith [hzcot, hzcot0]
  -- ψ ≥ 1
  have hpsi_ge : 1 ≤ (2 * z / Real.sin (2 * z)) ^ 2 := by
    rw [div_pow, le_div_iff₀ hsin2sq]
    nlinarith [Real.sin_le h2z0.le, hsin2, h2z0]
  -- ψ ≤ π²/4
  have hpsi_le : (2 * z / Real.sin (2 * z)) ^ 2 ≤ Real.pi ^ 2 / 4 := by
    have hj : 4 * z ≤ Real.pi * Real.sin (2 * z) := by
      have h := Real.mul_le_sin (x := 2 * z) h2z0.le (by linarith)
      rw [show 2 / Real.pi * (2 * z) = 4 * z / Real.pi from by ring, div_le_iff₀ hpi] at h
      linarith
    rw [div_pow, div_le_iff₀ hsin2sq]
    nlinarith [hj, hsin2, hpi, mul_nonneg (by linarith : (0:ℝ) ≤ Real.pi * Real.sin (2 * z) - 4 * z)
      (by nlinarith [hsin2, h2z0, hpi] : (0:ℝ) ≤ Real.pi * Real.sin (2 * z) + 4 * z)]
  -- hstar via M_nonneg
  have hphi_eq : (z * Real.cot z) ^ 2 = 4 * z ^ 2 * Real.cos z ^ 4 / Real.sin (2 * z) ^ 2 := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_two_mul]; field_simp; ring
  have hpsi_eq : (2 * z / Real.sin (2 * z)) ^ 2 = 4 * z ^ 2 / Real.sin (2 * z) ^ 2 := by
    rw [div_pow]; ring_nf
  have hstar : (Real.pi ^ 2 / 4 - 1) * (z * Real.cot z) ^ 2
        + (1 - Real.pi ^ 2 / 16) * (2 * z / Real.sin (2 * z)) ^ 2 ≤ 3 * Real.pi ^ 2 / 16 := by
    rw [hphi_eq, hpsi_eq,
      show (Real.pi ^ 2 / 4 - 1) * (4 * z ^ 2 * Real.cos z ^ 4 / Real.sin (2 * z) ^ 2)
          + (1 - Real.pi ^ 2 / 16) * (4 * z ^ 2 / Real.sin (2 * z) ^ 2)
        = ((Real.pi ^ 2 / 4 - 1) * (4 * z ^ 2 * Real.cos z ^ 4) + (1 - Real.pi ^ 2 / 16) * (4 * z ^ 2))
            / Real.sin (2 * z) ^ 2 from by field_simp,
      div_le_iff₀ hsin2sq]
    nlinarith [M_nonneg hz0.le hz2]
  exact g_le_max hA hB hphi1 hpsi_ge hpsi_le hstar

end ApproxDegOr
