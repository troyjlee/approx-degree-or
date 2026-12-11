import ApproxDegOr.Rounding.Assembly

set_option linter.style.header false

/-!
# The sharpened threshold `N ≥ (729/128)d²` (`prop:sharpthreshold`)

`prop:sharpthreshold` re-runs the Step-6 assembly with three sharpened Step-3
sum bounds — `T_k^+ ≤ d²/3`, `Q_k^+ < 0.7 d²`, `T_k ≤ (5/6)d²` — for the
improved margin `σ_k D_P(w) ≤ 1 - 0.55 κ_k/N²` at `N ≥ (729/128)d² = 5.696… d²`.

This file formalizes the assembly (part (iv)): `assembly_general`,
`sharp_concavity_margin`, `sharp_cross_sum_bound`, and the top-level
`sharp_headline`.  The sharpened sum bounds (parts (i)–(iii)) enter through the
`L_k ≤ 1.190`, `|L_i| ≤ 2.60/(N|ξ_i-ξ_k|)`, `∑ q_i ≤ 0.7 d²` hypotheses, along
with the `dΔ/2 ≤ 0.131` displacement window.
-/

namespace ApproxDegOr

open Real Finset

/-- **General margin assembly.**  From the one-sided inequality and term bounds
with deficiency coefficient `dc`, penalty coefficient `pc`, cross bound `cb`,
a concavity fact and `mc ≤ dc - cb`, conclude `σ_k D_P(w) ≤ 1 - mc κ/N²`. -/
lemma assembly_general {σk DP Def ηkLk cross κ N u dc pc cb mc : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) (hσ : σk ^ 2 = 1)
    (honesided : σk * (DP - σk) ≤ -Def + ηkLk + cross)
    (hDef : dc * κ * (1 + u) ^ 2 / N ^ 2 ≤ Def)
    (hpen : ηkLk ≤ pc * κ * u ^ 2 / N ^ 2)
    (hcross : cross ≤ cb * κ / N ^ 2)
    (hconc : dc ≤ dc * (1 + u) ^ 2 - pc * u ^ 2)
    (hmc : mc ≤ dc - cb) :
    σk * DP ≤ 1 - mc * κ / N ^ 2 := by
  have hexp : σk * DP = σk * (DP - σk) + 1 := by linear_combination hσ
  have hκN : (0 : ℝ) < κ / N ^ 2 := by positivity
  have hconcN := mul_le_mul_of_nonneg_left hconc hκN.le
  rw [show dc * κ * (1 + u) ^ 2 / N ^ 2 = κ / N ^ 2 * (dc * (1 + u) ^ 2) from by ring] at hDef
  rw [show pc * κ * u ^ 2 / N ^ 2 = κ / N ^ 2 * (pc * u ^ 2) from by ring] at hpen
  rw [show cb * κ / N ^ 2 = κ / N ^ 2 * cb from by ring] at hcross
  rw [hexp, show (1 : ℝ) - mc * κ / N ^ 2 = 1 - κ / N ^ 2 * mc from by ring]
  nlinarith [honesided, hDef, hpen, hcross, hconcN, mul_le_mul_of_nonneg_left hmc hκN.le]

/-- Concavity fact for the sharpened threshold (`dc = 0.905`, `pc = 1.25`). -/
lemma sharp_concavity_margin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (0.905 : ℝ) ≤ 0.905 * (1 + u) ^ 2 - 1.25 * u ^ 2 := by
  nlinarith [mul_nonneg hu0 (by nlinarith : (0:ℝ) ≤ 1.810 - 0.345 * u)]

/-- **Sharp cross-sum bound.**  With `N ≥ (729/128)d²`, each term
`≤ 1.05·2.60·κ_k q_i/N³` and `∑ q_i ≤ 0.7 d²` (the sharpened `Q_k^+ < 0.7d²`)
give `∑ ≤ 0.336 κ_k/N²`. -/
lemma sharp_cross_sum_bound {N κk d : ℝ} (s : Finset ℕ) (term q : ℕ → ℝ)
    (hN : 729 / 128 * d ^ 2 ≤ N) (hNpos : 0 < N) (hκk : 0 ≤ κk)
    (hterm : ∀ i ∈ s, term i ≤ 1.05 * 2.60 * κk * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 0.7 * d ^ 2) :
    ∑ i ∈ s, term i ≤ 0.336 * κk / N ^ 2 := by
  calc ∑ i ∈ s, term i
      ≤ ∑ i ∈ s, 1.05 * 2.60 * κk * q i / N ^ 3 := Finset.sum_le_sum hterm
    _ = 1.05 * 2.60 * κk / N ^ 3 * ∑ i ∈ s, q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1.05 * 2.60 * κk / N ^ 3 * (0.7 * d ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 0.336 * κk / N ^ 2 := by
        rw [← sub_nonneg,
          show 0.336 * κk / N ^ 2 - 1.05 * 2.60 * κk / N ^ 3 * (0.7 * d ^ 2)
            = κk * (0.336 * N - 1.05 * 2.60 * 0.7 * d ^ 2) / N ^ 3 from by field_simp]
        apply div_nonneg (mul_nonneg hκk (by nlinarith [hN, hNpos])) (by positivity)

/-- **Top-level assembly of `prop:sharpthreshold`.**  With `N ≥ (729/128)d²`
and the sharpened inputs (`L_k ≤ 1.190`, `|L_i| ≤ 2.60/(N|ξ_i-ξ_k|)`, the
sharpened `Q_k^+ < 0.7d²`, and the `dΔ/2 ≤ 0.131` displacement window), the
same chain gives the improved margin `σ_k D_P(w) ≤ 1 - 0.55 κ_k/N²`. -/
theorem sharp_headline {N d lamk u σk DP Δ φk Lk : ℝ} {s : Finset ℕ} {η L q : ℕ → ℝ}
    (hN : 0 < N) (hd : 0 < d) (hlamk : 0 < lamk) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσ : σk ^ 2 = 1)
    (hNreg : 729 / 128 * d ^ 2 ≤ N)
    (hΔlo : 1.91 * (1 + u) / (N * lamk) ≤ Δ) (hΔhi : d * Δ / 2 ≤ 0.131)
    (hφk0 : 0 ≤ φk) (hφk : φk ≤ 2.049 * u / (N * lamk))
    (hLk0 : 0 ≤ Lk) (hLk : Lk ≤ 1.190)
    (hterm : ∀ i ∈ s, η i * L i ≤ 1.05 * 2.60 * (2 * d ^ 2 / lamk ^ 2) * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 0.7 * d ^ 2)
    (honesided : σk * (DP - σk) ≤ -(1 - Real.cos (d * Δ)) + (1 - Real.cos (d * φk)) * Lk
                                   + ∑ i ∈ s, η i * L i) :
    σk * DP ≤ 1 - 0.55 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 := by
  have hκk0 : (0 : ℝ) < 2 * d ^ 2 / lamk ^ 2 := by positivity
  have hDef : 0.905 * (2 * d ^ 2 / lamk ^ 2) * (1 + u) ^ 2 / N ^ 2 ≤ 1 - Real.cos (d * Δ) := by
    have hℓ0 : (0 : ℝ) ≤ 1.91 * (1 + u) * d / (N * lamk) := by positivity
    have hℓu : 1.91 * (1 + u) * d / (N * lamk) ≤ d * Δ := by
      calc 1.91 * (1 + u) * d / (N * lamk) = d * (1.91 * (1 + u) / (N * lamk)) := by ring
        _ ≤ d * Δ := mul_le_mul_of_nonneg_left hΔlo hd.le
    have huβ : d * Δ ≤ 0.262 := by linarith
    have hdef := deficiency_lower hℓ0 hℓu huβ (by norm_num)
    refine le_trans ?_ hdef
    rw [← sub_nonneg,
      show (1 - 5 / 48 * (0.262 : ℝ) ^ 2) * (1.91 * (1 + u) * d / (N * lamk)) ^ 2 / 2
          - 0.905 * (2 * d ^ 2 / lamk ^ 2) * (1 + u) ^ 2 / N ^ 2
        = ((1 - 5 / 48 * (0.262 : ℝ) ^ 2) * 1.91 ^ 2 / 2 - 0.905 * 2) * ((1 + u) ^ 2 * d ^ 2)
          / (N ^ 2 * lamk ^ 2) from by field_simp]
    apply div_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)
  have hηk : 1 - Real.cos (d * φk) ≤ 1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 :=
    penalty_bound (δ := u) hN hlamk hd hφk0 (by rw [abs_of_nonneg hu0]; exact hφk)
  have hpen : (1 - Real.cos (d * φk)) * Lk ≤ 1.25 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
    have hX : (0 : ℝ) ≤ (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by positivity
    calc (1 - Real.cos (d * φk)) * Lk
        ≤ (1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) * 1.190 := mul_le_mul hηk hLk hLk0 (by positivity)
      _ ≤ 1.25 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
          rw [show 1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 * 1.190
                = 1.2495 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring,
              show 1.25 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2
                = 1.25 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hX
  have hcross : ∑ i ∈ s, η i * L i ≤ 0.336 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 :=
    sharp_cross_sum_bound s (fun i => η i * L i) q hNreg hN hκk0.le hterm hq
  exact assembly_general hN hκk0 hσ honesided hDef hpen hcross
    (sharp_concavity_margin hu0 hu1) (by norm_num)

end ApproxDegOr
