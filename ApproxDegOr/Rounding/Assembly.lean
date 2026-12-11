import ApproxDegOr.Rounding.Deficiency

set_option linter.style.header false

/-!
# Step-6 assembly of `thm:inwardexp`

Step 6 of `thm:inwardexp` combines the one-sided mirror inequality `eq:onesided`
(Step 2) with the deficiency/penalty bounds (Step 5) and the outward cross-sum
bound to reach the headline `σ_k D_P(w) ≤ 1 - 0.015 κ_k/N²`.

The decisive arithmetic — the concavity argument that turns the term bounds into
the negative margin — is `concavity_margin` / `inward_assembly` below.  The
term-level inputs are taken as hypotheses: the deficiency `Def ≥ 0.907 κ a²/N²`
and penalty `η_k L_k ≤ 1.332 κ u²/N²` are Step 5 (`deficiency_bound`,
`penalty_bound`), and the cross-sum bound `cross ≤ 0.8905 κ/N²` packages the
Lagrange-factor estimates `L_k(w) ≤ 1.268`, `|L_i(w)| ≤ 3.434/(N|ξ_i-ξ_k|)`
(with `M_ik = 1` from the constancy of `W_i = ∏_{j≠i}|ξ_i-ξ_j|` via
`ω'(cos θ_i) = (-1)^i d 2^{1-d}`) times the `Q_k^+ < (5/3)d²` bound — the
polynomial-interpolation content, not reproduced here.
-/

namespace ApproxDegOr

open Real Finset

/-- The concavity fact behind Step 6's assembly: `f(u) = 0.907(1+u)² - 1.331u²`
is concave with `f(0) = 0.907`, `f(1) = 2.297`, hence `f(u) ≥ 0.907` on `[0,1]`. -/
lemma concavity_margin {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (0.906 : ℝ) ≤ 0.906 * (1 + u) ^ 2 - 1.332 * u ^ 2 := by
  nlinarith [mul_nonneg hu0 (by nlinarith : (0:ℝ) ≤ 1.812 - 0.426 * u)]

/-- **Step-6 assembly** of `thm:inwardexp`.  Feeding Step-5's deficiency and
penalty bounds and the outward cross-sum bound into the one-sided mirror
inequality `eq:onesided` yields the headline `σ_k D_P(w) ≤ 1 - 0.015 κ_k/N²`.

Here `Def = Def(w)`, `ηkLk = η_k L_k(w)`, `cross = ∑_{i>k} η_i |L_i(w)|`,
`a = 1 + u` with `u = -δ_k ∈ [0,1]`; the coefficient `1.332 ≥ 1.05·1.268`
(penalty × `L_k`-bound) and `0.8905 ≥ 1.05·3.434·(20/81)` (cross-sum × the
`Q_k^+ < (5/3)d²`, `N ≥ 27d²/4` bound). -/
lemma inward_assembly {σk DP Def ηkLk cross κ N u : ℝ}
    (hN : 0 < N) (hκ : 0 < κ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσ : σk ^ 2 = 1)
    (honesided : σk * (DP - σk) ≤ -Def + ηkLk + cross)
    (hDef : 0.906 * κ * (1 + u) ^ 2 / N ^ 2 ≤ Def)
    (hpen : ηkLk ≤ 1.332 * κ * u ^ 2 / N ^ 2)
    (hcross : cross ≤ 0.8905 * κ / N ^ 2) :
    σk * DP ≤ 1 - 0.015 * κ / N ^ 2 := by
  have hexp : σk * DP = σk * (DP - σk) + 1 := by linear_combination hσ
  have hκN : (0 : ℝ) < κ / N ^ 2 := by positivity
  have hconc := mul_le_mul_of_nonneg_left (concavity_margin hu0 hu1) hκN.le
  rw [show (0.906:ℝ) * κ * (1 + u) ^ 2 / N ^ 2 = κ / N ^ 2 * (0.906 * (1 + u) ^ 2) from by ring] at hDef
  rw [show (1.332:ℝ) * κ * u ^ 2 / N ^ 2 = κ / N ^ 2 * (1.332 * u ^ 2) from by ring] at hpen
  rw [show (0.8905:ℝ) * κ / N ^ 2 = κ / N ^ 2 * 0.8905 from by ring] at hcross
  rw [hexp, show (1:ℝ) - 0.015 * κ / N ^ 2 = 1 - κ / N ^ 2 * 0.015 from by ring]
  nlinarith [honesided, hDef, hpen, hcross, hconc]

/-- **Cross-sum assembly.**  The outward sum `∑ η_i |L_i(w)|`, with each term
`≤ 1.05·3.434·κ_k q_i/N³` (penalty × `|L_i| ≤ 3.434/(N|ξ_i-ξ_k|)`, `κ_i/κ_k`
ratio folded into `q_i = (λ_k/λ_i)²/(ξ_i-ξ_k)`) and `∑ q_i ≤ (5/3)d²`
(`Qk_plus_lt'`), is `≤ 0.8905 κ_k/N²` when `N ≥ (27/4)d²`. -/
lemma cross_sum_bound {N κk d : ℝ} (s : Finset ℕ) (term q : ℕ → ℝ)
    (hN : 27 / 4 * d ^ 2 ≤ N) (hNpos : 0 < N) (hκk : 0 ≤ κk)
    (hterm : ∀ i ∈ s, term i ≤ 1.05 * 3.434 * κk * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 5 / 3 * d ^ 2) :
    ∑ i ∈ s, term i ≤ 0.8905 * κk / N ^ 2 := by
  calc ∑ i ∈ s, term i
      ≤ ∑ i ∈ s, 1.05 * 3.434 * κk * q i / N ^ 3 := Finset.sum_le_sum hterm
    _ = 1.05 * 3.434 * κk / N ^ 3 * ∑ i ∈ s, q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1.05 * 3.434 * κk / N ^ 3 * (5 / 3 * d ^ 2) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 0.8905 * κk / N ^ 2 := by
        rw [← sub_nonneg,
          show 0.8905 * κk / N ^ 2 - 1.05 * 3.434 * κk / N ^ 3 * (5 / 3 * d ^ 2)
            = κk * (0.8905 * N - 1.05 * 3.434 * (5 / 3) * d ^ 2) / N ^ 3 from by field_simp]
        apply div_nonneg (mul_nonneg hκk (by nlinarith [hN, hNpos])) (by positivity)

/-- **Top-level assembly of `thm:inwardexp`.**  Chaining the step lemmas —
`deficiency_bound` (Step 5), `penalty_bound` (Step 5) times `L_k ≤ 1.268`,
`cross_sum_bound` (packaging Step-4 `eq:psi`, the `|L_i|` estimates and
`Qk_plus_lt'`), and `inward_assembly` (Step 6) — yields the headline
`σ_k D_P(w) ≤ 1 - 0.015 κ_k/N²`, `κ_k = 2d²/λ_k²`. -/
theorem inwardexp_headline {N d lamk u σk DP Δ φk Lk : ℝ} {s : Finset ℕ} {η L q : ℕ → ℝ}
    (hN : 0 < N) (hd : 0 < d) (hlamk : 0 < lamk) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσ : σk ^ 2 = 1)
    (hNreg : 27 / 4 * d ^ 2 ≤ N)
    (hΔlo : 1.91 * (1 + u) / (N * lamk) ≤ Δ) (hΔhi : d * Δ / 2 ≤ 0.12)
    (hφk0 : 0 ≤ φk) (hφk : φk ≤ 2.049 * u / (N * lamk))
    (hLk0 : 0 ≤ Lk) (hLk : Lk ≤ 1.268)
    (hterm : ∀ i ∈ s, η i * L i ≤ 1.05 * 3.434 * (2 * d ^ 2 / lamk ^ 2) * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 5 / 3 * d ^ 2)
    (honesided : σk * (DP - σk) ≤ -(1 - Real.cos (d * Δ)) + (1 - Real.cos (d * φk)) * Lk
                                   + ∑ i ∈ s, η i * L i) :
    σk * DP ≤ 1 - 0.015 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 := by
  have hκk0 : (0 : ℝ) < 2 * d ^ 2 / lamk ^ 2 := by positivity
  have hDef : 0.906 * (2 * d ^ 2 / lamk ^ 2) * (1 + u) ^ 2 / N ^ 2 ≤ 1 - Real.cos (d * Δ) :=
    deficiency_bound hN hlamk hd (by linarith) hΔlo hΔhi
  have hηk : 1 - Real.cos (d * φk) ≤ 1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
    have h := penalty_bound (N := N) (d := d) (lam := lamk) (δ := u) (φ := φk) hN hlamk hd hφk0
      (by rw [abs_of_nonneg hu0]; exact hφk)
    exact h
  have hpen : (1 - Real.cos (d * φk)) * Lk ≤ 1.332 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
    have hX : (0 : ℝ) ≤ (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by positivity
    calc (1 - Real.cos (d * φk)) * Lk
        ≤ (1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) * 1.268 :=
          mul_le_mul hηk hLk hLk0 (by positivity)
      _ ≤ 1.332 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
          rw [show 1.05 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 * 1.268
                = 1.3314 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring,
              show 1.332 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2
                = 1.332 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hX
  have hcross : ∑ i ∈ s, η i * L i ≤ 0.8905 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 :=
    cross_sum_bound s (fun i => η i * L i) q hNreg hN hκk0.le hterm hq
  exact inward_assembly hN hκk0 hu0 hu1 hσ honesided hDef hpen hcross

end ApproxDegOr
