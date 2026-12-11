import ApproxDegOr.Rounding.KCardinal
import ApproxDegOr.Rounding.SharpThreshold
import ApproxDegOr.Rounding.SharpSumBounds
import ApproxDegOr.Rounding.ChebBridge

set_option linter.style.header false

/-!
# The `3.9d²` margin assembly and mirror capstone (`prop:kthreshold`)

The analogue of `sharp_headline`/`sharp_mirror` with the `K`-refined
constants of `prop:kthreshold` at `c = N/d² ≥ 39/10`, `d ≥ 4`:

* deficiency `0.86` (windows `1.87`, `dΔ/2 ≤ 0.1951`),
* penalty `1.073` (window `2.071`),
* cardinals `L_k ≤ 1.319`, `|L_i| ≤ 4.28/(N|ξ_i-ξ_k|)`,
* cross bound `0.825` (via `∑ q_i ≤ 0.7d²`, threshold-independent),
* margin `0.02·κ_k/N²` (`F(0) = -0.86 + 0.825 = -0.035`; the assembly
  quadratic is convex, `pc = 1.416 ≤ 3·dc`).
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- Convexity margin for the `3.9d²` assembly (`dc = 0.86`, `pc = 1.416`;
here `pc > dc`, and the endpoint bound uses `pc ≤ 3·dc`). -/
lemma conc_39 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (0.86 : ℝ) ≤ 0.86 * (1 + u) ^ 2 - 1.416 * u ^ 2 := by
  nlinarith [mul_nonneg hu0 (by nlinarith : (0 : ℝ) ≤ 1.72 - 0.556 * u)]

/-- Cross-sum bound at `3.9d²`: terms `≤ 1.073·4.28·κ_k q_i/N³` and
`∑ q_i ≤ 0.7d²` give `∑ ≤ 0.825·κ_k/N²`. -/
lemma cross_sum_39 {N κk d : ℝ} (s : Finset ℕ) (term q : ℕ → ℝ)
    (hN : 39 / 10 * d ^ 2 ≤ N) (hNpos : 0 < N) (hκk : 0 ≤ κk)
    (hterm : ∀ i ∈ s, term i ≤ 1.073 * 4.28 * κk * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 0.7 * d ^ 2) :
    ∑ i ∈ s, term i ≤ 0.825 * κk / N ^ 2 := by
  calc ∑ i ∈ s, term i
      ≤ ∑ i ∈ s, 1.073 * 4.28 * κk * q i / N ^ 3 := Finset.sum_le_sum hterm
    _ = 1.073 * 4.28 * κk / N ^ 3 * ∑ i ∈ s, q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 1.073 * 4.28 * κk / N ^ 3 * (0.7 * d ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ 0.825 * κk / N ^ 2 := by
        rw [← sub_nonneg,
          show 0.825 * κk / N ^ 2 - 1.073 * 4.28 * κk / N ^ 3 * (0.7 * d ^ 2)
            = κk * (0.825 * N - 1.073 * 4.28 * 0.7 * d ^ 2) / N ^ 3 from by
              field_simp
              try ring]
        apply div_nonneg (mul_nonneg hκk (by nlinarith [hN, hNpos])) (by positivity)

/-- Penalty bound with the `K`-refined window `2.071`:
`η = 1 - cos(dφ) ≤ 1.073·κ·δ²/N²`. -/
lemma penalty_39 {N d lam δ φ : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hd : 0 < d)
    (hφ0 : 0 ≤ φ) (hφ : φ ≤ 2.071 * |δ| / (N * lam)) :
    1 - Real.cos (d * φ) ≤ 1.073 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2 := by
  refine le_trans (one_sub_cos_le (d * φ)) ?_
  have hdφ0 : 0 ≤ d * φ := mul_nonneg hd.le hφ0
  have hub : d * φ ≤ 2.071 * |δ| * d / (N * lam) := by
    calc d * φ ≤ d * (2.071 * |δ| / (N * lam)) := mul_le_mul_of_nonneg_left hφ hd.le
      _ = 2.071 * |δ| * d / (N * lam) := by ring
  have hsq : (d * φ) ^ 2 ≤ (2.071 * |δ| * d / (N * lam)) ^ 2 := pow_le_pow_left₀ hdφ0 hub 2
  have hkey : (2.071 * |δ| * d / (N * lam)) ^ 2 / 2
      ≤ 1.073 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2 := by
    rw [← sub_nonneg,
      show 1.073 * (2 * d ^ 2 / lam ^ 2) * δ ^ 2 / N ^ 2
          - (2.071 * |δ| * d / (N * lam)) ^ 2 / 2
        = (1.073 * 2 - 2.071 ^ 2 / 2) * (δ ^ 2 * d ^ 2) / (N ^ 2 * lam ^ 2) from by
      rw [show (2.071 * |δ| * d / (N * lam)) ^ 2
          = 2.071 ^ 2 * |δ| ^ 2 * d ^ 2 / (N ^ 2 * lam ^ 2) from by ring, sq_abs]
      field_simp
      try ring]
    apply div_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)
  linarith [hsq]

/-- **Top-level assembly at `3.9d²`** (`prop:kthreshold`): with the refined
windows and cardinal bounds, `σ_k D_P(w) ≤ 1 - 0.02·κ_k/N²`. -/
theorem headline_39 {N d lamk u σk DP Δ φk Lk : ℝ} {s : Finset ℕ} {η L q : ℕ → ℝ}
    (hN : 0 < N) (hd : 0 < d) (hlamk : 0 < lamk) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hσ : σk ^ 2 = 1)
    (hNreg : 39 / 10 * d ^ 2 ≤ N)
    (hΔlo : 1.87 * (1 + u) / (N * lamk) ≤ Δ) (hΔhi : (d : ℝ) * Δ / 2 ≤ 0.1951)
    (hφk0 : 0 ≤ φk) (hφk : φk ≤ 2.071 * u / (N * lamk))
    (hLk0 : 0 ≤ Lk) (hLk : Lk ≤ 1.319)
    (hterm : ∀ i ∈ s, η i * L i ≤ 1.073 * 4.28 * (2 * d ^ 2 / lamk ^ 2) * q i / N ^ 3)
    (hq : ∑ i ∈ s, q i ≤ 0.7 * d ^ 2)
    (honesided : σk * (DP - σk) ≤ -(1 - Real.cos (d * Δ)) + (1 - Real.cos (d * φk)) * Lk
                                   + ∑ i ∈ s, η i * L i) :
    σk * DP ≤ 1 - 0.02 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 := by
  have hκk0 : (0 : ℝ) < 2 * d ^ 2 / lamk ^ 2 := by positivity
  have hDef : 0.86 * (2 * d ^ 2 / lamk ^ 2) * (1 + u) ^ 2 / N ^ 2 ≤ 1 - Real.cos (d * Δ) := by
    have hℓ0 : (0 : ℝ) ≤ 1.87 * (1 + u) * d / (N * lamk) := by positivity
    have hℓu : 1.87 * (1 + u) * d / (N * lamk) ≤ d * Δ := by
      calc 1.87 * (1 + u) * d / (N * lamk) = d * (1.87 * (1 + u) / (N * lamk)) := by ring
        _ ≤ d * Δ := mul_le_mul_of_nonneg_left hΔlo hd.le
    have huβ : d * Δ ≤ 0.3902 := by linarith
    have hdef := deficiency_lower hℓ0 hℓu huβ (by norm_num)
    refine le_trans ?_ hdef
    rw [← sub_nonneg,
      show (1 - 5 / 48 * (0.3902 : ℝ) ^ 2) * (1.87 * (1 + u) * d / (N * lamk)) ^ 2 / 2
          - 0.86 * (2 * d ^ 2 / lamk ^ 2) * (1 + u) ^ 2 / N ^ 2
        = ((1 - 5 / 48 * (0.3902 : ℝ) ^ 2) * 1.87 ^ 2 / 2 - 0.86 * 2) * ((1 + u) ^ 2 * d ^ 2)
          / (N ^ 2 * lamk ^ 2) from by field_simp]
    apply div_nonneg (mul_nonneg (by norm_num) (by positivity)) (by positivity)
  have hηk : 1 - Real.cos (d * φk) ≤ 1.073 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 :=
    penalty_39 (δ := u) hN hlamk hd hφk0 (by rw [abs_of_nonneg hu0]; exact hφk)
  have hpen : (1 - Real.cos (d * φk)) * Lk ≤ 1.416 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
    have hX : (0 : ℝ) ≤ (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by positivity
    calc (1 - Real.cos (d * φk)) * Lk
        ≤ (1.073 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) * 1.319 :=
          mul_le_mul hηk hLk hLk0 (by positivity)
      _ ≤ 1.416 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 := by
          rw [show 1.073 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2 * 1.319
                = 1.415287 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring,
              show 1.416 * (2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2
                = 1.416 * ((2 * d ^ 2 / lamk ^ 2) * u ^ 2 / N ^ 2) from by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) hX
  have hcross : ∑ i ∈ s, η i * L i ≤ 0.825 * (2 * d ^ 2 / lamk ^ 2) / N ^ 2 :=
    cross_sum_39 s (fun i => η i * L i) q hNreg hN hκk0.le hterm hq
  exact assembly_general hN hκk0 hσ honesided hDef hpen hcross
    (conc_39 hu0 hu1) (by norm_num)

/-- The cross-term algebra at the `3.9d²` constants. -/
lemma cross_term_eq_39 {dR N a b : ℝ} (ha : a ≠ 0) (ha1 : (1 : ℝ) - a ≠ 0)
    (hb : b ≠ 0) (hb1 : (1 : ℝ) - b ≠ 0) (hg : a - b ≠ 0) (hN : N ≠ 0) :
    1.073 * (2 * dR ^ 2 / (4 * a * (1 - a))) * 1 ^ 2 / N ^ 2 * (428 / 100 / (N * (a - b)))
      = 1.073 * 4.28 * (2 * dR ^ 2 / (4 * b * (1 - b)))
          * (b * (1 - b) / (a * (1 - a) * (a - b))) / N ^ 3 := by
  field_simp
  ring

/-- **The `3.9d²` mirror capstone** (`prop:kthreshold`, conditional on the
`K`-refined displacement windows). -/
theorem k_mirror {d k : ℕ} {N w Δ u : ℝ} {t φ : ℕ → ℝ} {D : ℝ[X]}
    (hd : 4 ≤ d) (hk0 : 0 < k) (hkd : k < d)
    (hNreg : 39 / 10 * (d : ℝ) ^ 2 ≤ N)
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hDdeg : D.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    (hclose : ∀ j ∈ Finset.range (d + 1), |t j - N * Real.sin (j * Real.pi / (2 * d)) ^ 2| ≤ 1)
    (ht : ∀ i, i ≤ d → t i = xNode N (i * Real.pi / d + φ i)) (hφd : φ d = 0)
    (hw : w = xNode N (k * Real.pi / d - Δ))
    (hwlo : t (k - 1) < w) (hwhi : w < t k) (hwtk : |w - t k| ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hΔlo : 1.87 * (1 + u) / (N * Real.sin (k * Real.pi / d)) ≤ Δ)
    (hΔhi : (d : ℝ) * Δ / 2 ≤ 0.1951)
    (hφk : |φ k| ≤ 2.071 * u / (N * Real.sin (k * Real.pi / d)))
    (hφi : ∀ i, k < i → i < d → |φ i| ≤ 2.071 / (N * Real.sin (i * Real.pi / d))) :
    (-1 : ℝ) ^ (d + k) * D.eval w
      ≤ 1 - 0.02 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2) / N ^ 2 := by
  have hdpos : 0 < d := by omega
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by nlinarith [sq_nonneg ((d : ℝ) - 4)]) hNreg
  have hlamk : 0 < Real.sin (k * Real.pi / d) := lam_pos hk0 hkd
  have hσ : ((-1 : ℝ) ^ (d + k)) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨d + k, by ring⟩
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
  have hLk0 : 0 ≤ (Lagrange.basis (range (d + 1)) t k).eval w :=
    (basis_pos_center hadj hk0 hkd hwlo hwhi).le
  have hLk : (Lagrange.basis (range (d + 1)) t k).eval w ≤ 1.319 :=
    le_trans (le_abs_self _)
      (le_trans (cardinal_bound_39 hd hk0 hkd hNreg hclose hwtk) (by norm_num))
  have hterm : ∀ i ∈ Ico (k + 1) d,
      (1 - Real.cos (d * φ i)) * |(Lagrange.basis (range (d + 1)) t i).eval w|
        ≤ 1.073 * 4.28 * (2 * (d : ℝ) ^ 2 / Real.sin (k * Real.pi / d) ^ 2)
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
    have habs : 1 - Real.cos ((d : ℝ) * φ i) = 1 - Real.cos ((d : ℝ) * |φ i|) := by
      rcases abs_cases (φ i) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, Real.cos_neg]
    have hpen : 1 - Real.cos ((d : ℝ) * φ i)
        ≤ 1.073 * (2 * (d : ℝ) ^ 2 / Real.sin (i * Real.pi / d) ^ 2) * 1 ^ 2 / N ^ 2 := by
      rw [habs]
      refine penalty_39 hN0 hlami hd0 (abs_nonneg _) ?_
      calc |φ i| ≤ 2.071 / (N * Real.sin (i * Real.pi / d)) := hφi i hik hid
        _ = 2.071 * |(1 : ℝ)| / (N * Real.sin (i * Real.pi / d)) := by norm_num
    have hξik : 0 < Real.sin (i * Real.pi / (2 * d)) ^ 2
        - Real.sin (k * Real.pi / (2 * d)) ^ 2 :=
      sub_pos.mpr (sin_sq_mono (d := d) (i := k) (j := i) hik hid.le)
    have hLi : |(Lagrange.basis (range (d + 1)) t i).eval w|
        ≤ 428 / 100 / (N * (Real.sin (i * Real.pi / (2 * d)) ^ 2
            - Real.sin (k * Real.pi / (2 * d)) ^ 2)) := by
      have h := interior_cardinal_39 hd hi0 hid hk0 hkd (by omega) hNreg hclose hwtk
      rwa [abs_of_pos hξik] at h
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
    exact cross_term_eq_39 h1 h2 h3 h4 hξik.ne' hN0.ne'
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
  exact headline_39 hN0 hd0 hlamk hu0 hu1 hσ hNreg hΔlo hΔhi (abs_nonneg _) hφk hLk0 hLk
    hterm hq honesided

end ApproxDegOr
