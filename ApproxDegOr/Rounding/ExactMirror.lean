import ApproxDegOr.Univariate.SharpPhase
import ApproxDegOr.Rounding.Mirror

set_option linter.style.header false

/-!
# Exact mirror monotonicity and the full-range margins (`lem:exactmirror`, `cor:margin`)

The pointwise mechanism behind `thm:inwardexp`: for a rounding with gaps
`≥ 2`, `δ_k ≤ 0`, and the tested point `w = t_k − 1`, writing
`t_k = x(θ_k − φ)`, `w = x(θ_k − Ψ)` in the Chebyshev substitution
`x(θ) = (n−1)/2·(1 − cos θ)`,

* `exact_mirror_sines` / `exact_mirror`: `dΨ ≤ π` and, *exactly*,

  `Def(w) − η_k = 2·sin(d(Ψ+φ)/2)·sin(d(Ψ−φ)/2) > 0`,
  `1 = (n−1)·sin(θ_k − (Ψ+φ)/2)·sin((Ψ−φ)/2)`,

  where `Def(w) = 1 − σ_k T̃(w)` and `η_k = 1 − σ_k T̃(t_k)`: the main
  comparison inside `conj:inward` is exact at every `(n, d)`, with no
  constants at all.
* `mirror_crossterm_reduction`: consequently, by the sign structure of
  `eq:onesided` (`mirror_onesided_geom`), `conj:inward` at coordinate `k` is
  implied by the pure cross-term bound
  `η_k(L_k(w) − 1) + ∑_{i>k} η_i|L_i(w)| ≤ Def(w) − η_k`.
* `mirror_margin` (`cor:margin`): with `b = d(Ψ−φ)/2 ∈ (0, π/2)` and
  `p = (Ψ+φ)/2`, the margin admits the clean full-range lower bounds

  `Def(w) − η_k ≥ 2 sin²b ≥ 8d²/(π²(n−1)²·sin²(θ_k − p)) ≥ κ_k/(π²(n−1)²)`,
  `Def(w) − η_k ≥ sin(dΨ)·2d/(π(n−1)·sin(θ_k − p))`,

  with `κ_k = 2d²/sin²(kπ/d)`, valid through the entire range `dΨ ≤ π` with
  no small-angle hypothesis.

By reflection the same statements cover `δ_k ≥ 0` with `w = t_k + 1`.
-/

namespace ApproxDegOr

open Polynomial Finset Real

/-- The Chebyshev substitution `x(θ) = (n−1)/2·(1 − cos θ)`. -/
noncomputable def xAng (n : ℕ) (θ : ℝ) : ℝ := ((n : ℝ) - 1) / 2 * (1 - Real.cos θ)

lemma sNode_eq_xAng (n d k : ℕ) : sNode n d k = xAng n ((k : ℝ) * π / (d : ℝ)) := rfl

/-- `sin x ≤ x` for `x ≥ 0`. -/
lemma sin_le_self {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  · exact le_of_lt (Real.sin_lt hx')

/-- The key evaluation: `σ_k·T̃(x(θ_k − ψ)) = cos(dψ)`. -/
lemma sigma_Tch_xAng {n d : ℕ} (hd : 1 ≤ d) (hNpos : (0 : ℝ) < (n : ℝ) - 1)
    (k : ℕ) (ψ : ℝ) :
    (-1 : ℝ) ^ (d + k) * (Tch n d).eval (xAng n ((k : ℝ) * π / (d : ℝ) - ψ))
      = Real.cos ((d : ℝ) * ψ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hNne : ((n : ℝ) - 1) ≠ 0 := ne_of_gt hNpos
  rw [xAng, Tch_eval]
  have h1 : 2 * (((n : ℝ) - 1) / 2 * (1 - Real.cos ((k : ℝ) * π / (d : ℝ) - ψ)))
        / ((n : ℝ) - 1) - 1
      = Real.cos (π - ((k : ℝ) * π / (d : ℝ) - ψ)) := by
    rw [Real.cos_pi_sub]
    field_simp
    ring
  rw [h1, Polynomial.Chebyshev.T_real_cos]
  have h2 : ((d : ℤ) : ℝ) * (π - ((k : ℝ) * π / (d : ℝ) - ψ))
      = ((d : ℤ) : ℝ) * π - ((k : ℝ) * π - (d : ℝ) * ψ) := by
    push_cast
    field_simp
  rw [h2, Real.cos_int_mul_pi_sub, Real.cos_sub, Real.cos_nat_mul_pi,
    Real.sin_nat_mul_pi, zero_mul, add_zero]
  rw [show ((d : ℤ)) = ((d : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [show ((-1 : ℝ) ^ (d + k)) * ((-1 : ℝ) ^ d * ((-1 : ℝ) ^ k * Real.cos ((d : ℝ) * ψ)))
      = ((-1 : ℝ) ^ (d + k + (d + k))) * Real.cos ((d : ℝ) * ψ) from by
    rw [pow_add ((-1 : ℝ)) (d + k) (d + k), pow_add ((-1 : ℝ)) d k]
    ring]
  rw [show d + k + (d + k) = 2 * (d + k) from by ring, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- **`lem:exactmirror`, the two displays** (hypothesis form): if
`t_k = x(θ_k − φ)`, `w = x(θ_k − Ψ)` with `0 ≤ φ < Ψ` and `dΨ ≤ π`, then the
margin is an exact positive sine product and the unit distance constrains the
angles exactly. -/
theorem exact_mirror_sines {n d : ℕ} (hd : 1 ≤ d) (hNpos : (0 : ℝ) < (n : ℝ) - 1)
    {k : ℕ} {tk w φ Ψ : ℝ}
    (hxφ : xAng n ((k : ℝ) * π / (d : ℝ) - φ) = tk)
    (hxΨ : xAng n ((k : ℝ) * π / (d : ℝ) - Ψ) = w)
    (hφ0 : 0 ≤ φ) (hφΨ : φ < Ψ) (hΨπ : (d : ℝ) * Ψ ≤ π) :
    ((1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval w)
        - (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval tk)
      = 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) * Real.sin ((d : ℝ) * (Ψ - φ) / 2))
    ∧ (0 < 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) * Real.sin ((d : ℝ) * (Ψ - φ) / 2))
    ∧ (tk - w = ((n : ℝ) - 1)
        * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) * Real.sin ((Ψ - φ) / 2)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← hxφ, ← hxΨ, sigma_Tch_xAng hd hNpos k Ψ, sigma_Tch_xAng hd hNpos k φ]
    have h2 := Real.cos_sub_cos ((d : ℝ) * φ) ((d : ℝ) * Ψ)
    have h3 : ((d : ℝ) * φ - (d : ℝ) * Ψ) / 2 = -((d : ℝ) * (Ψ - φ) / 2) := by ring
    have h4 : ((d : ℝ) * φ + (d : ℝ) * Ψ) / 2 = (d : ℝ) * (Ψ + φ) / 2 := by ring
    rw [h3, h4, Real.sin_neg] at h2
    linarith [h2]
  · have hB0 : 0 < (d : ℝ) * (Ψ - φ) / 2 := by
      have := mul_pos hdpos (show (0 : ℝ) < Ψ - φ by linarith)
      linarith
    have hid : (d : ℝ) * (Ψ + φ) / 2 = (d : ℝ) * Ψ - (d : ℝ) * (Ψ - φ) / 2 := by ring
    have hA : (d : ℝ) * (Ψ + φ) / 2 < π := by linarith
    have hid2 : (d : ℝ) * (Ψ + φ) / 2 - (d : ℝ) * (Ψ - φ) / 2 = (d : ℝ) * φ := by ring
    have hdφ : 0 ≤ (d : ℝ) * φ := mul_nonneg (le_of_lt hdpos) hφ0
    exact mul_pos (mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) hA))
      (Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith))
  · rw [← hxφ, ← hxΨ, xAng, xAng]
    have h2 := Real.cos_sub_cos ((k : ℝ) * π / (d : ℝ) - Ψ) ((k : ℝ) * π / (d : ℝ) - φ)
    have h3 : (((k : ℝ) * π / (d : ℝ) - Ψ) + ((k : ℝ) * π / (d : ℝ) - φ)) / 2
        = (k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2 := by ring
    have h4 : (((k : ℝ) * π / (d : ℝ) - Ψ) - ((k : ℝ) * π / (d : ℝ) - φ)) / 2
        = -((Ψ - φ) / 2) := by ring
    rw [h3, h4, Real.sin_neg] at h2
    linear_combination (((n : ℝ) - 1) / 2) * h2

/-- `x(2·arcsin √(z/(n−1))) = z`, with the angle in `[0, π]`. -/
lemma xAng_arcsin {n : ℕ} (hNpos : (0 : ℝ) < (n : ℝ) - 1) {z : ℝ} (h0 : 0 ≤ z)
    (h1 : z ≤ (n : ℝ) - 1) :
    xAng n (2 * Real.arcsin (Real.sqrt (z / ((n : ℝ) - 1)))) = z ∧
    0 ≤ 2 * Real.arcsin (Real.sqrt (z / ((n : ℝ) - 1))) ∧
    2 * Real.arcsin (Real.sqrt (z / ((n : ℝ) - 1))) ≤ π := by
  set y : ℝ := Real.sqrt (z / ((n : ℝ) - 1)) with hydef
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy1 : y ≤ 1 := by
    rw [hydef]
    calc Real.sqrt (z / ((n : ℝ) - 1))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by rw [div_le_one hNpos]; exact h1)
      _ = 1 := Real.sqrt_one
  have hsin : Real.sin (Real.arcsin y) = y := Real.sin_arcsin (by linarith) hy1
  have hyy : y ^ 2 = z / ((n : ℝ) - 1) := by
    rw [hydef]
    exact Real.sq_sqrt (div_nonneg h0 (le_of_lt hNpos))
  refine ⟨?_, ?_, ?_⟩
  · have hcos : Real.cos (2 * Real.arcsin y) = 1 - 2 * y ^ 2 := by
      rw [Real.cos_two_mul' (Real.arcsin y), hsin]
      have := Real.sin_sq_add_cos_sq (Real.arcsin y)
      rw [hsin] at this
      linarith
    rw [xAng, hcos, hyy]
    have hNne : ((n : ℝ) - 1) ≠ 0 := ne_of_gt hNpos
    field_simp
    ring
  · have := Real.arcsin_nonneg.mpr hy0
    linarith
  · have := Real.arcsin_le_pi_div_two y
    linarith

/-- Order transfer along the substitution: `x` is strictly increasing on
`[0, π]`, so values order the angles. -/
lemma xAng_le_of_le {n : ℕ} (hNpos : (0 : ℝ) < (n : ℝ) - 1) {a b : ℝ}
    (_ha : 0 ≤ a) (haπ : a ≤ π) (hb : 0 ≤ b) (_hbπ : b ≤ π)
    (h : xAng n a ≤ xAng n b) : a ≤ b := by
  by_contra hcon
  rw [not_le] at hcon
  have hcc := Real.cos_lt_cos_of_nonneg_of_le_pi hb haπ hcon
  rw [xAng, xAng] at h
  nlinarith

lemma xAng_lt_of_lt {n : ℕ} (hNpos : (0 : ℝ) < (n : ℝ) - 1) {a b : ℝ}
    (_ha : 0 ≤ a) (haπ : a ≤ π) (hb : 0 ≤ b) (_hbπ : b ≤ π)
    (h : xAng n a < xAng n b) : a < b := by
  by_contra hcon
  rw [not_lt] at hcon
  have hcc := Real.cos_le_cos_of_nonneg_of_le_pi hb haπ hcon
  rw [xAng, xAng] at h
  nlinarith

set_option maxHeartbeats 1600000 in
-- long `nlinarith`/`field_simp` certificates in the angle estimates
/-- **`lem:exactmirror`** (existence form): for a rounding node `t_k ≤ s_k`
whose tested point `w = t_k − 1` still lies above `s_{k−1}` (gaps `≥ 2`), the
mirror angles exist with `dΨ ≤ π`, the margin `Def(w) − η_k` is the exact
positive sine product, and the unit distance pins the angles:
`1 = (n−1)·sin(θ_k − (Ψ+φ)/2)·sin((Ψ−φ)/2)`. -/
theorem exact_mirror {n d : ℕ} {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hNpos : (0 : ℝ) < (n : ℝ) - 1) {tk : ℝ}
    (hδk : tk ≤ sNode n d k) (hw0 : 0 ≤ tk - 1)
    (hws : sNode n d (k - 1) ≤ tk - 1) :
    ∃ φ Ψ : ℝ, 0 ≤ φ ∧ φ < Ψ ∧ (d : ℝ) * Ψ ≤ π ∧
      xAng n ((k : ℝ) * π / (d : ℝ) - φ) = tk ∧
      xAng n ((k : ℝ) * π / (d : ℝ) - Ψ) = tk - 1 ∧
      ((1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (tk - 1))
          - (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval tk)
        = 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) * Real.sin ((d : ℝ) * (Ψ - φ) / 2)) ∧
      (0 < 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) * Real.sin ((d : ℝ) * (Ψ - φ) / 2)) ∧
      (1 = ((n : ℝ) - 1)
          * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) * Real.sin ((Ψ - φ) / 2)) := by
  have hd : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hkdR : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hkd
  -- ranges of the target values
  have htk1 : tk ≤ (n : ℝ) - 1 := le_trans hδk (sNode_le n d hNpos k)
  have hw1 : tk - 1 ≤ (n : ℝ) - 1 := by linarith
  -- the two angles
  obtain ⟨hxtk, hθtk0, hθtkπ⟩ := xAng_arcsin hNpos (by linarith : (0:ℝ) ≤ tk) htk1
  obtain ⟨hxw, hθw0, hθwπ⟩ := xAng_arcsin hNpos hw0 hw1
  set θtk : ℝ := 2 * Real.arcsin (Real.sqrt (tk / ((n : ℝ) - 1))) with hθtkdef
  set θw : ℝ := 2 * Real.arcsin (Real.sqrt ((tk - 1) / ((n : ℝ) - 1))) with hθwdef
  -- the s-nodes as angles
  have hθk0 : (0 : ℝ) ≤ (k : ℝ) * π / (d : ℝ) := by positivity
  have hθkπ : (k : ℝ) * π / (d : ℝ) ≤ π := by
    rw [div_le_iff₀ hdpos]
    nlinarith [Real.pi_pos]
  have hθk1π : (0 : ℝ) ≤ ((k : ℝ) - 1) * π / (d : ℝ) := by
    have := Real.pi_pos
    have h1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    positivity
  have hθk1π' : ((k : ℝ) - 1) * π / (d : ℝ) ≤ π := by
    rw [div_le_iff₀ hdpos]
    nlinarith [Real.pi_pos]
  have hsk1 : sNode n d (k - 1) = xAng n (((k : ℝ) - 1) * π / (d : ℝ)) := by
    rw [sNode_eq_xAng]
    congr 2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  -- order transfers
  have hφ0 : θtk ≤ (k : ℝ) * π / (d : ℝ) := by
    refine xAng_le_of_le hNpos hθtk0 hθtkπ hθk0 hθkπ ?_
    rw [hxtk, ← sNode_eq_xAng]
    exact hδk
  have hΨφ : θw < θtk := by
    refine xAng_lt_of_lt hNpos hθw0 hθwπ hθtk0 hθtkπ ?_
    rw [hxtk, hxw]
    linarith
  have hΨub : ((k : ℝ) - 1) * π / (d : ℝ) ≤ θw := by
    refine xAng_le_of_le hNpos hθk1π hθk1π' hθw0 hθwπ ?_
    rw [hxw, ← hsk1]
    exact hws
  refine ⟨(k : ℝ) * π / (d : ℝ) - θtk, (k : ℝ) * π / (d : ℝ) - θw,
    by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · -- `dΨ ≤ π`
    have h1 : (k : ℝ) * π / (d : ℝ) - θw ≤ π / (d : ℝ) := by
      have h2 : (k : ℝ) * π / (d : ℝ) - ((k : ℝ) - 1) * π / (d : ℝ) = π / (d : ℝ) := by
        field_simp
        ring
      linarith
    calc (d : ℝ) * ((k : ℝ) * π / (d : ℝ) - θw) ≤ (d : ℝ) * (π / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hdpos)
      _ = π := by field_simp
  · rw [show (k : ℝ) * π / (d : ℝ) - ((k : ℝ) * π / (d : ℝ) - θtk) = θtk from by ring]
    exact hxtk
  · rw [show (k : ℝ) * π / (d : ℝ) - ((k : ℝ) * π / (d : ℝ) - θw) = θw from by ring]
    exact hxw
  · -- the sine identities, from `exact_mirror_sines`
    have h1 : (d : ℝ) * ((k : ℝ) * π / (d : ℝ) - θw) ≤ π := by
      have h2 : (k : ℝ) * π / (d : ℝ) - θw ≤ π / (d : ℝ) := by
        have h3 : (k : ℝ) * π / (d : ℝ) - ((k : ℝ) - 1) * π / (d : ℝ) = π / (d : ℝ) := by
          field_simp
          ring
        linarith
      calc (d : ℝ) * ((k : ℝ) * π / (d : ℝ) - θw) ≤ (d : ℝ) * (π / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hdpos)
        _ = π := by field_simp
    obtain ⟨hs1, hs2, hs3⟩ := exact_mirror_sines hd hNpos
      (k := k) (tk := tk) (w := tk - 1)
      (φ := (k : ℝ) * π / (d : ℝ) - θtk) (Ψ := (k : ℝ) * π / (d : ℝ) - θw)
      (by rw [show (k : ℝ) * π / (d : ℝ) - ((k : ℝ) * π / (d : ℝ) - θtk) = θtk from by
        ring]; exact hxtk)
      (by rw [show (k : ℝ) * π / (d : ℝ) - ((k : ℝ) * π / (d : ℝ) - θw) = θw from by
        ring]; exact hxw)
      (by linarith) (by linarith) h1
    refine ⟨hs1, hs2, ?_⟩
    linarith [hs3]

/-- **`lem:exactmirror`, the reduction** (its "consequently" clause): by the
sign structure of `eq:onesided` (`mirror_onesided_geom`), `conj:inward` at
coordinate `k` — that is, `σ_k D_P(t_k − 1) ≤ 1` — is implied by the pure
cross-term bound `η_k(L_k(w) − 1) + ∑_{i>k} η_i|L_i(w)| ≤ Def(w) − η_k`. -/
theorem mirror_crossterm_reduction {n d : ℕ} {t : ℕ → ℝ}
    (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hn1 : (1 : ℝ) < (n : ℝ))
    (hrange : ∀ i, i ≤ d → 0 ≤ t i ∧ t i ≤ (n : ℝ) - 1)
    (htd : t d = (n : ℝ) - 1)
    (hwlo : t (k - 1) < t k - 1)
    (hcross : (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (t k))
          * ((Lagrange.basis (range (d + 1)) t k).eval (t k - 1) - 1)
        + ∑ i ∈ Ico (k + 1) d, (1 - (-1 : ℝ) ^ (d + i) * (Tch n d).eval (t i))
            * |(Lagrange.basis (range (d + 1)) t i).eval (t k - 1)|
        ≤ (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (t k - 1))
          - (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (t k))) :
    (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k - 1) ≤ 1 := by
  have hd : 1 ≤ d := by omega
  have hNpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinj := injOn_of_adj hadj
  have hη : ∀ i, i ≤ d → 0 ≤ 1 - (-1 : ℝ) ^ (d + i) * (Tch n d).eval (t i) := by
    intro i hi
    obtain ⟨h0, h1⟩ := hrange i hi
    have habs := abs_Tch_le_one n d hNpos ⟨h0, h1⟩
    have h2 : (-1 : ℝ) ^ (d + i) * (Tch n d).eval (t i) ≤ 1 := by
      calc (-1 : ℝ) ^ (d + i) * (Tch n d).eval (t i)
          ≤ |(-1 : ℝ) ^ (d + i) * (Tch n d).eval (t i)| := le_abs_self _
        _ = |(Tch n d).eval (t i)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ 1 := habs
    linarith
  have hηd : (1 : ℝ) - (-1 : ℝ) ^ (d + d) * (Tch n d).eval (t d) = 0 := by
    rw [htd, ← sNode_last n d hd, Tch_eval_sNode n d hd hNpos (le_refl d),
      Nat.sub_self, pow_zero, mul_one, show d + d = 2 * d from by ring, pow_mul,
      neg_one_sq, one_pow]
    norm_num
  have h1 := mirror_onesided_geom hadj (DP_natDegree_le hinj) (natDegree_Tch_le n d)
    (fun i hi => DP_eval_node hinj hi) hk0 hkd hwlo
    (by linarith [hwlo] : t k - 1 < t k) hη hηd
  linarith

set_option maxHeartbeats 1600000 in
-- long `nlinarith`/`field_simp` certificates in the angle estimates
/-- **`cor:margin`** (full-range margin bounds): in the setting of
`lem:exactmirror`, with `b = d(Ψ−φ)/2` and `p = (Ψ+φ)/2`,

  `Def(w) − η_k ≥ 2 sin²b ≥ 8d²/(π²(n−1)²·sin²(θ_k − p)) ≥ κ_k/(π²(n−1)²)`

and `Def(w) − η_k ≥ sin(dΨ)·2d/(π(n−1)·sin(θ_k − p))`, where
`κ_k = 2d²/sin²(kπ/d)`. -/
theorem mirror_margin {n d : ℕ} (hNpos : (0 : ℝ) < (n : ℝ) - 1)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {tk φ Ψ : ℝ}
    (hxφ : xAng n ((k : ℝ) * π / (d : ℝ) - φ) = tk)
    (hxΨ : xAng n ((k : ℝ) * π / (d : ℝ) - Ψ) = tk - 1)
    (hφ0 : 0 ≤ φ) (hφΨ : φ < Ψ) (hΨπ : (d : ℝ) * Ψ ≤ π) :
    (2 * Real.sin ((d : ℝ) * (Ψ - φ) / 2) ^ 2
        ≤ (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (tk - 1))
          - (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval tk))
    ∧ (8 * (d : ℝ) ^ 2 / (π ^ 2 * ((n : ℝ) - 1) ^ 2
          * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) ^ 2)
        ≤ 2 * Real.sin ((d : ℝ) * (Ψ - φ) / 2) ^ 2)
    ∧ (2 * (d : ℝ) ^ 2 / Real.sin ((k : ℝ) * π / (d : ℝ)) ^ 2 / (π ^ 2 * ((n : ℝ) - 1) ^ 2)
        ≤ 8 * (d : ℝ) ^ 2 / (π ^ 2 * ((n : ℝ) - 1) ^ 2
          * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) ^ 2))
    ∧ (Real.sin ((d : ℝ) * Ψ) * (2 * (d : ℝ))
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))
        ≤ (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval (tk - 1))
          - (1 - (-1 : ℝ) ^ (d + k) * (Tch n d).eval tk)) := by
  have hd : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hkdR : (k : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hkd
  have hπ := Real.pi_pos
  obtain ⟨hs1, hs2, hs3⟩ := exact_mirror_sines hd hNpos hxφ hxΨ hφ0 hφΨ hΨπ
  -- abbreviate the four key angles
  have hB0 : 0 < (d : ℝ) * (Ψ - φ) / 2 := by
    have := mul_pos hdpos (show (0 : ℝ) < Ψ - φ by linarith)
    linarith
  have hBπ2 : (d : ℝ) * (Ψ - φ) / 2 ≤ π / 2 := by
    have hid : (d : ℝ) * (Ψ - φ) / 2 = (d : ℝ) * Ψ / 2 - (d : ℝ) * φ / 2 := by ring
    have hdφ : 0 ≤ (d : ℝ) * φ := mul_nonneg (le_of_lt hdpos) hφ0
    linarith
  have hidA : (d : ℝ) * (Ψ + φ) / 2 = (d : ℝ) * Ψ - (d : ℝ) * (Ψ - φ) / 2 := by ring
  have hdφ : 0 ≤ (d : ℝ) * φ := mul_nonneg (le_of_lt hdpos) hφ0
  have hidB : (d : ℝ) * (Ψ + φ) / 2 - (d : ℝ) * (Ψ - φ) / 2 = (d : ℝ) * φ := by ring
  have hAB : (d : ℝ) * (Ψ - φ) / 2 ≤ (d : ℝ) * (Ψ + φ) / 2 := by linarith
  have hAπ : (d : ℝ) * (Ψ + φ) / 2 ≤ π - (d : ℝ) * (Ψ - φ) / 2 := by linarith
  have hsinAB : Real.sin ((d : ℝ) * (Ψ - φ) / 2) ≤ Real.sin ((d : ℝ) * (Ψ + φ) / 2) :=
    sin_ge_sin_of_between hB0 hBπ2 hAB hAπ
  have hsinB0 : 0 < Real.sin ((d : ℝ) * (Ψ - φ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith)
  -- the mirror point `m = θ_k − p` and its sine
  have hp0 : 0 ≤ (Ψ + φ) / 2 := by linarith
  have hpub : (Ψ + φ) / 2 < Ψ := by linarith
  have hΨub : Ψ ≤ π / (d : ℝ) := by
    rw [le_div_iff₀ hdpos]
    linarith [hΨπ]
  have hθklo : π / (d : ℝ) ≤ (k : ℝ) * π / (d : ℝ) := by
    rw [div_le_div_iff₀ hdpos hdpos]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
      (le_of_lt hπ)) (le_of_lt hdpos)]
  have hθkhi : (k : ℝ) * π / (d : ℝ) ≤ π - π / (d : ℝ) := by
    rw [div_le_iff₀ hdpos]
    have h2 : (π - π / (d : ℝ)) * (d : ℝ) = π * (d : ℝ) - π := by field_simp
    rw [h2]
    nlinarith
  have hm0 : 0 < (k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2 := by linarith
  have hmπ : (k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2 < π := by linarith
  have hsinm : 0 < Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hm0 hmπ
  -- the distance relation, solved for `sin((Ψ−φ)/2)`
  have hdist : Real.sin ((Ψ - φ) / 2)
      = 1 / (((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2)) := by
    rw [eq_div_iff (ne_of_gt (mul_pos hNpos hsinm))]
    linarith [hs3]
  -- `sin b ≥ 2d/(π(n−1)·sin m)`
  have hsinb_lb : 2 * (d : ℝ)
        / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))
      ≤ Real.sin ((d : ℝ) * (Ψ - φ) / 2) := by
    have h1 := Real.mul_le_sin (le_of_lt hB0) hBπ2
    have h2 : Real.sin ((Ψ - φ) / 2) ≤ (Ψ - φ) / 2 := sin_le_self (by linarith)
    have h3 : (d : ℝ) * Real.sin ((Ψ - φ) / 2) ≤ (d : ℝ) * ((Ψ - φ) / 2) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hdpos)
    have h4 : 2 / π * ((d : ℝ) * Real.sin ((Ψ - φ) / 2))
        ≤ 2 / π * ((d : ℝ) * ((Ψ - φ) / 2)) := by
      have h5 : (0 : ℝ) ≤ 2 / π := by positivity
      exact mul_le_mul_of_nonneg_left h3 h5
    have h6 : 2 / π * ((d : ℝ) * ((Ψ - φ) / 2)) = 2 / π * ((d : ℝ) * (Ψ - φ) / 2) := by
      ring
    rw [hdist] at h4
    have h7 : 2 / π * ((d : ℝ)
          * (1 / (((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))))
        = 2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2)) := by
      field_simp
    rw [h7, h6] at h4
    calc 2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))
        ≤ 2 / π * ((d : ℝ) * (Ψ - φ) / 2) := h4
      _ ≤ Real.sin ((d : ℝ) * (Ψ - φ) / 2) := by
          have := Real.mul_le_sin (le_of_lt hB0) hBπ2
          calc 2 / π * ((d : ℝ) * (Ψ - φ) / 2)
              = 2 / π * ((d : ℝ) * (Ψ - φ) / 2) := rfl
            _ ≤ Real.sin ((d : ℝ) * (Ψ - φ) / 2) := this
  have hlb_pos : 0 < 2 * (d : ℝ)
      / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2)) := by
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `Def − η ≥ 2 sin²b`
    rw [hs1]
    nlinarith [hsinAB, hsinB0]
  · -- `2 sin²b ≥ 8d²/(π²N²sin²m)`
    have h1 : (2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))) ^ 2
        ≤ Real.sin ((d : ℝ) * (Ψ - φ) / 2) ^ 2 := by
      nlinarith [hsinb_lb, hlb_pos, hsinB0]
    have h2 : (2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))) ^ 2
        = 4 * (d : ℝ) ^ 2 / (π ^ 2 * ((n : ℝ) - 1) ^ 2
          * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) ^ 2) := by
      rw [div_pow]
      congr 1
      · ring
      · ring
    have h3 : 8 * (d : ℝ) ^ 2 / (π ^ 2 * ((n : ℝ) - 1) ^ 2
          * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) ^ 2)
        = 2 * ((2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))) ^ 2) := by
      rw [h2]
      ring
    rw [h3]
    linarith [h1]
  · -- `8d²/(π²N²sin²m) ≥ κ_k/(π²N²)`, i.e. `sin m ≤ 2 sin θ_k`
    have hsinθk : 0 < Real.sin ((k : ℝ) * π / (d : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · positivity
      · rw [div_lt_iff₀ hdpos]
        nlinarith
    have hsinp0 : 0 ≤ Real.sin ((Ψ + φ) / 2) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi hp0 ?_
      have : Ψ ≤ π := by
        calc Ψ ≤ π / (d : ℝ) := hΨub
          _ ≤ π := by
            rw [div_le_iff₀ hdpos]
            nlinarith
      linarith
    have hsinpθ : Real.sin ((Ψ + φ) / 2) ≤ Real.sin ((k : ℝ) * π / (d : ℝ)) := by
      have hβ2 : π / (d : ℝ) ≤ π / 2 := by
        rw [div_le_div_iff₀ hdpos (by norm_num)]
        nlinarith
      have h1 : Real.sin ((Ψ + φ) / 2) ≤ Real.sin (π / (d : ℝ)) := by
        have hmono := Real.strictMonoOn_sin.monotoneOn
        refine hmono ⟨by linarith, by linarith⟩
          ⟨by linarith [div_pos hπ hdpos], by linarith⟩ (by linarith [hpub, hΨub])
      have h2 : Real.sin (π / (d : ℝ)) ≤ Real.sin ((k : ℝ) * π / (d : ℝ)) :=
        sin_ge_sin_of_between (div_pos hπ hdpos) hβ2 hθklo hθkhi
      linarith
    have hkey : Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2)
        ≤ 2 * Real.sin ((k : ℝ) * π / (d : ℝ)) := by
      rw [Real.sin_sub]
      have hc1 := Real.abs_cos_le_one ((Ψ + φ) / 2)
      have hc2 := Real.abs_cos_le_one ((k : ℝ) * π / (d : ℝ))
      have ha1 := abs_le.mp hc1
      have ha2 := abs_le.mp hc2
      nlinarith [hsinθk, hsinp0, hsinpθ]
    have hsq : Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2) ^ 2
        ≤ 4 * Real.sin ((k : ℝ) * π / (d : ℝ)) ^ 2 := by
      nlinarith [hkey, hsinm, hsinθk]
    rw [div_div, div_le_div_iff₀
      (mul_pos (pow_pos hsinθk 2) (mul_pos (pow_pos hπ 2) (pow_pos hNpos 2)))
      (mul_pos (mul_pos (pow_pos hπ 2) (pow_pos hNpos 2)) (pow_pos hsinm 2))]
    nlinarith [mul_le_mul_of_nonneg_left hsq
      (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (π ^ 2 * ((n : ℝ) - 1) ^ 2) by positivity)]
  · -- `Def − η ≥ sin(dΨ)·2d/(πN·sin m)`
    have hsinA0 : 0 < Real.sin ((d : ℝ) * (Ψ + φ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hdΨ : Real.sin ((d : ℝ) * Ψ)
        ≤ 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) := by
      have hsplit : (d : ℝ) * Ψ = (d : ℝ) * (Ψ + φ) / 2 + (d : ℝ) * (Ψ - φ) / 2 := by
        ring
      rw [hsplit, Real.sin_add]
      have hc1 := abs_le.mp (Real.abs_cos_le_one ((d : ℝ) * (Ψ - φ) / 2))
      have hc2 := abs_le.mp (Real.abs_cos_le_one ((d : ℝ) * (Ψ + φ) / 2))
      nlinarith [hsinA0, hsinB0, hsinAB]
    have hsindΨ0 : 0 ≤ Real.sin ((d : ℝ) * Ψ) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ hΨπ
      have := mul_pos hdpos (show (0 : ℝ) < Ψ by linarith)
      linarith
    rw [hs1]
    have h1 : Real.sin ((d : ℝ) * Ψ) * (2 * (d : ℝ))
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))
        = Real.sin ((d : ℝ) * Ψ) * (2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2))) := by
      ring
    rw [h1]
    calc Real.sin ((d : ℝ) * Ψ) * (2 * (d : ℝ)
          / (π * ((n : ℝ) - 1) * Real.sin ((k : ℝ) * π / (d : ℝ) - (Ψ + φ) / 2)))
        ≤ Real.sin ((d : ℝ) * Ψ) * Real.sin ((d : ℝ) * (Ψ - φ) / 2) :=
          mul_le_mul_of_nonneg_left hsinb_lb hsindΨ0
      _ ≤ 2 * Real.sin ((d : ℝ) * (Ψ + φ) / 2) * Real.sin ((d : ℝ) * (Ψ - φ) / 2) :=
          mul_le_mul_of_nonneg_right hdΨ (le_of_lt hsinB0)

end ApproxDegOr
