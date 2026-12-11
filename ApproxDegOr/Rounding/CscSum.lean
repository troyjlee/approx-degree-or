import Mathlib

set_option linter.style.header false
set_option linter.unusedSimpArgs false

/-!
# Toward the cosecant-squared sum (Step 3 of `thm:inwardexp` of [Lee])

The backbone of Step 3 is the classical identity

  `∑_{k=1}^{n-1} csc²(kπ/n) = (n² − 1)/3`

(with `n = 2d`, this is `∑_{i=1}^{2d-1} csc²(iπ/2d) = (4d²−1)/3`, halving by the
`i ↦ 2d−i` symmetry to `∑_{r=1}^{d-1} ξ_r⁻¹ = (2/3)(d²−1)`, the input to `Q_k^+`).

The proof routes through the `n`-th roots of unity `ω^k = e^{2πik/n}`.  Since
`|1 − ω^k|² = 4 sin²(kπ/n)`, the sum is `4 ∑ 1/|1 − ω^k|²`, and the latter is
`(n²−1)/12` from the two power sums `∑ 1/(1−ω^k)` and `∑ 1/(1−ω^k)²`, which are
the logarithmic derivatives at `1` of the geometric polynomial
`∏_{k=1}^{n-1}(X − ω^k) = ∑_{j<n} X^j`.

This file develops that machinery:

* `norm_one_sub_exp` — the modulus–sine bridge `‖1 − e^{iθ}‖ = 2|sin(θ/2)|`;
* `sum_inv_eq`, `sum_inv_sq_eq` — the general sum-over-roots identities
  `∑_r 1/(a−r) = P'(a)/P(a)` and `∑_r 1/(a−r)² = (P'/P)² − P''/P` for
  `P = ∏(X − r)` (the algebraic heart);
* `prod_eq_geom` — the root factorization `∏_{k=1}^{n-1}(X − ω^k) = ∑_{j<n} X^j`.

The main result `sum_csc_sq` assembles these into
`∑_{k=1}^{n-1} csc²(kπ/n) = (n²−1)/3`.
-/

namespace ApproxDegOr

open Complex Polynomial Finset

/-- **Modulus–sine bridge.**  `‖1 − e^{iθ}‖ = 2 |sin(θ/2)|`; in particular
`|1 − ω^k|² = 4 sin²(kπ/n)` for `ω = e^{2πi/n}`, `θ = 2kπ/n`. -/
lemma norm_one_sub_exp (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (θ * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hre : ((1 : ℂ) - Complex.exp (↑θ * Complex.I)).re = 1 - Real.cos θ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((1 : ℂ) - Complex.exp (↑θ * Complex.I)).im = -Real.sin θ := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hnn : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ from by ring] at h
    nlinarith [h, Real.sin_sq_add_cos_sq (θ / 2)]
  have hs : Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ from by ring] at h
    have hcs : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [h]; nlinarith [hcs, sq_nonneg (Real.sin (θ / 2))]
  have hsq : ‖(1 : ℂ) - Complex.exp (↑θ * Complex.I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, hre, him,
      mul_pow, sq_abs]
    nlinarith [hc, hs]
  have hcong := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnn] at hcong

/-- **Sum over roots, first order.**  For `P = ∏_{r∈s}(X − r)` and `a` not a
root, `∑_r 1/(a − r) = P'(a)/P(a)`. -/
theorem sum_inv_eq (s : Finset ℂ) (a : ℂ) (ha : ∀ r ∈ s, a - r ≠ 0) :
    ∑ r ∈ s, (a - r)⁻¹
      = (derivative (∏ r ∈ s, (X - C r))).eval a / (∏ r ∈ s, (X - C r)).eval a := by
  have hev : ∀ r' : ℂ, (X - C r').eval a = a - r' := fun r' => by simp [eval_sub]
  have hprodne : (∏ r ∈ s, (X - C r)).eval a ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun r hr => by rw [hev]; exact ha r hr
  rw [eq_div_iff hprodne, Finset.sum_mul, derivative_prod_finset, eval_finsetSum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod, eval_prod,
    Finset.prod_congr rfl (fun r' _ => hev r'), Finset.prod_congr rfl (fun r' _ => hev r'),
    ← Finset.mul_prod_erase s (fun r => a - r) hr, ← mul_assoc, inv_mul_cancel₀ (ha r hr), one_mul]

/-- **Sum over roots, second order.**  For `P = ∏_{r∈s}(X − r)` and `a` not a
root, `∑_r 1/(a − r)² = (P'(a)/P(a))² − P''(a)/P(a)`.  Proved by differentiating
`sum_inv_eq`, which holds on the open set where all factors are nonzero. -/
theorem sum_inv_sq_eq (s : Finset ℂ) (a : ℂ) (ha : ∀ r ∈ s, a - r ≠ 0) :
    ∑ r ∈ s, ((a - r) ^ 2)⁻¹
      = ((derivative (∏ r ∈ s, (X - C r))).eval a / (∏ r ∈ s, (X - C r)).eval a) ^ 2
        - (derivative (derivative (∏ r ∈ s, (X - C r)))).eval a / (∏ r ∈ s, (X - C r)).eval a := by
  set P := ∏ r ∈ s, (X - C r) with hP
  have hev : ∀ r' : ℂ, (X - C r').eval a = a - r' := fun r' => by simp [eval_sub]
  have hPne : P.eval a ≠ 0 := by
    rw [hP, eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun r hr => by rw [hev]; exact ha r hr
  have hUopen : IsOpen {x : ℂ | ∀ r ∈ s, x - r ≠ 0} := by
    have hset : {x : ℂ | ∀ r ∈ s, x - r ≠ 0} = (↑s : Set ℂ)ᶜ := by
      ext x; simp [sub_ne_zero]
    rw [hset]; exact s.finite_toSet.isClosed.isOpen_compl
  have hmem : a ∈ {x : ℂ | ∀ r ∈ s, x - r ≠ 0} := ha
  have heq : (fun x => ∑ r ∈ s, (x - r)⁻¹) =ᶠ[nhds a]
      (fun x => (derivative P).eval x / P.eval x) := by
    filter_upwards [hUopen.mem_nhds hmem] with x hx using sum_inv_eq s x hx
  have hfun : (fun x => ∑ r ∈ s, (x - r)⁻¹) = ∑ r ∈ s, fun x : ℂ => (x - r)⁻¹ := by
    funext x; rw [Finset.sum_apply]
  have hdg : HasDerivAt (fun x => ∑ r ∈ s, (x - r)⁻¹) (∑ r ∈ s, -((a - r) ^ 2)⁻¹) a := by
    rw [hfun]
    exact HasDerivAt.sum fun r hr => by
      have h := ((hasDerivAt_id a).sub_const r).inv (ha r hr)
      simp only [id_eq] at h
      rw [show (-1 / (a - r) ^ 2 : ℂ) = -((a - r) ^ 2)⁻¹ from by rw [neg_div, one_div]] at h
      exact h
  have hdP : HasDerivAt (fun x => P.eval x) ((derivative P).eval a) a := P.hasDerivAt a
  have hdP' : HasDerivAt (fun x => (derivative P).eval x)
      ((derivative (derivative P)).eval a) a := (derivative P).hasDerivAt a
  have hdh : HasDerivAt (fun x => (derivative P).eval x / P.eval x)
      (((derivative (derivative P)).eval a * P.eval a
          - (derivative P).eval a * (derivative P).eval a) / P.eval a ^ 2) a :=
    hdP'.div hdP hPne
  have hde : (∑ r ∈ s, -((a - r) ^ 2)⁻¹)
      = ((derivative (derivative P)).eval a * P.eval a
          - (derivative P).eval a * (derivative P).eval a) / P.eval a ^ 2 := by
    rw [← hdg.deriv, heq.deriv_eq, hdh.deriv]
  rw [show (∑ r ∈ s, ((a - r) ^ 2)⁻¹) = -(∑ r ∈ s, -((a - r) ^ 2)⁻¹) from by
      rw [Finset.sum_neg_distrib, neg_neg], hde]
  field_simp
  ring

/-- **Root factorization of the geometric polynomial.**
`∏_{k=1}^{n-1}(X − ω^k) = ∑_{j<n} X^j`, for `ω` a primitive `n`-th root of
unity.  (The full set of `n`-th roots factors `X^n − 1`; dividing off the
`k = 0` factor `X − 1` leaves the geometric polynomial.) -/
lemma prod_eq_geom {n : ℕ} (hn : 0 < n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ∏ k ∈ Finset.Ico 1 n, (X - C (ω ^ k)) = ∑ j ∈ range n, X ^ j := by
  have hall : (X ^ n - 1 : ℂ[X]) = ∏ i ∈ range n, (X - C (ω ^ i)) := by
    have h := X_pow_sub_C_eq_prod hω hn (one_pow n)
    simpa using h
  rw [Finset.range_eq_Ico,
    ← Finset.prod_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ n),
    Finset.prod_Ico_eq_prod_range] at hall
  simp only [Nat.sub_zero] at hall
  have h1 : ∏ i ∈ range 1, (X - C (ω ^ (0 + i))) = X - 1 := by simp [pow_zero]
  rw [h1] at hall
  have hcancel : (X - 1 : ℂ[X]) ≠ 0 := by
    have : (X - 1 : ℂ[X]) = X - C 1 := by simp
    rw [this]; exact X_sub_C_ne_zero 1
  have hgeom := geom_sum_mul (X : ℂ[X]) n
  rw [mul_comm] at hgeom
  rw [← hgeom] at hall
  exact (mul_left_cancel₀ hcancel hall).symm

private lemma eval_F_one (n : ℕ) : (∑ j ∈ range n, (X : ℂ[X]) ^ j).eval 1 = n := by
  rw [eval_finsetSum]; simp

private lemma eval_dF_one (n : ℕ) :
    (derivative (∑ j ∈ range n, (X : ℂ[X]) ^ j)).eval 1 = n * (n - 1) / 2 := by
  have sc : ∑ j ∈ range n, (j : ℂ) = n * (n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [derivative_sum, eval_finsetSum, ← sc]
  exact Finset.sum_congr rfl fun j _ => by rw [derivative_X_pow]; simp

private lemma eval_ddF_one (n : ℕ) :
    (derivative (derivative (∑ j ∈ range n, (X : ℂ[X]) ^ j))).eval 1
      = n * (n - 1) * (n - 2) / 3 := by
  have sc : ∑ j ∈ range n, ((j : ℂ) * ((j : ℂ) - 1)) = n * (n - 1) * (n - 2) / 3 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hterm : ∀ j : ℕ, ((j : ℂ) * (((j - 1 : ℕ) : ℂ))) = (j : ℂ) * ((j : ℂ) - 1) := by
    intro j; rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    · rw [Nat.cast_sub h, Nat.cast_one]
  rw [derivative_sum, derivative_sum, eval_finsetSum, ← sc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_X_pow, derivative_C_mul, derivative_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [hterm]

private lemma root_setup {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    (∀ k ∈ Ico 1 n, ω ^ k ≠ 1) ∧
    (∀ x ∈ Ico 1 n, ∀ y ∈ Ico 1 n, ω ^ x = ω ^ y → x = y) ∧
    (∀ r ∈ (Ico 1 n).image (fun k => ω ^ k), (1 : ℂ) - r ≠ 0) := by
  have hne : ∀ k ∈ Ico 1 n, ω ^ k ≠ 1 := by
    intro k hk; simp only [mem_Ico] at hk; intro h
    have := hω.pow_inj (by omega : k < n) (by omega : 0 < n) (by rw [pow_zero]; exact h); omega
  refine ⟨hne, ?_, ?_⟩
  · intro x hx y hy h; simp only [mem_Ico] at hx hy; exact hω.pow_inj (by omega) (by omega) h
  · intro r hr; rw [mem_image] at hr; obtain ⟨k, hk, rfl⟩ := hr
    rw [sub_ne_zero]; exact (hne k hk).symm

private lemma S1_eq {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ∑ k ∈ Ico 1 n, (1 - ω ^ k)⁻¹ = ((n : ℂ) - 1) / 2 := by
  obtain ⟨_, hinj, ha⟩ := root_setup hn hω
  have h := sum_inv_eq ((Ico 1 n).image (fun k => ω ^ k)) 1 ha
  rw [Finset.sum_image hinj, Finset.prod_image hinj, prod_eq_geom (by omega) hω,
      eval_dF_one, eval_F_one] at h
  rw [h]; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp

private lemma S2_eq {n : ℕ} (hn : 2 ≤ n) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ∑ k ∈ Ico 1 n, ((1 - ω ^ k) ^ 2)⁻¹ = ((n : ℂ) - 1) * (5 - n) / 12 := by
  obtain ⟨_, hinj, ha⟩ := root_setup hn hω
  have h := sum_inv_sq_eq ((Ico 1 n).image (fun k => ω ^ k)) 1 ha
  rw [Finset.sum_image hinj, Finset.prod_image hinj, prod_eq_geom (by omega) hω,
      eval_dF_one, eval_ddF_one, eval_F_one] at h
  rw [h]; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring

/-- **The cosecant-squared sum** (the Step-3 backbone).
`∑_{k=1}^{n-1} csc²(kπ/n) = (n² − 1)/3`.  Proved via the `n`-th roots of unity:
`|1 − ω^k|² = 4 sin²(kπ/n)` turns the sum into `4 ∑ 1/|1 − ω^k|²`, which the two
logarithmic-derivative power sums `S₁ = (n−1)/2` and `S₂ = (n−1)(5−n)/12`
evaluate to `4(S₁ − S₂) = (n² − 1)/3`. -/
theorem sum_csc_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / Real.sin (k * Real.pi / n) ^ 2 = ((n : ℝ) ^ 2 - 1) / 3 := by
  set ω : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n) with hωdef
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (by omega)
  obtain ⟨hne, _, _⟩ := root_setup hn hω
  have hn0R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      ((1 / Real.sin (k * Real.pi / n) ^ 2 : ℝ) : ℂ)
        = 4 * ((1 - ω ^ k)⁻¹ - ((1 - ω ^ k) ^ 2)⁻¹) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hsin : Real.sin (k * Real.pi / n) ≠ 0 := by
      refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · exact div_pos (mul_pos (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < (k:ℝ)) Real.pi_pos) hn0R
      · rw [div_lt_iff₀ hn0R]; nlinarith [Real.pi_pos, (by exact_mod_cast hk.2 : (k:ℝ) < (n:ℝ))]
    have hsinC : (↑(Real.sin (k * Real.pi / n)) : ℂ) ≠ 0 := by exact_mod_cast hsin
    have hak1 : ω ^ k ≠ 1 := hne k (Finset.mem_Ico.mpr hk)
    have h1a : (1 : ℂ) - ω ^ k ≠ 0 := sub_ne_zero.mpr (Ne.symm hak1)
    have hexp : ω ^ k = Complex.exp (↑(2 * k * Real.pi / n) * Complex.I) := by
      rw [hωdef, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hak0 : ω ^ k ≠ 0 := by rw [hexp]; exact Complex.exp_ne_zero _
    have habs : ‖ω ^ k‖ = 1 := by rw [hexp]; exact Complex.norm_exp_ofReal_mul_I _
    have hnsq1 : Complex.normSq (ω ^ k) = 1 := by
      have : Complex.normSq (ω ^ k) = ‖ω ^ k‖ ^ 2 := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      rw [this, habs]; norm_num
    have hconj : (starRingEnd ℂ) (ω ^ k) = (ω ^ k)⁻¹ := by
      have hmul : ω ^ k * (starRingEnd ℂ) (ω ^ k) = 1 := by rw [Complex.mul_conj, hnsq1]; norm_num
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hbridge : Complex.normSq (1 - ω ^ k) = 4 * Real.sin (k * Real.pi / n) ^ 2 := by
      rw [hexp]
      have hnn : Complex.normSq (1 - Complex.exp (↑(2 * k * Real.pi / n) * Complex.I))
          = ‖(1 : ℂ) - Complex.exp (↑(2 * k * Real.pi / n) * Complex.I)‖ ^ 2 := by
        rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      rw [hnn, norm_one_sub_exp (2 * k * Real.pi / n),
          show (2 * (k:ℝ) * Real.pi / (n:ℝ)) / 2 = (k:ℝ) * Real.pi / (n:ℝ) from by ring, mul_pow, sq_abs]; ring
    have hprod : (1 - ω ^ k) * (1 - (ω ^ k)⁻¹) = ((4 * Real.sin (k * Real.pi / n) ^ 2 : ℝ) : ℂ) := by
      have hmc := Complex.mul_conj (1 - ω ^ k)
      rw [map_sub, map_one, hconj] at hmc
      rw [hmc, hbridge]
    have h1ainv : (1 : ℂ) - (ω ^ k)⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact hak1 (by rw [← inv_inv (ω ^ k), ← h, inv_one])
    have h4 : ((1 / Real.sin (k * Real.pi / n) ^ 2 : ℝ) : ℂ) = 4 / ((1 - ω ^ k) * (1 - (ω ^ k)⁻¹)) := by
      rw [hprod]; push_cast; field_simp
    rw [h4]; field_simp; ring
  have key : ((∑ k ∈ Ico 1 n, 1 / Real.sin (k * Real.pi / n) ^ 2 : ℝ) : ℂ)
      = (((n : ℝ) ^ 2 - 1) / 3 : ℝ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        Finset.sum_sub_distrib, S1_eq hn hω, S2_eq hn hω]
    push_cast; ring
  exact_mod_cast key

/-- **The `n = 2d` form** (the paper's Step-3 sum):
`∑_{i=1}^{2d-1} csc²(iπ/2d) = (4d² − 1)/3`. -/
theorem sum_csc_sq_two_mul {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Ico 1 (2 * d), 1 / Real.sin (k * Real.pi / (2 * d)) ^ 2
      = (4 * (d : ℝ) ^ 2 - 1) / 3 := by
  have h := sum_csc_sq (n := 2 * d) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h]; ring

/-- **The halved form** (the input to the `Q_k^+` bound), via the `i ↦ 2d − i`
symmetry: `∑_{r=1}^{d-1} ξ_r⁻¹ = (2/3)(d² − 1)`, where `ξ_r = sin²(rπ/2d)`. -/
theorem sum_csc_sq_half {d : ℕ} (hd : 1 ≤ d) :
    ∑ r ∈ Finset.Ico 1 d, 1 / Real.sin (r * Real.pi / (2 * d)) ^ 2
      = 2 * ((d : ℝ) ^ 2 - 1) / 3 := by
  set f : ℕ → ℝ := fun i => 1 / Real.sin (i * Real.pi / (2 * d)) ^ 2 with hf
  have hdR : (0 : ℝ) < 2 * d := by have : 0 < d := hd; positivity
  have hsymm : ∀ i, d < i → i < 2 * d → f (2 * d - i) = f i := by
    intro i hlo hhi
    have hcast : ((2 * d - i : ℕ) : ℝ) = 2 * (d : ℝ) - i := by
      rw [Nat.cast_sub (by omega : i ≤ 2 * d)]; push_cast; ring
    have harg : ((2 * d - i : ℕ) : ℝ) * Real.pi / (2 * d) = Real.pi - i * Real.pi / (2 * d) := by
      rw [hcast]; field_simp
    simp only [hf, harg, Real.sin_pi_sub]
  have hfd : f d = 1 := by
    have harg : (d : ℝ) * Real.pi / (2 * d) = Real.pi / 2 := by rw [div_eq_iff hdR.ne']; ring
    simp only [hf, harg, Real.sin_pi_div_two]; norm_num
  have hsplit : ∑ i ∈ Ico 1 (2 * d), f i
      = (∑ r ∈ Ico 1 d, f r) + f d + ∑ i ∈ Ico (d + 1) (2 * d), f i := by
    rw [← Finset.sum_Ico_consecutive f (by omega : 1 ≤ d) (by omega : d ≤ 2 * d),
        ← Finset.sum_Ico_consecutive f (by omega : d ≤ d + 1) (by omega : d + 1 ≤ 2 * d),
        show Ico d (d + 1) = ({d} : Finset ℕ) from by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
        Finset.sum_singleton]
    ring
  have hrefl : ∑ i ∈ Ico (d + 1) (2 * d), f i = ∑ r ∈ Ico 1 d, f r := by
    apply Finset.sum_nbij' (fun i => 2 * d - i) (fun r => 2 * d - r)
    · intro i hi; simp only [mem_Ico] at hi ⊢; omega
    · intro r hr; simp only [mem_Ico] at hr ⊢; omega
    · intro i hi; simp only [mem_Ico] at hi; omega
    · intro r hr; simp only [mem_Ico] at hr; omega
    · intro i hi; simp only [mem_Ico] at hi; exact (hsymm i (by omega) (by omega)).symm
  have hfull := sum_csc_sq_two_mul hd
  rw [hsplit, hrefl, hfd] at hfull
  linarith [hfull]

end ApproxDegOr
