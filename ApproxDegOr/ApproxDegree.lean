import ApproxDegOr.Headline

set_option linter.style.header false

/-!
# The approximate degree, and two-sided `Θ(√n)` bounds

`approxDegree n f ε` is the least total degree of a real multivariate
polynomial that ε-approximates `f` on the Boolean cube (an `sInf` over ℕ; the
defining set is nonempty for `ORf` thanks to the exact representation
`OR = 1 − ∏ᵢ(1 − xᵢ)`).

Main results:
* `lt_approxDegree_ORf` — the headline in `approxDegree` form:
  `approxDegree n ORf ε > ⌊(1−2ε)/(10(1−ε))·√n⌋` for `0 < ε < 1/2`;
* `approxDegree_ORf_third` — the two-sided `Θ(√n)` statement at `ε = 1/3`:
  `⌊√n/20⌋ < approxDegree n ORf (1/3) ≤ ⌈√n⌉` for `n ≥ 9`.
-/

namespace ApproxDegOr

open Polynomial Finset Real

lemma approximates_mono {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {f : (Fin n → Bool) → ℝ}
    {ε ε' : ℝ} (h : Approximates p f ε) (hεε' : ε ≤ ε') : Approximates p f ε' :=
  fun x => le_trans (h x) hεε'

/-- The multilinear polynomial `1 − ∏ᵢ(1 − Xᵢ)` representing OR exactly. -/
noncomputable def orPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  1 - ∏ i, (1 - MvPolynomial.X i)

lemma evalB_orPoly {n : ℕ} (x : Fin n → Bool) : evalB (orPoly n) x = ORf x := by
  rw [evalB, orPoly, map_sub, map_one, map_prod]
  have h1 : ∀ i ∈ (univ : Finset (Fin n)),
      MvPolynomial.eval (toReal x) (1 - MvPolynomial.X i) = 1 - toReal x i := by
    intro i _
    rw [map_sub, map_one, MvPolynomial.eval_X]
  rw [prod_congr rfl h1, ORf]
  by_cases h : ∃ i, x i
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [toReal, hi])]
    ring
  · rw [if_neg h, prod_eq_one]
    · ring
    · intro i _
      have hxi : x i = false := by
        rcases Bool.eq_false_or_eq_true (x i) with ht | hf
        · exact absurd ⟨i, ht⟩ h
        · exact hf
      simp [toReal, hxi]

lemma totalDegree_orPoly_le (n : ℕ) : (orPoly n).totalDegree ≤ n := by
  rw [orPoly, sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · simp
  · rw [MvPolynomial.totalDegree_neg]
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    have h1 : ∀ i ∈ (univ : Finset (Fin n)),
        ((1 : MvPolynomial (Fin n) ℝ) - MvPolynomial.X i).totalDegree ≤ 1 := by
      intro i _
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · rw [MvPolynomial.totalDegree_neg]
        exact le_of_eq (MvPolynomial.totalDegree_X _)
    refine le_trans (sum_le_sum h1) ?_
    simp

/-- The `ε`-approximate degree of `f` on the Boolean cube: the least total
degree of an ε-approximating real polynomial. -/
noncomputable def approxDegree (n : ℕ) (f : (Fin n → Bool) → ℝ) (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ Approximates p f ε}

lemma approxDegree_le {n : ℕ} {f : (Fin n → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (hpd : p.totalDegree ≤ d) (hpa : Approximates p f ε) :
    approxDegree n f ε ≤ d :=
  Nat.sInf_le ⟨p, hpd, hpa⟩

lemma approxDegree_ORf_le_n {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : approxDegree n ORf ε ≤ n := by
  refine approxDegree_le (orPoly n) (totalDegree_orPoly_le n) fun x => ?_
  rw [evalB_orPoly, sub_self, abs_zero]
  exact hε

/-- **The headline in `approxDegree` form**: for `0 < ε < 1/2`,
`approxDegree n ORf ε > ⌊(1−2ε)/(10(1−ε))·√n⌋`. -/
theorem lt_approxDegree_ORf (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1/2) :
    ⌊(1 - 2 * ε) / (10 * (1 - ε)) * Real.sqrt n⌋₊ < approxDegree n ORf ε := by
  by_contra hle
  push Not at hle
  have hne : {d : ℕ | ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree ≤ d ∧ Approximates p ORf ε}.Nonempty := by
    refine ⟨n, orPoly n, totalDegree_orPoly_le n, fun x => ?_⟩
    rw [evalB_orPoly, sub_self, abs_zero]
    exact le_of_lt hε
  obtain ⟨p, hpd, hpa⟩ := Nat.sInf_mem hne
  exact approxDegree_OR_lower_explicit n hn ε hε hε' p (le_trans hpd hle) hpa

/-! ## The two-sided `Θ(√n)` statement at `ε = 1/3` -/

lemma log_rho_ge {n : ℕ} (hs : 1 < Real.sqrt n) :
    2 / (Real.sqrt n + 1) ≤ Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) := by
  have hsm : (0 : ℝ) < Real.sqrt n - 1 := by linarith
  have hρpos : (0 : ℝ) < (Real.sqrt n + 1) / (Real.sqrt n - 1) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρpos)
  rw [Real.log_inv] at h1
  have h2 : ((Real.sqrt n + 1) / (Real.sqrt n - 1))⁻¹
      = (Real.sqrt n - 1) / (Real.sqrt n + 1) := by
    rw [inv_div]
  rw [h2] at h1
  have h3 : 1 - (Real.sqrt n - 1) / (Real.sqrt n + 1) = 2 / (Real.sqrt n + 1) := by
    field_simp
    ring
  linarith

lemma one_add_sq_half_le_cosh {t : ℝ} (ht : 0 ≤ t) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
  have h1 : t / 2 ≤ Real.sinh (t / 2) := Real.self_le_sinh_iff.mpr (by linarith)
  have h2 : Real.cosh t = 2 * Real.sinh (t / 2) ^ 2 + 1 := by
    have h3 := Real.cosh_two_mul (t / 2)
    have h4 := Real.cosh_sq (t / 2)
    rw [show 2 * (t / 2) = t from by ring] at h3
    linarith
  have h5 : 0 ≤ (Real.sinh (t / 2) - t / 2) * (Real.sinh (t / 2) + t / 2) :=
    mul_nonneg (by linarith) (by linarith)
  rw [h2]
  nlinarith

/-- **`approxDegree(OR, 1/3) = Θ(√n)`**, with explicit constants:
`⌊√n/20⌋ < approxDegree n ORf (1/3) ≤ ⌈√n⌉` for `n ≥ 9`. -/
theorem approxDegree_ORf_third (n : ℕ) (hn : 9 ≤ n) :
    ⌊Real.sqrt n / 20⌋₊ < approxDegree n ORf (1/3) ∧
      approxDegree n ORf (1/3) ≤ ⌈Real.sqrt n⌉₊ := by
  have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) < (n : ℝ) := by linarith
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hs3 : (3 : ℝ) ≤ Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg n]
  constructor
  · have h := lt_approxDegree_ORf n (by omega) (1/3) (by norm_num) (by norm_num)
    have heq : (1 - 2 * (1/3 : ℝ)) / (10 * (1 - 1/3)) * Real.sqrt n
        = Real.sqrt n / 20 := by
      rw [show (1 - 2 * (1/3 : ℝ)) / (10 * (1 - 1/3)) = 1/20 from by norm_num]
      ring
    rw [heq] at h
    exact h
  · obtain ⟨p, hpd, hpa⟩ := cube_upper_bound n ⌈Real.sqrt n⌉₊ h1n
    refine approxDegree_le p hpd (approximates_mono hpa ?_)
    have hs1 : 1 < Real.sqrt n := by linarith
    have hsm : (0 : ℝ) < Real.sqrt n - 1 := by linarith
    have hdge : Real.sqrt n ≤ ((⌈Real.sqrt n⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hLge := log_rho_ge hs1
    have hL0 : 0 ≤ Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) :=
      le_trans (by positivity) hLge
    have hr2 : Real.sqrt 2 ≤ 3/2 := by
      rw [show (3 : ℝ)/2 = Real.sqrt ((3/2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      apply Real.sqrt_le_sqrt
      norm_num
    have h7 : (3 : ℝ)/2 ≤ 2 * Real.sqrt n / (Real.sqrt n + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hs2 : Real.sqrt 2 ≤ Real.sqrt n * (2 / (Real.sqrt n + 1)) := by
      calc Real.sqrt 2 ≤ 3/2 := hr2
        _ ≤ 2 * Real.sqrt n / (Real.sqrt n + 1) := h7
        _ = Real.sqrt n * (2 / (Real.sqrt n + 1)) := by ring
    have hdL : Real.sqrt 2 ≤ ((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) := by
      calc Real.sqrt 2 ≤ Real.sqrt n * (2 / (Real.sqrt n + 1)) := hs2
        _ ≤ ((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
            * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)) :=
          mul_le_mul hdge hLge (by positivity) (by positivity)
    have hcosh2 : (2 : ℝ) ≤ Real.cosh (((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) := by
      have h8 := one_add_sq_half_le_cosh
        (t := ((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))
        (mul_nonneg (by positivity) hL0)
      have h10 : Real.sqrt 2 ^ 2 ≤ (((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2) hdL 2
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h10
      linarith
    have hc0 : (0 : ℝ) < 1 + Real.cosh (((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))) := by
      linarith [Real.cosh_pos (((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
        * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1)))]
    calc 1 / (1 + Real.cosh (((⌈Real.sqrt n⌉₊ : ℕ) : ℝ)
          * Real.log ((Real.sqrt n + 1) / (Real.sqrt n - 1))))
        ≤ 1 / (1 + 2) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 1/3 := by norm_num

end ApproxDegOr
