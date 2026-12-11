import ApproxDegOr.Rounding.FirstExtremum

/-! # A polynomial detecting a nonzero direction at the quarter node

Interpolation at the extrema aliases `T_{d+2}` to `T_{d-2}`. This gives a
direct polynomial evaluation of the two parity-dependent sums in the paper.
-/

namespace ApproxDegOr.Nearest
open Polynomial Chebyshev Real
noncomputable section

def cosNode (d j : ℕ) : ℝ := cos ((j : ℝ) * π / d)

private lemma ode (d : ℕ) (z : ℝ) :
    (1 - z ^ 2) * (T ℝ d).derivative.derivative.eval z = z * (T ℝ d).derivative.eval z - (d : ℝ) ^ 2 * (T ℝ d).eval z := by
  have h := congrArg (eval z) (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (d : ℤ))
  simpa [Function.iterate_succ_apply'] using h

private lemma at_node {d : ℕ} (dp : 0 < d) (j : ℕ) :
    (T ℝ d).eval (cosNode d j) = (-1 : ℝ) ^ j := by
  rw [cosNode, T_real_cos, Int.cast_natCast, show (d : ℝ) * ((j : ℝ) * π / d) = j * π by field_simp]
  exact cos_nat_mul_pi _

private lemma critical {d j : ℕ} (jp : 0 < j) (jd : j < d) : (T ℝ d).derivative.eval (cosNode d j) = 0 := by
  let angle := (j : ℝ) * π / d
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have st : 0 < sin angle := sin_pos_of_pos_of_lt_pi (by dsimp [angle]; positivity)
    ((div_lt_iff₀ dp).mpr (by nlinarith only [mul_pos (show 0 < (d : ℝ) - j by exact_mod_cast (show (0 : ℤ) < (d : ℤ) - j by omega)) pi_pos]))
  have h := U_real_cos angle ((d : ℤ) - 1)
  push_cast at h
  rw [sub_add_cancel, show (d : ℝ) * angle = j * π by dsimp [angle]; field_simp, sin_nat_mul_pi] at h
  have u := (mul_eq_zero.mp h).resolve_right st.ne'
  rw [T_derivative_eq_U, eval_mul]; change _ * (U ℝ ((d : ℤ) - 1)).eval (cos angle) = 0; rw [u, mul_zero]

private lemma alias_at_extremum {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    (T ℝ ((d : ℤ) - 2)).eval (cosNode d j) = (-1 : ℝ) ^ j * (2 * (cosNode d j) ^ 2 - 1) := by
  simp only [cosNode, T_real_cos, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [show ((d : ℝ) - 2) * ((j : ℝ) * π / d) = j * π - 2 * ((j : ℝ) * π / d) by field_simp,
    cos_nat_mul_pi_sub, Real.cos_two_mul]

private lemma derivative_at_third {d : ℕ} (hd : d % 6 = 3) :
    (T ℝ ((d : ℤ) - 2)).derivative.eval (1 / 2) = d - 2 := by
  let n := d / 6
  have nr : (d : ℝ) = 6 * (n : ℝ) + 3 := by exact_mod_cast (show d = 6 * n + 3 by dsimp [n]; omega)
  have angle : ((d : ℝ) - 2) * (π / 3) = π / 3 + n * (2 * π) := by rw [nr]; ring
  have h := U_real_cos (π / 3) (((d : ℤ) - 2) - 1)
  push_cast at h
  rw [sub_add_cancel, angle, sin_add_nat_mul_two_pi, cos_pi_div_three] at h
  have sp : 0 < sin (π / 3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have u : (U ℝ ((d : ℤ) - 2 - 1)).eval (1 / 2) = 1 := by nlinarith only [h, sp, sub_mul ((U ℝ ((d : ℤ) - 2 - 1)).eval (1 / 2)) 1 (sin (π / 3))]
  rw [T_derivative_eq_U, eval_mul, u, mul_one, eval_intCast]; push_cast; rfl

/-- Divide a polynomial that vanishes at both endpoints by `1-X²`, retaining
both its degree bound and its differentiated endpoint identities. -/
private lemma quotient_endpoints {d : ℕ} (hd : 2 ≤ d) (F : ℝ[X]) (deg : F.natDegree ≤ d)
    (at1 : F.eval 1 = 0) (atN : F.eval (-1) = 0) :
    ∃ Q : ℝ[X], Q.natDegree + 2 ≤ d ∧
      (∀ z, (1 - z ^ 2) * Q.eval z = F.eval z) ∧
      ∀ z, -2 * z * Q.eval z + (1 - z ^ 2) * Q.derivative.eval z = F.derivative.eval z := by
  obtain ⟨U, hu⟩ := (dvd_iff_isRoot (p := F) (a := (1 : ℝ))).mpr at1
  have un : U.eval (-1) = 0 := by rw [hu] at atN; norm_num at atN; exact atN
  obtain ⟨V, hv⟩ := (dvd_iff_isRoot (p := U) (a := (-1 : ℝ))).mpr un
  let Q := -V
  have fac : (1 - X ^ 2) * Q = F := by rw [hu, hv]; simp [Q]; ring
  have dq : Q.natDegree + 2 ≤ d := by
    by_cases z : Q = 0
    · simpa [z] using hd
    have nd : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by compute_degree!
    have ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := fun e => by rw [e, natDegree_zero] at nd; omega
    rw [←fac, natDegree_mul ne z, nd] at deg; omega
  refine ⟨Q, dq, fun z => by simpa using congrArg (eval z) fac, ?_⟩
  intro z
  have h := congrArg (fun f : ℝ[X] => f.derivative.eval z) fac
  simp [derivative_mul, derivative_sub, derivative_pow] at h; linarith only [h]

/-- The conjugate node indexed by the chosen coprime power. -/
def tiePower (d : ℕ) := if Even d then d - 1 else d + 2

lemma tiePower_coprime {d : ℕ} (hd : 2 ≤ d) : (tiePower d).Coprime (2 * d) := by
  by_cases ev : Even d
  · rw [tiePower, if_pos ev]
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr (by obtain ⟨m, hm⟩ := ev; exact ⟨m - 1, by omega⟩)
    · rw [show d = (d - 1) + 1 by omega] <;> simp
  · rw [tiePower, if_neg ev]
    have odd := Nat.not_even_iff_odd.mp ev
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_right.mpr (by obtain ⟨m, hm⟩ := odd; exact ⟨m + 1, by omega⟩)
    · simpa [Nat.coprime_add_self_left] using (Nat.coprime_two_left.mpr odd)

lemma conjugate_cos {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    cosNode d (tiePower d * j) = (-1 : ℝ) ^ j * (if Even d then cosNode d j else 2 * (cosNode d j) ^ 2 - 1) := by
  by_cases ev : Even d
  · simp only [tiePower, if_pos ev, cosNode, Nat.cast_mul, Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    rw [show ((d : ℝ) - 1) * j * π / d = j * π - ((j : ℝ) * π / d) by field_simp, cos_nat_mul_pi_sub]
  · simp only [tiePower, if_neg ev, cosNode, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [show ((d : ℝ) + 2) * j * π / d = 2 * ((j : ℝ) * π / d) + j * π by field_simp; ring, cos_add_nat_mul_pi, cos_two_mul]

/-- The derivative at the quarter node is nonzero. The auxiliary polynomial
interpolates the squared displacement under the cyclotomic conjugation,
multiplied by the signed Chebyshev curvature. -/
theorem tie_direction_polynomial {d k : ℕ} (hd : 6 ≤ d) (eq : 3 * k = d) :
    ∃ V : ℝ[X], V.natDegree ≤ d ∧ V.eval 1 = 0 ∧ V.eval (-1) = 0 ∧ V.derivative.eval (1 / 2) ≠ 0 ∧
      ∀ j : ℕ, 0 < j → j < d →
        (1 - (cosNode d j) ^ 2) * V.eval (cosNode d j) =
        4 * (-1 : ℝ) ^ j * (extremum d (tiePower d * j) - extremum d j) ^ 2 := by
  let p := T ℝ (d : ℤ)
  let t := T ℝ ((d : ℤ) - 2)
  have deg : p.natDegree = d := by simp [p, natDegree_T]
  have dt : t.natDegree ≤ d := by simp only [t, natDegree_T]; omega
  have delta := natDegree_derivative_le p
  have xd : (X * p.derivative).natDegree ≤ d := by
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := p.derivative); rw [natDegree_X] at this; omega
  have kp : 0 < k := by omega
  have kd : k < d := by omega
  have cj : cosNode d k = 1 / 2 := by
    unfold cosNode; rw [←eq, Nat.cast_mul, Nat.cast_ofNat, show (k : ℝ) * π / (3 * k) = π / 3 by field_simp, cos_pi_div_three]
  have criticalK : p.derivative.eval (1 / 2) = 0 := cj ▸ critical kp kd
  have pK := at_node (d := d) (by omega) k
  rw [cj] at pK
  have d1 := derivative_T_eval_one (R := ℝ) (d : ℤ)
  change p.derivative.eval 1 = (d : ℝ) ^ 2 at d1
  have p1 : p.eval 1 = 1 := T_eval_one _ _
  have pn : p.eval (-1) = (-1 : ℝ) ^ d := by simp [p]
  have dN := ode d (-1); have dK := ode d (1 / 2)
  change (1 - (-1 : ℝ) ^ 2) * _ = -1 * p.derivative.eval (-1) - (d : ℝ) ^ 2 * p.eval (-1) at dN
  change (1 - (1 / 2 : ℝ) ^ 2) * p.derivative.derivative.eval (1 / 2) =
    (1 / 2) * p.derivative.eval (1 / 2) - (d : ℝ) ^ 2 * p.eval (1 / 2) at dK
  rw [pn] at dN; norm_num at dN
  rw [criticalK] at dK
  have displacement (j : ℕ) : extremum d (tiePower d * j) - extremum d j =
      (cosNode d j - (-1 : ℝ) ^ j * (if Even d then cosNode d j else 2 * (cosNode d j) ^ 2 - 1)) / 2 := by
    change (1 - cosNode d (tiePower d * j)) / 2 - (1 - cosNode d j) / 2 = _
    rw [conjugate_cos (by omega)]; ring
  have signs (j : ℕ) : (-1 : ℝ) ^ j = 1 ∨ (-1 : ℝ) ^ j = -1 := by
    rcases Nat.even_or_odd j with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  by_cases ev : Even d
  · have evenK : Even k := by obtain ⟨m, hm⟩ := ev; exact ⟨k / 2, by omega⟩
    rw [evenK.neg_one_pow] at pK
    have ng := ev.neg_one_pow (α := ℝ)
    rw [ng] at pn dN
    let F := p - 1
    obtain ⟨Q, dq, vals, ders⟩ := quotient_endpoints (by omega : 2 ≤ d) F
      ((natDegree_sub_le ..).trans (by simp [deg])) (by simp [F, p1]) (by simp [F, pn])
    simp only [F, eval_sub, eval_one, derivative_sub, derivative_one, sub_zero] at vals ders
    let V := C 2 * X ^ 2 * Q + X * p.derivative
    have vd (z : ℝ) : V.derivative.eval z = 4 * z * Q.eval z + 2 * z ^ 2 * Q.derivative.eval z +
        p.derivative.eval z + z * p.derivative.derivative.eval z := by simp [V, derivative_mul, derivative_pow]; ring
    refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
    · apply (natDegree_add_le ..).trans (max_le _ xd)
      have nd : (C 2 * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
      have := natDegree_mul_le (p := (C 2 * X ^ 2 : ℝ[X])) (q := Q); omega
    · simp only [V, eval_add, eval_mul, eval_C, eval_pow, eval_X, d1]; linarith [ders 1]
    · simp only [V, eval_add, eval_mul, eval_C, eval_pow, eval_X]; linarith [ders (-1)]
    · rw [vd]; intro zero
      change p.eval (1 / 2) = 1 at pK
      have a := vals (1 / 2); have b := ders (1 / 2)
      nlinarith only [zero, a, b, pK, criticalK, dK, sq_pos_of_pos (show (0 : ℝ) < d by positivity)]
    · intro j jp jd; have a := vals (cosNode d j); have h := at_node (d := d) (by omega) j
      change p.eval _ = _ at h; rw [h] at a
      rw [displacement, if_pos ev]; simp only [V, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have cr : p.derivative.eval (cosNode d j) = 0 := critical jp jd
      rw [cr, mul_zero, add_zero]
      rcases signs j with s|s <;> rw [s] at a ⊢ <;> linear_combination (2 * (cosNode d j) ^ 2) * a
  · have oddD := Nat.not_even_iff_odd.mp ev
    have oddK : Odd k := by obtain ⟨m, hm⟩ := oddD; exact ⟨k / 2, by omega⟩
    have dk : d % 6 = 3 := by obtain ⟨m, hm⟩ := oddK; omega
    rw [oddK.neg_one_pow] at pK
    have ng := oddD.neg_one_pow (α := ℝ)
    rw [ng] at pn dN
    let F := p - X
    obtain ⟨Q, dq, vals, ders⟩ := quotient_endpoints (by omega : 2 ≤ d) F
      ((natDegree_sub_le ..).trans (by simp [deg]; omega)) (by simp [F, p1]) (by simp [F, pn])
    simp only [F, eval_sub, eval_X, derivative_sub, derivative_X, eval_one] at vals ders
    let V := C (-2) * t - C 3 * p + C 4 * X + C 2 * Q + X * p.derivative
    have vd (z : ℝ) : V.derivative.eval z = -2 * t.derivative.eval z - 3 * p.derivative.eval z + 4 +
        2 * Q.derivative.eval z + p.derivative.eval z + z * p.derivative.derivative.eval z := by
      simp [V, derivative_add, derivative_sub, derivative_mul]; ring
    refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
    · apply (natDegree_add_le ..).trans (max_le _ xd)
      apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by omega)))
      apply (natDegree_add_le ..).trans (max_le _ ((natDegree_C_mul_le ..).trans (by simp; omega)))
      apply (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans dt) ((natDegree_C_mul_le ..).trans deg.le))
    · simp only [V, eval_add, eval_sub, eval_mul, eval_C, eval_X, p1, d1, show t.eval 1 = 1 from T_eval_one _ _]; linarith [ders 1]
    · have tn : t.eval (-1) = -1 := by
        have q := alias_at_extremum (d := d) (by omega) d
        have n : cosNode d d = -1 := by simp [cosNode, show (d : ℝ) * π / d = π by field_simp]
        rw [n, ng] at q; change t.eval (-1) = _ at q; linarith only [q]
      simp only [V, eval_add, eval_sub, eval_mul, eval_C, eval_X, pn, tn]; linarith [ders (-1)]
    · rw [vd]; intro zero; change p.eval (1 / 2) = -1 at pK
      have a := vals (1 / 2); have b := ders (1 / 2)
      have der : t.derivative.eval (1 / 2) = (d : ℝ) - 2 := derivative_at_third dk
      have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have big : (3 : ℝ) < d := by exact_mod_cast (show 3 < d by omega)
      nlinarith only [zero, a, b, pK, criticalK, dK, der, mul_pos dp (sub_pos.mpr big)]
    · intro j jp jd; have a := vals (cosNode d j); have h := at_node (d := d) (by omega) j
      change p.eval _ = _ at h; rw [h] at a
      have rt : t.eval (cosNode d j) = _ := alias_at_extremum (d := d) (by omega) j
      have cr : p.derivative.eval (cosNode d j) = 0 := critical jp jd
      rw [displacement, if_neg ev]; simp only [V, eval_add, eval_sub, eval_mul, eval_C, eval_X, rt, h, cr, mul_zero, add_zero]
      rcases signs j with s|s <;> rw [s] at a ⊢ <;> linear_combination 2 * a

end
end ApproxDegOr.Nearest
