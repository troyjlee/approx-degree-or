import ApproxDegOr.Rounding.NearestChebyshev
import ApproxDegOr.Rounding.OneSidedApproximation

/-! # The cubic term at the first Chebyshev extremum -/

namespace ApproxDegOr.Nearest

open Polynomial Finset Real Filter Topology Set
noncomputable section

private lemma slope_derivative {S : Finset ℕ} {x : ℕ → ℝ} {k j : ℕ} (hk : k ∈ S) (hj : k ≠ j) :
    cardinalSlope S x k j 0 1 = (Lagrange.basis S x j).derivative.eval (x k) := by
  have h := mem_erase.mpr ⟨hj, hk⟩
  rw [Lagrange.basis, ←mul_prod_erase (S.erase j) (fun i => Lagrange.basisDivisor (x j) (x i)) h]
  simp only [derivative_mul, eval_add, eval_mul, Lagrange.eval_basisDivisor_right, zero_mul, add_zero]
  simp only [Lagrange.basisDivisor, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_X, sub_zero, mul_one, eval_C, eval_prod, eval_mul, eval_sub, eval_X]
  simp [cardinalSlope, div_eq_mul_inv, mul_comm]

lemma differentiated_interpolation {S : Finset ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (S : Set ℕ))
    {k : ℕ} (hk : k ∈ S) (p : ℝ[X]) (hp : p.degree < S.card) :
    p.derivative.eval (x k) = ∑ j ∈ S.erase k, (p.eval (x j) - p.eval (x k)) * cardinalSlope S x k j 0 1 := by
  have c (q : ℝ[X]) (hd : q.degree < S.card) :
      q.derivative.eval (x k) = ∑ j ∈ S, q.eval (x j) * (Lagrange.basis S x j).derivative.eval (x k) := by
    have eq := congrArg (fun r : ℝ[X] => r.derivative.eval (x k)) (Lagrange.eq_interpolate hx hd)
    simpa only [Lagrange.interpolate_apply, derivative_sum, derivative_mul, derivative_C, zero_mul,
      zero_add, eval_finsetSum, eval_mul, eval_C] using eq
  have hs := congrArg (fun r : ℝ[X] => r.derivative.eval (x k)) (Lagrange.sum_basis hx ⟨k, hk⟩)
  simp only [derivative_sum, eval_finsetSum, derivative_one, eval_zero] at hs
  rw [c p hp]
  have eq : ∑ j ∈ S, (p.eval (x j) - p.eval (x k)) * (Lagrange.basis S x j).derivative.eval (x k) =
      ∑ j ∈ S, p.eval (x j) * (Lagrange.basis S x j).derivative.eval (x k) := by
    simp_rw [sub_mul, sum_sub_distrib, ←mul_sum, hs, mul_zero, sub_zero]
  rw [← eq, ← sum_erase_add (s := S) (f := fun j => (p.eval (x j) - p.eval (x k)) * _) hk]
  simp only [sub_self, zero_mul, add_zero]
  exact sum_congr rfl fun j hj => by rw [slope_derivative hk (mem_erase.mp hj).1.symm]

private lemma slope_ratio {S : Finset ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (S : Set ℕ))
    {k j : ℕ} (hk : k ∈ S) (hj : j ∈ S) (hkj : k ≠ j) :
    (x k - x j) * cardinalSlope S x k j 0 1 * Lagrange.nodalWeight S x k = Lagrange.nodalWeight S x j := by
  let I := (S.erase j).erase k
  have e : (S.erase k).erase j = I := erase_right_comm
  have hjk : x j - x k ≠ 0 := sub_ne_zero.mpr (fun h => hkj (hx hj hk h).symm)
  have hkx : x k - x j ≠ 0 := sub_ne_zero.mpr (fun h => hkj (hx hk hj h))
  have hp : ∏ i ∈ I, (x k - x i) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr
    (fun h => (mem_erase.mp hi).1 (hx hk (mem_of_mem_erase (mem_of_mem_erase hi)) h).symm))
  rw [Lagrange.nodalWeight, Lagrange.nodalWeight]
  rw [←mul_prod_erase (S.erase k) (fun i => (x k - x i)⁻¹) (mem_erase.mpr ⟨hkj.symm, hj⟩)]
  rw [←mul_prod_erase (S.erase j) (fun i => (x j - x i)⁻¹) (mem_erase.mpr ⟨hkj, hk⟩)]
  simp only [cardinalSlope, zero_mul, add_zero, prod_div_distrib, prod_inv_distrib, e]
  change (x k - x j) * (1 / (x j - x k) * ((∏ i ∈ I, (x k - x i)) / (∏ i ∈ I, (x j - x i)))) *
    ((x k - x j)⁻¹ * (∏ i ∈ I, (x k - x i))⁻¹) = (x j - x k)⁻¹ * (∏ i ∈ I, (x j - x i))⁻¹
  field_simp

private lemma interior_slope_sign {d j : ℕ} (hj : 1 < j) (hd : j ≤ d) :
    levelSign d 1 * levelSign d j * cardinalSlope (range (d + 1)) (extremum d) 1 j 0 1 < 0 := by
  let S := range (d + 1)
  let x := extremum d
  have adj := extremum_adj (by omega : 0 < d)
  have inj := injOn_of_adj adj
  have e := slope_ratio inj (k := 1) (j := j) (mem_range.mpr (by omega))
    (mem_range.mpr (by omega)) (by omega)
  rw [signed_weight adj (by omega : 1 ≤ d), signed_weight adj hd] at e
  have wp (i : ℕ) (hi : i ≤ d) : 0 < weight d x i :=
    abs_pos.mpr (Lagrange.nodalWeight_ne_zero inj (mem_range.mpr (by omega)))
  let l := cardinalSlope S x 1 j 0 1
  change (x 1 - x j) * l * (levelSign d 1 * weight d x 1) = levelSign d j * weight d x j at e
  have id : (x 1 - x j) * (levelSign d 1 * levelSign d j * l) * weight d x 1 = weight d x j := by
    linear_combination (levelSign d j) * e + weight d x j * (levelSign_sq d j)
  have xn : x 1 - x j < 0 := sub_neg.mpr (chain_lt adj hj hd)
  have pn : 0 < (x 1 - x j) * (levelSign d 1 * levelSign d j * l) :=
    pos_of_mul_pos_left (id.trans_gt (wp j hd)) (wp 1 (by omega)).le
  exact neg_of_mul_pos_right pn xn.le

/-- The two differentiated Chebyshev equations in unit-interval coordinates. -/
theorem shifted_ode (d : ℕ) (x : ℝ) :
    let P := Tch 2 d
    x * (1 - x) * P.derivative.derivative.eval x =
       (x - 1 / 2) * P.derivative.eval x - (d : ℝ) ^ 2 * P.eval x ∧
    x * (1 - x) * P.derivative.derivative.derivative.eval x =
       3 * (x - 1 / 2) * P.derivative.derivative.eval x - ((d : ℝ) ^ 2 - 1) * P.derivative.eval x := by
  let z := 2 * x - 1
  let T := Chebyshev.T ℝ (d : ℤ)
  have ode0 := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (d : ℤ) 0 z
  have ode1 := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (d : ℤ) 1 z
  norm_num only [Nat.cast_zero, Nat.cast_one, Int.cast_natCast, Function.iterate_zero_apply,
    Function.iterate_one, Function.iterate_succ_apply', zero_pow (by decide : 2 ≠ 0), one_pow,
    mul_zero, zero_add, sub_zero, one_mul, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] at ode0 ode1
  have aff : affScale 2 = C (2 : ℝ) * X - 1 := by norm_num [affScale]
  dsimp only
  simp [Tch, aff, derivative_comp, derivative_mul, eval_comp]
  dsimp [z] at ode0 ode1
  constructor
  · linear_combination ode0
  · linear_combination 2 * ode1

private lemma taylor2 (P : ℝ[X]) (x : ℝ) :
    2 * (taylor x P).coeff 2 = P.derivative.derivative.eval x := by
  rw [taylor_coeff]
  have h := congrArg (fun F : ℝ[X] → ℝ[X] => (F P).eval x) (factorial_smul_hasseDeriv (R := ℝ) (k := 2))
  change (Nat.factorial 2 • _ : ℝ[X]).eval x = _ at h
  simpa [Nat.factorial, nsmul_eq_mul] using h

private lemma taylor3 (P : ℝ[X]) (x : ℝ) :
    6 * (taylor x P).coeff 3 = P.derivative.derivative.derivative.eval x := by
  rw [taylor_coeff]
  have h := congrArg (fun F : ℝ[X] → ℝ[X] => (F P).eval x) (factorial_smul_hasseDeriv (R := ℝ) (k := 3))
  change (Nat.factorial 3 • _ : ℝ[X]).eval x = _ at h
  simpa [Nat.factorial, nsmul_eq_mul] using h

private lemma endpoint_slopes {d : ℕ} (hd : 2 ≤ d) {k : ℕ} (hk : 0 < k) (hkd : k < d) :
    let S := range (d + 1)
    let x := extremum d
    let P := Tch 2 d
    let xk := x k
    P.derivative.derivative.eval 0 * cardinalSlope S x k 0 0 1 +
      P.derivative.derivative.eval 1 * cardinalSlope S x k d 0 1 =
      (2 * xk - 1) * (2 * ((d : ℝ) ^ 2 - 1) / 3) * P.derivative.derivative.eval xk := by
  dsimp only
  let S := range (d + 1)
  let x := extremum d
  let P := Tch 2 d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have x0 : x 0 = 0 := by simp [x, extremum]
  have xd : x d = 1 := by
    dsimp [x, extremum]; rw [show (d : ℝ) * π / d = π by field_simp]; norm_num
  have iS : k ∈ S := mem_range.mpr (by omega)
  have inj := injOn_of_adj (extremum_adj (by omega : 0 < d))
  have degP := natDegree_Tch_le 2 d
  have dp : P.derivative.natDegree + 1 ≤ d := by
    have := natDegree_derivative_le P; dsimp [P] at * ; omega
  let Q := (1 - X) * P.derivative
  let R := X * P.derivative
  have degQ : Q.degree < S.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_range]; exact_mod_cast (show Q.natDegree < d + 1 by
      have := natDegree_mul_le (p := (1 - X : ℝ[X])) (q := P.derivative)
      have aux := natDegree_sub_le (1 : ℝ[X]) X
      simp only [natDegree_one, natDegree_X] at aux; dsimp [Q]; omega)
  have degR : R.degree < S.card := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [card_range]; exact_mod_cast (show R.natDegree < d + 1 by
      have := natDegree_mul_le (p := (X : ℝ[X])) (q := P.derivative)
      rw [natDegree_X] at this; dsimp [R]; omega)
  have atK := cheb_critical hk hkd
  have qk : Q.eval (x k) = 0 := by simp [Q, P, x, atK]
  have rk : R.eval (x k) = 0 := by simp [R, P, x, atK]
  have l := differentiated_interpolation inj iS Q degQ
  have r := differentiated_interpolation inj iS R degR
  rw [qk] at l; rw [rk] at r
  simp only [sub_zero] at l r
  have left_sum :
      ∑ j ∈ S.erase k, Q.eval (x j) * cardinalSlope S x k j 0 1 =
        Q.eval (x 0) * cardinalSlope S x k 0 0 1 := by
    refine sum_eq_single 0 ?_ (fun h => False.elim (h (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)))
    intro j hj hj0
    have jd : j ≤ d := by have := mem_range.mp (mem_of_mem_erase hj); omega
    rcases eq_or_lt_of_le jd with rfl|h
    · simp [Q, xd]
    · simp [Q, P, x, cheb_critical (by omega : 0 < j) h]
  have right_sum :
      ∑ j ∈ S.erase k, R.eval (x j) * cardinalSlope S x k j 0 1 =
        R.eval (x d) * cardinalSlope S x k d 0 1 := by
    refine sum_eq_single d ?_ (fun h => False.elim (h (mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩)))
    intro j hj hjd
    have jd : j ≤ d := by have := mem_range.mp (mem_of_mem_erase hj); omega
    by_cases j0 : j = 0
    · subst j; simp [R, x0]
    · simp [R, P, x, cheb_critical (by omega : 0 < j) (by omega : j < d)]
  rw [left_sum] at l; rw [right_sum] at r
  change P.derivative.eval (x k) = 0 at atK
  simp [Q, derivative_mul, x0, atK] at l
  simp [R, derivative_mul, xd, atK] at r
  have a := (shifted_ode d 0).2
  have b := (shifted_ode d 1).2
  change P.derivative.derivative.eval 0 * _ + P.derivative.derivative.eval 1 * _ = _ * _ * P.derivative.derivative.eval _
  change (0 : ℝ) * (1 - 0) * _ = 3 * (0 - 1 / 2) * P.derivative.derivative.eval 0 - _ * P.derivative.eval 0 at a
  change (1 : ℝ) * (1 - 1) * _ = 3 * (1 - 1 / 2) * P.derivative.derivative.eval 1 - _ * P.derivative.eval 1 at b
  change P.derivative.eval (extremum d k) = 0 at atK
  rw [atK] at l r
  linear_combination (2 / 3 : ℝ) * cardinalSlope S x k 0 0 1 * a -
    (2 / 3 : ℝ) * cardinalSlope S x k d 0 1 * b +
    (2 / 3 : ℝ) * ((d : ℝ) ^ 2 - 1) * (l - r)


private lemma signed_curvature_neg {d j : ℕ} (hj : 0 < j) (hd : j < d) :
    levelSign d j * (taylor (extremum d j) (Tch 2 d)).coeff 2 < 0 := by
  have c := curvature hj hd
  let x := extremum d j
  have ix := extremum_interior hj hd
  have pos : 0 < 2 * x * (1 - x) := mul_pos (by dsimp [x]; linarith [ix.1]) (sub_pos.mpr ix.2)
  have id : (2 * x * (1 - x)) * (levelSign d j * (taylor x (Tch 2 d)).coeff 2) = -(d : ℝ) ^ 2 := by
    linear_combination (levelSign d j) * c - (d : ℝ) ^ 2 * (levelSign_sq d j)
  apply neg_of_mul_neg_right (id.trans_lt _) pos.le
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  nlinarith only [sq_pos_of_pos dp]

/-- The lower bound for the cubic coefficient, uniform on the tied face at
the first extremum, with no assumptions on how other ties are resolved. -/
theorem first_face_margin {d : ℕ} (hd : 7 ≤ d) (v : ℕ → ℝ)
    (vb : ∀ j, |v j| ≤ 1 / 2) (v0 : v 0 = 0) (vd : v d = 0) (v1 : v 1 = -(1 / 2)) :
    let x := extremum d
    let P := Tch 2 d
    let σ := levelSign d 1;
    -2 * σ * (taylor (x 1) P).coeff 2 <
      σ * remainder (range (d + 1)) P x 1 1 0 v := by
  let S := range (d + 1)
  let I := S.erase 1
  let x := extremum d
  let P := Tch 2 d
  let σ := levelSign d 1
  let c (j : ℕ) := (taylor (x j) P).coeff 2
  let l (j : ℕ) := cardinalSlope S x 1 j 0 1
  let q := P.derivative.derivative
  let z := x 1
  have hk : 1 < d := by omega
  have hS : 1 ∈ S := mem_range.mpr (by omega)
  have h0 : 0 ∈ I := mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have hdI : d ∈ I := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have x0 : x 0 = 0 := by simp [x, extremum]
  have xd : x d = 1 := by
    dsimp [x, extremum]; rw [show (d : ℝ) * π / d = π by field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (show d ≠ 0 by omega)]]
    norm_num
  have cj (j) : 2 * c j = q.eval (x j) := taylor2 P (x j)
  have c3 := taylor3 P z
  have dp : q.degree < S.card := calc
    _ ≤ P.degree := degree_derivative_le.trans degree_derivative_le
    _ ≤ (P.natDegree : WithBot ℕ) := degree_le_natDegree
    _ < _ := by dsimp [S]; rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le (natDegree_Tch_le 2 d))
  have der := differentiated_interpolation (injOn_of_adj (extremum_adj (by omega : 0 < d))) hS q dp
  change q.derivative.eval z = ∑ j ∈ I, (q.eval (x j) - q.eval (x 1)) * l j at der
  have base : ∑ j ∈ I, (-c j / 4 + c 1 / 4) * σ * l j = -σ * q.derivative.eval z / 8 := by
    rw [der]
    have id := sum_congr (s₁ := I) rfl (fun j _ => show (-c j / 4 + c 1 / 4) * σ * l j =
        (-σ / 8) * ((q.eval (x j) - q.eval (x 1)) * l j) by rw [←cj j, ←cj 1]; ring)
    rw [id, ←mul_sum]; ring
  have ep : ∑ j ∈ I, ((if j = 0 then c 0 / 4 * σ * l 0 else 0) + (if j = d then c d / 4 * σ * l d else 0)) =
      c 0 / 4 * σ * l 0 + c d / 4 * σ * l d := by simp [sum_add_distrib, h0, hdI]
  have terms : ∑ j ∈ I, ((-c j / 4 + c 1 / 4) * σ * l j +
      ((if j = 0 then c 0 / 4 * σ * l 0 else 0) + (if j = d then c d / 4 * σ * l d else 0))) ≤
      ∑ j ∈ I, (-(v j) ^ 2 * c j + c 1 / 4) * σ * l j := by
    apply sum_le_sum; intro j hj
    have j1 := (mem_erase.mp hj).1
    have jd : j ≤ d := by have := mem_range.mp (mem_of_mem_erase hj); omega
    by_cases j0 : j = 0
    · subst j; simp [v0, show (0 : ℕ) ≠ d by omega]; linarith
    by_cases jd' : j = d
    · subst j; simp [vd, j0]; linarith
    simp only [if_neg j0, if_neg jd', add_zero]
    have C : levelSign d j * c j < 0 := signed_curvature_neg (by omega) (by omega)
    have L : σ * levelSign d j * l j < 0 := interior_slope_sign (by omega) jd
    have eq : (levelSign d j * c j) * (σ * levelSign d j * l j) = c j * σ * l j := by
      linear_combination (c j * σ * l j) * (levelSign_sq d j)
    have cp := eq ▸ mul_pos_of_neg_of_neg C L
    have vv := abs_le.mp (vb j)
    have vp : 0 ≤ 1 / 4 - (v j) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr vv.2) (show 0 ≤ 1 / 2 + v j by linarith [vv.1])]
    nlinarith only [mul_nonneg vp cp.le]
  rw [sum_add_distrib, base, ep] at terms
  have rr : σ * remainder S P x 1 1 0 v =
      σ * (taylor z P).coeff 3 / 4 + ∑ j ∈ I, (-(v j) ^ 2 * c j + c 1 / 4) * σ * l j := by
    rw [remainder_zero, v1, mul_add, mul_sum]
    congr 1
    · dsimp [z]; ring
    · apply sum_congr rfl; intro j _; dsimp [c, l]; ring
  have endp := endpoint_slopes (by omega : 2 ≤ d) (by decide : 0 < 1) hk
  change q.eval 0 * l 0 + q.eval 1 * l d = (2 * z - 1) * (2 * ((d : ℝ) ^ 2 - 1) / 3) * q.eval z at endp
  have ec0 := cj 0
  have ecd := cj d
  rw [x0] at ec0; rw [xd] at ecd
  have lim : -σ * q.derivative.eval z / 12 +
        σ / 8 * ((2 * z - 1) * (2 * ((d : ℝ) ^ 2 - 1) / 3) * q.eval z) ≤ σ * remainder S P x 1 1 0 v := by
    rw [rr, ←endp, ←ec0, ←ecd, ←c3]
    rw [← c3] at terms
    linarith only [terms]
  have neg : σ * c 1 < 0 := signed_curvature_neg (by decide) hk
  have amp : 0 < -2 * σ * c 1 := by linarith
  have cur := (shifted_ode d z).2
  change z * (1 - z) * q.derivative.eval z = 3 * (z - 1 / 2) * q.eval z - _ * P.derivative.eval z at cur
  rw [show P.derivative.eval z = 0 from cheb_critical (by decide) hk, mul_zero, sub_zero] at cur
  have zz : 0 < z ∧ z < 1 := extremum_interior (by decide) hk
  have zr : z * (1 - z) ≠ 0 := ne_of_gt (mul_pos zz.1 (sub_pos.mpr zz.2))
  have tr : 1 - 2 * z = cos (π / d) := by simp [z, x, extremum]; ring
  have sin2 : sin (π / d) ^ 2 = 4 * z * (1 - z) := by
    have t := sin_sq_add_cos_sq (π / d); rw [←tr] at t; nlinarith
  have eq : -σ * q.derivative.eval z / 12 +
      σ / 8 * ((2 * z - 1) * (2 * ((d : ℝ) ^ 2 - 1) / 3) * q.eval z) =
      (-2 * σ * c 1) * (cos (π / d) * (((d : ℝ) ^ 2 - 1) / 12 - 1 / (2 * sin (π / d) ^ 2))) := by
    rw [← tr, sin2, show q.derivative.eval z = 3 * (z - 1 / 2) * q.eval z / (z * (1 - z)) by
      apply (eq_div_iff zr).mpr; linarith only [cur], ← cj 1]
    field_simp [zz.1.ne', (sub_pos.mpr zz.2).ne']; ring
  rw [eq] at lim
  exact (lt_mul_of_one_lt_right amp (first_node_margin hd)).trans_le lim

end
end ApproxDegOr.Nearest
