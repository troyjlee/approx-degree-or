import ApproxDegOr.Rounding.SeparatedRounding

/-!
# The cardinal polynomials at the interior extrema

The first two reciprocal sums of the spacings can be read off from the
first three derivatives of the nodal polynomial. The Chebyshev differential
equation evaluates these derivatives after rescaling to the grid.
-/

namespace ApproxDegOr.PairedMoments

open Polynomial Finset Real
noncomputable section

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem nodal_log_derivatives (I : Finset ι) (s : ι → ℝ) (x : ℝ)
    (hx : ∀ i ∈ I, x ≠ s i) :
    let Q := Lagrange.nodal I s
    let u := ∑ i ∈ I, (x - s i)⁻¹
    let V := ∑ i ∈ I, (x - s i)⁻¹ ^ 2
    Q.derivative.eval x = Q.eval x * u ∧
      Q.derivative.derivative.eval x = Q.eval x * (u ^ 2 - V) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Lagrange.nodal]
  | @insert i I hi ih =>
    have hi' := hx i (mem_insert_self ..)
    obtain ⟨h₁, h₂⟩ := ih (fun j hj ↦ hx j (mem_insert_of_mem hj))
    dsimp only at h₁ h₂ ⊢
    rw [Lagrange.nodal_insert_eq_nodal hi]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, derivative_add, eval_mul, eval_sub, eval_X, eval_C, eval_add, sum_insert hi, h₁, h₂]
    set t := x - s i
    have ht : t ≠ 0 := sub_ne_zero.mpr hi'
    constructor <;> field_simp [ht]
    all_goals ring

/-- Derivatives at a simple prescribed root, with the singular term omitted. -/
theorem nodal_derivatives_at_root [Fintype ι] (s : ι → ℝ) (hs : Function.Injective s) (j : ι) :
    let Q := Lagrange.nodal univ s
    let u := ∑ i ∈ univ.erase j, (s j - s i)⁻¹
    let V := ∑ i ∈ univ.erase j, (s j - s i)⁻¹ ^ 2
    Q.derivative.derivative.eval (s j) = 2 * Q.derivative.eval (s j) * u ∧
    Q.derivative.derivative.derivative.eval (s j) = 3 * Q.derivative.eval (s j) * (u ^ 2 - V) := by
  obtain ⟨h₁, h₂⟩ := nodal_log_derivatives (univ.erase j) s (s j)
    (fun i hi ↦ fun h ↦ (mem_erase.mp hi).1 (hs h).symm)
  dsimp only at h₁ h₂ ⊢
  rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ j)]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, derivative_add, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero, h₁, h₂]
  constructor <;> ring

private def affine (N : ℝ) : ℝ[X] := 1 - C (2 / N) * X
private def Ugrid (N : ℝ) (m : ℕ) : ℝ[X] := (Chebyshev.U ℝ m).comp (affine N)

private lemma affine_eval {N : ℝ} (hN : N ≠ 0) (θ : ℝ) :
    (affine N).eval (N / 2 * (1 - cos θ)) = cos θ := by simp [affine]; field_simp; ring

private lemma derivative_comp_affine (N : ℝ) (p : ℝ[X]) (a : ℕ) :
    derivative^[a] (p.comp (affine N)) =
      C ((-(2 / N)) ^ a) * (derivative^[a] p).comp (affine N) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      Function.iterate_succ_apply', pow_succ]
    simp only [affine, derivative_sub, derivative_one, derivative_C_mul, derivative_X,
      mul_one, zero_sub, map_mul, map_neg]
    ring

private lemma angle_mem {m : ℕ} (i : Fin m) :
    (0 : ℝ) < (i.val + 1) * π / (m + 1) ∧ (i.val + 1) * π / (m + 1) < π := by
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr hi) Real.pi_pos]

private theorem U_at_cos {m : ℕ} (i : Fin m) :
    (Chebyshev.U ℝ m).eval (cos ((i.val + 1) * π / (m + 1))) = 0 := by
  let θ := ((i.val : ℝ) + 1) * π / (m + 1)
  have h := Chebyshev.U_real_cos (n := (m : ℤ)) (θ := θ)
  have hθ := angle_mem i
  have he : (((m : ℤ) : ℝ) + 1) * θ = (i.val + 1) * π := by dsimp [θ]; push_cast; field_simp
  rw [he, ← Nat.cast_add_one, sin_nat_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_right (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

private theorem U_factor {n m : ℕ} (hN : (0 : ℝ) < n - 1)
    (hinj : Function.Injective (targets n m)) :
    ∃ b : ℝ, b ≠ 0 ∧ Ugrid ((n : ℝ) - 1) m = C b * Lagrange.nodal univ (targets n m) := by
  let N := (n : ℝ) - 1
  let P := Ugrid N m
  let s := targets n m
  let Q := Lagrange.nodal univ s
  have hP0 : P ≠ 0 := by
    intro h
    have he := congrArg (eval 0) h
    have hpos : (0 : ℝ) < m + 1 := by positivity
    apply hpos.ne'
    simpa [P, Ugrid, affine, Chebyshev.U_eval_one] using he
  have hr (i : Fin m) : P.eval (s i) = 0 := by
    change (Ugrid N m).eval (sNode n (m + 1) (i.val + 1)) = 0
    simp only [Ugrid, eval_comp, sNode, Nat.cast_add, Nat.cast_one]
    rw [affine_eval hN.ne']; exact U_at_cos i
  have hv : Q ∣ P := by
    have h := prod_X_sub_C_dvd hP0 (s := univ.image s) (fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx; exact hr i)
    rwa [Finset.prod_image hinj.injOn] at h
  have hdeg : P.natDegree ≤ m := by
    have hA : (affine N).natDegree ≤ 1 := (natDegree_sub_le ..).trans
      (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))
    exact natDegree_comp_le.trans (by
      have h1 := Nat.mul_le_mul_left (Chebyshev.U ℝ m).natDegree hA
      simpa [Chebyshev.natDegree_U_natCast] using h1)
  obtain ⟨u, hu⟩ := hv
  have hQ : Q ≠ 0 := (Lagrange.nodal_monic (s := univ) (v := s)).ne_zero
  have hu0 : u ≠ 0 := by
    intro e
    exact hP0 (by simpa only [e, mul_zero] using hu)
  rw [hu, natDegree_mul hQ hu0] at hdeg
  have hQdeg : Q.natDegree = m := by simp [Q, Lagrange.natDegree_nodal]
  obtain ⟨b, hb⟩ := (natDegree_eq_zero (p := u)).mp (by omega)
  refine ⟨b, fun he ↦ hu0 (by rw [← hb, he, map_zero]), ?_⟩
  change P = C b * Q
  rw [hu, hb, mul_comm]

def reciprocalSum [Fintype ι] (s : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ univ.erase j, (s j - s i)⁻¹

def reciprocalSquares [Fintype ι] (s : ι → ℝ) (j : ι) : ℝ :=
  ∑ i ∈ univ.erase j, (s j - s i)⁻¹ ^ 2

private lemma rescale_ode {a b d σ v x q₁ q₂ q₃ p₁ p₂ p₃ : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (e₁ : b * q₁ = a * p₁) (e₂ : b * q₂ = a ^ 2 * p₂) (e₃ : b * q₃ = a ^ 3 * p₃)
    (h₁ : d * σ = -(a ^ 2 * v * p₁)) (h₂ : a ^ 2 * v * p₂ = 3 * x * p₁)
    (h₃ : a ^ 2 * v * p₃ = 5 * x * p₂ - (d ^ 2 - 4) * p₁) :
    v * q₁ = (-d / (a * b)) * σ ∧ a * v * q₂ = 3 * x * q₁ ∧
    a * v * q₃ = 5 * x * q₂ - a * (d ^ 2 - 4) * q₁ := by
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero ha hb)]
    linear_combination a * v * e₁ + h₁
  constructor <;> apply mul_left_cancel₀ hb
  · linear_combination a * v * e₂ - 3 * x * e₁ + a * h₂
  · linear_combination a * v * e₃ - 5 * x * e₂ + a * (d ^ 2 - 4) * e₁ + a ^ 2 * h₃

/-- The Chebyshev ODE gives the signed nodal weights and both spacing estimates,
including the exact second reciprocal sum. The common factor in the weights
cancels in every ratio of cardinal polynomials. -/
theorem chebyshev_reciprocal_geometry {n m : ℕ} (hN : (0 : ℝ) < n - 1)
    (hinj : Function.Injective (targets n m)) :
    let s := targets n m
    let N := (n : ℝ) - 1
    let Q := Lagrange.nodal univ s
    ∃ K : ℝ, K ≠ 0 ∧ ∀ j : Fin m,
      let v := s j * (N - s j)
      v * Q.derivative.eval (s j) = K * (-1) ^ (j.val + 1) ∧
      4 * v * reciprocalSum s j = -3 * (N - 2 * s j) ∧
      3 * v * reciprocalSquares s j ≤ ((m : ℝ) + 1) ^ 2 ∧
      9 * v * reciprocalSquares s j =
        3 * (((m : ℝ) + 1) ^ 2 - 4) - 11 * v * reciprocalSum s j ^ 2 := by
  dsimp only
  let N := (n : ℝ) - 1
  let s := targets n m
  let Q := Lagrange.nodal univ s
  let U := Chebyshev.U ℝ m
  let a := -(2 / N)
  let d := (m : ℝ) + 1
  have ha : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero (by norm_num) hN.ne')
  have hd : d ≠ 0 := by dsimp [d]; positivity
  obtain ⟨b, hb, hP⟩ := U_factor hN hinj
  refine ⟨-d / (a * b), div_ne_zero (neg_ne_zero.mpr hd) (mul_ne_zero ha hb), fun j ↦ ?_⟩
  let θ := ((j.val : ℝ) + 1) * π / d
  let x := cos θ
  let z := s j
  let v := z * (N - z)
  let σ : ℝ := (-1) ^ (j.val + 1)
  let D := 1 - x ^ 2
  have hx : (affine N).eval z = x := by
    change (affine N).eval ((n - 1 : ℝ) / 2 * (1 - cos _)) = _
    rw [affine_eval hN.ne']; simp [x, θ, d]
  have hz : z = N / 2 * (1 - x) := by simp [z, s, targets, sNode, N, x, θ, d]
  have hDv : D = a ^ 2 * v := by
    dsimp [D, a, v]; rw [hz]; field_simp [show N ≠ 0 from hN.ne']; ring
  have hv : 0 < v := by
    have hθ := angle_mem j
    have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hD : 0 < D := by dsimp [D, x]; nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hsin]
    rw [hDv] at hD
    exact pos_of_mul_pos_right hD (sq_nonneg _)
  have hder (k : ℕ) : (derivative^[k] Q).eval z = a ^ k * (derivative^[k] U).eval x / b := by
    have h := congrArg (fun P : ℝ[X] ↦ (derivative^[k] P).eval z) hP
    change (derivative^[k] (U.comp (affine N))).eval z = (derivative^[k] (C b * Q)).eval z at h
    rw [derivative_comp_affine, iterate_derivative_C_mul, eval_mul, eval_C, eval_comp, hx,
      eval_mul, eval_C] at h
    exact (eq_div_iff hb).mpr (by simpa [a, mul_comm] using h.symm)
  have hU0 : U.eval x = 0 := U_at_cos j
  have hT : (Chebyshev.T ℝ ((m : ℤ) + 1)).eval x = σ := by
    dsimp [x, θ]; rw [Chebyshev.T_real_cos]
    push_cast
    rw [show ((m : ℝ) + 1) * (((j : ℝ) + 1) * π / d) = ((j.val + 1 : ℕ) : ℝ) * π by
      dsimp [d]; push_cast; field_simp]
    exact cos_nat_pi _
  have h₁ := congrArg (eval x) (Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (m : ℤ))
  simp only [eval_mul, eval_add, eval_one, eval_intCast, eval_X, eval_sub, eval_pow] at h₁
  change d * _ = x * U.eval x - D * U.derivative.eval x at h₁
  rw [hT, hU0, mul_zero, zero_sub, hDv] at h₁
  have h₂ := Chebyshev.one_sub_X_sq_mul_iterate_derivative_U_eval (R := ℝ) (m : ℤ) 0 x
  have h₃ := Chebyshev.one_sub_X_sq_mul_iterate_derivative_U_eval (R := ℝ) (m : ℤ) 1 x
  change D * U.derivative.derivative.eval x = _ at h₂
  change D * U.derivative.derivative.derivative.eval x = _ at h₃
  rw [hDv] at h₂ h₃
  have hr₂ : a ^ 2 * v * U.derivative.derivative.eval x = 3 * x * U.derivative.eval x := by
    have hh : (Chebyshev.U ℝ (m : ℤ)).eval x = 0 := hU0
    simpa [hh, U] using h₂
  have hr₃ : a ^ 2 * v * U.derivative.derivative.derivative.eval x =
      5 * x * U.derivative.derivative.eval x - (d ^ 2 - 4) * U.derivative.eval x := by
    norm_num [U, d] at h₃ ⊢
    exact h₃
  have hmul (k : ℕ) : b * (derivative^[k] Q).eval z = a ^ k * (derivative^[k] U).eval x := by
    rw [mul_comm]; exact (eq_div_iff hb).mp (hder k)
  obtain ⟨hq1, hq2, hq3⟩ := rescale_ode ha hb
    (show b * Q.derivative.eval z = a * U.derivative.eval x by simpa using hmul 1)
    (show b * Q.derivative.derivative.eval z = a ^ 2 * U.derivative.derivative.eval x from hmul 2)
    (show b * Q.derivative.derivative.derivative.eval z =
        a ^ 3 * U.derivative.derivative.derivative.eval x from hmul 3)
    h₁ hr₂ hr₃
  have hqne : Q.derivative.eval z ≠ 0 := by
    intro he; rw [he, mul_zero] at hq1
    exact (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hd) (mul_ne_zero ha hb))
      (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))) hq1.symm
  obtain ⟨hlog, hsq⟩ := nodal_derivatives_at_root s hinj j
  let u := reciprocalSum s j
  let V := reciprocalSquares s j
  change Q.derivative.derivative.eval z = 2 * Q.derivative.eval z * u at hlog
  change Q.derivative.derivative.derivative.eval z = 3 * Q.derivative.eval z * (u ^ 2 - V) at hsq
  have hu : 2 * a * v * u = 3 * x := by
    apply mul_right_cancel₀ hqne
    linear_combination hq2 - a * v * hlog
  have hV : 3 * a * v * (u ^ 2 - V) = 10 * x * u - a * (d ^ 2 - 4) := by
    apply mul_right_cancel₀ hqne
    linear_combination hq3 - a * v * hsq + 5 * x * hlog
  have he : 9 * v * V = 3 * (d ^ 2 - 4) - 11 * v * u ^ 2 := by
    apply mul_left_cancel₀ ha
    linear_combination - 3 * hV + 10 * u * hu
  refine ⟨hq1, ?_, ?_, he⟩
  · change 4 * v * u = -3 * (N - 2 * z)
    dsimp [a] at hu; rw [hz]; field_simp [show N ≠ 0 from hN.ne'] at hu
    linarith only [hu]
  · change 3 * v * V ≤ d ^ 2
    nlinarith [mul_nonneg hv.le (sq_nonneg u)]

end
end ApproxDegOr.PairedMoments
