import ApproxDegOr.Rounding.ForcedOptimal

/-! # Computing the rational coefficients of the normalized interpolant -/

namespace ApproxDegOr.Forced
open Finset Polynomial

/-- Coefficients in increasing powers of the variable. -/
noncomputable def asPoly : List ℚ → ℝ[X]
  | [] => 0
  | q :: qs => C (q : ℝ) + X * asPoly qs

def coeffAdd : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: coeffAdd as bs

def scale (q : ℚ) (a : List ℚ) := a.map (fun v => q * v)
def linearFactor (t : ℕ) (a : List ℚ) := coeffAdd (0 :: a) (scale (-(t : ℚ)) a)

private lemma add_correct (a b : List ℚ) : asPoly (coeffAdd a b) = asPoly a + asPoly b := by
  induction a generalizing b with
  | nil => simp [coeffAdd, asPoly]
  | cons q a ih =>
    cases b with
    | nil => simp [coeffAdd, asPoly]
    | cons v b => simp only [coeffAdd, asPoly, ih, Rat.cast_add, map_add]; ring

private lemma scale_correct (q : ℚ) (a : List ℚ) : asPoly (scale q a) = C (q : ℝ) * asPoly a := by
  induction a with
  | nil => simp [scale, asPoly]
  | cons v a ih =>
    change C ((q * v : ℚ) : ℝ) + X * asPoly (scale q a) = _
    rw [ih, asPoly, Rat.cast_mul, map_mul]; ring

private lemma linear_correct (t : ℕ) (a : List ℚ) :
    asPoly (linearFactor t a) = (X - C (t : ℝ)) * asPoly a := by
  rw [linearFactor, add_correct, asPoly, scale_correct]; push_cast
  simp only [map_zero, map_neg, zero_add]; ring

/-- Accumulate both the nodal product and its weighted sum of leave-one-out products.
Adding a node uses one linear-factor multiplication for each polynomial. -/
def expand (t : ℕ → ℕ) (w : ℕ → ℚ) : ℕ → List ℚ × List ℚ
  | 0 => ([1], [])
  | r + 1 =>
    let v := expand t w r
    (linearFactor (t r) v.1, coeffAdd (linearFactor (t r) v.2) (scale (w r) v.1))

theorem expand_correct (t : ℕ → ℕ) (w : ℕ → ℚ) (r : ℕ) :
    asPoly (expand t w r).1 = ∏ i ∈ range r, (X - C (t i : ℝ)) ∧
    asPoly (expand t w r).2 =
      ∑ j ∈ range r, C (w j : ℝ) * ∏ i ∈ (range r).erase j, (X - C (t i : ℝ)) := by
  induction r with
  | zero => simp [expand, asPoly]
  | succ r ih =>
    simp only [expand, linear_correct, add_correct, scale_correct, ih.1, ih.2]
    constructor
    · rw [prod_range_succ, mul_comm]
    · rw [range_add_one, sum_insert (notMem_range_self),
        erase_insert (notMem_range_self), mul_sum, add_comm]
      congr 1
      apply sum_congr rfl; intro j hj
      have ne := (mem_range.mp hj).ne
      rw [erase_insert_of_ne ne.symm, prod_insert (fun hh => notMem_range_self (mem_erase.mp hh).2)]
      ring

private lemma coeffAdd_length (a b : List ℚ) : (coeffAdd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [coeffAdd]
  | cons q a ih =>
    cases b with
    | nil => simp [coeffAdd]
    | cons v b => simp [coeffAdd, ih]

private lemma linearFactor_length (t : ℕ) (a : List ℚ) :
    (linearFactor t a).length = a.length + 1 := by
  simp [linearFactor, coeffAdd_length, scale]

/-- The linear-factor step visits coefficient lists of these lengths at iteration r. -/
theorem expand_lengths (t : ℕ → ℕ) (w : ℕ → ℚ) (r : ℕ) :
    (expand t w r).1.length = r + 1 ∧ (expand t w r).2.length = r := by
  induction r with
  | zero => simp [expand]
  | succ r ih => simp [expand, linearFactor_length, coeffAdd_length, scale, ih.1, ih.2]

def weights (d : ℕ) (t : ℕ → ℕ) : ℕ → ℚ := fun j => rationalWeight d ⟨t, t⟩ j

lemma weights_cast (d : ℕ) (t : ℕ → ℕ) (j : ℕ) :
    (weights d t j : ℝ) = Nearest.weight d (fun i => (t i : ℝ)) j := by
  unfold weights rationalWeight Nearest.weight Lagrange.nodalWeight; push_cast; rfl

theorem coefficients_correct {t : ℕ → ℕ} {d : ℕ} (adj : ∀ i < d, t i < t (i + 1)) :
    asPoly (expand t (weights d t) (d + 1)).2 = DP d (fun i => (t i : ℝ)) := by
  rw [(expand_correct t (weights d t) (d + 1)).2, DP, Lagrange.interpolate_apply]
  apply sum_congr rfl; intro j hj
  have radj (i : ℕ) (hi : i < d) : (t i : ℝ) < t (i + 1) := by exact_mod_cast adj i hi
  have signed := Nearest.signed_weight radj (show j ≤ d by simpa using hj)
  have basis : Lagrange.basis (range (d + 1)) (fun i => (t i : ℝ)) j =
      C (Lagrange.nodalWeight (range (d + 1)) (fun i => (t i : ℝ)) j) *
        ∏ i ∈ (range (d + 1)).erase j, (X - C (t i : ℝ)) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib,
      Lagrange.nodalWeight, map_prod]
  rw [basis]
  rw [signed, weights_cast,← mul_assoc,← map_mul]
  rcases neg_one_pow_eq_or ℝ (d + j) with eq|eq <;> simp [eq]

def horner (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | q :: qs => q + x * horner x qs

lemma horner_correct (x : ℚ) (a : List ℚ) : (horner x a : ℝ) = (asPoly a).eval (x : ℝ) := by
  induction a with
  | nil => simp [horner, asPoly]
  | cons v a ih => simp [horner, asPoly, ih]

structure PolynomialOutput where
  coefficients : List ℚ
  error : ℚ
  deriving Repr

def fromNodes (n d : ℕ) (t : ℕ → ℕ) : PolynomialOutput :=
  let a := (expand t (weights d t) (d + 1)).2
  let e := 2 / (1 + horner n a)
  ⟨coeffAdd (scale e a) [-1], e⟩

theorem fromNodes_correct {n d : ℕ} {t : ℕ → ℕ} (adj : ∀ i < d, t i < t (i + 1))
    (below : ∀ i ≤ d, t i < n) :
    ((fromNodes n d t).error : ℝ) = 2 / (1 + BP n (nodesP d t)) ∧
      asPoly (fromNodes n d t).coefficients = gP n d t := by
  let a := (expand t (weights d t) (d + 1)).2
  have hval : (horner (n : ℚ) a : ℝ) = BP n (nodesP d t) := by
    rw [horner_correct, BP_eq_DP_eval adj below]; simp [a, coefficients_correct adj]
  have err : ((2 / (1 + horner n a) : ℚ) : ℝ) = 2 / (1 + BP n (nodesP d t)) := by
    push_cast; rw [hval]
  refine ⟨err,?_⟩
  change asPoly (coeffAdd (scale (2 / (1 + horner n a)) a) [-1]) = _
  rw [add_correct, scale_correct, err, show asPoly a = _ from coefficients_correct adj]
  simp [asPoly, gP, sub_eq_add_neg]

end ApproxDegOr.Forced
