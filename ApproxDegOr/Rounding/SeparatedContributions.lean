import ApproxDegOr.Rounding.SeparatedRows
import ApproxDegOr.Rounding.CardinalKernels

/-! # The contributions of individual pairs to the Chebyshev moments -/

namespace ApproxDegOr.PairedMoments
open Polynomial Finset Real
noncomputable section

def nodeProduct (n m : ℕ) (i : Fin m) : ℝ := targets n m i * ((n : ℝ) - 1 - targets n m i)

def weight (n m : ℕ) (k j : Fin m) : ℝ :=
  nodeProduct n m k / nodeProduct n m j / |targets n m j - targets n m k|

def contribution (n m : ℕ) (c : Fin m → ℝ) (k j : Fin m) : ℝ :=
  (signs m k * signs m j) * change (targets n m j) (c j) (Lagrange.basis univ (targets n m) k)

theorem nodeProduct_pos {n m : ℕ} (hn : 2 ≤ n) (i : Fin m) : 0 < nodeProduct n m i := by
  have h := sin_sq_bounds (d := m + 1) (i := i.val + 1) (by omega) (by have := i.isLt; omega)
  have hN : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  unfold nodeProduct targets
  rw [sNode_sine]
  exact mul_pos (mul_pos hN h.1) (sub_pos.mpr (mul_lt_of_lt_one_right hN h.2))

private theorem sign_sq (m : ℕ) (i : Fin m) : signs m i * signs m i = 1 := by
  unfold signs
  rw [← pow_add]
  exact Even.neg_one_pow ⟨m + i.val, rfl⟩

theorem signed_derivative_ratio {n m : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (j k : Fin m) :
    let Q := Lagrange.nodal univ (targets n m)
    let s := targets n m
    (signs m k * signs m j) * (Q.derivative.eval (s j) / Q.derivative.eval (s k)) =
      nodeProduct n m k / nodeProduct n m j := by
  let Q := Lagrange.nodal univ (targets n m)
  let D (i : Fin m) := Q.derivative.eval (targets n m i)
  let v := nodeProduct n m
  have hN : (0 : ℝ) < n - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨K, hK, H⟩ := chebyshev_reciprocal_geometry hN (targets_strictMono hn hs).injective
  have he (i : Fin m) : signs m i * (v i * D i) = -((-1 : ℝ) ^ m * K) := by
    change signs m i * (nodeProduct n m i * Q.derivative.eval (targets n m i)) = _
    rw [show nodeProduct n m i * Q.derivative.eval (targets n m i) =
      K * (-1) ^ (i.val + 1) from (H i).1]
    unfold signs
    rw [pow_add, pow_succ]
    have hpow : (-1 : ℝ) ^ i.val * (-1) ^ i.val = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨i.val, rfl⟩
    linear_combination - ((-1 : ℝ) ^ m * K) * hpow
  have hv (i : Fin m) : 0 < v i := nodeProduct_pos hn i
  have hD : D k ≠ 0 := by
    intro hz
    have h := he k
    rw [hz, mul_zero, mul_zero] at h
    exact (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hK)) h.symm
  change (signs m k * signs m j) * (D j / D k) = v k / v j
  field_simp [hD, (hv j).ne']
  linarith only [congrArg (fun x ↦ signs m k * x) ((he j).trans (he k).symm),
    congrArg (fun x ↦ x * (v k * D k)) (sign_sq m k)]

/-- Pointwise magnitude and sign of the cross cardinal on the entire window. -/
private theorem cross_kernel {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {j k : Fin m} (hjk : j ≠ k) {t : ℝ} (ht : |t| ≤ 1 / 2 + radius (row j)) :
    let s := targets n m
    let σ := signs m k * signs m j
    let q := Lagrange.basis univ s k
    |q.eval (s j + t)| ≤ weight n m k j * |t| * exp (slope (row j) * |t|) ∧
      0 ≤ t * ((s j - s k) * σ * q.eval (s j + t)) := by
  let s := targets n m
  let v := nodeProduct n m
  let I := (univ.erase j).erase k
  let a (i : Fin m) := (s j - s i)⁻¹
  let σ := signs m k * signs m j
  let q := Lagrange.basis univ s k
  let P := ∏ i ∈ I, (1 + t * a i)
  let g := gapBound (row j)
  let R := 1 / 2 + radius (row j)
  obtain ⟨_, hg, _, hA⟩ := row_geometry hd hn hs j
  obtain ⟨hgp, hRg, _, _, _⟩ := row_parameters (row_mem j).1 (row_mem j).2
  have ha (i : Fin m) (hi : i ∈ I) : |t * a i| ≤ R / g := by
    change |t * (s j - s i)⁻¹| ≤ R / g
    rw [← div_eq_mul_inv, abs_div]
    apply div_le_div₀ ((abs_nonneg t).trans ht) ht hgp
    exact hg _ (mem_erase.mp (mem_erase.mp hi).2).1
  have he := product_enclosure I (fun i ↦ t * a i) ((div_lt_one hgp).mpr hRg) ha
  have hP : 0 ≤ P := (exp_pos _).le.trans he.1
  have hPu : P ≤ exp (slope (row j) * |t|) := by
    apply he.2.trans
    rw [← mul_sum, exp_le_exp, mul_comm (slope _) _]
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_left (hA _ hjk.symm) (abs_nonneg _)))
  have hs' := (targets_strictMono hn hs).injective
  have hgap : s j - s k ≠ 0 := sub_ne_zero.mpr (hs'.ne hjk)
  have hv := div_nonneg (nodeProduct_pos hn k).le (nodeProduct_pos hn j).le
  have hσ : |σ| = 1 := by simp [σ, signs, abs_mul]
  have hid : σ * q.eval (s j + t) = (v k / v j) * (t / (s j - s k)) * P := by
    rw [show q.eval (s j + t) = _ from basis_cross s hs' hjk t]
    change σ * (_ * _ * P) = _
    rw [← mul_assoc, ← mul_assoc, signed_derivative_ratio hn hs]
  change |q.eval (s j + t)| ≤ _ ∧ 0 ≤ t * ((s j - s k) * σ * q.eval (s j + t))
  constructor
  · have hab := congrArg abs hid
    simp only [abs_mul, hσ, one_mul, abs_div, abs_of_nonneg hP] at hab
    rw [hab]
    change |v k| / |v j| * (|t| / |s j - s k|) * P ≤ (v k / v j / |s j - s k|) * |t| * _
    rw [abs_of_pos (nodeProduct_pos hn k), abs_of_pos (nodeProduct_pos hn j)]
    rw [show v k / v j * (|t| / |s j - s k|) = v k / v j / |s j - s k| * |t| by ring]
    gcongr
  · rw [mul_assoc (s j - s k), hid]
    have heq : t * ((s j - s k) * ((v k / v j) * (t / (s j - s k)) * P)) =
        t ^ 2 * (v k / v j) * P := by
      field_simp [hgap]
    rw [heq]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hv) hP

/-- Signed off-diagonal changes have the sign of the node difference and the
magnitude from the cross-integral row of the table. -/
theorem cross_contribution {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (c : Fin m → ℝ) {j k : Fin m} (hjk : j ≠ k) (hc : |c j - targets n m j| ≤ radii m j) :
    |contribution n m c k j| ≤ weight n m k j * crossBound (row j) ∧
      0 ≤ (targets n m j - targets n m k) * contribution n m c k j := by
  let s := targets n m
  let q := Lagrange.basis univ s k
  let r := radius (row j)
  let σ := signs m k * signs m j
  let g := s j - s k
  have hσ : |σ| = 1 := by simp [σ, signs, abs_mul]
  have hW : 0 ≤ weight n m k j := div_nonneg (div_nonneg (nodeProduct_pos hn k).le
    (nodeProduct_pos hn j).le) (abs_nonneg _)
  have hr := row_mem j
  have hpar := row_parameters hr.1 hr.2
  have hbox : |c j - s j| ≤ r := hc.trans_eq (radius_row j).symm
  have hK := fun t (h : |t| ≤ 1 / 2 + r) ↦ cross_kernel hd hn hs hjk h
  have hr' : r ≤ 1 / 2 := (radius_le _).trans (by norm_num)
  constructor
  · change |σ * change (s j) (c j) q| ≤ _
    rw [abs_mul, hσ, one_mul]
    exact (cross_change_bound (radius_pos _).le hr' hbox hW hpar.2.2.2.1 hpar.2.2.2.2
      (fun t ht ↦ (hK t ht).1)).trans
      (mul_le_mul_of_nonneg_left (moment_constants hr.1 hr.2).1.le hW)
  · let f (x : ℝ) := g * σ * q.eval x
    have h0 : f (s j) = 0 := by
      simp [f, q, Lagrange.eval_basis_of_ne hjk.symm (mem_univ j)]
    have hpos (y : ℝ) (hy : |y - s j| ≤ 1 / 2 + r) : 0 ≤ g * σ * (∫ x in s j..y, q.eval x) := by
      have h := oriented_nonneg (f := f) hy h0 (fun t ht ↦ (hK _ ht).2)
      rw [show s j + (y - s j) = y by ring] at h
      simpa only [f, intervalIntegral.integral_const_mul] using h
    have hb : |halfWidth (c j)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (show 0 ≤ halfWidth (c j) from abs_nonneg _)]; exact halfWidth_le _
    have hl := hpos (left (c j)) (by
      rw [left, sub_right_comm]; linarith only [(abs_sub ..).trans (add_le_add hbox hb)])
    have hu := hpos (right (c j)) (by
      rw [right, add_sub_right_comm]; linarith only [(abs_add_le ..).trans (add_le_add hbox hb)])
    change 0 ≤ g * (σ * ((_ + _) / 2))
    linarith only [hl, hu]

/-- The diagonal mean lies within the table's error margin of its center displacement. -/
theorem diagonal_contribution {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (c : Fin m → ℝ) (k : Fin m) (hc : |c k - targets n m k| ≤ radii m k) :
    |contribution n m c k k - (c k - targets n m k)| < radii m k - diagonalBound (row k) := by
  let s := targets n m
  let r := radius (row k)
  let R := 1 / 2 + r
  let g := gapBound (row k)
  let S := squaresBound (row k)
  let C := (expUpper (R * uBound (row k)) - 1) / R
  let B := S / (2 * (1 - R / g))
  obtain ⟨hu, hgap, hS, _⟩ := row_geometry hd hn hs k
  obtain ⟨hg, hRg, hU, _, _⟩ := row_parameters (row_mem k).1 (row_mem k).2
  have hr : 0 < r := radius_pos _
  have hR : 0 < R := by dsimp [R]; linarith
  have hC : 0 ≤ C := by
    apply div_nonneg _ hR.le
    have h := exp_le_expUpper (mul_nonneg hR.le ((abs_nonneg _).trans hu)) hU
    linarith [add_one_le_exp (R * uBound (row k)), mul_nonneg hR.le ((abs_nonneg _).trans hu)]
  have hB : 0 ≤ B := by
    apply div_nonneg ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans hS)
    have h := (div_lt_one hg).mpr hRg
    dsimp [R, g] at *; linarith
  have hbox := hc.trans_eq (radius_row k).symm
  have h := diagonal_change_bound hr.le ((radius_le _).trans (by norm_num)) hbox hC hB
    (q := Lagrange.basis univ s k) (fun t ht ↦ by
      have h := diagonal_enclosure s (targets_strictMono hn hs).injective
        k hu hS hg hR hRg hU hgap ht
      rw [sq_abs]; exact h.trans_eq (by dsimp [C, B, S, g, R]; ring))
  have hh := (moment_constants (row_mem k).1 (row_mem k).2).2
  rw [contribution, sign_sq, one_mul, ← radius_row]
  apply h.trans_lt
  change diagonalBound (row k) < r - C / 2 * (r ^ 2 + 1 / 4) -
    S * (R ^ 3 + (1 / 2 - r) ^ 3) / (12 * (1 - R / g)) at hh
  change C / 2 * (r ^ 2 + 1 / 4) + B / 6 * (R ^ 3 + (1 / 2 - r) ^ 3) < r - diagonalBound (row k)
  have hden : 1 - R / g ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hg).mpr hRg))
  have heq : B / 6 * (R ^ 3 + (1 / 2 - r) ^ 3) =
      S * (R ^ 3 + (1 / 2 - r) ^ 3) / (12 * (1 - R / g)) := by
    dsimp only [B]; field_simp [hden]; ring
  linarith only [heq, hh]

/-- At an extreme interior node the mean integral lies on the favorable side
of its linear term. The two signs give the first and last nodes. -/
theorem endpoint_diagonal {n m : ℕ} (hd : 7 ≤ m + 1) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (c : Fin m → ℝ) (k : Fin m) (hc : |c k - targets n m k| ≤ radii m k) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hside : ∀ i, i ≠ k → ε * (targets n m k - targets n m i) ≤ 0) :
    ε * (contribution n m c k k - (c k - targets n m k)) ≤ 0 := by
  let s := targets n m
  let q := Lagrange.basis univ s k
  let r := radius (row k)
  let f (x : ℝ) := ε * (1 - q.eval x)
  have hsq : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have ht := (targets_strictMono hn hs).injective
  have h0 : f (s k) = 0 := by
    change ε * (1 - q.eval (s k)) = 0
    rw [show q.eval (s k) = 1 from Lagrange.eval_basis_self ht.injOn (mem_univ k)]
    ring
  obtain ⟨_, hgap, _, _⟩ := row_geometry hd hn hs k
  obtain ⟨hg, hRg, _, _, _⟩ := row_parameters (row_mem k).1 (row_mem k).2
  have hf (t : ℝ) (ht' : |t| ≤ 1 / 2 + r) : 0 ≤ t * f (s k + t) := by
    let a (i : Fin m) := (s k - s i)⁻¹
    have ha (i : Fin m) (hi : i ∈ univ.erase k) : ε * a i ≤ 0 := by
      have h := hside i (mem_erase.mp hi).1
      rcases hε with he | he <;> simp [he, s, a] at h ⊢ <;> linarith
    have hprod (i : Fin m) : (ε * t) * (ε * a i) = t * a i := by
      linear_combination t * a i * hsq
    have hq := basis_diagonal s ht k t
    change q.eval (s k + t) = ∏ i ∈ univ.erase k, (1 + t * a i) at hq
    change 0 ≤ t * (ε * (1 - q.eval (s k + t)))
    rw [show t * (ε * (1 - q.eval (s k + t))) = (ε * t) * (1 - q.eval (s k + t)) by ring, hq]
    by_cases hb : 0 ≤ ε * t
    · apply mul_nonneg hb (sub_nonneg.mpr (prod_le_one _ _))
      · intro i hi
        have hbound : |t * a i| ≤ (1 / 2 + r) / gapBound (row k) := by
          change |t * (s k - s i)⁻¹| ≤ _
          rw [← div_eq_mul_inv, abs_div]
          exact div_le_div₀ ((abs_nonneg t).trans ht') ht' hg (hgap i (mem_erase.mp hi).1)
        linarith [(abs_le.mp hbound).1, (div_lt_one hg).mpr hRg]
      · intro i hi
        linarith only [mul_nonpos_of_nonneg_of_nonpos hb (ha i hi), hprod i]
    · apply mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (sub_nonpos.mpr (one_le_prod _))
      intro i hi
      linarith only [mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (ha i hi), hprod i]
  have hi (y : ℝ) (hy : |y - s k| ≤ 1 / 2 + r) :
      0 ≤ ε * ((y - s k) - ∫ x in s k..y, q.eval x) := by
    have h := oriented_nonneg (f := f) hy h0 hf
    rw [show s k + (y - s k) = y by ring] at h
    simpa [f, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)] using h
  have he : |halfWidth (c k)| ≤ 1 / 2 := by
    rw [abs_of_nonneg (show 0 ≤ halfWidth (c k) from abs_nonneg _)]; exact halfWidth_le _
  have hc' : |c k - s k| ≤ r := hc.trans_eq (radius_row k).symm
  have hl := hi (left (c k)) (by
    rw [left, sub_right_comm]; linarith only [(abs_sub ..).trans (add_le_add hc' he)])
  have hu := hi (right (c k)) (by
    rw [right, add_sub_right_comm]; linarith only [(abs_add_le ..).trans (add_le_add hc' he)])
  rw [contribution, sign_sq, one_mul]
  change ε * (((_ + _) / 2) - (c k - s k)) ≤ 0
  dsimp only [left, right] at hl hu ⊢
  linarith only [hl, hu]

end
end ApproxDegOr.PairedMoments
