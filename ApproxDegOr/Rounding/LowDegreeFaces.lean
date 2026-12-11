import ApproxDegOr.Rounding.SeparatedContributions

/-!
# Face signs from a finite table of constants

In every degree `d = m + 1 ≥ 3` the pair estimates of the high-degree argument hold with
constants read off from the cosines `c_j = cos((j+1)π/d)` of the interior Chebyshev
angles. With `N = n - 1` and `e = 1 - c_0`, every quantity in those estimates is a
negative power of `N` times a function of the cosines, and `2 ≤ N e` is the separation
`s_1 ≥ 1`. So the worst case is `s_1 = 1`, and the face signs reduce to the finitely many
inequalities collected in `LowTable`. They use the interior gap `2 ≤ |s_i - s_j|` in place
of the high-degree gap bounds.
-/

namespace ApproxDegOr.PairedMoments
open Finset Real Polynomial
noncomputable section

/-- Cosines of the interior Chebyshev angles `(j+1)π/(m+1)`. -/
def unitCos (m : ℕ) (j : Fin m) : ℝ := cos (((j.val : ℝ) + 1) * π / ((m : ℝ) + 1))

/-- The factor `1 - cos(π/d)`, so that `s_1 = N (1 - cos(π/d)) / 2`. -/
def unitE (m : ℕ) : ℝ := 1 - cos (π / ((m : ℝ) + 1))

/-- The sign of `c_k - c_j`, which is the sign of `j - k`. -/
def ori {m : ℕ} (k j : Fin m) : ℝ := if k < j then 1 else -1

/-- The numerator of the cross slope `3 c_j/(1 - c_j²) + 2/(c_k - c_j)`. -/
def crossNum (m : ℕ) (k j : Fin m) : ℝ :=
  3 * unitCos m j * (unitCos m k - unitCos m j) + 2 * (1 - unitCos m j ^ 2)

/-- The mean of the cross primitive over the two ends of a pair at the box corner. -/
def crossMean (A r : ℝ) : ℝ := (crossPrimitive A (1 / 2 + r) + crossPrimitive A (1 / 2 - r)) / 2

/-- The diagonal error bound for the gap `2`. -/
def diagError (U S r : ℝ) : ℝ :=
  (expUpper ((1 / 2 + r) * U) - 1) / (1 / 2 + r) / 2 * (r ^ 2 + 1 / 4) +
    S / (2 * (1 - (1 / 2 + r) / 2)) / 6 * ((1 / 2 + r) ^ 3 + (1 / 2 - r) ^ 3)

theorem targets_eq_cos (n m : ℕ) (j : Fin m) :
    targets n m j = ((n : ℝ) - 1) / 2 * (1 - unitCos m j) := by
  simp [targets, sNode, unitCos]

private theorem angle_bounds {m : ℕ} (j : Fin m) :
    0 < ((j.val : ℝ) + 1) * π / ((m : ℝ) + 1) ∧ ((j.val : ℝ) + 1) * π / ((m : ℝ) + 1) < π := by
  have hj : (j.val : ℝ) + 1 < (m : ℝ) + 1 := by
    have h : (j.val : ℝ) < m := by exact_mod_cast j.isLt
    linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [pi_pos, mul_pos (sub_pos.mpr hj) pi_pos]

theorem unitCos_sq_lt_one {m : ℕ} (j : Fin m) : unitCos m j ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := angle_bounds j
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have h := sin_sq_add_cos_sq (((j.val : ℝ) + 1) * π / ((m : ℝ) + 1))
  unfold unitCos; nlinarith [sq_pos_of_pos hs]

theorem unitCos_strictAnti {m : ℕ} {i j : Fin m} (h : i < j) : unitCos m j < unitCos m i := by
  obtain ⟨hi0, hi1⟩ := angle_bounds i
  obtain ⟨hj0, hj1⟩ := angle_bounds j
  apply strictAntiOn_cos ⟨hi0.le, hi1.le⟩ ⟨hj0.le, hj1.le⟩
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  nlinarith [pi_pos]

theorem unitCos_zero {m : ℕ} (h : 0 < m) : unitCos m ⟨0, h⟩ = 1 - unitE m := by
  simp [unitCos, unitE]

theorem ori_mul {m : ℕ} {k j : Fin m} (h : k ≠ j) :
    ori k j * (unitCos m k - unitCos m j) = |unitCos m k - unitCos m j| := by
  unfold ori
  split_ifs with hkj
  · rw [one_mul, abs_of_pos (sub_pos.mpr (unitCos_strictAnti hkj))]
  · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hkj) (Ne.symm h)
    rw [abs_of_neg (sub_neg.mpr (unitCos_strictAnti hjk))]; ring

theorem unitCos_ne {m : ℕ} {k j : Fin m} (h : k ≠ j) : unitCos m k - unitCos m j ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (sub_pos.mpr (unitCos_strictAnti h)).ne'
  · exact (sub_neg.mpr (unitCos_strictAnti h)).ne

/-- Interior Chebyshev extrema are at least `2 s_1 ≥ 2` apart. -/
theorem interior_gap {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {i j : Fin m} (hij : i ≠ j) : 2 ≤ |targets n m j - targets n m i| := by
  have ht := targets_strictMono hn hs
  have key : ∀ a b : Fin m, a < b → 2 ≤ targets n m b - targets n m a := by
    intro a b hab
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    have hstep := two_first_le_interior_step (n := n) (d := m + 1) (k := a.val + 1)
      (by omega) (by omega) (by omega) (by omega)
    let a' : Fin m := ⟨a.val + 1, by omega⟩
    have hmono : targets n m a' ≤ targets n m b := ht.monotone (by change a.val + 1 ≤ b.val; omega)
    change sNode n (m + 1) (a.val + 1 + 1) ≤ sNode n (m + 1) (b.val + 1) at hmono
    change 2 ≤ sNode n (m + 1) (b.val + 1) - sNode n (m + 1) (a.val + 1)
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · rw [abs_of_pos (sub_pos.mpr (ht h))]; exact key i j h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ht h))]; exact key j i h

/-- The scale facts `N > 0`, `e > 0` and `N e ≥ 2` (the separation `s_1 ≥ 1`). -/
theorem scale_facts {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1) :
    0 < (n : ℝ) - 1 ∧ 0 < unitE m ∧ 2 ≤ ((n : ℝ) - 1) * unitE m := by
  have hN : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hc := unitCos_sq_lt_one (⟨0, hm⟩ : Fin m)
  have hc1 : unitCos m ⟨0, hm⟩ < 1 := by nlinarith [sq_nonneg (unitCos m ⟨0, hm⟩ - 1)]
  rw [unitCos_zero] at hc1
  have h1 : sNode n (m + 1) 1 = targets n m ⟨0, hm⟩ := rfl
  rw [h1, targets_eq_cos, unitCos_zero] at hs
  exact ⟨hN, by linarith, by linarith⟩

theorem nodeProduct_eq_cos (n m : ℕ) (j : Fin m) :
    nodeProduct n m j = ((n : ℝ) - 1) ^ 2 / 4 * (1 - unitCos m j ^ 2) := by
  unfold nodeProduct; rw [targets_eq_cos]; ring

theorem weight_le_table {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {k j : Fin m} (hkj : k ≠ j) {W : ℝ}
    (hW : unitE m * (1 - unitCos m k ^ 2) ≤
      W * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j)))) :
    weight n m k j ≤ W := by
  obtain ⟨hN, he, hNe⟩ := scale_facts hm hn hs
  have hcj := unitCos_sq_lt_one j
  have hck := unitCos_sq_lt_one k
  rw [ori_mul hkj] at hW
  have hg : 0 < |unitCos m k - unitCos m j| := abs_pos.mpr (unitCos_ne hkj)
  have hd : |targets n m j - targets n m k| = ((n : ℝ) - 1) / 2 * |unitCos m k - unitCos m j| := by
    rw [targets_eq_cos, targets_eq_cos, show ((n : ℝ) - 1) / 2 * (1 - unitCos m j) -
      ((n : ℝ) - 1) / 2 * (1 - unitCos m k) =
      ((n : ℝ) - 1) / 2 * (unitCos m k - unitCos m j) by ring, abs_mul,
      abs_of_pos (by positivity)]
  unfold weight
  rw [nodeProduct_eq_cos, nodeProduct_eq_cos, hd, div_div, div_le_iff₀ (by
    apply mul_pos (mul_pos (by positivity) (by linarith)) (mul_pos (by positivity) hg))]
  have p1 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ ((n : ℝ) - 1) ^ 3 / 8)
  have p2 : 0 ≤ (((n : ℝ) - 1) * unitE m - 2) * (1 - unitCos m k ^ 2) * (((n : ℝ) - 1) ^ 2 / 8) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  nlinarith [p1, p2]

/-- The first reciprocal sum in closed form. -/
theorem reciprocalSum_cos {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    (j : Fin m) :
    ((n : ℝ) - 1) * (1 - unitCos m j ^ 2) * reciprocalSum (targets n m) j = -3 * unitCos m j := by
  obtain ⟨hN, -, -⟩ := scale_facts hm hn hs
  obtain ⟨_, _, H⟩ := chebyshev_reciprocal_geometry hN (targets_strictMono hn hs).injective
  obtain ⟨_, hu, _, _⟩ := H j
  rw [targets_eq_cos] at hu
  apply mul_left_cancel₀ hN.ne'
  linear_combination hu

theorem crossSum_le_table {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {k j : Fin m} (hkj : k ≠ j) {A : ℝ}
    (hA₁ : unitE m * crossNum m k j ≤
      2 * A * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j))))
    (hA₂ : -(unitE m * crossNum m k j) ≤
      2 * A * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j)))) :
    |∑ i ∈ (univ.erase j).erase k, (targets n m j - targets n m i)⁻¹| ≤ A := by
  obtain ⟨hN, he, hNe⟩ := scale_facts hm hn hs
  let s := targets n m
  let N := (n : ℝ) - 1
  let c := unitCos m
  let a (i : Fin m) := (s j - s i)⁻¹
  let u := reciprocalSum s j
  let δ := c k - c j
  let b := 1 - c j ^ 2
  let P := crossNum m k j
  have hδ : δ ≠ 0 := unitCos_ne hkj
  have hN0 : 0 < N := hN
  have hb : 0 < b := by have := unitCos_sq_lt_one j; dsimp [b, c]; linarith
  have hu : N * b * u = -3 * c j := reciprocalSum_cos hm hn hs j
  have hki : k ∈ univ.erase j := mem_erase.mpr ⟨hkj, mem_univ _⟩
  have hsplit : (∑ i ∈ (univ.erase j).erase k, a i) = u - a k := by
    have h := add_sum_erase (univ.erase j) a hki
    change a k + ∑ i ∈ (univ.erase j).erase k, a i = u at h
    linarith
  have hak : a k = (N / 2 * δ)⁻¹ := by
    change (s j - s k)⁻¹ = _
    rw [show s j - s k = N / 2 * δ by
      simp only [s, targets_eq_cos]; dsimp [N, δ, c]; ring]
  have h2 : (N / 2 * δ)⁻¹ * (N * (b * δ)) = 2 * b := by
    field_simp [hN0.ne', hδ]
  let x := ∑ i ∈ (univ.erase j).erase k, a i
  have hx : x * (N * (b * δ)) = -P := by
    change (∑ i ∈ (univ.erase j).erase k, a i) * _ = _
    rw [hsplit, hak]
    dsimp only [P, crossNum]
    linear_combination δ * hu - h2
  rw [ori_mul hkj] at hA₁ hA₂
  have hP : unitE m * |P| ≤ 2 * A * (b * |δ|) := by
    rcases abs_cases P with ⟨hp, -⟩ | ⟨hp, -⟩ <;> rw [hp] <;> linarith
  have hbd : |b * δ| = b * |δ| := by rw [abs_mul, abs_of_pos hb]
  have hxabs : |x| * (N * (b * |δ|)) = |P| := by
    rw [← hbd, ← abs_of_pos hN0, ← abs_mul, ← abs_mul, hx, abs_neg]
  have hpos : 0 < N * (b * |δ|) := mul_pos hN0 (mul_pos hb (abs_pos.mpr hδ))
  change |x| ≤ A
  rw [← mul_le_mul_iff_of_pos_right hpos, hxabs]
  have q1 := mul_le_mul_of_nonneg_left hP hN.le
  have q2 := mul_nonneg (sub_nonneg.mpr hNe) (abs_nonneg P)
  nlinarith [q1, q2]

theorem reciprocalSum_le_table {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {k : Fin m} {U : ℝ}
    (hU₁ : unitE m * (3 * unitCos m k) ≤ 2 * U * (1 - unitCos m k ^ 2))
    (hU₂ : -(unitE m * (3 * unitCos m k)) ≤ 2 * U * (1 - unitCos m k ^ 2)) :
    |reciprocalSum (targets n m) k| ≤ U := by
  obtain ⟨hN, he, hNe⟩ := scale_facts hm hn hs
  have hu := reciprocalSum_cos hm hn hs k
  have hb : 0 < 1 - unitCos m k ^ 2 := by have := unitCos_sq_lt_one k; linarith
  have hc : unitE m * |3 * unitCos m k| ≤ 2 * U * (1 - unitCos m k ^ 2) := by
    rcases abs_cases (3 * unitCos m k) with ⟨hp, -⟩ | ⟨hp, -⟩ <;> rw [hp] <;> linarith
  have hab : |reciprocalSum (targets n m) k| * (((n : ℝ) - 1) * (1 - unitCos m k ^ 2)) =
      |3 * unitCos m k| := by
    rw [← abs_of_pos (mul_pos hN hb), ← abs_mul, mul_comm, hu, neg_mul, abs_neg]
  have hpos : 0 < ((n : ℝ) - 1) * (1 - unitCos m k ^ 2) := mul_pos hN hb
  rw [← mul_le_mul_iff_of_pos_right hpos, hab]
  have q1 := mul_le_mul_of_nonneg_left hc hN.le
  have q2 := mul_nonneg (sub_nonneg.mpr hNe) (abs_nonneg (3 * unitCos m k))
  nlinarith [q1, q2]

theorem reciprocalSquares_le_table {n m : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) {k : Fin m} {S : ℝ}
    (hS : unitE m ^ 2 * (12 * (((m : ℝ) + 1) ^ 2 - 4) * (1 - unitCos m k ^ 2) -
      99 * unitCos m k ^ 2) ≤ 36 * S * (1 - unitCos m k ^ 2) ^ 2) :
    reciprocalSquares (targets n m) k ≤ S := by
  obtain ⟨hN, he, hNe⟩ := scale_facts hm hn hs
  obtain ⟨_, _, H⟩ := chebyshev_reciprocal_geometry hN (targets_strictMono hn hs).injective
  obtain ⟨_, _, _, h4⟩ := H k
  rw [targets_eq_cos] at h4
  have hu := reciprocalSum_cos hm hn hs k
  set N := (n : ℝ) - 1
  set c := unitCos m k
  set u := reciprocalSum (targets n m) k
  set V := reciprocalSquares (targets n m) k
  set b := 1 - c ^ 2
  set Z := 12 * (((m : ℝ) + 1) ^ 2 - 4) * b - 99 * c ^ 2
  have hb : 0 < b := by have := unitCos_sq_lt_one k; dsimp [b, c]; linarith
  have hZ : 9 * N ^ 2 * b ^ 2 * V = Z := by
    linear_combination 4 * b * h4 - 11 * (N * b * u - 3 * c) * hu
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hZ0 : 0 ≤ Z := by rw [← hZ]; positivity
  have hNe2 : 4 ≤ (N * unitE m) ^ 2 := by nlinarith
  have q1 := mul_le_mul_of_nonneg_left hS (sq_nonneg N)
  have q2 := mul_nonneg (sub_nonneg.mpr hNe2) hZ0
  have hfin : 9 * N ^ 2 * b ^ 2 * V ≤ 9 * N ^ 2 * b ^ 2 * S := by nlinarith [q1, q2]
  exact le_of_mul_le_mul_left hfin (by positivity)

private theorem sign_sq' (m : ℕ) (i : Fin m) : signs m i * signs m i = 1 := by
  unfold signs
  rw [← pow_add]
  exact Even.neg_one_pow ⟨m + i.val, rfl⟩

/-- Pointwise magnitude and sign of a cross cardinal, with explicit constants. -/
theorem cross_kernel_table {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {j k : Fin m} (hjk : j ≠ k) {W A R : ℝ} (hR : R < 2)
    (hW : weight n m k j ≤ W)
    (hA : |∑ i ∈ (univ.erase j).erase k, (targets n m j - targets n m i)⁻¹| ≤ A)
    {t : ℝ} (ht : |t| ≤ R) :
    let s := targets n m
    let σ := signs m k * signs m j
    let q := Lagrange.basis univ s k
    |q.eval (s j + t)| ≤ W * |t| * exp (A * |t|) ∧
      0 ≤ t * ((s j - s k) * σ * q.eval (s j + t)) := by
  let s := targets n m
  let v := nodeProduct n m
  let I := (univ.erase j).erase k
  let a (i : Fin m) := (s j - s i)⁻¹
  let σ := signs m k * signs m j
  let q := Lagrange.basis univ s k
  let P := ∏ i ∈ I, (1 + t * a i)
  have hR0 : 0 ≤ R := (abs_nonneg t).trans ht
  have ha (i : Fin m) (hi : i ∈ I) : |t * a i| ≤ R / 2 := by
    change |t * (s j - s i)⁻¹| ≤ R / 2
    rw [← div_eq_mul_inv, abs_div]
    exact div_le_div₀ hR0 ht (by norm_num)
      (interior_gap hm hn hs (mem_erase.mp (mem_erase.mp hi).2).1)
  have he := product_enclosure I (fun i ↦ t * a i) (by linarith : R / 2 < 1) ha
  have hP : 0 ≤ P := (exp_pos _).le.trans he.1
  have hPu : P ≤ exp (A * |t|) := by
    apply he.2.trans
    rw [← mul_sum, exp_le_exp, mul_comm A]
    exact (le_abs_self _).trans ((abs_mul ..).le.trans
      (mul_le_mul_of_nonneg_left hA (abs_nonneg _)))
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
    change |v k| / |v j| * (|t| / |s j - s k|) * P ≤ W * |t| * _
    rw [abs_of_pos (nodeProduct_pos hn k), abs_of_pos (nodeProduct_pos hn j)]
    rw [show v k / v j * (|t| / |s j - s k|) = v k / v j / |s j - s k| * |t| by ring]
    have hw : v k / v j / |s j - s k| ≤ W := hW
    have hw0 : 0 ≤ v k / v j / |s j - s k| := div_nonneg hv (abs_nonneg _)
    calc v k / v j / |s j - s k| * |t| * P ≤ W * |t| * P := by gcongr
      _ ≤ W * |t| * exp (A * |t|) :=
        mul_le_mul_of_nonneg_left hPu (mul_nonneg (hw0.trans hw) (abs_nonneg _))
  · rw [mul_assoc (s j - s k), hid]
    have heq : t * ((s j - s k) * ((v k / v j) * (t / (s j - s k)) * P)) =
        t ^ 2 * (v k / v j) * P := by
      field_simp [hgap]
    rw [heq]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hv) hP

/-- A cross contribution with explicit weight and slope constants. -/
theorem cross_contribution_table {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) (c : Fin m → ℝ) {j k : Fin m} (hjk : j ≠ k)
    (hc : |c j - targets n m j| ≤ radii m j) {W A : ℝ} (hW : weight n m k j ≤ W)
    (hW0 : 0 ≤ W) (hA0 : 0 ≤ A) (hAR : A * (1 / 2 + radii m j) ≤ 1)
    (hA : |∑ i ∈ (univ.erase j).erase k, (targets n m j - targets n m i)⁻¹| ≤ A) :
    |contribution n m c k j| ≤ W * crossMean A (radii m j) ∧
      0 ≤ (targets n m j - targets n m k) * contribution n m c k j := by
  let s := targets n m
  let q := Lagrange.basis univ s k
  let r := radii m j
  let σ := signs m k * signs m j
  let g := s j - s k
  have hσ : |σ| = 1 := by simp [σ, signs, abs_mul]
  have hr0 : 0 ≤ r := (radius_pos _).le
  have hr' : r ≤ 1 / 2 := (radius_le _).trans (by norm_num)
  have hK := fun t (h : |t| ≤ 1 / 2 + r) ↦
    cross_kernel_table hm hn hs hjk (R := 1 / 2 + r) (by linarith) hW hA h
  constructor
  · change |σ * change (s j) (c j) q| ≤ _
    rw [abs_mul, hσ, one_mul]
    exact cross_change_bound hr0 hr' hc hW0 hA0 hAR (fun t ht ↦ (hK t ht).1)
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
      rw [left, sub_right_comm]; linarith only [(abs_sub ..).trans (add_le_add hc hb)])
    have hu := hpos (right (c j)) (by
      rw [right, add_sub_right_comm]; linarith only [(abs_add_le ..).trans (add_le_add hc hb)])
    change 0 ≤ g * (σ * ((_ + _) / 2))
    linarith only [hl, hu]

/-- The diagonal contribution with explicit reciprocal-sum constants and the gap `2`. -/
theorem diagonal_contribution_table {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) (c : Fin m → ℝ) (k : Fin m)
    (hc : |c k - targets n m k| ≤ radii m k) {U S : ℝ}
    (hU : |reciprocalSum (targets n m) k| ≤ U) (hS : reciprocalSquares (targets n m) k ≤ S)
    (hUR : (1 / 2 + radii m k) * U ≤ 1) :
    |contribution n m c k k - (c k - targets n m k)| ≤ diagError U S (radii m k) := by
  let s := targets n m
  let r := radii m k
  let R := 1 / 2 + r
  let C := (expUpper (R * U) - 1) / R
  let B := S / (2 * (1 - R / 2))
  have hr : 0 < r := radius_pos _
  have hr' : r ≤ 1 / 2 := (radius_le _).trans (by norm_num)
  have hR : 0 < R := by dsimp [R]; linarith
  have hRg : R < 2 := by dsimp [R]; linarith
  have hU0 : 0 ≤ U := (abs_nonneg _).trans hU
  have hC : 0 ≤ C := by
    apply div_nonneg _ hR.le
    have hx := mul_nonneg hR.le hU0
    unfold expUpper
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  have hB : 0 ≤ B := by
    apply div_nonneg ((sum_nonneg fun _ _ ↦ sq_nonneg _).trans hS)
    dsimp [R] at hRg ⊢; linarith
  have h := diagonal_change_bound hr.le hr' hc hC hB
    (q := Lagrange.basis univ s k) (fun t ht ↦ by
      have h := diagonal_enclosure s (targets_strictMono hn hs).injective k hU hS
        (by norm_num : (0 : ℝ) < 2) hR hRg hUR
        (fun i hi ↦ interior_gap hm hn hs hi) ht
      rw [sq_abs]; exact h.trans_eq (by dsimp [C, B, R]; ring))
  rw [contribution, sign_sq', one_mul]
  exact h.trans_eq (by dsimp [C, B, R, r, diagError])

/-- At an extreme interior node the mean integral lies on the favorable side of its
linear term. -/
theorem endpoint_diagonal_table {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hs : 1 ≤ sNode n (m + 1) 1) (c : Fin m → ℝ) (k : Fin m)
    (hc : |c k - targets n m k| ≤ radii m k) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hside : ∀ i, i ≠ k → ε * (targets n m k - targets n m i) ≤ 0) :
    ε * (contribution n m c k k - (c k - targets n m k)) ≤ 0 := by
  let s := targets n m
  let q := Lagrange.basis univ s k
  let r := radii m k
  let f (x : ℝ) := ε * (1 - q.eval x)
  have hsq : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have ht := (targets_strictMono hn hs).injective
  have hr' : r ≤ 1 / 2 := (radius_le _).trans (by norm_num)
  have h0 : f (s k) = 0 := by
    change ε * (1 - q.eval (s k)) = 0
    rw [show q.eval (s k) = 1 from Lagrange.eval_basis_self ht.injOn (mem_univ k)]
    ring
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
        have hbound : |t * a i| ≤ (1 / 2 + r) / 2 := by
          change |t * (s k - s i)⁻¹| ≤ _
          rw [← div_eq_mul_inv, abs_div]
          exact div_le_div₀ ((abs_nonneg t).trans ht') ht' (by norm_num)
            (interior_gap hm hn hs (mem_erase.mp hi).1)
        linarith [(abs_le.mp hbound).1]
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
  have hl := hi (left (c k)) (by
    rw [left, sub_right_comm]; linarith only [(abs_sub ..).trans (add_le_add hc he)])
  have hu := hi (right (c k)) (by
    rw [right, add_sub_right_comm]; linarith only [(abs_add_le ..).trans (add_le_add hc he)])
  rw [contribution, sign_sq', one_mul]
  change ε * (((_ + _) / 2) - (c k - s k)) ≤ 0
  dsimp only [left, right] at hl hu ⊢
  linarith only [hl, hu]

/-- The finitely many inequalities that give the face signs in one degree `d = m + 1`:
weights `W`, cross slopes `A`, first reciprocal sums `U` and second reciprocal sums `S`
dominate their closed forms at `s_1 = 1`, and the two margins of every row are positive. -/
structure LowTable (m : ℕ) (W A : Fin m → Fin m → ℝ) (U S : Fin m → ℝ) : Prop where
  weight : ∀ k j, k ≠ j → unitE m * (1 - unitCos m k ^ 2) ≤
    W k j * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j)))
  cross_up : ∀ k j, k ≠ j → unitE m * crossNum m k j ≤
    2 * A k j * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j)))
  cross_lo : ∀ k j, k ≠ j → -(unitE m * crossNum m k j) ≤
    2 * A k j * ((1 - unitCos m j ^ 2) * (ori k j * (unitCos m k - unitCos m j)))
  recip_up : ∀ k, unitE m * (3 * unitCos m k) ≤ 2 * U k * (1 - unitCos m k ^ 2)
  recip_lo : ∀ k, -(unitE m * (3 * unitCos m k)) ≤ 2 * U k * (1 - unitCos m k ^ 2)
  squares : ∀ k, unitE m ^ 2 * (12 * (((m : ℝ) + 1) ^ 2 - 4) * (1 - unitCos m k ^ 2) -
    99 * unitCos m k ^ 2) ≤ 36 * S k * (1 - unitCos m k ^ 2) ^ 2
  slope_nonneg : ∀ k j, k ≠ j → 0 ≤ A k j
  slope_le : ∀ k j, k ≠ j → A k j * (1 / 2 + radii m j) ≤ 1
  recip_le : ∀ k, (1 / 2 + radii m k) * U k ≤ 1
  upper : ∀ k, (∑ j ∈ univ.filter (· < k), W k j * crossMean (A k j) (radii m j)) +
    (if k.val + 1 = m then 0 else diagError (U k) (S k) (radii m k)) < radii m k
  lower : ∀ k, (∑ j ∈ univ.filter (k < ·), W k j * crossMean (A k j) (radii m j)) +
    (if k.val = 0 then 0 else diagError (U k) (S k) (radii m k)) < radii m k

private theorem sum_split {m : ℕ} (k : Fin m) (f : Fin m → ℝ) :
    ∑ j, f j = f k + (∑ j ∈ univ.filter (· < k), f j) + ∑ j ∈ univ.filter (k < ·), f j := by
  have h1 := sum_filter_add_sum_filter_not univ (· < k) f
  have h2 : univ.filter (fun j ↦ ¬ j < k) = insert k (univ.filter (k < ·)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [h2, sum_insert (by simp)] at h1
  linarith

/-- **Face signs from a table.** In degree `d = m + 1 ≥ 3`, a table satisfying `LowTable`
gives the face conditions for every separated grid. -/
theorem faceSigns_of_table {n m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hs : 1 ≤ sNode n (m + 1) 1)
    {W A : Fin m → Fin m → ℝ} {U S : Fin m → ℝ} (T : LowTable m W A U S) : FaceSigns n m := by
  intro c hc k
  let s := targets n m
  have hb (i : Fin m) : |c i - s i| ≤ radii m i := by
    have hl := hc.1 i
    have hh := hc.2 i
    change s i - radii m i ≤ c i at hl
    change c i ≤ s i + radii m i at hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm1 : 1 ≤ m := by omega
  have ht := targets_strictMono hn hs
  let X (j : Fin m) := contribution n m c k j
  have hsum : moments s (signs m) c k = ∑ j, X j := rfl
  have hW0 (j : Fin m) (hj : j ≠ k) : 0 ≤ W k j := by
    have h := T.weight k j hj.symm
    rw [ori_mul hj.symm] at h
    obtain ⟨-, he, -⟩ := scale_facts hm1 hn hs
    have hck : 0 < 1 - unitCos m k ^ 2 := by have := unitCos_sq_lt_one k; linarith
    have hcj : 0 < 1 - unitCos m j ^ 2 := by have := unitCos_sq_lt_one j; linarith
    have hg : 0 < |unitCos m k - unitCos m j| := abs_pos.mpr (unitCos_ne hj.symm)
    by_contra! hneg
    have : W k j * ((1 - unitCos m j ^ 2) * |unitCos m k - unitCos m j|) < 0 :=
      mul_neg_of_neg_of_pos hneg (mul_pos hcj hg)
    nlinarith [mul_pos he hck]
  have hcross (j : Fin m) (hj : j ≠ k) :
      |X j| ≤ W k j * crossMean (A k j) (radii m j) ∧ 0 ≤ (s j - s k) * X j :=
    cross_contribution_table hm hn hs c hj (hb j)
      (weight_le_table hm1 hn hs hj.symm (T.weight k j hj.symm)) (hW0 j hj)
      (T.slope_nonneg k j hj.symm) (T.slope_le k j hj.symm)
      (crossSum_le_table hm1 hn hs hj.symm (T.cross_up k j hj.symm) (T.cross_lo k j hj.symm))
  have hdiag : |X k - (c k - s k)| ≤ diagError (U k) (S k) (radii m k) :=
    diagonal_contribution_table hm hn hs c k (hb k)
      (reciprocalSum_le_table hm1 hn hs (T.recip_up k) (T.recip_lo k))
      (reciprocalSquares_le_table hm1 hn hs (T.squares k)) (T.recip_le k)
  have hsplit := sum_split k X
  change (c k = s k - radii m k → moments s (signs m) c k < 0) ∧
    (c k = s k + radii m k → 0 < moments s (signs m) c k)
  rw [hsum, hsplit]
  constructor
  · intro hck
    have hbelow : (∑ j ∈ univ.filter (· < k), X j) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      have hjk : j < k := (mem_filter.mp hj).2
      have h := (hcross j hjk.ne).2
      have hneg : s j - s k < 0 := sub_neg.mpr (ht hjk)
      by_contra! hp
      exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hneg hp)
    have habove : (∑ j ∈ univ.filter (k < ·), X j) ≤
        ∑ j ∈ univ.filter (k < ·), W k j * crossMean (A k j) (radii m j) := by
      apply sum_le_sum
      intro j hj
      have hkj : k < j := (mem_filter.mp hj).2
      exact (le_abs_self _).trans (hcross j hkj.ne').1
    have hXk : X k ≤ -radii m k + (if k.val = 0 then 0 else diagError (U k) (S k) (radii m k)) := by
      split_ifs with h0
      · have h := endpoint_diagonal_table hm hn hs c k (hb k) (Or.inl rfl) (fun i hi ↦ by
          have hki : k < i := by
            change k.val < i.val
            have : i.val ≠ k.val := fun e ↦ hi (Fin.ext e)
            omega
          linarith [ht hki])
        change 1 * (X k - (c k - s k)) ≤ 0 at h
        linarith
      · have h := (abs_le.mp hdiag).2
        linarith
    linarith [T.lower k]
  · intro hck
    have habove : 0 ≤ (∑ j ∈ univ.filter (k < ·), X j) := by
      apply sum_nonneg
      intro j hj
      have hkj : k < j := (mem_filter.mp hj).2
      have h := (hcross j hkj.ne').2
      have hpos : 0 < s j - s k := sub_pos.mpr (ht hkj)
      by_contra! hp
      exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hpos hp)
    have hbelow : -(∑ j ∈ univ.filter (· < k), W k j * crossMean (A k j) (radii m j)) ≤
        (∑ j ∈ univ.filter (· < k), X j) := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro j hj
      have hjk : j < k := (mem_filter.mp hj).2
      exact neg_le_of_abs_le (hcross j hjk.ne).1
    have hXk : radii m k -
        (if k.val + 1 = m then 0 else diagError (U k) (S k) (radii m k)) ≤ X k := by
      split_ifs with hl
      · have h := endpoint_diagonal_table hm hn hs c k (hb k) (Or.inr rfl) (fun i hi ↦ by
          have hik : i < k := by
            change i.val < k.val
            have : i.val ≠ k.val := fun e ↦ hi (Fin.ext e)
            have := i.isLt
            omega
          linarith [ht hik])
        change -1 * (X k - (c k - s k)) ≤ 0 at h
        linarith
      · have h := (abs_le.mp hdiag).1
        linarith
    linarith [T.upper k]

end
end ApproxDegOr.PairedMoments
