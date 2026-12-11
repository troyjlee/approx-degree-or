import ApproxDegOr.Rounding.NearestExpansion
import ApproxDegOr.Rounding.ExistsRounding
import ApproxDegOr.Univariate.Chebyshev

/-! # Ideal extrema and the quadratic near-tie test for the OR interpolant -/

namespace ApproxDegOr.Nearest

open Polynomial Finset Real Set Filter Topology
noncomputable section

/-- The Chebyshev extrema on the unit interval. -/
def extremum (d j : ℕ) : ℝ := (1 - cos ((j : ℝ) * π / d)) / 2

/-- The signs on the alternating support. -/
def levelSign (d k : ℕ) : ℝ := (-1 : ℝ) ^ (d + k)

lemma levelSign_sq (d k : ℕ) : levelSign d k * levelSign d k = 1 := by
  dsimp [levelSign]; rw [← pow_add]; exact Even.neg_one_pow ⟨d + k, rfl⟩

lemma normalized_node (n d j : ℕ) : sNode n d j = ((n : ℝ) - 1) * extremum d j := by
  simp only [sNode, extremum]; ring

private lemma angles {d k : ℕ} (hk : 0 < k) (hkd : k < d) :
    0 < (k : ℝ) * π / d ∧ (k : ℝ) * π / d < π := by
  have dp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨by positivity, (div_lt_iff₀ dp).mpr ?_⟩
  have hk' : (k : ℝ) < d := by exact_mod_cast hkd
  nlinarith [mul_pos (sub_pos.mpr hk') pi_pos]

lemma extremum_adj {d : ℕ} (hd : 0 < d) (j : ℕ) (hj : j < d) : extremum d j < extremum d (j + 1) := by
  have dp : (0 : ℝ) < d := by exact_mod_cast hd
  have hj' : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj
  have b : ((j : ℝ) + 1) * π / d ≤ π := (div_le_iff₀ dp).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') pi_pos.le])
  have a : (j : ℝ) * π / d < ((j : ℝ) + 1) * π / d := by apply div_lt_div_of_pos_right _ dp; linarith [pi_pos]
  have hc := strictAntiOn_cos ⟨by positivity, a.le.trans b⟩ ⟨by positivity, b⟩ a
  unfold extremum; push_cast; linarith

lemma cheb_value {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    (Tch 2 d).eval (extremum d j) = levelSign d j := by
  have h := Tch_eval_sNode 2 d hd (by norm_num) hj
  rw [normalized_node] at h
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h
  rw [h, levelSign, show d + j = d - j + 2 * j by omega, pow_add, pow_mul]; norm_num

private lemma standard_critical {d k : ℕ} (hk : 0 < k) (hd : k < d) :
    let z := 2 * extremum d k - 1
    (Chebyshev.T ℝ (d : ℤ)).derivative.eval z = 0 := by
  dsimp only
  let θ := π - (k : ℝ) * π / d
  have hθ : 0 < θ ∧ θ < π := by
    obtain ⟨a, b⟩ := angles hk hd; dsimp [θ]; constructor <;> linarith
  have eqz : 2 * extremum d k - 1 = cos θ := by dsimp [extremum, θ]; rw [cos_pi_sub]; ring
  have θn : (d : ℝ) * θ = ((d : ℝ) - (k : ℝ)) * π := by
    dsimp [θ]; field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast (show d ≠ 0 by omega)]
  have sine := Chebyshev.U_real_cos θ ((d : ℤ) - 1)
  push_cast at sine
  rw [sub_add_cancel, θn, ← Nat.cast_sub hd.le, sin_nat_mul_pi] at sine
  have hz := (mul_eq_zero.mp sine).resolve_right (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [eqz, Chebyshev.T_derivative_eq_U, eval_mul, hz, mul_zero]

lemma cheb_critical {d k : ℕ} (hk : 0 < k) (hd : k < d) :
    (Tch 2 d).derivative.eval (extremum d k) = 0 := by
  rw [Tch_deriv_eval]
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one, standard_critical hk hd, mul_zero]

lemma curvature {d k : ℕ} (hk : 0 < k) (hd : k < d) :
    let x := extremum d k
    2 * x * (1 - x) * (taylor x (Tch 2 d)).coeff 2 = -(d : ℝ) ^ 2 * levelSign d k := by
  dsimp only
  let x := extremum d k
  let z := 2 * x - 1
  let T := Chebyshev.T ℝ (d : ℤ)
  have val : T.eval z = levelSign d k := by
    have e := cheb_value (by omega : 0 < d) hd.le
    rw [Tch, eval_comp, affScale_eval] at e
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at e
    exact e
  have crit : T.derivative.eval z = 0 := standard_critical hk hd
  have ode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (d : ℤ) 0 z
  change (1 - z ^ 2) * T.derivative.derivative.eval z = _ at ode
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, one_mul, Function.iterate_one, Function.iterate_zero,
    id_eq, Int.cast_natCast, zero_pow (by decide : 2 ≠ 0), sub_zero] at ode
  change (1 - z ^ 2) * T.derivative.derivative.eval z =
    z * T.derivative.eval z - (d : ℝ) ^ 2 * T.eval z at ode
  rw [val, crit, mul_zero, zero_sub] at ode
  have aff : affScale 2 = C (2 : ℝ) * X - 1 := by norm_num [affScale]
  have second : (Tch 2 d).derivative.derivative.eval x = 4 * T.derivative.derivative.eval z := by
    unfold Tch; rw [aff]
    simp [derivative_comp, derivative_mul, eval_comp, T, z]
    ring
  have fact := congrArg (fun F : ℝ[X] → ℝ[X] => (F (Tch 2 d)).eval x)
    (factorial_smul_hasseDeriv (R := ℝ) (k := 2))
  change (Nat.factorial 2 • (hasseDeriv 2 (Tch 2 d))).eval x = (Tch 2 d).derivative.derivative.eval x at fact
  rw [taylor_coeff]
  norm_num [Nat.factorial, eval_smul, nsmul_eq_mul] at fact
  dsimp [z] at ode
  change 2 * x * (1 - x) * _ = _
  linear_combination ode + (x * (1 - x)) * (fact.trans second)

/-- Changing the scale of all nodes and the evaluation point leaves the
interpolated value unchanged. -/
lemma interpolate_scaled (S : Finset ℕ) (t f : ℕ → ℝ) {h : ℝ} (hp : h ≠ 0) (z : ℝ) :
    (Lagrange.interpolate S (fun i => h * t i) f).eval (h * z) = (Lagrange.interpolate S t f).eval z := by
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis,
    eval_prod, Lagrange.basisDivisor, eval_sub, eval_X]
  apply sum_congr rfl; intro j hj
  congr 1; apply prod_congr rfl; intro i hi
  rw [←mul_sub, ←mul_sub, mul_inv_rev]
  field_simp


/-- Errors off the interpolation support are set to zero so the error vector
belongs to the same compact box in every dimension. -/
def errors (d N : ℕ) (t : ℕ → ℤ) (j : ℕ) : ℝ :=
  if j ≤ d then (t j : ℝ) - (N : ℝ) * extremum d j else 0

def NearestSupport (N d : ℕ) (t : ℕ → ℤ) : Prop :=
  t 0 = 0 ∧ t d = (N : ℤ) ∧ (∀ i, i < d → t i < t (i + 1)) ∧
  ∀ i, i ≤ d → |(t i : ℝ) - (N : ℝ) * extremum d i| ≤ 1 / 2

lemma errors_bounded {N d : ℕ} {t : ℕ → ℤ} (ht : NearestSupport N d t) (j : ℕ) :
    |errors d N t j| ≤ 1 / 2 := by
  unfold errors; split_ifs with h
  · exact ht.2.2.2 j h
  · norm_num

/-- The exact quadratic leading term and continuous cubic remainder for
the actual grid interpolant at a legal or blocked unit move. -/
theorem grid_expansion {N d k : ℕ} {t : ℕ → ℤ} (ht : NearestSupport N d t)
    (hn : 0 < N) (hk : 0 < k) (hkd : k < d) (e : ℝ) :
    let x := extremum d
    let v := errors d N t
    let h := (N : ℝ)⁻¹
    (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e) - levelSign d k =
      h ^ 2 * (taylor (x k) (Tch 2 d)).coeff 2 * ((v k + e) ^ 2 - (v k) ^ 2) +
      h ^ 3 * remainder (range (d + 1)) (Tch 2 d) x k e h v := by
  dsimp only
  let x := extremum d
  let v := errors d N t
  let h := (N : ℝ)⁻¹
  let y := shiftedNodes x h v
  let S := range (d + 1)
  have dp : 0 < d := by omega
  have np : (0 : ℝ) < N := by exact_mod_cast hn
  have hkS : k ∈ S := mem_range.mpr (by omega)
  have yj {j : ℕ} (hj : j ≤ d) : y j = h * (t j : ℝ) := by
    dsimp [y, shiftedNodes, v, errors, x, h]; rw [if_pos hj]; field_simp; ring
  have adj (i : ℕ) (hi : i < d) : y i < y (i + 1) := by
    rw [yj hi.le, yj (by omega)]; apply mul_lt_mul_of_pos_left _ (inv_pos.mpr np)
    exact_mod_cast ht.2.2.1 i hi
  have deg : (Tch 2 d).degree < S.card := calc
    _ ≤ ((Tch 2 d).natDegree : WithBot ℕ) := degree_le_natDegree
    _ < _ := by
      dsimp [S]; rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le (natDegree_Tch_le 2 d))
  have stat (j : ℕ) (hj : j ∈ S) : v j * (Tch 2 d).derivative.eval (x j) = 0 := by
    have hle : j ≤ d := by have := mem_range.mp hj; omega
    by_cases j0 : j = 0
    · subst j; dsimp [v, errors, x, extremum]; simp [ht.1]
    by_cases jd : j = d
    · subst j
      have ex : extremum d d = 1 := by
        dsimp [extremum]; rw [show (d : ℝ) * π / d = π by field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast dp.ne']]
        norm_num
      simp [v, errors, ht.2.1, ex]
    · rw [show x j = extremum d j from rfl, cheb_critical (by omega) (by omega), mul_zero]
  have H := neighbor_expansion hkS (Tch 2 d) x v h e (injOn_of_adj adj) deg stat (cheb_critical hk hkd)
  dsimp only at H
  have val : (Lagrange.interpolate S y (fun j => (Tch 2 d).eval (x j))) = DP d y :=
    Lagrange.interpolate_eq_of_values_eq_on _ _ (fun j hj => cheb_value dp (by have := mem_range.mp hj; omega))
  change (Lagrange.interpolate S y _).eval (y k + h * e) - (Tch 2 d).eval (x k) = _ at H
  rw [val, cheb_value dp hkd.le, yj hkd.le, ←mul_add] at H
  have same : DP d y = DP d (fun j => h * (t j : ℝ)) :=
    DP_congr (fun j hj => yj (by have := mem_range.mp hj; omega))
  rw [same] at H
  have scale := interpolate_scaled S (fun j => (t j : ℝ)) (levelSign d) (h := h) (inv_ne_zero np.ne')
    ((t k : ℝ) + e)
  change (DP d (fun j => h * (t j : ℝ))).eval _ = (DP d (fun j => (t j : ℝ))).eval _ at scale
  rwa [scale] at H

lemma extremum_interior {d k : ℕ} (hk : 0 < k) (hkd : k < d) :
    0 < extremum d k ∧ extremum d k < 1 := by
  obtain ⟨a, b⟩ := angles hk hkd
  have lo := strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      ⟨a.le, b.le⟩ a
  have hi := strictAntiOn_cos (show (k : ℝ) * π / d ∈ Set.Icc 0 π from ⟨a.le, b.le⟩)
      ⟨pi_pos.le, le_rfl⟩ b
  rw [cos_zero] at lo; rw [cos_pi] at hi
  dsimp [extremum]; constructor <;> linarith

/-- At a fixed interior extremum, any signed overshoot forces an odd numerator
with approximation error bounded by a constant divided by ((2N)^2). -/
theorem near_tie_at_node {d k : ℕ} (hk : 0 < k) (hkd : k < d) (e : ℤ) (he : e = -1 ∨ e = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℤ, NearestSupport N d t →
      1 < levelSign d k * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e) →
      let p := 2 * t k + e
      p % 2 = 1 ∧ |extremum d k - (p : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
  let S := range (d + 1)
  let x := extremum d k
  let σ := levelSign d k
  let A := -σ * (taylor x (Tch 2 d)).coeff 2
  have pos := extremum_interior hk hkd
  have base : 0 < 2 * x * (1 - x) := mul_pos (by dsimp [x]; linarith [pos.1]) (sub_pos.mpr pos.2)
  have curv := curvature hk hkd
  change 2 * x * (1 - x) * _ = _ at curv
  have s2 : σ * σ = 1 := levelSign_sq d k
  have prod : 2 * x * (1 - x) * A = (d : ℝ) ^ 2 := by
    dsimp [A]; change 2 * x * (1 - x) * (-σ * _) = _
    linear_combination -σ * curv + (d : ℝ) ^ 2 * s2
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ap : 0 < A := pos_of_mul_pos_right (prod.trans_gt (sq_pos_of_pos hp)) base.le
  obtain ⟨M, Mp, uniform⟩ := uniform_remainder (injOn_of_adj (extremum_adj (by omega : 0 < d)))
    (mem_range.mpr (by omega : k < d + 1)) (Tch 2 d) (e : ℝ)
  have tend : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨2 * M / A, by positivity, ?_⟩
  filter_upwards [tend.eventually uniform, eventually_gt_atTop 0] with N bound hn
  intro t ht hv
  let v := errors d N t
  let h := (N : ℝ)⁻¹
  let R := remainder S (Tch 2 d) (extremum d) k (e : ℝ) h v
  have bb : |R| ≤ M := bound v (errors_bounded ht)
  have hs : σ * R ≤ M := by
    calc _ ≤ |σ * R| := le_abs_self _
         _ = |R| := by simp [σ, levelSign, abs_mul, abs_pow]
         _ ≤ _ := bb
  have H := grid_expansion ht hn hk hkd (e : ℝ)
  change _ - σ = h ^ 2 * _ * ((v k + e) ^ 2 - (v k) ^ 2) + h ^ 3 * R at H
  have H' : 0 < h ^ 2 * (-A * ((v k + e) ^ 2 - (v k) ^ 2) + h * (σ * R)) := by
    have id : σ * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e) - 1 =
        h ^ 2 * (-A * ((v k + e) ^ 2 - (v k) ^ 2) + h * (σ * R)) := by
      dsimp [A]; linear_combination σ * H + s2
    rw [← id]; exact sub_pos.mpr hv
  have np : (0 : ℝ) < N := by exact_mod_cast hn
  have hh : 0 < h := inv_pos.mpr np
  have hterm := pos_of_mul_pos_right H' (sq_nonneg h)
  have vb := abs_le.mp (errors_bounded ht k)
  change -(1 / 2 : ℝ) ≤ v k ∧ v k ≤ 1 / 2 at vb
  have eqabs : (v k + e) ^ 2 - (v k) ^ 2 = 2 * |v k + (e : ℝ) / 2| := by
    rcases he with rfl|rfl <;> norm_num only [Int.cast_neg, Int.cast_one]
    · rw [abs_of_nonpos (by linarith [vb.2])]; ring
    · rw [abs_of_nonneg (by linarith [vb.1])]; ring
  rw [eqabs] at hterm
  have absbound : |v k + (e : ℝ) / 2| ≤ h * M / (2 * A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hterm, mul_le_mul_of_nonneg_left hs hh.le]
  dsimp only
  refine ⟨by omega, ?_⟩
  have formula : extremum d k - ((2 * t k + e : ℤ) : ℝ) / (2 * N) = -(v k + (e : ℝ) / 2) / (N : ℝ) := by
    dsimp [v, errors]; rw [if_pos hkd.le]; push_cast; field_simp; ring
  rw [formula, abs_div, abs_neg, abs_of_pos np]
  calc _ ≤ (h * M / (2 * A)) / (N : ℝ) := div_le_div_of_nonneg_right absbound np.le
       _ = _ := by dsimp [h]; field_simp


/-- A single constant works at every failed grid test at fixed degree.
The rational center and quarter-point ties are included in this statement. -/
theorem failure_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℤ, NearestSupport N d t →
      (∃ z : ℤ, 0 ≤ z ∧ z ≤ (N : ℤ) ∧ 1 < |(DP d (fun i => (t i : ℝ))).eval (z : ℝ)|) →
      ∃ k : ℕ, 0 < k ∧ k < d ∧ ∃ e : ℤ, (e = -1 ∨ e = 1) ∧
        t (k - 1) < t k + e ∧ t k + e < t (k + 1) ∧
        1 < levelSign d k * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e) ∧
        |extremum d k - ((2 * t k + e : ℤ) : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
  classical
  let inds := (Finset.Ioo 0 d) ×ˢ ({-1, 1} : Finset ℤ)
  have each (i : ℕ × ℤ) : ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℤ, i ∈ inds → NearestSupport N d t →
      1 < levelSign d i.1 * (DP d (fun j => (t j : ℝ))).eval ((t i.1 : ℝ) + i.2) →
      |extremum d i.1 - ((2 * t i.1 + i.2 : ℤ) : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
    by_cases h : i ∈ inds
    · obtain ⟨hk, he⟩ := mem_product.mp h
      obtain ⟨a, b⟩ := mem_Ioo.mp hk
      have es : i.2 = -1 ∨ i.2 = 1 := by simpa using he
      obtain ⟨K, Kp, H⟩ := near_tie_at_node a b i.2 es
      refine ⟨K, Kp, ?_⟩
      filter_upwards [H] with N hn
      exact fun t _ ht hv => (hn t ht hv).2
    · exact ⟨1, by norm_num, Eventually.of_forall fun _ _ hi => (h hi).elim⟩
  choose K pos prop using each
  let B := 1 + ∑ i ∈ inds, K i
  have Bp : 0 < B := by
    have ht := sum_nonneg (s := inds) (fun j _ => (pos j).le); dsimp [B]; linarith
  refine ⟨B, Bp, ?_⟩
  filter_upwards [(Filter.eventually_all_finset inds).mpr (fun i _ => prop i)] with N hN
  intro t ht fail
  obtain ⟨k, hk, hkd, e, he, hl, hu, hw⟩ :=
    (fails_iff_neighbor hd ht.2.2.1 ht.1 ht.2.1).mp fail
  have hpos := (signed_neighbor_iff
    (t := fun j => (t j : ℝ)) (fun j hj => by exact_mod_cast ht.2.2.1 j hj) hk hkd (e := (e : ℝ))
    (by rcases he with rfl|rfl <;> norm_num) (by exact_mod_cast hl) (by exact_mod_cast hu)).mpr hw
  have hi : (k, e) ∈ inds := mem_product.mpr ⟨mem_Ioo.mpr ⟨hk, hkd⟩, by simpa using he⟩
  have near := hN (k, e) hi t hi ht hpos
  have le : K (k, e) ≤ ∑ i ∈ inds, K i := single_le_sum (fun i _ => (pos i).le) hi
  exact ⟨k, hk, hkd, e, he, hl, hu, hpos, near.trans (div_le_div_of_nonneg_right (by dsimp [B]; linarith)
    (sq_nonneg _))⟩

end
end ApproxDegOr.Nearest
