import ApproxDegOr.Rounding.FirstExtremum
import ApproxDegOr.Rounding.CardinalBound
import ApproxDegOr.Rounding.NearestSparsity
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # The explicit finite-mesh constant in the near-tie bound

The derivatives are bounded on `[0,1]`. A telescoping product estimate controls
how far a cardinal polynomial moves between two neighboring grid points.
-/

namespace ApproxDegOr.Nearest
open Polynomial Finset Real Set
noncomputable section

private lemma poly_rolle (P : ℝ[X]) {b : ℝ} (bp : 0 < b) (h : P.eval 0 = P.eval b) :
    ∃ c ∈ Set.Ioo 0 b, P.derivative.eval c = 0 :=
  exists_hasDerivAt_eq_zero bp P.continuous.continuousOn h (fun x _ => P.hasDerivAt x)

private lemma segment_mem {x y t : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) : x + (y - x) * t ∈ Set.Icc 0 1 := by
  obtain ⟨x0, x1⟩ := hx
  obtain ⟨y0, y1⟩ := hy
  obtain ⟨t0, t1⟩ := ht
  constructor
  · nlinarith only [mul_nonneg x0 (sub_nonneg.mpr t1), mul_nonneg y0 t0]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr t1),
      mul_nonneg (sub_nonneg.mpr y1) t0]

private lemma taylor_bounds (P : ℝ[X]) {x y M₂ M₃ : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (crit : P.derivative.eval x = 0)
    (h₂ : ∀ u ∈ Set.Icc 0 1, |P.derivative.derivative.eval u| ≤ M₂)
    (h₃ : ∀ u ∈ Set.Icc 0 1, |P.derivative.derivative.derivative.eval u| ≤ M₃) :
    |P.eval y - P.eval x| ≤ M₂ / 2 * |y - x| ^ 2 ∧
    |P.eval y - P.eval x - P.derivative.derivative.eval x / 2 * (y - x) ^ 2| ≤
      M₃ / 6 * |y - x| ^ 3 := by
  let z := y - x
  let aff : ℝ[X] := C x + C z * X
  have av (t : ℝ) : aff.eval t = x + z * t := by simp [aff]
  have ad : aff.derivative = C z := by simp [aff, derivative_mul]
  have d₁ : (P.comp aff).derivative = (P.derivative.comp aff) * C z := by
    rw [derivative_comp, ad, mul_comm]
  have d₂ : (P.comp aff).derivative.derivative = (P.derivative.derivative.comp aff) * C z ^ 2 := by
    rw [d₁, derivative_mul, derivative_C, mul_zero, add_zero, derivative_comp, ad]; ring
  have d₃ : (P.comp aff).derivative.derivative.derivative =
      (P.derivative.derivative.derivative.comp aff) * C z ^ 3 := by
    rw [d₂, derivative_mul, derivative_comp, ad]; simp [derivative_pow]; ring
  have ends : aff.eval 0 = x ∧ aff.eval 1 = y := by simp [av, z]
  let B := P.eval y - P.eval x
  let H := P.derivative.derivative.eval x / 2 * z ^ 2
  let D := B - H
  -- These corrections vanish at both endpoints. Their lower derivatives vanish at zero.
  let U := P.comp aff - C (P.eval x) - C B * X ^ 2
  let V := P.comp aff - C (P.eval x) - C H * X ^ 2 - C D * X ^ 3
  have ud : U.derivative = (P.comp aff).derivative - C (2 * B) * X := by
    simp [U, derivative_mul, derivative_pow]; ring
  have vd : V.derivative = (P.comp aff).derivative - C (2 * H) * X - C (3 * D) * X ^ 2 := by
    simp [V, derivative_mul, derivative_pow]; ring
  have u₂ : U.derivative.derivative = (P.comp aff).derivative.derivative - C (2 * B) := by
    simp [ud, derivative_mul]
  have v₂ : V.derivative.derivative =
      (P.comp aff).derivative.derivative - C (2 * H) - C (6 * D) * X := by
    simp [vd, derivative_mul, derivative_pow]; norm_num only [map_ofNat]; ring
  have v₃ : V.derivative.derivative.derivative =
      (P.comp aff).derivative.derivative.derivative - C (6 * D) := by
    simp [v₂, derivative_mul]
  have uz : U.eval 0 = U.eval 1 := by simp [U, ends, B]
  have vz : V.eval 0 = V.eval 1 := by simp [V, ends, D, B]
  obtain ⟨a, ha, au⟩ := poly_rolle U zero_lt_one uz
  obtain ⟨b, hb, bv⟩ := poly_rolle V zero_lt_one vz
  have uz' : U.derivative.eval 0 = 0 := by simp [ud, d₁, ends, crit]
  have vz' : V.derivative.eval 0 = 0 := by simp [vd, d₁, ends, crit]
  have vz'' : V.derivative.derivative.eval 0 = 0 := by simp [v₂, d₂, ends, H]; ring
  obtain ⟨c, hc, cu⟩ := poly_rolle U.derivative ha.1 (uz'.trans au.symm)
  obtain ⟨e, he, ev⟩ := poly_rolle V.derivative hb.1 (vz'.trans bv.symm)
  obtain ⟨f, hf, fv⟩ := poly_rolle V.derivative.derivative he.1 (vz''.trans ev.symm)
  rw [u₂, d₂] at cu; rw [v₃, d₃] at fv
  simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_comp, av] at cu fv
  have bound₂ := h₂ _ (segment_mem hx hy ⟨hc.1.le, (hc.2.trans ha.2).le⟩)
  have bound₃ := h₃ _ (segment_mem hx hy ⟨hf.1.le, ((hf.2.trans he.2).trans hb.2).le⟩)
  have ub : |(2 : ℝ) * B| = |P.derivative.derivative.eval (x + z * c)| * |z| ^ 2 := by
    rw [←abs_pow, ←abs_mul, sub_eq_zero.mp cu]
  have vb : |(6 : ℝ) * D| = |P.derivative.derivative.derivative.eval (x + z * f)| * |z| ^ 3 := by
    rw [←abs_pow, ←abs_mul, sub_eq_zero.mp fv]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ub
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at vb
  change |B| ≤ M₂ / 2 * |z| ^ 2 ∧ |D| ≤ M₃ / 6 * |z| ^ 3
  exact ⟨by linarith only [ub, mul_le_mul_of_nonneg_right bound₂ (sq_nonneg |z|)],
    by linarith only [vb, mul_le_mul_of_nonneg_right bound₃ (pow_nonneg (abs_nonneg z) 3)]⟩

private lemma product_move (I : Finset ℕ) (y : ℕ → ℝ) {u z : ℝ}
    (hu : u ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (hy : ∀ i ∈ I, y i ∈ Set.Icc 0 1) :
    |(∏ i ∈ I, (u - y i)) - (∏ i ∈ I, (z - y i))| ≤ I.card * |u - z| := by
  classical
  have dist {a b : ℝ} (a0 : a ∈ Set.Icc 0 1) (b0 : b ∈ Set.Icc 0 1) : |a - b| ≤ 1 := by
    rw [abs_le]; obtain ⟨a1, a2⟩ := a0; obtain ⟨b1, b2⟩ := b0; constructor <;> linarith
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I ne ih =>
    have yy (j : ℕ) (hj : j ∈ I) := hy j (mem_insert_of_mem hj)
    have st := ih yy
    let U := ∏ j ∈ I, (u - y j)
    let Z := ∏ j ∈ I, (z - y j)
    have small : |Z| ≤ 1 := by
      dsimp [Z]; rw [Finset.abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) (fun j hj => dist hz (yy j hj))
    have ai := dist hu (hy i (mem_insert_self ..))
    rw [prod_insert ne, prod_insert ne, card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one]
    change |(u - y i) * U - (z - y i) * Z| ≤ _
    rw [show (u - y i) * U - (z - y i) * Z = (u - y i) * (U - Z) + (u - z) * Z by ring]
    apply (abs_add_le ..).trans; rw [abs_mul, abs_mul]
    have a := mul_le_mul ai st (abs_nonneg _) zero_le_one
    have b := mul_le_mul_of_nonneg_left small (abs_nonneg (u - z))
    change |u - y i| * |U - Z| ≤ 1 * (I.card * |u - z|) at a; linarith

private lemma basis_move {d j : ℕ} (hj : j ≤ d) (y : ℕ → ℝ) {u z g : ℝ} (gp : 0 < g)
    (hu : u ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (yr : ∀ i, i ≤ d → y i ∈ Set.Icc 0 1)
    (gap : ∀ i, i ≤ d → i ≠ j → g ≤ |y j - y i|) :
    let L := Lagrange.basis (range (d + 1)) y j
    |L.eval u - L.eval z| ≤ d * |u - z| / g ^ d := by
  let I := (range (d + 1)).erase j
  have hI : I.card = d := by simp [I, card_erase_of_mem (mem_range.mpr (show j < d + 1 by omega))]
  let den := ∏ i ∈ I, (y j - y i)
  have low : g ^ d ≤ |den| := by
    dsimp [den]; rw [Finset.abs_prod, ←hI, ←Finset.prod_const]
    apply prod_le_prod (fun _ _ => gp.le); intro i hi
    obtain ⟨ne, r⟩ := mem_erase.mp hi; exact gap i (by have := mem_range.mp r; omega) ne
  have denom : 0 < |den| := (pow_pos gp _).trans_le low
  let L := Lagrange.basis (range (d + 1)) y j
  have val (a : ℝ) : L.eval a = (∏ i ∈ I, (a - y i)) / den := by
    simp only [L, Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C,
      eval_sub, eval_X]
    dsimp only [I, den]; simp [div_eq_mul_inv, mul_comm, prod_mul_distrib, prod_inv_distrib]
  change |L.eval u - L.eval z| ≤ _
  rw [val, val, ←sub_div, abs_div]
  have e := product_move I y hu hz (fun i hi =>
    yr i (by have := mem_range.mp (mem_of_mem_erase hi); omega))
  rw [hI] at e
  exact (div_le_div_of_nonneg_right e denom.le).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos gp _) low)

private lemma correction_drift {d : ℕ} (hd : 2 ≤ d) (P : ℝ[X]) (f y : ℕ → ℝ)
    (inj : Set.InjOn y (Finset.range (d + 1))) (deg : P.degree < (range (d + 1)).card)
    (ends : f 0 = P.eval (y 0) ∧ f d = P.eval (y d)) {z u g m : ℝ}
    (hm : 0 ≤ m) (gp : 0 < g) (hu : u ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1)
    (yr : ∀ i, i ≤ d → y i ∈ Set.Icc 0 1)
    (gap : ∀ i j, i ≤ d → j ≤ d → i ≠ j → g ≤ |y j - y i|)
    (data : ∀ j, 0 < j → j < d → |f j - P.eval (y j)| ≤ m) :
    let D := Lagrange.interpolate (range (d + 1)) y f
    |(D.eval u - P.eval u) - (D.eval z - P.eval z)| ≤
      ((d : ℝ) - 1) * m * (d * |u - z| / g ^ d) := by
  classical
  let S := range (d + 1)
  let J := Finset.Ioo 0 d
  let L := Lagrange.basis S y
  let b (j : ℕ) := f j - P.eval (y j)
  let diff (j : ℕ) := b j * ((L j).eval u - (L j).eval z)
  have corr (a : ℝ) : (Lagrange.interpolate S y f).eval a - P.eval a =
      ∑ j ∈ S, b j * (L j).eval a := by
    have eqP := congrArg (eval a) (Lagrange.eq_interpolate inj deg)
    change P.eval a = (Lagrange.interpolate S y _).eval a at eqP
    rw [eqP]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    dsimp only [b, L]; ring
  have sub : J ⊆ S := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ioo.mp hj).2)
  have cut : (∑ j ∈ J, diff j) = ∑ j ∈ S, diff j := by
    apply sum_subset sub; intro j hj hj'
    have le := mem_range.mp hj
    have ex : j = 0 ∨ j = d := by
      by_contra! none
      exact hj' (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    rcases ex with rfl | rfl <;> simp [diff, b, ends]
  have count : (J.card : ℝ) = (d : ℝ) - 1 := by
    dsimp [J]; rw [Nat.card_Ioo, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  dsimp only
  rw [corr, corr, ← sum_sub_distrib]
  have eqsum : (∑ j ∈ S, (b j * (L j).eval u - b j * (L j).eval z)) =
      ∑ j ∈ S, diff j := by
    apply sum_congr rfl; intro j _; dsimp [diff]; ring
  rw [eqsum, ← cut]
  calc |∑ j ∈ J, diff j| ≤ ∑ j ∈ J, |diff j| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j ∈ J, m * ((d : ℝ) * |u - z| / g ^ d) := by
         apply sum_le_sum; intro j hj
         obtain ⟨jpos, jd⟩ := Finset.mem_Ioo.mp hj
         have lm := basis_move jd.le y gp hu hz yr (fun i hi ne => gap i j hi jd.le ne)
         dsimp only [diff]; rw [abs_mul]
         exact mul_le_mul (data j jpos jd) lm (abs_nonneg _) hm
       _ = _ := by rw [sum_const, nsmul_eq_mul, count]; ring

private lemma extremum_gap {d i j : ℕ} (hd : 0 < d) (hi : i ≤ d) (hj : j ≤ d) (ne : i ≠ j) :
    extremum d 1 ≤ |extremum d j - extremum d i| := by
  have trig (a : ℕ) : extremum d a = sin ((a : ℝ) * π / (2 * d)) ^ 2 := by
    let θ := (a : ℝ) * π / (2 * d)
    have angle : (a : ℝ) * π / d = 2 * θ := by dsimp [θ]; ring
    dsimp only [extremum]; rw [angle, cos_two_mul]
    change _ = sin θ ^ 2
    nlinarith only [sin_sq_add_cos_sq θ]
  simpa only [trig, Nat.cast_one, one_mul] using grid_gap_abs hd hi hj ne

private lemma taylor_drift (P : ℝ[X]) {x z u h M₂ M₃ : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (crit : P.derivative.eval x = 0) (h₂ : ∀ a ∈ Set.Icc 0 1, |P.derivative.derivative.eval a| ≤ M₂)
    (h₃ : ∀ a ∈ Set.Icc 0 1, |P.derivative.derivative.derivative.eval a| ≤ M₃)
    (dz : |z - x| ≤ h / 2) (du : |u - x| ≤ 3 * h / 2) :
    |P.eval u - P.eval z - P.derivative.derivative.eval x / 2 * ((u - x) ^ 2 - (z - x) ^ 2)| ≤
      7 * M₃ / 12 * h ^ 3 := by
  let R (v : ℝ) := P.eval v - P.eval x - P.derivative.derivative.eval x / 2 * (v - x) ^ 2
  have Mpos := (abs_nonneg _).trans (h₃ x hx)
  have bound (v : ℝ) (hv : v ∈ Set.Icc 0 1) {b : ℝ} (le : |v - x| ≤ b) :
      |R v| ≤ M₃ / 6 * b ^ 3 :=
    (taylor_bounds P hx hv crit h₂ h₃).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) le _) (by positivity))
  have eqn : P.eval u - P.eval z - P.derivative.derivative.eval x / 2 * ((u - x) ^ 2 - (z - x) ^ 2)
      = R u - R z := by dsimp [R]; ring
  rw [eqn]
  calc |R u - R z| ≤ |R u| + |R z| := abs_sub _ _
       _ ≤ M₃ / 6 * (3 * h / 2) ^ 3 + M₃ / 6 * (h / 2) ^ 3 :=
         add_le_add (bound u hu du) (bound z hz dz)
       _ = _ := by ring

/-- A signed overshoot at an interior rounded node gives the manuscript's
explicit odd-numerator bound as soon as `N ≥ 2 / x₁`. Any uniform bounds
on the two derivatives may be used, in particular their exact maxima. -/
theorem explicit_near_tie_at_node {N d k : ℕ} {t : ℕ → ℤ}
    (ht : NearestSupport N d t) (hk : 0 < k) (hkd : k < d)
    (mesh : 2 / extremum d 1 ≤ (N : ℝ)) (e : ℤ) (he : e = -1 ∨ e = 1)
    {M₂ M₃ : ℝ}
    (h₂ : ∀ a ∈ Set.Icc 0 1, |(Tch 2 d).derivative.derivative.eval a| ≤ M₂)
    (h₃ : ∀ a ∈ Set.Icc 0 1, |(Tch 2 d).derivative.derivative.derivative.eval a| ≤ M₃)
    (overshoot : 1 < levelSign d k * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e)) :
    let p := 2 * t k + e
    let K := (7 * M₃ / 12 + (d : ℝ) * (d - 1 : ℝ) * M₂ * (2 / extremum d 1) ^ d / 8) / (d : ℝ) ^ 2
    p % 2 = 1 ∧ |extremum d k - (p : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
  let x := extremum d
  let P := Tch 2 d
  let h := (N : ℝ)⁻¹
  let g := x 1 / 2
  let y (j : ℕ) := h * (t j : ℝ)
  let u := h * ((t k : ℝ) + e)
  let v := (t k : ℝ) - (N : ℝ) * x k
  let σ := levelSign d k
  let A := -σ * P.derivative.derivative.eval (x k) / 2
  let B := 7 * M₃ / 12 + (d : ℝ) * (d - 1 : ℝ) * M₂ * (2 / x 1) ^ d / 8
  have hd : 2 ≤ d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have x₁ : 0 < x 1 := (extremum_interior (by decide : 0 < 1) (by omega : 1 < d)).1
  have gp : 0 < g := by dsimp [g]; positivity
  have np : 0 < (N : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) x₁) mesh
  have hp : 0 < h := inv_pos.mpr np
  have hg : h ≤ g := by
    have two := (div_le_iff₀ x₁).mp mesh
    dsimp [h, g]; rw [← one_div, div_le_iff₀ np]; linarith only [two]
  have hN : h * (N : ℝ) = 1 := inv_mul_cancel₀ np.ne'
  have x0 : x 0 = 0 := by simp [x, extremum]
  have xd : x d = 1 := by
    dsimp [x, extremum]; rw [show (d : ℝ) * π / d = π by field_simp]; norm_num
  have y0 : y 0 = 0 := by simp [y, ht.1]
  have yd : y d = 1 := by simpa [y, ht.2.1] using hN
  have adj (j : ℕ) (hj : j < d) : y j < y (j + 1) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast ht.2.2.1 j hj) hp
  have yr (i : ℕ) (hi : i ≤ d) : y i ∈ Set.Icc 0 1 :=
    ⟨y0 ▸ chain_le adj (Nat.zero_le i) hi, yd ▸ chain_le adj hi le_rfl⟩
  have xr (i : ℕ) (hi : i ≤ d) : x i ∈ Set.Icc 0 1 :=
    ⟨x0 ▸ chain_le (extremum_adj (by omega)) (Nat.zero_le i) hi,
     xd ▸ chain_le (extremum_adj (by omega)) hi le_rfl⟩
  have close (j : ℕ) (hj : j ≤ d) : |y j - x j| ≤ h / 2 := by
    have eqn : y j - x j = h * ((t j : ℝ) - (N : ℝ) * x j) := by
      dsimp [y]; linear_combination x j * hN
    rw [eqn, abs_mul, abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left (ht.2.2.2 j hj) hp.le]
  have gap (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (ne : i ≠ j) : g ≤ |y j - y i| := by
    have b := extremum_gap (by omega : 0 < d) hi hj ne
    change x 1 ≤ |x j - x i| at b
    have step := calc |x j - x i| = |(x j - y j) + ((y j - y i) + (y i - x i))| := by congr 1; ring
                      _ ≤ |x j - y j| + (|y j - y i| + |y i - x i|) :=
                        (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    rw [abs_sub_comm (x j) (y j)] at step
    dsimp [g] at hg ⊢; linarith only [close i hi, close j hj, hg, step, b]
  have sign : |(e : ℝ)| = 1 := by rcases he with rfl | rfl <;> norm_num
  have move : |u - y k| = h := by
    dsimp [u, y]; rw [show h * ((t k : ℝ) + e) - h * t k = h * e by ring,
      abs_mul, sign, abs_of_pos hp, mul_one]
  have ur : u ∈ Set.Icc 0 1 := by
    have left := chain_lt adj hk hkd.le
    have right := chain_lt adj hkd le_rfl
    rw [y0] at left
    change h * (t k : ℝ) < h * (t d : ℝ) at right
    have lk : (0 : ℤ) < t k := by exact_mod_cast (pos_of_mul_pos_right left hp.le)
    have rk : t k < t d := by exact_mod_cast (lt_of_mul_lt_mul_left right hp.le)
    have lo : (0 : ℤ) ≤ t k + e := by omega
    have hi : t k + e ≤ t d := by omega
    constructor
    · exact mul_nonneg hp.le (by exact_mod_cast lo)
    · rw [← yd]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hp.le
  have far : |u - x k| ≤ 3 * h / 2 := by
    have step := abs_add_le (u - y k) (y k - x k)
    rw [sub_add_sub_cancel, move] at step
    linarith only [step, close k hkd.le]
  have mpos := (abs_nonneg _).trans (h₂ _ (xr k hkd.le))
  have data (j : ℕ) (jp : 0 < j) (jd : j < d) :
      |levelSign d j - P.eval (y j)| ≤ M₂ * h ^ 2 / 8 := by
    rw [← cheb_value (by omega) jd.le, abs_sub_comm]
    have b := (taylor_bounds P (xr j jd.le) (yr j jd.le) (cheb_critical jp jd) h₂ h₃).1
    have w := pow_le_pow_left₀ (abs_nonneg _) (close j jd.le) 2
    exact b.trans (by nlinarith only [mul_le_mul_of_nonneg_left w mpos])
  have ends : levelSign d 0 = P.eval (y 0) ∧ levelSign d d = P.eval (y d) := by
    rw [y0, yd, ← x0, ← xd]
    exact ⟨(cheb_value (by omega) (Nat.zero_le d)).symm, (cheb_value (by omega) le_rfl).symm⟩
  have deg : P.degree < (range (d + 1)).card := calc
    _ ≤ (P.natDegree : WithBot ℕ) := degree_le_natDegree
    _ < _ := by rw [card_range]; exact_mod_cast (Nat.lt_succ_of_le (natDegree_Tch_le 2 d))
  have inj := injOn_of_adj adj
  have drift := correction_drift hd P (levelSign d) y inj deg ends (m := M₂ * h ^ 2 / 8)
    (by positivity) gp ur (yr k hkd.le) yr gap data
  change |((DP d y).eval u - P.eval u) - ((DP d y).eval (y k) - P.eval (y k))| ≤ _ at drift
  have at_node : (DP d y).eval (y k) = σ := DP_eval_node inj hkd.le
  rw [at_node, move] at drift
  have invg : 2 / x 1 = g⁻¹ := by dsimp [g]; field_simp
  have bound : |(DP d y).eval u - σ -
      P.derivative.derivative.eval (x k) / 2 * ((u - x k) ^ 2 - (y k - x k) ^ 2)| ≤ B * h ^ 3 := by
    have tw := taylor_drift P (xr k hkd.le) (yr k hkd.le) ur (cheb_critical hk hkd) h₂ h₃
      (close k hkd.le) far
    let q := P.derivative.derivative.eval (x k) / 2 * ((u - x k) ^ 2 - (y k - x k) ^ 2)
    change |(DP d y).eval u - σ - q| ≤ _
    rw [show (DP d y).eval u - σ - q = (((DP d y).eval u - P.eval u) - (σ - P.eval (y k))) +
      (P.eval u - P.eval (y k) - q) by ring]
    apply (abs_add_le ..).trans
    apply (add_le_add drift tw).trans_eq
    dsimp only [B]
    rw [invg, inv_pow]
    dsimp only [h]
    ring_nf
  have σ₂ : σ * σ = 1 := levelSign_sq d k
  have P₂ : (x k) * (1 - x k) * P.derivative.derivative.eval (x k) = -(d : ℝ) ^ 2 * σ := by
    have law := (shifted_ode d (x k)).1
    simpa only [show (Tch 2 d).derivative.eval (x k) = 0 from cheb_critical hk hkd,
      mul_zero, zero_sub, show (Tch 2 d).eval (x k) = σ from cheb_value (by omega) hkd.le,
      neg_mul] using law
  have curv : 2 * x k * (1 - x k) * A = (d : ℝ) ^ 2 := by
    dsimp only [A]; linear_combination -σ * P₂ + (d : ℝ) ^ 2 * σ₂
  have interior := extremum_interior hk hkd
  have apos : 0 < A := pos_of_mul_pos_right (curv.trans_gt (sq_pos_of_pos hd'))
    (mul_nonneg (mul_nonneg (by norm_num) interior.1.le) (sub_nonneg.mpr interior.2.le))
  have a_low : 2 * (d : ℝ) ^ 2 ≤ A := by
    nlinarith only [curv, mul_nonneg (sq_nonneg (2 * x k - 1)) apos.le]
  have vb := abs_le.mp (ht.2.2.2 k hkd.le)
  change -(1 / 2 : ℝ) ≤ v ∧ v ≤ 1 / 2 at vb
  have eqabs : (v + e) ^ 2 - v ^ 2 = 2 * |v + (e : ℝ) / 2| := by
    rcases he with rfl | rfl <;> norm_num only [Int.cast_neg, Int.cast_one]
    · rw [abs_of_nonpos (by linarith [vb.2])]; ring
    · rw [abs_of_nonneg (by linarith [vb.1])]; ring
  have local_y : y k - x k = h * v := by dsimp [y, v]; linear_combination x k * hN
  have local_u : u - x k = h * (v + e) := by dsimp [u, v]; linear_combination x k * hN
  have shape : (u - x k) ^ 2 - (y k - x k) ^ 2 = h ^ 2 * (2 * |v + (e : ℝ) / 2|) := by
    rw [local_y, local_u, ← eqabs]; ring
  rw [shape] at bound
  have scale := interpolate_scaled (range (d + 1)) (fun i => (t i : ℝ)) (levelSign d)
    (h := h) hp.ne' ((t k : ℝ) + e)
  change (DP d y).eval u = (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e) at scale
  change 1 < σ * _ at overshoot
  rw [← scale] at overshoot
  let err := (DP d y).eval u - σ -
    P.derivative.derivative.eval (x k) / 2 * (h ^ 2 * (2 * |v + (e : ℝ) / 2|))
  have upper : σ * err ≤ B * h ^ 3 := calc
    _ ≤ |σ * err| := le_abs_self _
    _ = |err| := by simp [σ, levelSign, abs_mul, abs_pow]
    _ ≤ _ := bound
  have id : σ * err = σ * (DP d y).eval u - 1 + A * h ^ 2 * (2 * |v + (e : ℝ) / 2|) := by
    dsimp [err, A]; linear_combination -σ₂
  have small : 4 * (d : ℝ) ^ 2 * |v + (e : ℝ) / 2| ≤ B * h := by
    apply le_of_mul_le_mul_right (a := h ^ 2) _ (sq_pos_of_pos hp)
    rw [id] at upper
    nlinarith only [overshoot, upper, mul_le_mul_of_nonneg_right a_low
      (mul_nonneg (sq_nonneg h) (abs_nonneg (v + (e : ℝ) / 2)))]
  dsimp only
  refine ⟨by omega, ?_⟩
  have exact_error : x k - ((2 * t k + e : ℤ) : ℝ) / (2 * N) = -(v + (e : ℝ) / 2) / (N : ℝ) := by
    dsimp [v]; push_cast; field_simp; ring
  change |x k - _| ≤ B / (d : ℝ) ^ 2 / (2 * N) ^ 2
  rw [exact_error, abs_div, abs_neg, abs_of_pos np]
  dsimp [h] at small
  field_simp [np.ne', hd'.ne'] at small ⊢
  nlinarith only [small]

/-- Maximum absolute value of a real polynomial on the closed unit interval. -/
def unitAbsMax (P : ℝ[X]) : ℝ :=
  sSup ((fun a => |P.eval a|) '' Set.Icc 0 1)

private lemma le_unitAbsMax (P : ℝ[X]) (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    |P.eval a| ≤ unitAbsMax P :=
  le_csSup (isCompact_Icc.image_of_continuousOn P.continuous.abs.continuousOn).bddAbove ⟨a, ha, rfl⟩

/-- The constant in the finite near-tie window, with the derivative maxima
evaluated on the unit interval. -/
def nearTieConstant (d : ℕ) : ℝ :=
  let P := Tch 2 d
  let M₂ := unitAbsMax P.derivative.derivative
  let M₃ := unitAbsMax P.derivative.derivative.derivative
  (7 * M₃ / 12 + (d : ℝ) * (d - 1 : ℝ) * M₂ * (2 / extremum d 1) ^ d / 8) / (d : ℝ) ^ 2

/-- Every failing nearest support at a mesh satisfying the explicit threshold
has an interior extremum in the specified window about an odd numerator. -/
theorem finite_mesh_failure_witness {N d : ℕ} {t : ℕ → ℤ} (hd : 2 ≤ d)
    (ht : NearestSupport N d t) (mesh : 2 / extremum d 1 ≤ (N : ℝ)) (fail : GridFails N d t) :
    ∃ k : ℕ, 0 < k ∧ k < d ∧ ∃ e : ℤ, (e = -1 ∨ e = 1) ∧
      (2 * t k + e) % 2 = 1 ∧
      |extremum d k - ((2 * t k + e : ℤ) : ℝ) / (2 * N)| ≤ nearTieConstant d / (2 * N) ^ 2 := by
  obtain ⟨k, hk, hkd, e, he, hl, hu, hw⟩ :=
    (fails_iff_neighbor (by omega) ht.2.2.1 ht.1 ht.2.1).mp fail
  have signed := (signed_neighbor_iff (t := fun j => (t j : ℝ))
    (fun j hj => by exact_mod_cast ht.2.2.1 j hj) hk hkd (e := (e : ℝ))
    (by rcases he with rfl | rfl <;> norm_num) (by exact_mod_cast hl) (by exact_mod_cast hu)).mpr hw
  exact ⟨k, hk, hkd, e, he, explicit_near_tie_at_node ht hk hkd mesh e he
    (le_unitAbsMax _) (le_unitAbsMax _) signed⟩

end
end ApproxDegOr.Nearest
