import ApproxDegOr.Rounding.NearestTies

/-! # Continued-fraction candidates and the obstruction to bounded norms -/

namespace ApproxDegOr.Nearest
open Real Finset Filter Topology Polynomial
noncomputable section

/-- All the normalized nodes are algebraic. Thus Roth's theorem applies
at precisely the nodes proved irrational by the geometric witness theorem. -/
theorem extremum_algebraic (d j : ℕ) : IsAlgebraic ℤ (extremum d j) := by
  have eq : (j : ℝ) * π / d = (((j : ℚ) / d : ℚ) : ℝ) * π := by push_cast; ring
  rw [extremum, eq]
  rw [div_eq_mul_inv]
  exact (isAlgebraic_one.sub (isAlgebraic_cos_rat_mul_pi ((j : ℚ) / d))).mul
    ((show IsAlgebraic ℤ (2 : ℝ) by simpa using (isAlgebraic_nat (R := ℤ) (A := ℝ) 2)).inv)

/-- The usual algebraic-irrational statement of Roth supplies the finite set
of hypotheses for the subpolynomial count. -/
theorem roth_at_extrema (roth : ∀ α : ℝ, IsAlgebraic ℤ α → Irrational α → RothBound α)
    {d k : ℕ} (irr : Irrational (extremum d k)) : RothBound (2 * extremum d k) := by
  apply roth
  · exact (show IsAlgebraic ℤ (2 : ℝ) by simpa using (isAlgebraic_nat (R := ℤ) (A := ℝ) 2)).mul (extremum_algebraic d k)
  · simpa using (irrational_natCast_mul_iff (n := 2) (x := extremum d k)).mpr ⟨by decide, irr⟩

/-- For neighboring convergents `(u,q),(r,s)`, only boundedly many values
of the second basis coordinate can occur in a quadratic approximation window. -/
theorem convergent_coordinates {u q r s p Q : ℤ} {α K : ℝ} (qp : 0 < q) (qQ : q ≤ Q)
    (det : u * s - q * r = 1 ∨ u * s - q * r = -1) (conv : |(q : ℝ) * α - u| < 1 / Q)
    (near : |(Q : ℝ) * α - p| ≤ K / Q) :
    ∃ a b : ℤ, p = a * u + b * r ∧ Q = a * q + b * s ∧ |(b : ℝ)| < 1 + K := by
  let D := u * s - q * r
  let a := D * (p * s - Q * r)
  let b := D * (Q * u - p * q)
  have d2 : D * D = 1 := by rcases det with e|e <;> change D = _ at e <;> rw [e] <;> norm_num
  have dab : |(D : ℝ)| = 1 := by rcases det with e|e <;> change D = _ at e <;> rw [e] <;> norm_num
  have pq : (0 : ℝ) < Q := by exact_mod_cast qp.trans_le qQ
  have pp : (0 : ℝ) < q := by exact_mod_cast qp
  have qle : (q : ℝ) ≤ Q := by exact_mod_cast qQ
  have kp : 0 ≤ K / Q := (abs_nonneg _).trans near
  have x : (Q : ℝ) * |(q : ℝ) * α - u| < 1 := by simpa [mul_comm] using (lt_div_iff₀ pq).mp conv
  have y : (q : ℝ) * |(Q : ℝ) * α - p| ≤ K := calc
    _ ≤ (q : ℝ) * (K / Q) := mul_le_mul_of_nonneg_left near pp.le
    _ ≤ (Q : ℝ) * (K / Q) := mul_le_mul_of_nonneg_right qle kp
    _ = K := by field_simp
  refine ⟨a, b, ?_, ?_, ?_⟩
  · calc p = p * (D * D) := by rw [d2, mul_one]
         _ = _ := by dsimp [a, b, D]; ring
  · calc Q = Q * (D * D) := by rw [d2, mul_one]
         _ = _ := by dsimp [a, b, D]; ring
  · dsimp only [b]; push_cast; rw [abs_mul, dab, one_mul]
    rw [show (Q : ℝ) * u - p * q = q * ((Q : ℝ) * α - p) - Q * ((q : ℝ) * α - u) by ring]
    have t := abs_sub ((q : ℝ) * ((Q : ℝ) * α - p)) ((Q : ℝ) * ((q : ℝ) * α - u))
    rw [abs_mul, abs_mul, abs_of_pos pp, abs_of_pos pq] at t; linarith

/-- At a simple algebraic root of degree at least three, the absolute
homogenized polynomial values along quadratic approximants eventually exceed
any specified bound. The irrationality input is the classical Roth bound. -/
theorem unbounded_norm {α K : ℝ} (kp : 0 < K) (R : RothBound α) (F : ℝ[X])
    (root : F.eval α = 0) (simple : F.derivative.eval α ≠ 0) {s : ℕ} (hs : 3 ≤ s) (B : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ p : ℤ, |α - (p : ℝ) / Q| ≤ K / (Q : ℝ) ^ 2 →
      B < |(Q : ℝ) ^ s * F.eval ((p : ℝ) / Q)| := by
  obtain ⟨G, fac⟩ := (dvd_iff_isRoot (p := F) (a := α)).mpr root
  have nonzero : G.eval α ≠ 0 := by simpa [fac, derivative_mul] using simple
  let m := |G.eval α| / 2
  have mp : 0 < m := half_pos (abs_pos.mpr nonzero)
  have hood : {y : ℝ | m < |G.eval y|} ∈ 𝓝 α :=
    G.continuous.abs.continuousAt.tendsto (Ioi_mem_nhds (by dsimp [m]; linarith [abs_pos.mpr nonzero]))
  obtain ⟨δ, dp, nbh⟩ := Metric.mem_nhds_iff.mp hood
  obtain ⟨c, cp, roth⟩ := R (2 / 3) (by norm_num) (by norm_num)
  let A := (max B 1) / m
  have toR := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [toR.eventually_gt_atTop (K / δ), toR.eventually_gt_atTop (A ^ 2 / c ^ 3), eventually_gt_atTop 0]
    with Q close big hn
  intro p near
  have qr : (0 : ℝ) < Q := by exact_mod_cast hn
  have q1 : (1 : ℝ) ≤ Q := by exact_mod_cast hn
  let y := (p : ℝ) / Q
  let e := |(Q : ℝ) * α - p|
  have ep : 0 ≤ e := abs_nonneg _
  have id : e = Q * |α - y| := by
    dsimp only [e, y]; rw [show (Q : ℝ) * α - p = Q * (α - (p : ℝ) / Q) by field_simp, abs_mul, abs_of_pos qr]
  have dlt : |α - y| < δ := by
    apply near.trans_lt ((div_lt_iff₀ (sq_pos_of_pos qr)).mpr ?_)
    have z := (div_lt_iff₀ dp).mp close
    nlinarith only [z, mul_nonneg dp.le (show 0 ≤ (Q : ℝ) ^ 2 - Q by nlinarith only [mul_nonneg qr.le (sub_nonneg.mpr q1)])]
  have gly : m ≤ |G.eval y| := (nbh (show y ∈ Metric.ball α δ by rwa [Metric.mem_ball, Real.dist_eq, abs_sub_comm])).le
  have facy : |F.eval y| = |α - y| * |G.eval y| := by simp only [fac, eval_mul, eval_sub, eval_X, eval_C, abs_mul, abs_sub_comm y α]
  change B < |(Q : ℝ) ^ s * F.eval y|
  rw [abs_mul, abs_of_pos (pow_pos qr _), facy]
  by_contra! bound
  have bound' : (Q : ℝ) ^ 3 * (|α - y| * m) ≤ max B 1 :=
    (mul_le_mul (pow_le_pow_right₀ q1 hs) (mul_le_mul_of_nonneg_left gly (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) mp.le) (by positivity)).trans (bound.trans (le_max_left ..))
  have cap : (Q : ℝ) ^ 2 * e ≤ A := by apply (le_div_iff₀ mp).mpr; rw [id]; linarith only [bound']
  have rr : c ≤ (Q : ℝ) * e ^ (2 / 3 : ℝ) := roth Q hn p
  have cube := pow_le_pow_left₀ cp.le rr 3
  rw [mul_pow, ←rpow_mul_natCast ep] at cube
  norm_num at cube
  have upper := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) ep) cap 2
  have contradiction := (div_lt_iff₀ (pow_pos cp 3)).mp big
  nlinarith only [mul_le_mul_of_nonneg_left cube qr.le, upper, contradiction]

end
end ApproxDegOr.Nearest
