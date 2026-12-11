import ApproxDegOr.Scaling.ResonantGrid
import ApproxDegOr.Scaling.Nonresonance

/-! A finite polynomial perturbation of the scaled Chebyshev polynomial.
This gives a strict asymptotic gap directly on the OR grid. -/

namespace ApproxDegOr.Scaling

open Real Polynomial Filter Topology

noncomputable section

private def firstCos (d : ℕ) : ℝ := cos (π/d)
private def secondKind (d : ℕ) : ℝ[X] := Chebyshev.U ℝ ((d-1 : ℕ) : ℤ)
private def dividedU (d : ℕ) : ℝ[X] := secondKind d /ₘ (X - C (firstCos d))

private theorem quotient_identity {d : ℕ} (hd : 2 ≤ d) :
    (X - C (firstCos d)) * dividedU d = secondKind d := by
  apply mul_divByMonic_eq_iff_isRoot.2
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have ha : 0 < π/(d : ℝ) := by positivity
  have hb : π/(d : ℝ) < π := (div_lt_iff₀ (by linarith)).2 (by nlinarith [pi_pos])
  have hu := Chebyshev.U_real_cos (π/(d:ℝ)) ((d-1 : ℕ) : ℤ)
  have harg : ((((d-1 : ℕ) : ℤ) : ℝ)+1)*(π/(d:ℝ)) = π := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    field_simp
    ring
  rw [harg, Real.sin_pi] at hu
  exact (mul_eq_zero.mp hu).resolve_right (Real.sin_pos_of_pos_of_lt_pi ha hb).ne'

private theorem quotient_eval {d : ℕ} (hd : 2 ≤ d) (y : ℝ) :
    (y-firstCos d)*(dividedU d).eval y = (secondKind d).eval y := by
  simpa only [eval_mul, eval_sub, eval_X, eval_C] using
    congrArg (fun p : ℝ[X] => p.eval y) (quotient_identity hd)

/-- In the Chebyshev coordinate this is (y²-1)U_{d-1}(y)/((y-c)√N),
where c is the first interior critical point. -/
private def gridPerturb (n d : ℕ) : ℝ[X] := C (1/√((n:ℝ)-1)) *
  (((X^2-1)*dividedU d).comp (affScale n))

private theorem gridPerturb_degree {n d : ℕ} (hd : 2 ≤ d) : (gridPerturb n d).natDegree ≤ d := by
  have hq : (dividedU d).natDegree = d-1-1 := by
    rw [dividedU, natDegree_divByMonic _ (monic_X_sub_C _), secondKind,
      Chebyshev.natDegree_U_natCast, natDegree_X_sub_C]
  have hp : ((X^2-1 : ℝ[X])*dividedU d).natDegree ≤ d := by
    apply (natDegree_mul_le ..).trans
    rw [hq]
    have hdeg : (X^2-1 : ℝ[X]).natDegree ≤ 2 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    omega
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_comp_le ..).trans ((Nat.mul_le_mul hp (natDegree_affScale_le n)).trans (by simp))

private theorem gridPerturb_eval (n d : ℕ) (x : ℝ) :
    (gridPerturb n d).eval x = (1/√((n:ℝ)-1)) *
      (((affScale n).eval x)^2-1) * (dividedU d).eval ((affScale n).eval x) := by
  simp only [gridPerturb, eval_mul, eval_C, eval_comp, eval_sub, eval_pow, eval_X, eval_one]
  ring

private theorem first_node_eq (n d : ℕ) : sNode n d 1 = ((n:ℝ)-1)/2*(1-firstCos d) := by
  simp [sNode, firstCos]

private theorem cauchy_circle {A B X Y : ℝ} (hxy : X^2+Y^2 ≤ 1) :
    |A*X+B*Y| ≤ √(A^2+B^2) := by
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs]
  nlinarith [sq_nonneg (A*Y-B*X), mul_nonneg (add_nonneg (sq_nonneg A) (sq_nonneg B))
    (sub_nonneg.mpr hxy)]

/-- A uniform bound for the finite perturbation at every grid point. -/
private theorem grid_combination_bound {n d z : ℕ} (hn : 1 < (n:ℝ)) (hd : 2 ≤ d)
    (hz : z < n) {L : ℝ} (hL : 0 < L)
    (havoid : ∀ k : ℕ, (k : ℝ) ≠ sNode n d 1)
    (hbound : ∀ k : ℕ, |√k / ((k : ℝ)-sNode n d 1)| ≤ L) (A B : ℝ) :
    |A*(Tch n d).eval (z:ℝ)+B*(gridPerturb n d).eval (z:ℝ)| ≤ √(A^2+(B*L)^2) := by
  let N := (n : ℝ)-1
  let k := n-1-z
  let y := (affScale n).eval (z : ℝ)
  let θ := Real.arccos y
  let b := sNode n d 1
  have hN : 0 < N := by dsimp [N]; linarith
  have hk : (k:ℝ) = N-z := by dsimp [k,N]; push_cast [Nat.cast_sub (by omega : z ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hy : y = 1-2*k/N := by rw [hk]; dsimp [y,N]; rw [affScale_eval]; field_simp [sub_ne_zero.mpr hn.ne']; ring
  have hcos : cos θ = y := by
    apply Real.cos_arccos
    · have hkN : (k : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) z]
      have hl : 2*(k : ℝ)/N ≤ 2 := (div_le_iff₀ hN).2 (by linarith)
      rw [hy]; linarith
    · rw [hy]; linarith [show (0:ℝ) ≤ 2*k/N by positivity]
  have hb : firstCos d = 1-2*b/N := by
    dsimp [b]; rw [first_node_eq]; dsimp [N]; field_simp [sub_ne_zero.mpr hn.ne']; ring
  have hdiff : y-firstCos d = -2*((k:ℝ)-b)/N := by rw [hy,hb]; ring
  have hneq : (k:ℝ)-b ≠ 0 := sub_ne_zero.mpr (havoid k)
  have hyc : y-firstCos d ≠ 0 := hdiff ▸ div_ne_zero (mul_ne_zero (by norm_num) hneq) hN.ne'
  have hs : sin θ ^2 = 4*(k:ℝ)/N*(1-k/N) := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hcos, hy] at h
    linear_combination h
  have hU : (secondKind d).eval y*sin θ = sin ((d:ℝ)*θ) := by
    rw [secondKind, ← hcos, Chebyshev.U_real_cos]
    push_cast [Nat.cast_sub (by omega : 1 ≤ d)]
    ring_nf
  let coeff := -sin θ / (√N*(y-firstCos d))
  have hcoeff : |coeff| ≤ L := by
    apply le_trans _ (hbound k)
    have hS : |sin θ| *√N ≤ 2*√(k : ℝ) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, sq_abs, sq_sqrt hN.le, mul_pow, sq_sqrt (Nat.cast_nonneg _), hs]
      field_simp
      nlinarith [sq_nonneg (k : ℝ)]
    dsimp [coeff]
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_div, abs_mul, abs_of_pos hN,
      abs_of_nonneg (sqrt_nonneg _), abs_div, abs_of_nonneg (sqrt_nonneg _)]
    norm_num only [abs_neg, abs_two]
    have hK := abs_pos.mpr hneq
    have hR := sqrt_pos.2 hN
    rw [div_le_div_iff₀ (by positivity) hK]
    have hh : N = √N*√N := (Real.mul_self_sqrt hN.le).symm
    rw [hh]
    field_simp
    rw [sqrt_sq hR.le]
    nlinarith [mul_le_mul_of_nonneg_right hS hR.le]
  have hT : (Tch n d).eval (z:ℝ) = cos ((d:ℝ)*θ) := by
    rw [Tch, eval_comp]
    change (Chebyshev.T ℝ d).eval y = _
    rw [← hcos, Chebyshev.T_real_cos]
    norm_cast
  have hP : (gridPerturb n d).eval (z:ℝ) = coeff*sin ((d:ℝ)*θ) := by
    rw [gridPerturb_eval]
    change (1/√N)*(y^2-1)*(dividedU d).eval y = coeff*_
    have ht : y^2-1 = -(sin θ)^2 := by rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
    rw [ht, ← hU, ← quotient_eval hd y]
    dsimp [coeff]
    field_simp [hyc]
  let u := coeff/L
  have hu : |u| ≤ 1 := by rw [show |u| = |coeff|/L by simp [u, abs_div, abs_of_pos hL]]; exact (div_le_one hL).2 hcoeff
  have hCircle : cos ((d:ℝ)*θ)^2+(u*sin ((d:ℝ)*θ))^2 ≤ 1 := by
    have hsq := sq_le_sq' (abs_le.mp hu).1 (abs_le.mp hu).2
    nlinarith [Real.sin_sq_add_cos_sq ((d:ℝ)*θ),
      mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (sin ((d:ℝ)*θ)))]
  rw [hT, hP, show B*(coeff*sin ((d:ℝ)*θ)) = (B*L)*(u*sin ((d:ℝ)*θ)) by dsimp [u]; field_simp]
  exact cauchy_circle hCircle

private theorem U_above_one {y : ℝ} (hy : 1 ≤ y) (r : ℕ) :
    (r : ℝ)+1 ≤ (Chebyshev.U ℝ (r : ℤ)).eval y ∧
    1 ≤ (Chebyshev.U ℝ ((r : ℤ)+1)).eval y - (Chebyshev.U ℝ (r : ℤ)).eval y := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Chebyshev.U_zero, Chebyshev.U_one, eval_one,
      eval_mul, eval_ofNat, eval_X]
    exact ⟨le_rfl, by linarith⟩
  | succ r ih =>
    push_cast
    rw [show (r : ℤ)+1+1 = r+2 by ring, Chebyshev.U_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    constructor
    · linarith [ih.1, ih.2]
    · have hpos : 0 ≤ (Chebyshev.U ℝ ((r:ℤ)+1)).eval y := by
        linarith [ih.1, ih.2, Nat.cast_nonneg (α := ℝ) r]
      nlinarith [ih.2, mul_nonneg (sub_nonneg.mpr hy) hpos]

private theorem exterior_perturb_lower {n d : ℕ} (hn : 1 < (n:ℝ)) (hd : 2 ≤ d) :
    2*((d:ℝ)/√(n:ℝ))/(1+sNode n d 1) ≤ (gridPerturb n d).eval (n:ℝ) := by
  let N := (n : ℝ)-1
  let b := sNode n d 1
  let y := (affScale n).eval (n:ℝ)
  have hN : 0 < N := by dsimp [N]; linarith
  have hR : 0 < √N := sqrt_pos.2 hN
  have hn0 : 0 < √(n:ℝ) := sqrt_pos.2 (by linarith)
  have hb : 0 ≤ b := sNode_nonneg _ _ hN _
  have hbp : 0 < 1+b := by linarith
  have hy : y = 1+2/N := by dsimp [y,N]; rw [affScale_eval]; field_simp [sub_ne_zero.mpr hn.ne']; ring
  have hgeom : y-firstCos d = 2*(1+b)/N := by
    dsimp [b]; rw [first_node_eq, hy]; dsimp [N]; field_simp [sub_ne_zero.mpr hn.ne']; ring
  have hneq : y-firstCos d ≠ 0 := hgeom ▸ (by positivity)
  have hfac : (y^2-1)/(y-firstCos d) = (2*(1+1/N))/(1+b) := by
    rw [hgeom, hy]; field_simp [hbp.ne', hN.ne']; ring
  have heval : (gridPerturb n d).eval (n:ℝ) = (1+1/N)*
      (2*(secondKind d).eval y/√N/(1+b)) := by
    rw [gridPerturb_eval]
    change 1/√N*(y^2-1)*(dividedU d).eval y = _
    have hq := quotient_eval hd y
    have hr : (dividedU d).eval y = (secondKind d).eval y/(y-firstCos d) :=
      (eq_div_iff hneq).2 (by linarith)
    rw [hr]
    linear_combination (norm := field_simp [hneq, hbp.ne', hN.ne', hR.ne'] <;> ring_nf)
      (secondKind d).eval y / √N * hfac
  have hu : (d : ℝ) ≤ (secondKind d).eval y := by
    have hh := (U_above_one (show 1 ≤ y by rw [hy]; linarith [div_pos two_pos hN]) (d-1)).1
    simpa only [secondKind, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel] using hh
  have hroot : √N ≤ √(n:ℝ) := sqrt_le_sqrt (by dsimp [N]; linarith)
  have hu' : (d : ℝ)/√(n:ℝ) ≤ (secondKind d).eval y /√N :=
    div_le_div₀ (le_trans (Nat.cast_nonneg _) hu) hu hR hroot
  rw [heval]
  calc
    _ ≤ 2*(secondKind d).eval y/√N/(1+b) := by
      apply div_le_div_of_nonneg_right _ hbp.le
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hu' (by norm_num)
    _ ≤ _ := le_mul_of_one_le_left (by positivity [le_trans (Nat.cast_nonneg d) hu])
      (by linarith [one_div_pos.mpr hN])

private theorem normalize_grid_combination {n d : ℕ} (hn : 1 < (n:ℝ)) (hd : 2 ≤ d)
    {L : ℝ} (hL : 0 < L) (havoid : ∀ k : ℕ, (k : ℝ) ≠ sNode n d 1)
    (hbound : ∀ k : ℕ, |√k / ((k : ℝ)-sNode n d 1)| ≤ L)
    {A B : ℝ} (hpos : 0 < A) :
    (A*(Tch n d).eval (n:ℝ)+B*(gridPerturb n d).eval (n:ℝ))/√(A^2+(B*L)^2)
      ∈ exteriorValues n d := by
  let D := √(A^2+(B*L)^2)
  have hD : 0 < D := sqrt_pos.2 (by positivity)
  let p := C (1/D)*(C A*Tch n d + C B*gridPerturb n d)
  have hp : p.natDegree ≤ d := (natDegree_C_mul_le _ _).trans
    ((natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_Tch_le n d))
      ((natDegree_C_mul_le _ _).trans (gridPerturb_degree hd))))
  have hpEv (x : ℝ) : p.eval x = (A*(Tch n d).eval x+B*(gridPerturb n d).eval x)/D := by
    simp only [p, eval_mul, eval_add, eval_C]; ring
  refine ⟨p,hp,fun z hz => ?_, hpEv _⟩
  rw [hpEv, abs_div, abs_of_pos hD, div_le_one hD]
  exact grid_combination_bound hn hd hz hL havoid hbound _ _

/-- A fixed positive gap below the continuous Chebyshev error persists along
every finite critical sequence with a nonintegral limiting endpoint node. -/
theorem CriticalSequence.orError_gap_of_nonintegral {n d : ℕ → ℕ} {γ : ℝ}
    (h : CriticalSequence n d γ) (hnon : ∀ k : ℤ, (π/(2*γ))^2 ≠ k) :
    ∃ e < 1/Real.cosh γ^2, ∀ᶠ i in atTop, orMinimaxError (n i) (d i) ≤ e := by
  let lam := (π/(2*γ))^2
  let A := Real.cosh (2*γ)
  let δ := integerDistance lam
  have hA : 0 < A := Real.cosh_pos _
  have hlam : 0 ≤ lam := sq_nonneg _
  have hδ : 0 < δ := by
    rw [show δ = |lam-round lam| by exact integerDistance_eq _]
    exact abs_pos.mpr (sub_ne_zero.mpr (hnon _))
  obtain ⟨L, hL, hcoeff⟩ := exists_sampling_bound hlam hnon
  let K := γ/(1+lam)
  let B := K/(2*L)^2
  let D := √(A^2+(B*(2*L))^2)
  have hK : 0 < K := div_pos h.positive (by positivity)
  have hB : 0 < B := div_pos hK (by positivity)
  have hD : 0 < D := sqrt_pos.2 (by positivity)
  have hnorm : A^2+B*K = D^2 := by
    rw [show D^2 = A^2+(B*(2*L))^2 by exact sq_sqrt (by positivity)]
    dsimp [B]; field_simp
  have hDgt : A < D := by nlinarith [mul_pos hB hK]
  let v := (A+D)/2
  have hv : A < v := by dsimp [v]; linarith
  have hvD : v < D := by dsimp [v]; linarith
  have hs : Tendsto (fun i => sNode (n i) (d i) 1) atTop (𝓝 lam) := by
    simpa only [Nat.cast_one, one_pow, mul_one] using h.node_limit 1
  have hlim := (h.benchmark.const_mul A).add (tendsto_const_nhds (x := B*K))
  have hklim := (h.scale.const_mul 2).div ((tendsto_const_nhds (x := (1:ℝ))).add hs)
    (by linarith : (1:ℝ)+lam ≠ 0)
  have hclose := Metric.tendsto_nhds.mp hs (δ/2) (by positivity)
  have hlow : K < 2*γ/(1+lam) := by dsimp [K]; gcongr <;> linarith [h.positive]
  have hvlim : v*D < A*A+B*K := by nlinarith [mul_pos (sub_pos.mpr hvD) hD]
  have hev : ∀ᶠ i in atTop, v ≤ exteriorMax (n i) (d i) := by
    filter_upwards [hclose, hklim.eventually_const_lt hlow, hlim.eventually_const_lt hvlim,
      h.degrees_lt, h.sizes.eventually_gt_atTop 1, h.degrees.eventually_ge_atTop 2]
      with i hc hk hT hd hn hdeg
    let b := sNode (n i) (d i) 1
    have hnear : |b-lam| < δ/2 := by simpa only [Real.dist_eq] using hc
    have hdistance (k : ℕ) : δ ≤ |(k:ℝ)-lam| := by
      rw [abs_sub_comm, show δ = |lam-round lam| by exact integerDistance_eq _]
      exact_mod_cast round_le lam (k : ℤ)
    have hrel (k : ℕ) : |(k:ℝ)-lam| ≤ 2*|(k:ℝ)-b| := by
      have ht := abs_sub_le (k:ℝ) b lam
      linarith [hdistance k]
    have havoid (k : ℕ) : (k:ℝ) ≠ b := by
      intro he
      have hh := hrel k
      rw [he, sub_self, abs_zero, mul_zero] at hh
      have hdk := hdistance k
      rw [he] at hdk
      linarith
    have hbnd (k : ℕ) : |√k/((k:ℝ)-b)| ≤ 2*L := by
      have ht := hcoeff k
      rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (hδ.trans_le (hdistance k))] at ht
      rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (havoid k)))]
      nlinarith [mul_le_mul_of_nonneg_left (hrel k) hL.le]
    have hn' : 1 < (n i : ℝ) := by exact_mod_cast hn
    have hmem := normalize_grid_combination hn' hdeg (by positivity : 0 < 2*L) havoid hbnd
      (A := A) (B := B) hA
    apply le_trans _ ((exteriorMax_attained hd).2 hmem)
    apply (le_div_iff₀ hD).2
    have hP := exterior_perturb_lower hn' hdeg
    change K < 2*((d i : ℝ)/√(n i))/(1+b) at hk
    change v*D < A*(Tch (n i) (d i)).eval (n i : ℝ)+B*K at hT
    nlinarith [mul_le_mul_of_nonneg_left (hk.le.trans hP) hB.le]
  refine ⟨2/(1+v), ?_, ?_⟩
  · have hh : 2/(1+A) = 1/Real.cosh γ^2 := by
      dsimp [A]; rw [Real.cosh_two_mul]
      field_simp [ne_of_gt (Real.cosh_pos γ)]; nlinarith [Real.cosh_sq γ]
    rw [← hh]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · filter_upwards [hev,h.degrees_lt] with i hv' hd
    rw [finite_error_identity hd]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- Equality with the continuous Chebyshev limit is equivalent to an integer
scale, with no hypothesis of convergence at nonresonant scales. -/
theorem CriticalSequence.orError_tendsto_chebyshev_iff {n d : ℕ → ℕ} {γ : ℝ}
    (h : CriticalSequence n d γ) :
    Tendsto (fun i => orMinimaxError (n i) (d i)) atTop (𝓝 (1/Real.cosh γ^2)) ↔
      ∃ m : ℕ, (π/(2*γ))^2 = m := by
  refine ⟨fun ht => ?_, fun ⟨m,hm⟩ => h.orError_at_resonance hm⟩
  by_contra hnot
  have hn : ∀ z : ℤ, (π/(2*γ))^2 ≠ z := by
    intro z hz
    have hzp : 0 ≤ z := by exact_mod_cast (hz ▸ sq_nonneg (π/(2*γ)))
    apply hnot
    refine ⟨z.toNat, hz.trans ?_⟩
    exact_mod_cast (Int.toNat_of_nonneg hzp).symm
  obtain ⟨e, he, hb⟩ := h.orError_gap_of_nonintegral hn
  exact he.not_ge (le_of_tendsto_of_tendsto ht tendsto_const_nhds hb)

end

end ApproxDegOr.Scaling
