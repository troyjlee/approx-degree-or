import ApproxDegOr.Scaling.CriticalGrid
import ApproxDegOr.Scaling.Profile
import ApproxDegOr.Univariate.SharpPhase

/-! At an integral critical scale the rounded extrema have uniformly vanishing
phase loss, even at the first separation threshold. This proves convergence of
the original finite OR problems directly, using only real polynomials. -/

namespace ApproxDegOr.Scaling

open Polynomial Real Filter Topology Finset

noncomputable section

theorem reflected_node {n d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    sNode n d (d-j) = (n : ℝ)-1-sNode n d j := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [sNode, sNode, Nat.cast_sub hj, show ((d : ℝ)-j)*π/d = π-(j : ℝ)*π/d by field_simp,
    Real.cos_pi_sub]
  ring

private theorem reflected_distance {n d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    integerDistance (sNode n d (d-j)) = integerDistance (sNode n d j) := by
  rw [reflected_node hd hj]
  rw [show (n : ℝ)-1-sNode n d j = -(sNode n d j) + (((n : ℤ)-1 : ℤ) : ℝ) by push_cast; ring,
    integerDistance_add_int]
  unfold integerDistance
  rw [AddCircle.coe_neg, norm_neg]

private theorem node_phase_le {n d k : ℕ} (hd : 1 ≤ d) (hn : 1 < (n : ℝ)) (hk : k ≤ d) :
    etaK n d (tNode n d) k ≤ 2 * (d : ℝ)^2 / (n-1) * integerDistance (sNode n d k) := by
  have hN : (0 : ℝ) < n-1 := by linarith
  have h0 := sNode_nonneg n d hN k
  have h1 := sNode_le n d hN k
  have ht := tNode_lt n d k hN h0 h1
  have ht' : (tNode n d k : ℝ)+1 ≤ n := by exact_mod_cast ht
  have hdist := Tch_dist n d hd hN ⟨h0,h1⟩ (y := (tNode n d k : ℝ)) ⟨by positivity, by linarith⟩
  have hval := Tch_eval_sNode n d hd hN hk
  let s := (-1 : ℝ)^(d-k)
  have hsq : s*s = 1 := by
    dsimp [s]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have heq : etaK n d (tNode n d) k =
      -s*((Tch n d).eval (tNode n d k : ℝ) - (Tch n d).eval (sNode n d k)) := by
    rw [etaK, hval]
    change 1 - s * _ = -s * (_ - s)
    linarith only [hsq]
  calc
    _ ≤ |etaK n d (tNode n d) k| := le_abs_self _
    _ = _ := by rw [heq, abs_mul, abs_neg, abs_neg_one_pow, one_mul]
    _ ≤ _ := hdist
    _ = _ := by rw [tNode_cast n d k h0, abs_sub_comm, integerDistance_eq]

private lemma rounded_adjacent {n d : ℕ} (hn : 1 < (n : ℝ)) (hd : 3 ≤ d)
    (hs : 1/2 < sNode n d 1) : ∀ k < d, tNode n d k < tNode n d (k+1) := by
  have hn' : 1 ≤ n := by exact_mod_cast (by linarith : (1:ℝ) ≤ n)
  have H := fun k => abs_le.mp (tNode_dist n d k (sNode_nonneg n d (by linarith) k))
  intro k hk
  by_cases h0 : k = 0
  · subst k
    rw [tNode_zero]
    have := (H 1).1
    change 0 < tNode n d 1
    exact_mod_cast (show (0:ℝ) < tNode n d 1 by linarith)
  by_cases hlast : k+1 = d
  · rw [hlast, tNode_last n d (by omega) hn']
    have hr := reflected_node (n := n) (j := 1) (by omega : 0 < d) (by omega)
    have hk' : d-1 = k := by omega
    rw [hk'] at hr
    have := (H k).2
    exact_mod_cast (show (tNode n d k : ℝ) < ((n-1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hn', Nat.cast_one]; linarith)
  · have hgap := PairedMoments.two_first_le_interior_step hd hn' (Nat.pos_of_ne_zero h0)
      (by omega : k+1 < d)
    have hleft := (H k).2
    have hright := (H (k+1)).1
    exact_mod_cast (show (tNode n d k : ℝ) < (tNode n d (k+1) : ℝ) by linarith)

/-- An index at distance at least `J` from both ends has a large sine denominator. -/
private theorem interior_G {n d k J : ℕ} (hn : 1 < (n : ℝ)) (hd : 0 < d)
    (h₁ : J ≤ k) (h₂ : J ≤ d-k) (hk : k ≤ d) :
    ((n : ℝ)-1)/(d : ℝ)*(J : ℝ) ≤ Gk n d k := by
  let j := min k (d-k)
  have hj : J ≤ j := le_min h₁ h₂
  have hj' : 2*j ≤ d := by dsimp [j]; omega
  have hd' : 0 < (d : ℝ) := by positivity
  have hangle : (j : ℝ)*π/d ≤ π/2 := by
    rw [div_le_div_iff₀ hd' (by norm_num)]
    have : 2*(j : ℝ) ≤ d := by exact_mod_cast hj'
    nlinarith [mul_le_mul_of_nonneg_right this pi_pos.le]
  have hs := Real.mul_le_sin (by positivity : 0 ≤ (j : ℝ)*π/d) hangle
  have hsin : sin ((k : ℝ)*π/d) = sin ((j : ℝ)*π/d) := by
    rcases le_total k (d-k) with h | h
    · simp [j, h]
    · rw [show j = d-k by exact min_eq_right h, Nat.cast_sub hk]
      rw [show ((d : ℝ)-k)*π/d = π-(k : ℝ)*π/d by field_simp, Real.sin_pi_sub]
  rw [Gk, hsin]
  have hpi : π ≠ 0 := pi_pos.ne'
  have hlow : 2*(j : ℝ)/d ≤ sin ((j : ℝ)*π/d) := by
    convert hs using 1
    field_simp
  calc
    _ ≤ ((n : ℝ)-1)/(d : ℝ)*j := by gcongr
    _ = ((n : ℝ)-1)/2*(2*j/d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)

/-- Away from the endpoints, the phase bound is uniform in the grid size. -/
private theorem interior_phase {n d k J : ℕ} {a b ε : ℝ}
    (hd : 2 ≤ d) (hn : 1 < (n : ℝ)) (ha : 0 < a)
    (hl : a ≤ ((n : ℝ)-1)/(d : ℝ)^2) (hu : ((n : ℝ)-1)/(d : ℝ)^2 ≤ b)
    (hJ : 1 ≤ J) (hε : 0 < ε) (hlarge : 1 ≤ ε*((a*(J : ℝ))^2-(b+1)))
    (hk : k ≤ d) (h₁ : J ≤ k) (h₂ : J ≤ d-k) :
    etaK n d (tNode n d) k ≤ ε := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd2 : 0 < (d : ℝ)^2 := by positivity
  have hG := interior_G hn (by omega : 0 < d) h₁ h₂ hk
  have hG' : a*(J : ℝ)*(d : ℝ) ≤ Gk n d k := by
    apply le_trans _ hG
    have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd2).mp hl) (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd0).2
    linarith only [hh]
  have hsq := sq_le_sq₀ (by positivity : 0 ≤ a*(J : ℝ)*d)
    ((by positivity : 0 ≤ a*(J : ℝ)*d).trans hG')
  have hw := hsq.mpr hG'
  have hu' := (div_le_iff₀ hd2).mp hu
  have hub : (n : ℝ)/2 ≤ (b+1)*(d : ℝ)^2 := by nlinarith [sq_nonneg ((d : ℝ)-1)]
  have hkey : (d : ℝ)^2 ≤ ε * (Gk n d k^2 - n/2) := by
    calc
      _ ≤ (ε*((a*(J : ℝ))^2-(b+1))) * (d : ℝ)^2 := by
        simpa using mul_le_mul_of_nonneg_right hlarge hd2.le
      _ ≤ _ := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hw),
          mul_nonneg hε.le (sub_nonneg.mpr hub)]
  have hden : (n : ℝ)/2 < Gk n d k^2 := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr hh)]
  have h := etaK_le_phase_of_pos n d hd (by linarith) (by omega : 0 < k) (by omega : k < d) hden
  apply h.trans
  apply (div_le_iff₀ (sub_pos.mpr hden)).2
  have hdelta := tNode_dist n d k (sNode_nonneg n d (by linarith) k)
  have hh := sq_le_sq' (abs_le.mp hdelta).1 (abs_le.mp hdelta).2
  nlinarith [mul_nonneg hd2.le (sub_nonneg.mpr hh)]


/-- On an integral limiting grid the largest finite phase defect tends to zero. -/
theorem CriticalSequence.resonant_phase {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ)
    {m : ℕ} (hm : (π/(2*γ))^2 = m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ k ≤ d i, etaK (n i) (d i) (tNode (n i) (d i)) k ≤ ε := by
  let w := 1/γ^2
  let a := w/2
  let b := w+1
  have hw : 0 < w := by dsimp [w]; positivity [h.positive]
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (√(b+1+1/ε)/a))
  have hJ₁ : 1 ≤ J := by
    have hh : (1:ℝ) < J := (le_max_left _ _).trans_lt hJ
    exact_mod_cast hh.le
  have hlarge : 1 ≤ ε*((a*(J : ℝ))^2-(b+1)) := by
    have hh := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hJ)
    have hsq := (sq_lt_sq₀ (sqrt_nonneg _) (by positivity : 0 ≤ (J : ℝ)*a)).2 hh
    rw [sq_sqrt (by positivity)] at hsq
    have h1 : 1/ε ≤ (a*(J : ℝ))^2-(b+1) := by nlinarith
    have := (div_le_iff₀ he).mp h1
    linarith
  have near (j : ℕ) : ∀ᶠ i in atTop, integerDistance (sNode (n i) (d i) j) < ε*a/2 := by
    have hz : integerDistance ((π/(2*γ))^2 * j^2) = 0 := by
      rw [hm, integerDistance_eq, ← Nat.cast_pow, ← Nat.cast_mul, round_natCast]
      simp
    have ht := continuous_integerDistance.continuousAt.tendsto.comp (h.node_limit j)
    rw [hz] at ht
    exact ht.eventually_lt_const (by positivity)
  have hfin := (eventually_all_finset (range J)).2 (fun j _ => near j)
  filter_upwards [hfin, h.degrees.eventually_ge_atTop 2, h.sizes.eventually_gt_atTop 1,
    h.width_ratio.eventually_const_lt (show a < w by dsimp [a]; linarith),
    h.width_ratio.eventually_lt_const (show w < b by dsimp [b]; linarith)] with i bound hd hn hl hu
  intro k hk
  have hn' : (1 : ℝ) < n i := by exact_mod_cast hn
  by_cases hi : J ≤ k ∧ J ≤ d i-k
  · exact interior_phase hd hn' ha hl.le hu.le hJ₁ he hlarge hk hi.1 hi.2
  · have hdist : integerDistance (sNode (n i) (d i) k) < ε*a/2 := by
      by_cases hleft : k < J
      · exact bound k (mem_range.mpr hleft)
      · have hj : d i-k < J := by omega
        have hh := bound (d i-k) (mem_range.mpr hj)
        rwa [reflected_distance (by omega : 0 < d i) hk] at hh
    apply (node_phase_le (by omega) hn' hk).trans
    have hd0 : 0 < (d i : ℝ)^2 := by positivity
    have hN : (0 : ℝ) < (n i)-1 := by linarith
    have hh := (lt_div_iff₀ hd0).mp hl
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr hh.le),
      mul_nonneg hd0.le (sub_nonneg.mpr hdist.le)]

private theorem exterior_le_mass {n d : ℕ} (hd : d < n) {t : ℕ → ℕ}
    (hadj : ∀ k < d, t k < t (k+1)) (ht : ∀ k ≤ d, t k < n) :
    exteriorMax n d ≤ BP n (nodesP d t) := by
  obtain ⟨p, hp, hgrid, hval⟩ := (exteriorMax_attained hd).1
  rw [← hval, eval_n_eq_interpolation hadj hp, BP_eq_sum_abs_nodeL hadj]
  apply sum_le_sum
  intro k hk
  have h := hgrid _ (ht k (by simpa using hk))
  calc
    _ ≤ |p.eval (t k : ℝ) * nodeL n d t k| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem benchmark_le_exterior {n d : ℕ} (hn : 1 < (n : ℝ)) (hd : d < n) :
    (Tch n d).eval (n : ℝ) ≤ exteriorMax n d := by
  apply (exteriorMax_attained hd).2
  refine ⟨Tch n d, natDegree_Tch_le n d, ?_, rfl⟩
  intro z hz
  apply abs_Tch_le_one n d (by linarith)
  have h : (z : ℝ)+1 ≤ n := by exact_mod_cast hz
  exact ⟨by positivity, by linarith⟩

/-- At *every* positive integer resonance the actual finite exterior maxima
converge to the continuous Chebyshev value along every critical degree sequence. -/
theorem CriticalSequence.exterior_at_resonance {n d : ℕ → ℕ} {γ : ℝ}
    (h : CriticalSequence n d γ) {m : ℕ} (hm : (π/(2*γ))^2 = m) :
    Tendsto (fun i => exteriorMax (n i) (d i)) atTop (𝓝 (Real.cosh (2*γ))) := by
  have hmpos : 0 < (m : ℝ) := hm ▸ sq_pos_of_pos (div_pos pi_pos (by linarith [h.positive]))
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hmpos)
  have hnodes := h.node_limit 1
  simp only [Nat.cast_one, one_pow, mul_one, hm] at hnodes
  apply tendsto_order.2
  constructor
  · intro x hx
    filter_upwards [h.benchmark.eventually_const_lt hx, h.sizes.eventually_gt_atTop 1,
      h.degrees_lt] with i hi hn hd
    exact hi.trans_le (benchmark_le_exterior (by exact_mod_cast hn) hd)
  · intro x hx
    let A := Real.cosh (2*γ)
    let e := (x-A)/(2*x)
    have hA : 0 < A := Real.cosh_pos _
    have hx' : A < x := hx
    have hx0 : 0 < x := hA.trans hx'
    have he : 0 < e := div_pos (sub_pos.mpr hx') (by positivity)
    have hex : e*x = (x-A)/2 := by dsimp [e]; field_simp
    have he1 : e < 1 := by nlinarith
    have hh : A < (1-e)*x := by linarith
    filter_upwards [h.resonant_phase hm he, h.benchmark.eventually_lt_const hh,
      hnodes.eventually_const_lt (show (1:ℝ)/2 < m by linarith), h.degrees_lt,
      h.sizes.eventually_gt_atTop 1, h.degrees.eventually_ge_atTop 3] with i heta hT hs hd hn hdeg
    have hn' : (1 : ℝ) < n i := by exact_mod_cast hn
    let t := tNode (n i) (d i)
    have adj := rounded_adjacent hn' hdeg hs
    have htn : ∀ k ≤ d i, t k < n i := fun k _ => tNode_lt _ _ k (by linarith)
      (sNode_nonneg _ _ (by linarith) k) (sNode_le _ _ (by linarith) k)
    have hid := rounding_identity (n i) (d i) adj htn
    have hsum : ∑ k ∈ range (d i + 1), etaK (n i) (d i) t k * |nodeL (n i) (d i) t k| ≤
        e * BP (n i) (nodesP (d i) t) := by
      rw [BP_eq_sum_abs_nodeL adj, mul_sum]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (heta k (by simpa using hk)) (abs_nonneg _)
    have hmass : BP (n i) (nodesP (d i) t) < x := by
      apply (mul_lt_mul_iff_right₀ (sub_pos.mpr he1)).mp
      change BP (n i) (nodesP (d i) t) = _ at hid
      linarith
    exact (exterior_le_mass hd adj htn).trans_lt hmass

/-- The sign-valued finite OR minimax error tends to `sech² γ` at resonance. -/
theorem CriticalSequence.orError_at_resonance {n d : ℕ → ℕ} {γ : ℝ}
    (h : CriticalSequence n d γ) {m : ℕ} (hm : (π/(2*γ))^2 = m) :
    Tendsto (fun i => orMinimaxError (n i) (d i)) atTop (𝓝 (1 / Real.cosh γ ^ 2)) := by
  have ht := tendsto_orError_of_exterior h.degrees_lt (h.exterior_at_resonance hm)
  convert ht using 2
  rw [Real.cosh_two_mul]
  field_simp [ne_of_gt (Real.cosh_pos γ)]
  nlinarith [Real.cosh_sq γ]

end

end ApproxDegOr.Scaling
