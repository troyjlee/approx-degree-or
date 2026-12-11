import ApproxDegOr.Scaling.QuadraticIdeal
import ApproxDegOr.Scaling.PhaseEstimate

/-! Finite truncations of the separated arithmetic extremum. Both the sum
and the products stop at the same endpoint. -/

namespace ApproxDegOr.Scaling
open Real Filter Finset Set Topology
noncomputable section

def nearestQuadratic (v : ℝ) (j : ℕ) : ℕ := (round (v*(j:ℝ)^2)).toNat

theorem nearestQuadratic_cast {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    (nearestQuadratic v j : ℝ) = (round (v*(j:ℝ)^2) : ℤ) := by
  have hnn : 0 ≤ round (v*(j:ℝ)^2) := by rw [round_eq]; apply Int.le_floor.mpr; push_cast; positivity
  unfold nearestQuadratic
  exact_mod_cast Int.toNat_of_nonneg hnn

theorem nearestQuadratic_rounding {v : ℝ} (hv : 0 ≤ v) : QuadraticRounding v (nearestQuadratic v) := by
  intro j
  rw [nearestQuadratic_cast hv,abs_sub_comm]
  exact (abs_sub_round _).trans_lt (by norm_num)

theorem phase_minimum_spacing {v : ℝ} (hv : 1 < v) :
    IsLeast {x : ℝ | ∃ r : ℕ → ℕ, QuadraticRounding v r ∧
      (∑' j, phaseLoss (π/√v) r j * infiniteWeight r j) = x} (entireMax (π/√v)-Real.cosh (π/√v)) := by
  have hv0 := zero_lt_one.trans hv
  let γ := π/(2*√v)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hτ : 2*γ = π/√v := by dsimp [γ]; ring
  have he : (π/(2*γ))^2 = v := by rw [hτ,div_div_eq_mul_div, mul_comm π, mul_div_cancel_right₀ _ Real.pi_ne_zero,Real.sq_sqrt hv0.le]
  have hh := separated_phase_minimum hγ (he ▸ hv)
  rw [he,hτ] at hh
  exact hh

def truncationCost (v : ℝ) (r : ℕ → ℕ) (J : ℕ) : ℝ :=
  ∑ j ∈ range (J+1), phaseLoss (π/√v) r j * partialWeight (fun k => (r k:ℝ)) J j

def truncationValue (v : ℝ) (J : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ r : ℕ → ℕ, QuadraticRounding v r ∧ truncationCost v r J = x}

theorem truncationCost_nonneg (v : ℝ) (r : ℕ → ℕ) (J : ℕ) : 0 ≤ truncationCost v r J := by
  exact sum_nonneg (fun j _ => mul_nonneg (phaseLoss_bounds ..).1 (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) j))

theorem partialWeight_increases {r : ℕ → ℕ} (hr : StrictMono r) {J j : ℕ} (hj : j ≤ J) :
    partialWeight (fun k => (r k:ℝ)) J j ≤ partialWeight (fun k => (r k:ℝ)) (J+1) j := by
  have hneq : J+1 ≠ j := by omega
  have he : (range (J+1+1)).erase j = insert (J+1) ((range (J+1)).erase j) := by
    rw [range_add_one,erase_insert_of_ne hneq]
  change _ ≤ ∏ k ∈ (range (J+1+1)).erase j, (1+(r k:ℝ))/|(r k:ℝ)-r j|
  rw [he,prod_insert (by simp)]
  have hp : (r j:ℝ) < r (J+1) := by exact_mod_cast hr (show j < J+1 by omega)
  have hfac : 1 ≤ (1+(r (J+1):ℝ))/|(r (J+1):ℝ)-r j| := by
    rw [abs_of_pos (sub_pos.mpr hp),le_div_iff₀ (sub_pos.mpr hp)]; linarith [Nat.cast_nonneg (α := ℝ) (r j)]
  exact le_mul_of_one_le_left (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) _) hfac

theorem truncationCost_mono {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) :
    Monotone (truncationCost v r) := by
  apply monotone_nat_of_le_succ
  intro J
  change _ ≤ ∑ j ∈ range (J+1+1), _
  rw [sum_range_succ]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (phaseLoss_bounds ..).1 (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) _))
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (partialWeight_increases (hr.strictMono hv) (by simpa using hj)) (phaseLoss_bounds ..).1

private theorem truncation_bdd (v : ℝ) (J : ℕ) :
    BddBelow {x : ℝ | ∃ r, QuadraticRounding v r ∧ truncationCost v r J = x} :=
  ⟨0,fun _ ⟨r,_,hx⟩ => hx ▸ truncationCost_nonneg v r J⟩

theorem truncationValue_le {v : ℝ} {r : ℕ → ℕ} (hr : QuadraticRounding v r) (J : ℕ) :
    truncationValue v J ≤ truncationCost v r J :=
  csInf_le (truncation_bdd v J) ⟨r,hr,rfl⟩

theorem truncationValue_mono {v : ℝ} (hv : 1 < v) : Monotone (truncationValue v) := by
  intro a b hab
  change _ ≤ sInf {x : ℝ | ∃ r, QuadraticRounding v r ∧ truncationCost v r b = x}
  have hne : {x : ℝ | ∃ r, QuadraticRounding v r ∧ truncationCost v r b = x}.Nonempty :=
    ⟨_,nearestQuadratic v,nearestQuadratic_rounding (zero_lt_one.trans hv).le,rfl⟩
  apply le_csInf hne
  rintro _ ⟨r,hr,rfl⟩
  exact (truncationValue_le hr a).trans (truncationCost_mono hv hr hab)

theorem inverse_square_tail {m : ℕ} (hm : 0 < m) :
    (∑' n : ℕ, 1/((n:ℝ)+m+1)^2) ≤ 1/(m:ℝ) := by
  have hcut (J : ℕ) : ∑ k ∈ range J, 1/((k:ℝ)+m+1)^2 ≤ 1/(m:ℝ)-1/((J:ℝ)+m) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ,Nat.cast_succ]
      let x := (J:ℝ)+m
      have hx : 0 < x := by dsimp [x]; positivity
      have hx1 : 0 < x+1 := by linarith
      have hterm : 1/(x+1)^2 ≤ 1/x-1/(x+1) := by
        field_simp [hx.ne',hx1.ne']
        nlinarith
      change _ + 1/(x+1)^2 ≤ _
      rw [show (J:ℝ)+1+m = x+1 by dsimp [x]; ring]
      change _ ≤ 1/(m:ℝ)-1/x at ih
      linarith
  exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) (fun J =>
    (hcut J).trans (sub_le_self _ (by positivity)))

private theorem truncated_log {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {J j : ℕ} (hj : j ≤ J) :
    partialWeight (fun k => (r k:ℝ)) J j = Real.exp (∑ k ∈ range (J+1), logFactor r j k) := by
  let S := (range (J+1)).erase j
  have hp (k : ℕ) (hk : k ∈ S) : 0 < (1+(r k:ℝ))/|(r k:ℝ)-r j| := by
    have hne : r k ≠ r j := (hr.strictMono hv).injective.ne (mem_erase.mp hk).1
    exact div_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne)))
  change (∏ k ∈ S, (1+(r k:ℝ))/|(r k:ℝ)-r j|) = _
  rw [← Real.exp_log (prod_pos hp),Real.log_prod (fun k hk => (hp k hk).ne')]
  congr 1
  have hz : logFactor r j j = 0 := by simp [logFactor]
  rw [← sum_erase_add _ _ (show j ∈ range (J+1) by simpa using hj),hz,add_zero]
  apply sum_congr rfl
  intro k hk
  rw [logFactor,if_neg (mem_erase.mp hk).1]

private theorem weight_deficit {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {j m : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    infiniteWeight r j - partialWeight (fun k => (r k:ℝ)) (2*m) j ≤
      infiniteWeight r j * (3*(1+(r j:ℝ))/v) / (m:ℝ) := by
  let h := fun k => logFactor r j k
  let tail := ∑' k : ℕ, h (k+(2*m+1))
  have hs := hr.log_summable hv j
  have htail : tail ≤ 3*(1+(r j:ℝ))/v/(m:ℝ) := by
    have hshift : Summable (fun k : ℕ => 1/((k:ℝ)+m+1)^2) := by
      simpa [Nat.cast_add,add_assoc,add_left_comm,add_comm] using
        (summable_nat_add_iff (m+1)).2 hasSum_zeta_two.summable
    have hdom (k : ℕ) : h (k+(2*m+1)) ≤ (3*(1+(r j:ℝ))/v)*(1/((k:ℝ)+m+1)^2) := by
      have hk : j < k+(2*m+1) := by omega
      have hc := tail_log (by linarith : 0 < v/3) hk (hr.gap hv hk)
      apply (le_abs_self _).trans
      rw [← Real.norm_eq_abs]
      apply hc.trans
      rw [show (1+(r j:ℝ))/(v/3) = 3*(1+(r j:ℝ))/v by ring]
      apply mul_le_mul_of_nonneg_left _ (by have := zero_lt_one.trans hv; positivity)
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [show (j:ℝ) ≤ m by exact_mod_cast hj]
    apply (((summable_nat_add_iff (2*m+1)).2 hs).tsum_le_tsum hdom (hshift.mul_left _)).trans
    rw [tsum_mul_left,div_eq_mul_one_div (3*(1+(r j:ℝ))/v)]
    exact mul_le_mul_of_nonneg_left (inverse_square_tail hm) (by have := zero_lt_one.trans hv; positivity)
  have hid := hs.sum_add_tsum_nat_add (2*m+1)
  change (∑ k ∈ range (2*m+1), h k)+tail = _ at hid
  have hw : partialWeight (fun k => (r k:ℝ)) (2*m) j = infiniteWeight r j*Real.exp (-tail) := by
    rw [truncated_log hv hr (by omega),infiniteWeight,← Real.exp_add,← hid]
    congr 1; ring
  have hpos : 0 ≤ infiniteWeight r j := (Real.exp_pos _).le
  rw [hw,← mul_one_sub,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hpos
  have hlin : 1-Real.exp (-tail) ≤ tail := by linarith [Real.add_one_le_exp (-tail)]
  exact hlin.trans htail

private theorem uniform_envelope {v : ℝ} (hv : 1 < v) :
    ∃ B > 0, ∀ {r : ℕ → ℕ}, QuadraticRounding v r → ∀ j : ℕ, 0 < j →
      infiniteWeight r j ≤ B/(j:ℝ)^2 ∧ phaseLoss (π/√v) r j ≤ B/(j:ℝ)^2 := by
  obtain ⟨A,_,hA⟩ := quadratic_weight_bounds
  let H := 2*(Real.sinh (π/√v)/(π/√v))*Real.exp (A/v)
  let L := π^2/(8*v^2)*(1+(3+π^2/12))
  have hv0 := zero_lt_one.trans hv
  have hτ : 0 < π/√v := by positivity
  have hbase : 0 ≤ Real.sinh (π/√v)/(π/√v) := div_nonneg (Real.sinh_nonneg_iff.2 hτ.le) hτ.le
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨max H L+1,by linarith [le_max_left H L],?_⟩
  intro r hr j hj
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjs : 1 ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-1)]
  have hA' := (hA hv hr j hj).2
  obtain ⟨q,hq,he,herr⟩ := hr.phase_factor hv hj
  have hd : 1 ≤ v*(j:ℝ)^2 := one_le_mul_of_one_le_of_one_le hv.le hjs
  have he2 : ((r j:ℝ)-v*(j:ℝ)^2)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hr j).le
  have hq1 : q ≤ 1+(3+π^2/12) := by
    have hh := div_le_self (by positivity : 0 ≤ 3+π^2/12) hd
    linarith [(abs_le.mp herr).2]
  constructor
  · apply hA'.trans
    rw [div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_left hH (by positivity : 0 < (j:ℝ)^2) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (sq_nonneg (j:ℝ))])).trans
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change H ≤ max H L+1
    linarith [le_max_left H L]
  · rw [he,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (by positivity)]
    calc
      _ ≤ (π^2/(8*v^2)*1)*(1+(3+π^2/12)) := by gcongr
      _ ≤ _ := by rw [mul_one]; change L ≤ max H L+1; linarith [le_max_right H L]

private theorem partial_le_full {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {J j : ℕ} (hj : j ≤ J) : partialWeight (fun k => (r k:ℝ)) J j ≤ infiniteWeight r j := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hr.weight_limit hv j)
  filter_upwards [eventually_ge_atTop J] with d hd
  induction d,hd using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih => exact ih.trans (partialWeight_increases (hr.strictMono hv) (hj.trans hd))

private theorem cost_series {v : ℝ} {B : ℝ} (hB : 0 < B) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    (hW : ∀ j : ℕ, 0 < j → infiniteWeight r j ≤ B/(j:ℝ)^2) :
    Summable (fun j => phaseLoss (π/√v) r j * infiniteWeight r j) := by
  apply Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left (2*B))
  intro j
  have hn : 0 ≤ phaseLoss (π/√v) r j*infiniteWeight r j :=
    mul_nonneg (phaseLoss_bounds ..).1 (Real.exp_pos _).le
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [phaseLoss,hr.zero]
  · have h := mul_le_mul (phaseLoss_bounds (π/√v) r j).2 (hW j hj) (Real.exp_pos _).le (by norm_num)
    exact h.trans_eq (by ring)

theorem phase_series_summable {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) :
    Summable (fun j => phaseLoss (π/√v) r j*infiniteWeight r j) := by
  obtain ⟨B,hB,hbound⟩ := uniform_envelope hv
  exact cost_series hB hr (fun j hj => (hbound hr j hj).1)

private theorem truncation_tail {v : ℝ} (hv : 1 < v) :
    ∃ C > 0, ∀ {r : ℕ → ℕ}, QuadraticRounding v r → ∀ {m : ℕ}, 0 < m →
      0 ≤ (∑' j, phaseLoss (π/√v) r j*infiniteWeight r j)-truncationCost v r (2*m) ∧
      (∑' j, phaseLoss (π/√v) r j*infiniteWeight r j)-truncationCost v r (2*m) ≤ C/m := by
  obtain ⟨B,hB,hbound⟩ := uniform_envelope hv
  let A := 3*B*(2+v)/v
  let Z := ∑' k : ℕ, 1/(k:ℝ)^2
  have hv0 := zero_lt_one.trans hv
  have hA : 0 < A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := tsum_nonneg (fun _ => by positivity)
  refine ⟨A*B*Z+2*B,by positivity,?_⟩
  intro r hr m hm
  let E := phaseLoss (π/√v) r
  let W := infiniteWeight r
  let w := fun j => partialWeight (fun k => (r k:ℝ)) (2*m) j
  have hE (j : ℕ) : 0 ≤ E j := (phaseLoss_bounds ..).1
  have hW (j : ℕ) : 0 ≤ W j := (Real.exp_pos _).le
  have hs := cost_series hB hr (fun j hj => (hbound hr j hj).1)
  have hh (j : ℕ) (hj : j ≤ m) : E j*W j ≤ E j*w j + (A*B/m)*(1/(j:ℝ)^2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [E,phaseLoss,hr.zero]
    · have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj0
      have hjs : 1 ≤ (j:ℝ)^2 := by nlinarith [sq_nonneg ((j:ℝ)-1)]
      have hrj : (1+(r j:ℝ)) ≤ (2+v)*(j:ℝ)^2 := by linarith [(abs_lt.mp (hr j)).2]
      have hpr := mul_le_mul (hbound hr j hj0).1 hrj (by positivity) (by positivity : 0 ≤ B/(j:ℝ)^2)
      have hprod : W j*(1+(r j:ℝ)) ≤ B*(2+v) := by
        apply hpr.trans_eq
        field_simp
      have hd := weight_deficit hv hr hm hj
      have hdef : W j-w j ≤ A/m := by
        apply hd.trans
        dsimp only [A,W,w]
        rw [div_le_div_iff_of_pos_right (by positivity),← mul_div_assoc,div_le_div_iff_of_pos_right hv0]
        change _ ≤ _
        linarith [show infiniteWeight r j*(3*(1+(r j:ℝ))) = 3*(W j*(1+(r j:ℝ))) by dsimp [W]; ring]
      have hu := (mul_le_mul_of_nonneg_left hdef (hE j)).trans
        (mul_le_mul_of_nonneg_right (hbound hr j hj0).2 (by positivity))
      have he : (B/(j:ℝ)^2)*(A/m) = (A*B/m)*(1/(j:ℝ)^2) := by ring
      nlinarith [he]
  have hhead := sum_le_sum (s := range (m+1)) (fun j hj => hh j (by simpa using hj))
  rw [sum_add_distrib,← mul_sum] at hhead
  have hz : (∑ k ∈ range (m+1), 1/(k:ℝ)^2) ≤ Z :=
    hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hwpart : (∑ j ∈ range (m+1), E j*w j) ≤ truncationCost v r (2*m) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ =>
      mul_nonneg (hE j) (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) _)
  have htaildom (k : ℕ) : E (k+(m+1))*W (k+(m+1)) ≤ 2*B*(1/((k:ℝ)+m+1)^2) := by
    have hc := mul_le_mul (phaseLoss_bounds (π/√v) r (k+(m+1))).2
      (hbound hr (k+(m+1)) (by omega)).1 (hW _) (by norm_num : (0:ℝ) ≤ 2)
    apply hc.trans_eq; push_cast; ring
  have hshift := ((summable_nat_add_iff (m+1)).2 hasSum_zeta_two.summable).mul_left (2*B)
  have hcmp := ((summable_nat_add_iff (m+1)).2 hs).tsum_le_tsum htaildom
    (by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hshift)
  rw [tsum_mul_left] at hcmp
  have hcut := hs.sum_add_tsum_nat_add (m+1)
  have hi : truncationCost v r (2*m) ≤ ∑' j, E j*W j := by
    apply le_trans _ (hs.sum_le_tsum (range (2*m+1)) (fun j _ => mul_nonneg (hE j) (hW j)))
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (partial_le_full hv hr (by simpa using hj)) (hE j)
  refine ⟨sub_nonneg.mpr hi,?_⟩
  change (∑ j ∈ range (m+1), E j*W j)+(∑' k, E (k+(m+1))*W (k+(m+1))) = ∑' j, E j*W j at hcut
  change (∑' k, E (k+(m+1))*W (k+(m+1))) ≤ _ at hcmp
  change (∑' j, E j*W j)-truncationCost v r (2*m) ≤ _
  rw [add_div]
  have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ A*B/(m:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (inverse_square_tail hm) (show 0 ≤ 2*B by positivity)
  linarith [show A*B/(m:ℝ)*Z = A*B*Z/m by ring,show 2*B*(1/(m:ℝ)) = 2*B/m by ring]

/-- Finite minima increase to the exact correction with error O(1/J). -/
theorem truncation_rate {v : ℝ} (hv : 1 < v) :
    ∃ C > 0, ∀ J : ℕ, 2 ≤ J →
      0 ≤ (entireMax (π/√v)-Real.cosh (π/√v))-truncationValue v J ∧
      (entireMax (π/√v)-Real.cosh (π/√v))-truncationValue v J ≤ C/J := by
  obtain ⟨C,hC,hb⟩ := truncation_tail hv
  have hmin := phase_minimum_spacing hv
  obtain ⟨r,hr,he⟩ := hmin.1
  refine ⟨3*C,by positivity,?_⟩
  intro J hJ
  have hm : 0 < J/2 := by omega
  have hle : truncationValue v J ≤ entireMax (π/√v)-Real.cosh (π/√v) := by
    rw [← he]
    apply (truncationValue_le hr J).trans
    exact ((truncationCost_mono hv hr) (show J ≤ 2*J by omega)).trans
      (sub_nonneg.mp (hb hr (show 0 < J by omega)).1)
  refine ⟨sub_nonneg.mpr hle,?_⟩
  have hne : {x : ℝ | ∃ z, QuadraticRounding v z ∧ truncationCost v z J = x}.Nonempty := ⟨_,r,hr,rfl⟩
  suffices hh : entireMax (π/√v)-Real.cosh (π/√v) - 3*C/J ≤ truncationValue v J by linarith
  apply le_csInf hne
  rintro _ ⟨z,hz,rfl⟩
  have h₁ := hmin.2 ⟨z,hz,rfl⟩
  have h₂ := (hb hz hm).2
  have h₃ := truncationCost_mono hv hz (show 2*(J/2) ≤ J by omega)
  have h₄ : C/((J/2:ℕ):ℝ) ≤ 3*C/J := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (J:ℝ) ≤ 3*((J/2:ℕ):ℝ) := by exact_mod_cast (by omega : J ≤ 3*(J/2))
    nlinarith [mul_le_mul_of_nonneg_left hh hC.le]
  linarith

private theorem truncationCost_congr (v : ℝ) {r z : ℕ → ℕ} {J : ℕ} (h : ∀ j ≤ J, r j = z j) :
    truncationCost v r J = truncationCost v z J := by
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ J := by simpa using hj
  have he : phaseLoss (π/√v) r j = phaseLoss (π/√v) z j := by simp [phaseLoss,h j hj']
  rw [he]
  congr 1
  apply prod_congr rfl
  intro k hk
  have hk' : k ≤ J := by simpa using (mem_erase.mp hk).2
  simp only [h k hk',h j hj']

/-- The infimum defining the truncation is attained because its costs depend
only on the finite prefix of the rounded nodes. -/
theorem truncation_attained {v : ℝ} (hv : 1 < v) (J : ℕ) :
    ∃ r : ℕ → ℕ, QuadraticRounding v r ∧ truncationCost v r J = truncationValue v J := by
  classical
  let B := ⌈v*(J:ℝ)^2+1⌉₊+1
  let S := {x : ℝ | ∃ r, QuadraticRounding v r ∧ truncationCost v r J = x}
  let decode := fun (f : Fin (J+1) → Fin B) (j : ℕ) => if h : j < J+1 then (f ⟨j,h⟩ : ℕ) else 0
  have hf : S.Finite := by
    apply (Set.finite_range (fun f => truncationCost v (decode f) J)).subset
    rintro _ ⟨r,hr,rfl⟩
    have hb (j : Fin (J+1)) : r j < B := by
      have hj : (j:ℕ) ≤ J := by have := j.isLt; omega
      have hsq : ((j:ℕ):ℝ)^2 ≤ (J:ℝ)^2 := by gcongr
      have hlt := (abs_lt.mp (hr j)).2
      have hh : (r j:ℝ) ≤ v*(J:ℝ)^2+1 := by linarith [mul_le_mul_of_nonneg_left hsq (zero_lt_one.trans hv).le]
      have hnat : r j ≤ ⌈v*(J:ℝ)^2+1⌉₊ := by exact_mod_cast hh.trans (Nat.le_ceil _)
      exact Nat.lt_succ_of_le hnat
    let f := fun j : Fin (J+1) => (⟨r j,hb j⟩ : Fin B)
    exact ⟨f,truncationCost_congr v (fun j hj => by simp only [decode,dif_pos (show j < J+1 by omega),f])⟩
  have hn : S.Nonempty := ⟨_,nearestQuadratic v,nearestQuadratic_rounding (zero_lt_one.trans hv).le,rfl⟩
  have hn' : hf.toFinset.Nonempty := by simpa using hn
  obtain ⟨x,hx,hmin⟩ := hf.toFinset.exists_min_image id hn'
  have hx' : x ∈ S := by simpa using hx
  obtain ⟨r,hr,he⟩ := hx'
  refine ⟨r,hr,he.trans (le_antisymm ?_ ((truncationValue_le hr J).trans_eq he))⟩
  exact le_csInf hn (fun y hy => hmin _ (hf.mem_toFinset.mpr (show y ∈ S from hy)))

theorem truncation_limit {v : ℝ} (hv : 1 < v) :
    Tendsto (truncationValue v) atTop (𝓝 (entireMax (π/√v)-Real.cosh (π/√v))) := by
  obtain ⟨C,_,hC⟩ := truncation_rate hv
  have hzero : Tendsto (fun J : ℕ => C/(J:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let g := entireMax (π/√v)-Real.cosh (π/√v)
  have hlo := (tendsto_const_nhds (x := g)).sub hzero
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with J hJ
    change g-C/(J:ℝ) ≤ truncationValue v J
    dsimp [g]; linarith [(hC J hJ).2]
  · filter_upwards [eventually_ge_atTop 2] with J hJ
    exact sub_nonneg.mp (hC J hJ).1

end
end ApproxDegOr.Scaling
