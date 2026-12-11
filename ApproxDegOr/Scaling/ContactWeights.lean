import ApproxDegOr.Scaling.QuadraticIdeal

/-! Rounding is asymptotically invisible in high-index weights near an
integer spacing if the fixed coordinates stabilize at the integral grid. -/
namespace ApproxDegOr.Scaling
open Real Filter Finset Topology
noncomputable section

private def num (v : ℝ) (r : ℕ → ℕ) (k : ℕ) :=
  |Real.log (1+(r k:ℝ))-Real.log (1+v*(k:ℝ)^2)|
def numeratorDeviation (v : ℝ) (r : ℕ → ℕ) := ∑' k, num v r k
private def den (j : ℕ) (z : ℤ) : ℝ := 6/(|(z:ℝ)| * max |(z:ℝ)| (j:ℝ))
def denominatorDeviation (j : ℕ) := ∑' z : ℤ, den j z

private theorem num_le {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) (k : ℕ) :
    num v r k ≤ 1/(k:ℝ)^2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [num,hr.zero]
  have hx : 0 < (k:ℝ)^2 := by positivity
  have he := (abs_lt.mp (hr k)).1
  have hb := le_mul_of_one_le_left hx.le hv.le
  have hd : |(1+(r k:ℝ))-(1+v*(k:ℝ)^2)| ≤ 1 := by simpa using (hr k).le
  exact log_gap (by positivity) (by have := zero_lt_one.trans hv; positivity) hx (by linarith) (by linarith) hd

private theorem num_summable {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) :
    Summable (num v r) :=
  hasSum_zeta_two.summable.of_nonneg_of_le (fun _ => abs_nonneg _) (num_le hv hr)

private theorem den_le (j : ℕ) (z : ℤ) : den j z ≤ 6*(1/(z:ℝ)^2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [den]
  have hp := abs_pos.mpr (show (z:ℝ) ≠ 0 by exact_mod_cast hz)
  rw [den,show 6*(1/(z:ℝ)^2) = 6/(|(z:ℝ)| * |(z:ℝ)|) by rw [← sq_abs (z:ℝ),sq]; ring]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hp hp)
  exact mul_le_mul_of_nonneg_left (le_max_left ..) hp.le

private theorem den_majorant : Summable (fun z : ℤ => 6*(1/(z:ℝ)^2)) := by
  apply Summable.mul_left
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hasSum_zeta_two.summable

private theorem den_nonneg (j : ℕ) (z : ℤ) : 0 ≤ den j z := by
  dsimp [den]; exact div_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left ..)))

private theorem den_summable (j : ℕ) : Summable (den j) := den_majorant.of_nonneg_of_le (den_nonneg j) (den_le j)

theorem denominatorDeviation_limit : Tendsto denominatorDeviation atTop (𝓝 0) := by
  have hl (z : ℤ) : Tendsto (fun j : ℕ => den j z) atTop (𝓝 0) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [den]
    · have hp := abs_pos.mpr (show (z:ℝ) ≠ 0 by exact_mod_cast hz)
      have hh : Tendsto (fun j : ℕ => (6/|(z:ℝ)|)/(j:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      apply hh.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |(z:ℝ)|] with j hj
      simp [den,max_eq_right hj,div_div]
  have hh := tendsto_tsum_of_dominated_convergence den_majorant hl (Eventually.of_forall fun j z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (den_nonneg j z)]; exact den_le j z)
  change Tendsto (fun j => ∑' z, den j z) atTop (𝓝 0)
  simpa using hh

theorem numeratorDeviation_limit {v : ℕ → ℝ} {m : ℕ} {r : ℕ → ℕ → ℕ}
    (hv : ∀ i, 1 < v i) (hr : ∀ i, QuadraticRounding (v i) (r i))
    (hl : Tendsto v atTop (𝓝 (m:ℝ))) (hst : ∀ k, ∀ᶠ i in atTop, r i k = m*k^2) :
    Tendsto (fun i => numeratorDeviation (v i) (r i)) atTop (𝓝 0) := by
  have hc (k : ℕ) : Tendsto (fun i => num (v i) (r i) k) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (hl.mul_const ((k:ℝ)^2))
    have hh := (tendsto_const_nhds (x := Real.log (1+(m:ℝ)*(k:ℝ)^2))).sub (h.log (by positivity))
    simpa using (hh.abs.congr' ((hst k).mono (fun i hi => by simp [num,hi])))
  have hh := tendsto_tsum_of_dominated_convergence hasSum_zeta_two.summable hc (Eventually.of_forall fun i k => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ num (v i) (r i) k from abs_nonneg _)]; exact num_le (hv i) (hr i) k)
  simpa [numeratorDeviation] using hh

private theorem den_difference {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {k j : ℕ} (hne : k ≠ j) :
    abs (Real.log |(r k:ℝ)-r j|-Real.log |idealQuad v k-idealQuad v j|) ≤ den j ((k:ℤ)-j) := by
  have hv0 := zero_lt_one.trans hv
  let x := |(k:ℝ)-j|
  have hx : 0 < x := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  let y := max x (j:ℝ)
  have hy : 0 < y := hx.trans_le (le_max_left ..)
  have hyb : y ≤ (k:ℝ)+j := by
    apply max_le
    · change |(k:ℝ)-j| ≤ (k:ℝ)+j
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) j]
    · linarith [Nat.cast_nonneg (α := ℝ) k]
  have hid : |idealQuad v k-idealQuad v j| = v*(x*((k:ℝ)+j)) := by
    dsimp [idealQuad,x]; rw [← mul_sub,abs_mul,abs_of_pos hv0,sq_sub_sq,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+j)]; ring
  have hlow : x*y ≤ |idealQuad v k-idealQuad v j| := by
    rw [hid]
    exact (mul_le_mul_of_nonneg_left hyb hx.le).trans (le_mul_of_one_le_left (by positivity) hv.le)
  have hdr : 1 ≤ |(r k:ℝ)-r j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : (r k:ℝ)+1 ≤ r j := by exact_mod_cast hr.strictMono hv h
      rw [abs_of_neg (by linarith)]; linarith
    · have hh : (r j:ℝ)+1 ≤ r k := by exact_mod_cast hr.strictMono hv h
      rw [abs_of_pos (by linarith)]; linarith
  have hd : abs (|(r k:ℝ)-r j|-|idealQuad v k-idealQuad v j|) ≤ 2 := by
    apply (abs_abs_sub_abs_le_abs_sub ..).trans
    rw [show (r k:ℝ)-r j-(idealQuad v k-idealQuad v j) =
        ((r k:ℝ)-v*(k:ℝ)^2)-((r j:ℝ)-v*(j:ℝ)^2) by dsimp [idealQuad]; ring]
    exact (abs_sub ..).trans (by linarith [(hr k).le,(hr j).le])
  have h0 := mul_pos hx hy
  have hh := log_gap (by linarith : 0 < |(r k:ℝ)-r j|) (h0.trans_le hlow)
    (by positivity : 0 < x*y/3) (by linarith [(abs_le.mp hd).1]) (by linarith) hd
  apply hh.trans_eq
  dsimp [den,y,x]; push_cast; ring

/-- A uniform comparison with the ideal quadratic weight in which the
numerator error depends on the support and the denominator error tends to
zero with the index. -/
theorem contact_weight_bounds {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {j : ℕ} (hj : 0 < j) :
    let B := numeratorDeviation v r+denominatorDeviation j
    let W := 2*(Real.sinh (π/√v)/(π/√v))/(1+v*(j:ℝ)^2)
    W*Real.exp (-B) ≤ infiniteWeight r j ∧ infiniteWeight r j ≤ W*Real.exp B := by
  have hv0 := zero_lt_one.trans hv
  let b := idealQuad v
  let z := fun k => (r k:ℝ)
  let B := numeratorDeviation v r+denominatorDeviation j
  have hmul (J : ℕ) : partialWeight b J j*Real.exp (-B) ≤ partialWeight z J j ∧
      partialWeight z J j ≤ partialWeight b J j*Real.exp B := by
    let s := (range (J+1)).erase j
    let f := fun (a : ℕ → ℝ) k => (1+a k)/|a k-a j|
    have injb : StrictMono b := by
      intro k l h; dsimp [b,idealQuad]; gcongr
    have hp (a : ℕ → ℝ) (ha : Function.Injective a) (hn : ∀ k, 0 ≤ a k) (k : ℕ) (hk : k ∈ s) :
        0 < f a k := div_pos (by linarith [hn k]) (abs_pos.mpr (sub_ne_zero.mpr (ha.ne (mem_erase.mp hk).1)))
    have hz : Function.Injective z := by intro k l he; dsimp [z] at he; exact (hr.strictMono hv).injective (by exact_mod_cast he)
    have hposb := hp b injb.injective (fun k => by dsimp [b,idealQuad]; positivity)
    have hposz := hp z hz (fun k => Nat.cast_nonneg _)
    have hlog (k : ℕ) (hk : k ∈ s) : |Real.log (f z k)-Real.log (f b k)| ≤
        num v r k + den j ((k:ℤ)-j) := by
      have hne := (mem_erase.mp hk).1
      dsimp [f]
      rw [Real.log_div (by dsimp [z]; positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hne))),
        Real.log_div (by dsimp [b,idealQuad]; positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr (injb.injective.ne hne)))]
      rw [show Real.log (1+z k)-Real.log |z k-z j|-(Real.log (1+b k)-Real.log |b k-b j|) =
          (Real.log (1+z k)-Real.log (1+b k))-(Real.log |z k-z j|-Real.log |b k-b j|) by ring]
      exact (abs_sub ..).trans (add_le_add (le_refl _) (den_difference hv hr hne))
    have hshift : Function.Injective (fun k : ℕ => (k:ℤ)-j) := by intro a b he; dsimp at he; omega
    have hsum := (den_summable j).sum_le_tsum (s.image fun k : ℕ => (k:ℤ)-j) (fun k _ => den_nonneg j k)
    rw [sum_image (fun i _ k _ h => hshift h)] at hsum
    have hcomp : |Real.log (partialWeight z J j)-Real.log (partialWeight b J j)| ≤ B := by
      change |Real.log (∏ k ∈ s, f z k)-Real.log (∏ k ∈ s, f b k)| ≤ _
      rw [Real.log_prod (fun k hk => (hposz k hk).ne'),Real.log_prod (fun k hk => (hposb k hk).ne'),← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hlog).trans ?_)
      rw [sum_add_distrib]
      exact add_le_add ((num_summable hv hr).sum_le_tsum s (fun k _ => abs_nonneg _)) hsum
    have hpz : 0 < partialWeight z J j := prod_pos hposz
    have hpb : 0 < partialWeight b J j := prod_pos hposb
    constructor
    · rw [← Real.exp_log hpb,← Real.exp_add,← Real.exp_log hpz,Real.exp_le_exp]
      linarith [(abs_le.mp hcomp).1]
    · rw [← Real.exp_log hpz,← Real.exp_log hpb,← Real.exp_add,Real.exp_le_exp]
      linarith [(abs_le.mp hcomp).2]
  exact ⟨le_of_tendsto_of_tendsto ((ideal_quad_limit hv0 hj).mul_const _) (hr.weight_limit hv j)
      (Eventually.of_forall fun J => (hmul J).1),
    le_of_tendsto_of_tendsto (hr.weight_limit hv j) ((ideal_quad_limit hv0 hj).mul_const _)
      (Eventually.of_forall fun J => (hmul J).2)⟩

end
end ApproxDegOr.Scaling
