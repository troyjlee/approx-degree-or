import ApproxDegOr.Scaling.RoundedWeights
import ApproxDegOr.Rounding.Conjecture
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Infinite weights of rounded quadratic supports. Coordinatewise convergence
of finite integer grids, together with a quadratic gap, controls each product. -/

namespace ApproxDegOr.Scaling
open Real Filter Finset Set Topology
noncomputable section

/-- The absolute error is strictly below one exactly for floor/ceiling choices. -/
def QuadraticRounding (v : ℝ) (r : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, |(r j:ℝ)-v*(j:ℝ)^2| < 1

theorem quadraticRounding_iff {v : ℝ} (hv : 0 ≤ v) (r : ℕ → ℕ) :
    QuadraticRounding v r ↔ ∀ j : ℕ, (r j:ℤ) = ⌊v*(j:ℝ)^2⌋ ∨ (r j:ℤ) = ⌈v*(j:ℝ)^2⌉ := by
  constructor
  · intro h j; exact round_of_abs_lt_one (a := (r j:ℤ)) (by exact_mod_cast h j)
  · intro h j
    rcases h j with hj | hj
    · have ht : (r j:ℝ) = (⌊v*(j:ℝ)^2⌋:ℤ) := by exact_mod_cast hj
      rw [ht,abs_lt]
      constructor <;> linarith [Int.floor_le (v*(j:ℝ)^2),Int.lt_floor_add_one (v*(j:ℝ)^2)]
    · have ht : (r j:ℝ) = (⌈v*(j:ℝ)^2⌉:ℤ) := by exact_mod_cast hj
      rw [ht,abs_lt]
      constructor <;> linarith [Int.le_ceil (v*(j:ℝ)^2),Int.ceil_lt_add_one (v*(j:ℝ)^2)]

def logFactor (r : ℕ → ℕ) (j k : ℕ) : ℝ :=
  if k = j then 0 else Real.log ((1+(r k:ℝ))/|(r k:ℝ)-r j|)

def infiniteWeight (r : ℕ → ℕ) (j : ℕ) : ℝ := Real.exp (∑' k, logFactor r j k)

private def cutoffLog (r : ℕ → ℕ) (d j k : ℕ) : ℝ :=
  if k ∈ (Finset.range (d+1)).erase j then logFactor r j k else 0

theorem partialWeight_exp {r : ℕ → ℕ} {d j : ℕ} (hj : j ≤ d)
    (hi : ∀ k ≤ d, k ≠ j → r k ≠ r j) :
    partialWeight (fun k => (r k:ℝ)) d j = Real.exp (∑' k, cutoffLog r d j k) := by
  let s := (Finset.range (d+1)).erase j
  have hpos (k : ℕ) (hk : k ∈ s) : 0 < (1+(r k:ℝ))/|(r k:ℝ)-r j| := by
    have h := mem_erase.mp hk
    exact div_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hi k (by simpa using h.2) h.1)))
  have hsum : (∑' k, cutoffLog r d j k) = ∑ k ∈ s, cutoffLog r d j k :=
    tsum_eq_sum (fun k hk => if_neg hk)
  change (∏ k ∈ s, (1+(r k:ℝ))/|(r k:ℝ)-r j|) = _
  rw [hsum,← Real.exp_log (prod_pos hpos),Real.log_prod (fun k hk => (hpos k hk).ne')]
  congr 1
  apply sum_congr rfl
  intro k hk
  rw [cutoffLog,if_pos hk,logFactor,if_neg (mem_erase.mp hk).1]

theorem tail_log {r : ℕ → ℕ} {j k : ℕ} {c : ℝ} (hc : 0 < c) (hk : j < k)
    (hg : c*((k:ℝ)-j)^2 ≤ (r k:ℝ)-r j) :
    ‖logFactor r j k‖ ≤ ((1+(r j:ℝ))/c) * (1/((k:ℝ)-j)^2) := by
  have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hk.ne' : (k:ℝ) ≠ j))
  have hp := (mul_pos hc hsq).trans_le hg
  have hnum : 1+(r k:ℝ) = ((r k:ℝ)-r j)+(1+r j) := by ring
  have he : (1+(r k:ℝ))/|(r k:ℝ)-r j| = 1+(1+(r j:ℝ))/((r k:ℝ)-r j) := by
    rw [abs_of_pos hp,hnum,add_div,div_self hp.ne']
  have ha : 0 ≤ (1+(r j:ℝ))/((r k:ℝ)-r j) := div_nonneg (by positivity) hp.le
  rw [logFactor,if_neg hk.ne',he,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+(1+(r j:ℝ))/((r k:ℝ)-r j))
  apply (show Real.log (1+(1+(r j:ℝ))/((r k:ℝ)-r j)) ≤ (1+(r j:ℝ))/((r k:ℝ)-r j) by linarith).trans
  apply (div_le_div_of_nonneg_left (by positivity) (mul_pos hc hsq) hg).trans_eq
  field_simp [hc.ne',hsq.ne']

/-- Convergence of one exterior weight under stabilization of each integer
coordinate. The gap estimate is required only on the current finite grid. -/
theorem partialWeight_limit {D : ℕ → ℕ} {r : ℕ → ℕ} {t : ℕ → ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hD : Tendsto D atTop atTop) (hst : ∀ k, ∀ᶠ i in atTop, t i k = r k)
    (hg : ∀ᶠ i in atTop, ∀ j k : ℕ, j < k → k ≤ D i → c*((k:ℝ)-j)^2 ≤ (t i k:ℝ)-t i j) (j : ℕ) :
    Tendsto (fun i => partialWeight (fun k => (t i k:ℝ)) (D i) j) atTop (𝓝 (infiniteWeight r j)) := by
  let head := fun k => if k ∈ Finset.range (j+1) then ‖logFactor r j k‖ else 0
  let B := fun k : ℕ => head k + ((1+(r j:ℝ))/c)*(1/((k:ℝ)-j)^2)
  have hs : Summable B := (summable_of_ne_finset_zero (s := Finset.range (j+1))
    (f := head) (fun k hk => if_neg hk)).add ((summable_shift_square j).mul_left _)
  have hcoord (k : ℕ) : Tendsto (fun i => cutoffLog (t i) (D i) j k) atTop (𝓝 (logFactor r j k)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hst k,hst j,hD.eventually_ge_atTop k] with i hi hj hd
    by_cases he : k = j <;> simp [cutoffLog,logFactor,hi,hj,he,show k < D i+1 by omega]
  have hfinite := (eventually_all_finset (Finset.range (j+1))).2 (fun k _ => hst k)
  have hbound : ∀ᶠ i in atTop, ∀ k, ‖cutoffLog (t i) (D i) j k‖ ≤ B k := by
    filter_upwards [hg,hfinite,hst j] with i hi hf hj
    intro k
    have hnon : 0 ≤ head k := by dsimp [head]; split <;> positivity
    have htail : 0 ≤ ((1+(r j:ℝ))/c)*(1/((k:ℝ)-j)^2) := by positivity
    by_cases hk : k ∈ (Finset.range (D i+1)).erase j
    · rw [cutoffLog,if_pos hk]
      by_cases hjk : j < k
      · apply le_trans (tail_log hc hjk (hi j k hjk (by simpa using (mem_erase.mp hk).2)))
        rw [hj]
        dsimp [B]; linarith
      · have hkr : k ∈ Finset.range (j+1) := mem_range.mpr (by omega)
        simp only [B,head,if_pos hkr,logFactor,hf k hkr,hj]
        linarith
    · rw [cutoffLog,if_neg hk,norm_zero]
      exact add_nonneg hnon htail
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp (tendsto_tsum_of_dominated_convergence hs hcoord hbound)
  apply hlim.congr'
  filter_upwards [hg,hD.eventually_ge_atTop j] with i hi hj
  apply (partialWeight_exp hj ?_).symm
  intro k hk hne he
  have hcast : (t i k:ℝ) = (t i j:ℝ) := by exact_mod_cast he
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := hi k j h hj
    have hpos := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne' : (j:ℝ) ≠ k)))
    linarith
  · have hh := hi j k h hk
    have hpos := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h.ne' : (k:ℝ) ≠ j)))
    linarith

theorem QuadraticRounding.zero {v : ℝ} {r : ℕ → ℕ} (hr : QuadraticRounding v r) : r 0 = 0 := by
  have hh := hr 0
  simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r 0))] at hh
  have : r 0 < 1 := by exact_mod_cast hh
  omega

theorem QuadraticRounding.strictMono {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) :
    StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hi := abs_lt.mp (hr j)
  have hj := abs_lt.mp (hr (j+1))
  push_cast at hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [hr.zero]
    have h := abs_lt.mp (hr 1)
    simp only [Nat.cast_one,one_pow,mul_one] at h
    exact_mod_cast (show (0:ℝ) < r 1 by linarith [h.1])
  · have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hpos
    have hh := mul_lt_mul_of_pos_right hv (by positivity : 0 < 2*(j:ℝ)+1)
    exact_mod_cast (show (r j:ℝ) < r (j+1) by nlinarith [hi.2,hj.1])

theorem QuadraticRounding.gap {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r)
    {j k : ℕ} (hk : j < k) : v/3*((k:ℝ)-j)^2 ≤ (r k:ℝ)-r j := by
  have hone : (r j:ℝ)+1 ≤ r k := by exact_mod_cast hr.strictMono hv hk
  have hsq : ((k:ℝ)-j)^2 ≤ (k:ℝ)^2-(j:ℝ)^2 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr (by exact_mod_cast hk.le : (j:ℝ) ≤ k))]
  have hprod := mul_le_mul_of_nonneg_left hsq (zero_lt_one.trans hv).le
  linarith [(abs_lt.mp (hr k)).1,(abs_lt.mp (hr j)).2]

theorem QuadraticRounding.log_summable {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) :
    Summable (logFactor r j) := by
  let c := v/3
  have hc : 0 < c := by dsimp [c]; linarith
  apply Summable.of_norm_bounded_eventually ((summable_shift_square j).mul_left ((1+(r j:ℝ))/c))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop j] with k hk
  exact tail_log hc hk (hr.gap hv hk)

/-- The logarithmic definition of an infinite weight equals the convergent
product used in the paper. -/
theorem QuadraticRounding.weight_hasProd {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) :
    HasProd (fun k => if k = j then 1 else (1+(r k:ℝ))/|(r k:ℝ)-r j|) (infiniteWeight r j) := by
  apply Real.hasProd_of_hasSum_log
  · intro k; split_ifs with he
    · exact zero_lt_one
    · have hn : r k ≠ r j := (hr.strictMono hv).injective.ne he
      exact div_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hn : (r k:ℝ) ≠ r j)))
  · apply (hr.log_summable hv j).hasSum.congr_fun
    intro k
    by_cases he : k = j <;> simp [logFactor,he]

theorem QuadraticRounding.weight_limit {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) :
    Tendsto (fun J => partialWeight (fun k => (r k:ℝ)) J j) atTop (𝓝 (infiniteWeight r j)) := by
  exact partialWeight_limit (D := id) (r := r) (t := fun _ => r) (c := v/3) (by linarith) tendsto_id (fun _ => Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ _ _ hj _ => hr.gap hv hj) j

end
end ApproxDegOr.Scaling
