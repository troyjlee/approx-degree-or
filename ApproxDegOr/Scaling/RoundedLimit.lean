import ApproxDegOr.Scaling.IdealWeights
import ApproxDegOr.Scaling.InfiniteWeights

/-! Limit of the complete interpolation sum and of its nonnegative phase
correction under coordinatewise convergence of finite rounded supports. -/

namespace ApproxDegOr.Scaling
open Real Filter Finset Set Topology Polynomial
noncomputable section

theorem roundedRow_close {n d : ℕ} {t : ℕ → ℕ} (hn : 1 < n) (hd : 0 < d)
    (h : FloorCeilRounding n d t) {k : ℕ} (hk : k ≤ d) : |(t k:ℝ)-sNode n d k| ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | h0
  · simp [h.1,sNode_zero]
  rcases eq_or_lt_of_le hk with rfl | hk'
  · rw [sNode_last n k hd]
    have hv := congrArg (fun v : ℕ => (v:ℝ)) h.2.1
    push_cast at hv
    rw [show (t k:ℝ) = n-1 by linarith]
    simp
  rcases h.2.2.2 k (Nat.pos_of_ne_zero h0) hk' with hh | hh
  · have ht : (t k:ℝ) = (⌊sNode n d k⌋:ℤ) := by exact_mod_cast hh
    rw [ht,abs_le]
    constructor <;> linarith [Int.floor_le (sNode n d k),Int.lt_floor_add_one (sNode n d k)]
  · have ht : (t k:ℝ) = (⌈sNode n d k⌉:ℤ) := by exact_mod_cast hh
    rw [ht,abs_le]
    constructor <;> linarith [Int.le_ceil (sNode n d k),Int.ceil_lt_add_one (sNode n d k)]

theorem roundedRow_lt_size {n d : ℕ} {t : ℕ → ℕ} (h : FloorCeilRounding n d t) {k : ℕ} (hk : k ≤ d) :
    t k < n := by
  have htt : t k ≤ t d := by
    rcases eq_or_lt_of_le hk with rfl | hkd
    · exact le_rfl
    · exact (lt_of_adj h.2.2.1 hkd le_rfl).le
  have := h.2.1
  omega

private theorem row_estimates {n d : ℕ} {t : ℕ → ℕ} (hn : 1 < n) (hd : 0 < d)
    (ht : FloorCeilRounding n d t) {c : ℝ} (hc : 0 < c) (hw : c ≤ ((n:ℝ)-1)/d^2) :
    (∀ j ≤ d, ∀ k ≤ d, c*((j:ℝ)-k)^2 ≤ |sNode n d j-sNode n d k|) ∧
    (∀ k ≤ d, c*(k:ℝ)^2 ≤ sNode n d k) ∧
    (∀ j k : ℕ, j < k → k ≤ d → c/3*((k:ℝ)-j)^2 ≤ (t k:ℝ)-t j) := by
  have hs (j : ℕ) (hj : j ≤ d) (k : ℕ) (hk : k ≤ d) :
      c*((j:ℝ)-k)^2 ≤ |sNode n d j-sNode n d k| :=
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans (ideal_gap hn hd hk hj)
  have hN : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  refine ⟨hs,fun k hk => ?_,fun j k hj hk => ?_⟩
  · simpa only [Nat.cast_zero,sub_zero,sNode_zero,abs_of_nonneg (sNode_nonneg n d hN k)]
      using hs k hk 0 (Nat.zero_le _)
  · have h1 : (t j:ℝ)+1 ≤ t k := by exact_mod_cast lt_of_adj ht.2.2.1 hj hk
    have h2 := (abs_le.mp (roundedRow_close hn hd ht hk)).1
    have h3 := (abs_le.mp (roundedRow_close hn hd ht (hj.le.trans hk))).2
    have hib : sNode n d j < sNode n d k := by
      rw [PairedMoments.sNode_sine,PairedMoments.sNode_sine]
      exact mul_lt_mul_of_pos_left (sin_sq_mono hj hk) hN
    have hh := hs k hk j (hj.le.trans hk)
    rw [abs_of_pos (sub_pos.mpr hib)] at hh
    linarith

private theorem summable_quadratic {B : ℝ} (hB : 0 ≤ B) :
    Summable (fun k : ℕ => B/(1+(k:ℝ)^2)) := by
  have hs := ((summable_nat_add_iff 1).2 hasSum_zeta_two.summable).mul_left (2*B)
  apply hs.of_nonneg_of_le (fun k => by positivity)
  intro k
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hB (sq_nonneg ((k:ℝ)-1))]

/-- Absolute weights have a common summable bound along every critical sequence
of finite floor/ceiling supports. -/
theorem CriticalSequence.rounded_domination_uniform {n d : ℕ → ℕ} {γ : ℝ}
    (h : CriticalSequence n d γ) :
    ∃ B > 0, ∀ {t : ℕ → ℕ → ℕ}, (∀ᶠ i in atTop, FloorCeilRounding (n i) (d i) (t i)) → ∀ᶠ i in atTop, ∀ j ≤ d i,
      partialWeight (fun k => (t i k:ℝ)) (d i) j ≤ B/(1+(j:ℝ)^2) := by
  obtain ⟨A,hA,hcomp⟩ := rounded_weight_comparison
  let c := min 1 (1/(2*γ^2))
  have hc : 0 < c := lt_min (by norm_num) (by have := h.positive; positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcr : c < 1/γ^2 := by
    apply (min_le_right _ _).trans_lt
    rw [div_lt_div_iff₀ (by have := h.positive; positivity) (by have := h.positive; positivity)]
    nlinarith [sq_pos_of_pos h.positive]
  let b₁ := (π/(2*γ))^2
  let B := (Real.cosh (2*γ)+1)*(2+b₁)*Real.exp (A/c)/c
  refine ⟨B,by dsimp [B,b₁]; positivity,?_⟩
  intro t ht
  have hnode : Tendsto (fun i => sNode (n i) (d i) 1) atTop (𝓝 b₁) := by simpa [b₁] using h.node_limit 1
  filter_upwards [ht,h.sizes.eventually_gt_atTop 1,h.degrees.eventually_gt_atTop 0,
    h.width_ratio.eventually_const_lt hcr,hnode.eventually_lt_const (lt_add_one b₁),
    h.benchmark.eventually_lt_const (lt_add_one (Real.cosh (2*γ)))] with i hrow hn hd hw h₁ hT
  intro j hj
  obtain ⟨hgap,hb,_⟩ := row_estimates hn hd hrow hc hw.le
  have hInt (k : ℕ) (hk : k ≤ d i) (q : ℕ) (hq : q ≤ d i) (hne : k ≠ q) : 1 ≤ |(t i k:ℝ)-t i q| := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · have hh : (t i k:ℝ)+1 ≤ t i q := by exact_mod_cast lt_of_adj hrow.2.2.1 hl hq
      rw [abs_of_neg (by linarith)]; linarith
    · have hh : (t i q:ℝ)+1 ≤ t i k := by exact_mod_cast lt_of_adj hrow.2.2.1 hl hk
      rw [abs_of_pos (by linarith)]; linarith
  have hcmp := (hcomp (r := fun k => (t i k:ℝ)) hc hj (by simp [hrow.1]) (sNode_zero ..)
    (fun k _ => Nat.cast_nonneg _) (fun k hk => roundedRow_close hn hd hrow hk) hgap hb hInt).2
  apply hcmp.trans
  have hden : 0 < 1+sNode (n i) (d i) j := by nlinarith [hb j hj,mul_nonneg hc.le (sq_nonneg (j:ℝ))]
  have hdB : c*(1+(j:ℝ)^2) ≤ 1+sNode (n i) (d i) j := by linarith [hb j hj]
  have hideal := ideal_weight_bound hn hd hj
  have hpp : 0 ≤ (Tch (n i) (d i)).eval (n i:ℝ) := by
    rw [← sum_ideal_weights hn hd]
    apply sum_nonneg
    exact fun k _ => partialWeight_nonneg (fun l _ => sNode_nonneg _ _ (sub_pos.mpr (by exact_mod_cast hn)) l) k
  have hnu : (Tch (n i) (d i)).eval (n i:ℝ)*(1+sNode (n i) (d i) 1) ≤
      (Real.cosh (2*γ)+1)*(2+b₁) :=
    mul_le_mul hT.le (by linarith) (by linarith [sNode_nonneg (n i) (d i) (sub_pos.mpr (by exact_mod_cast hn)) 1]) (by positivity)
  have hquot := (div_le_div_of_nonneg_right hnu hden.le).trans
    (div_le_div_of_nonneg_left (by dsimp [b₁]; positivity) (mul_pos hc (by positivity)) hdB)
  apply (mul_le_mul_of_nonneg_right (hideal.trans hquot) (Real.exp_pos _).le).trans_eq
  dsimp [B]
  field_simp [hc.ne',show 1+(j:ℝ)^2 ≠ 0 by positivity]
  <;> ring

def phaseLoss (τ : ℝ) (r : ℕ → ℕ) (j : ℕ) : ℝ := 1-(-1:ℝ)^j*Real.cos (τ*√(r j:ℝ))

theorem CriticalSequence.rounded_factor_sum {n d : ℕ → ℕ} {γ : ℝ} {t : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (h : CriticalSequence n d γ) (ht : ∀ᶠ i in atTop, FloorCeilRounding (n i) (d i) (t i))
    (hst : ∀ k, ∀ᶠ i in atTop, t i k = r k) {g : ℕ → ℕ → ℝ} {G : ℕ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hg : ∀ j, Tendsto (fun i => g i j) atTop (𝓝 (G j)))
    (hb : ∀ᶠ i in atTop, ∀ j ≤ d i, |g i j| ≤ L) :
    Tendsto (fun i => ∑ j ∈ range (d i+1), g i j * partialWeight (fun k => (t i k:ℝ)) (d i) j)
      atTop (𝓝 (∑' j, G j * infiniteWeight r j)) := by
  let c := 1/(2*γ^2)
  have hc : 0 < c := by dsimp [c]; have := h.positive; positivity
  have hw : c < 1/γ^2 := by
    have := h.positive
    dsimp [c]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos h.positive]
  have hgap : ∀ᶠ i in atTop, ∀ j k : ℕ, j < k → k ≤ d i →
      c/3*((k:ℝ)-j)^2 ≤ (t i k:ℝ)-t i j := by
    filter_upwards [ht,h.sizes.eventually_gt_atTop 1,h.degrees.eventually_gt_atTop 0,
      h.width_ratio.eventually_const_lt hw] with i hi hn hd hwi
    exact (row_estimates hn hd hi hc hwi.le).2.2
  let f := fun i j => if j ≤ d i then g i j * partialWeight (fun k => (t i k:ℝ)) (d i) j else 0
  have hcoord (j : ℕ) : Tendsto (fun i => f i j) atTop (𝓝 (G j * infiniteWeight r j)) :=
    ((hg j).mul (partialWeight_limit (by positivity : 0 < c/3) h.degrees hst hgap j)).congr'
      ((h.degrees.eventually_ge_atTop j).mono fun i hi => by simp [f,hi])
  obtain ⟨B,hB,hbound₀⟩ := h.rounded_domination_uniform
  have hbound := hbound₀ ht
  have hsum := tendsto_tsum_of_dominated_convergence (summable_quadratic (mul_nonneg hL hB.le)) hcoord
    (show ∀ᶠ i in atTop, ∀ j : ℕ, ‖f i j‖ ≤ L*B/(1+(j:ℝ)^2) from (hbound.and hb).mono (fun i hi j => by
      dsimp only [f]
      split_ifs with hj
      · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) _)]
        rw [mul_div_assoc]
        exact mul_le_mul (hi.2 j hj) (hi.1 j hj) (partialWeight_nonneg (fun k _ => Nat.cast_nonneg _) _) hL
      · rw [norm_zero]; positivity))
  apply hsum.congr
  intro i
  change (∑' j, f i j) = _
  rw [tsum_eq_sum (s := range (d i+1)) (fun j hj => show f i j = 0 from if_neg (by simpa using hj))]
  exact sum_congr rfl (fun j hj => if_pos (by simpa using hj))

theorem CriticalSequence.rounded_weight_sum {n d : ℕ → ℕ} {γ : ℝ} {t : ℕ → ℕ → ℕ} {r : ℕ → ℕ}
    (h : CriticalSequence n d γ) (ht : ∀ᶠ i in atTop, FloorCeilRounding (n i) (d i) (t i))
    (hst : ∀ k, ∀ᶠ i in atTop, t i k = r k) :
    Tendsto (fun i => ∑ j ∈ range (d i+1), partialWeight (fun k => (t i k:ℝ)) (d i) j)
      atTop (𝓝 (∑' j, infiniteWeight r j)) := by
  simpa only [one_mul] using h.rounded_factor_sum ht hst (g := fun _ _ => 1) (G := fun _ => 1)
    zero_le_one (fun _ => tendsto_const_nhds) (Eventually.of_forall (fun _ _ _ => by norm_num))

end
end ApproxDegOr.Scaling
