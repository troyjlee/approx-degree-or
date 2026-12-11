import ApproxDegOr.Scaling.RoundedLimit

/-! Compactness and recovery for separated rounded supports, and the infinite
minimum for the critical exterior optimum. -/

namespace ApproxDegOr.Scaling
open Real Filter Finset Topology Set
noncomputable section

private def matchingNodes (r : ℕ → ℕ) (n d k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = d then n-1 else
  if |(r k:ℝ)-sNode n d k| < 1 then r k else tNode n d k

private theorem matching_close {r : ℕ → ℕ} {n d : ℕ} (hn : 1 < n) (hd : 0 < d)
    (k : ℕ) : |(matchingNodes r n d k:ℝ)-sNode n d k| < 1 := by
  have hN : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  dsimp only [matchingNodes]
  split_ifs with h0 hlast hc
  · simp [h0,sNode_zero]
  · simp [hlast,sNode_last n d hd,Nat.cast_sub hn.le]
  · exact hc
  · exact (tNode_dist n d k (sNode_nonneg n d hN k)).trans_lt (by norm_num)

private theorem matching_rounding {r : ℕ → ℕ} {n d : ℕ} (hn : 1 < n) (hd : 3 ≤ d)
    (hgap : 1 < sNode n d 1) : FloorCeilRounding n d (matchingNodes r n d) := by
  let t := matchingNodes r n d
  have hd0 : 0 < d := by omega
  have h0 : t 0 = 0 := by simp [t,matchingNodes]
  have hend : t d = n-1 := by simp [t,matchingNodes,hd0.ne']
  have hc (k : ℕ) := abs_lt.mp (matching_close (r := r) hn hd0 k)
  refine ⟨h0,by change t d+1 = n; rw [hend]; omega,fun k hk => ?_,fun k _ _ => ?_⟩
  · change t k < t (k+1)
    have hh₁ : (t k:ℝ) < sNode n d k+1 := by linarith [(hc k).2]
    have hh₂ : sNode n d (k+1)-1 < (t (k+1):ℝ) := by linarith [(hc (k+1)).1]
    by_cases hz : k = 0
    · subst k
      rw [h0]
      simp only [zero_add] at hh₂ ⊢
      exact_mod_cast (show (0:ℝ) < t 1 by linarith)
    by_cases hkd : k+1 = d
    · rw [hkd,hend]
      have href := reflected_node (n := n) (j := 1) hd0 (by omega)
      rw [show d-1 = k by omega] at href
      exact_mod_cast (show (t k:ℝ) < ((n-1:ℕ):ℝ) by rw [Nat.cast_sub hn.le,Nat.cast_one]; linarith)
    · have hstep := PairedMoments.two_first_le_interior_step hd hn.le (Nat.pos_of_ne_zero hz) (by omega : k+1 < d)
      exact_mod_cast (show (t k:ℝ) < t (k+1) by linarith)
  · apply round_of_abs_lt_one
    exact_mod_cast matching_close (r := r) hn hd0 k

theorem CriticalSequence.matching_supports {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ)
    (hs : 1 < (π/(2*γ))^2) {r : ℕ → ℕ} (hr : QuadraticRounding ((π/(2*γ))^2) r) :
    ∃ t : ℕ → ℕ → ℕ, (∀ᶠ i in atTop, FloorCeilRounding (n i) (d i) (t i)) ∧
      ∀ k, ∀ᶠ i in atTop, t i k = r k := by
  have hfirst : Tendsto (fun i => sNode (n i) (d i) 1) atTop (𝓝 ((π/(2*γ))^2)) := by simpa using h.node_limit 1
  refine ⟨fun i => matchingNodes r (n i) (d i),?_,fun k => ?_⟩
  · filter_upwards [h.sizes.eventually_gt_atTop 1,h.degrees.eventually_ge_atTop 3,hfirst.eventually_const_lt hs]
      with i hn hd hgap
    exact matching_rounding hn hd hgap
  · have hh := ((tendsto_const_nhds (x := (r k:ℝ))).sub (h.node_limit k)).abs
    filter_upwards [hh.eventually_lt_const (hr k),h.degrees.eventually_gt_atTop k] with i hi hd
    by_cases hk : k = 0
    · subst k
      have hr0 := hr 0
      simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r 0))] at hr0
      have hrlt : r 0 < 1 := by exact_mod_cast hr0
      have : r 0 = 0 := by omega
      simp [matchingNodes,this]
    · simp [matchingNodes,hk,ne_of_lt hd,hi]

private theorem stabilize {v : ℝ} {t : ℕ → ℕ → ℕ} (hv : 0 ≤ v)
    (ht : ∀ k, ∀ᶠ i in atTop, |(t i k:ℝ)-v*(k:ℝ)^2| < 1) :
    ∃ r : ℕ → ℕ, QuadraticRounding v r ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ∀ᶠ i in atTop, t (φ i) k = r k := by
  let B := fun k : ℕ => ⌈v*(k:ℝ)^2+1⌉₊
  let u := fun i k => min (t i k) (B k)
  have hcomp := isCompact_univ_pi (fun k : ℕ => isCompact_Icc (α := ℕ) (a := 0) (b := B k))
  obtain ⟨r,_,φ,hφ,hl⟩ := hcomp.tendsto_subseq (x := u) (fun i k _ => ⟨Nat.zero_le _,min_le_right _ _⟩)
  have hst (k : ℕ) : ∀ᶠ i in atTop, t (φ i) k = r k := by
    have hc := (tendsto_pi_nhds.1 hl k).eventually (isOpen_discrete ({r k} : Set ℕ) |>.mem_nhds (mem_singleton _))
    filter_upwards [hc,hφ.tendsto_atTop.eventually (ht k)] with i hi hv'
    change min (t (φ i) k) (B k) = r k at hi
    have hbound : (t (φ i) k:ℝ) ≤ (B k:ℝ) :=
      (by linarith [(abs_lt.mp hv').2] : (t (φ i) k:ℝ) ≤ v*(k:ℝ)^2+1).trans (Nat.le_ceil _)
    rwa [min_eq_left (by exact_mod_cast hbound : t (φ i) k ≤ B k)] at hi
  refine ⟨r,fun k => ?_,φ,hφ,hst⟩
  obtain ⟨i,hi,hh⟩ := ((hst k).and (hφ.tendsto_atTop.eventually (ht k))).exists
  simpa only [hi] using hh

theorem CriticalSequence.optimal_supports_close {n d : ℕ → ℕ} {γ : ℝ} (h : CriticalSequence n d γ)
    (hs : 1 < (π/(2*γ))^2) :
    ∃ r : ℕ → ℕ, QuadraticRounding ((π/(2*γ))^2) r ∧
      (∀ k : ℕ, |(r k:ℝ)-(π/(2*γ))^2*(k:ℝ)^2| ≤ 47/50) ∧
      (∑' j, infiniteWeight r j) = entireMax (2*γ) := by
  have hfirst : Tendsto (fun i => sNode (n i) (d i) 1) atTop (𝓝 ((π/(2*γ))^2)) := by simpa using h.node_limit 1
  let good := fun i => 7 ≤ d i ∧ d i < n i ∧ 1 ≤ sNode (n i) (d i) 1
  have hgood : ∀ᶠ i in atTop, good i := (h.degrees.eventually_ge_atTop 7).and
    (h.degrees_lt.and ((hfirst.eventually_const_lt hs).mono (fun _ h₁ => h₁.le)))
  have hchoose (i : ℕ) : ∃ t : ℕ → ℕ, good i → FloorCeilRounding (n i) (d i) t ∧
      (∀ k ≤ d i, |(t k:ℝ)-sNode (n i) (d i) k| ≤ 47/50) ∧
      exteriorMax (n i) (d i) = ∑ k ∈ range (d i+1), partialWeight (fun j => (t j:ℝ)) (d i) k := by
    by_cases hi : good i
    · obtain ⟨t,ht,hb,hc⟩ := separated_support (by have := hi.1; omega : 1 ≤ d i) hi.2.1 hi.2.2
      exact ⟨t,fun _ => ⟨ht,hb,exterior_eq_weight_sum_of_certified hi.2.1 ht.2.2.1
        (fun _ hk => roundedRow_lt_size ht hk) hc⟩⟩
    · exact ⟨fun _ => 0,fun hh => (hi hh).elim⟩
  choose t ht using hchoose
  have hcell (k : ℕ) : ∀ᶠ i in atTop, |(t i k:ℝ)-(π/(2*γ))^2*(k:ℝ)^2| < 1 := by
    have hc := (Metric.tendsto_nhds.1 (h.node_limit k)) (1/20) (by norm_num)
    filter_upwards [hgood,h.degrees.eventually_ge_atTop k,hc] with i hi hk he
    rw [Real.dist_eq] at he
    apply (abs_sub_le (t i k:ℝ) (sNode (n i) (d i) k) _).trans_lt
    linarith [(ht i hi).2.1 k hk]
  obtain ⟨r,hr,φ,hφ,hst⟩ := stabilize (sq_nonneg _) hcell
  have hrow := (hgood.mono (fun i hi => (ht i hi).1))
  have hlim := (h.subsequence hφ.tendsto_atTop).rounded_weight_sum (t := fun i => t (φ i))
    (hφ.tendsto_atTop.eventually hrow) hst
  have hclose (k : ℕ) : |(r k:ℝ)-(π/(2*γ))^2*(k:ℝ)^2| ≤ 47/50 := by
    apply le_of_tendsto (((tendsto_const_nhds (x := (r k:ℝ))).sub
      ((h.node_limit k).comp hφ.tendsto_atTop)).abs)
    filter_upwards [hst k,hφ.tendsto_atTop.eventually hgood,
      hφ.tendsto_atTop.eventually (h.degrees.eventually_ge_atTop k)] with i hst' hi hk
    simpa only [Function.comp_apply,hst'] using (ht _ hi).2.1 k hk
  refine ⟨r,hr,hclose,tendsto_nhds_unique hlim ?_⟩
  apply (h.exterior_limit.comp hφ.tendsto_atTop).congr'
  filter_upwards [hφ.tendsto_atTop.eventually hgood] with i hi
  exact (ht _ hi).2.2

/-- In the separated regime the entire extremum is the attained minimum of
the sums of the infinite exterior interpolation weights. -/
theorem separated_weight_minimum {γ : ℝ} (hγ : 0 < γ) (hs : 1 < (π/(2*γ))^2) :
    IsLeast {v : ℝ | ∃ r : ℕ → ℕ, QuadraticRounding ((π/(2*γ))^2) r ∧ (∑' j, infiniteWeight r j) = v}
      (entireMax (2*γ)) := by
  let h := floor_critical hγ
  obtain ⟨r,hr,_,he⟩ := h.optimal_supports_close hs
  refine ⟨⟨r,hr,he⟩,?_⟩
  rintro v ⟨r,hr,rfl⟩
  obtain ⟨t,ht,hst⟩ := h.matching_supports hs hr
  apply le_of_tendsto_of_tendsto h.exterior_limit (h.rounded_weight_sum ht hst)
  filter_upwards [ht,h.degrees_lt] with i hi hd
  exact exterior_le_weight_sum hd hi.2.2.1 (fun _ hk => roundedRow_lt_size hi hk)

end
end ApproxDegOr.Scaling
