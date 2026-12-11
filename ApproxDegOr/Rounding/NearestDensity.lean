import ApproxDegOr.Rounding.NearestTieDirection

/-! # Natural density of failures under a fixed nearest-tie convention

On the quarter-node progression almost every grid fails when both ties are
rounded up, or both down. The total density in either convention is one
quarter. No irrationality-exponent hypothesis is required for these limits.
-/

namespace ApproxDegOr.Nearest
open Real Finset Filter Topology
noncomputable section

/-- Proportion of lengths `0 ≤ N ≤ X` for which `P N` holds. -/
def proportion (P : ℕ → Prop) (X : ℕ) : ℝ := (countThrough P X : ℝ) / ((X : ℝ) + 1)

private lemma density_covered {ι : Type*} (s : Finset ι) (A : ℕ → Prop) (B : ι → ℕ → Prop)
    (cover : ∀ᶠ n : ℕ in atTop, A n → ∃ i ∈ s, B i n)
    (zero : ∀ i ∈ s, Tendsto (proportion (B i)) atTop (𝓝 0)) :
    Tendsto (proportion A) atTop (𝓝 0) := by
  classical
  obtain ⟨M, start⟩ := eventually_atTop.mp cover
  have seq : Tendsto (fun X : ℕ => (M : ℝ) / ((X : ℝ) + 1) + ∑ i ∈ s, proportion (B i) X) atTop (𝓝 0) := by
    have m := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (M : ℝ)
    simpa [div_eq_mul_inv] using m.add (tendsto_finsetSum (s := s) zero)
  apply squeeze_zero (fun X => by dsimp [proportion]; positivity) _ seq
  intro X
  let T (i : ι) := (range (X + 1)).filter (B i)
  have sub : (range (X + 1)).filter A ⊆ range M ∪ s.biUnion T := by
    intro n hn; obtain ⟨hX, h⟩ := mem_filter.mp hn
    by_cases hm : n < M
    · exact mem_union_left _ (mem_range.mpr hm)
    obtain ⟨i, hi, bi⟩ := start n (by omega) h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hX, bi⟩⟩)
  have h := (card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_range] at h
  have r : (countThrough A X : ℝ) ≤ M + ∑ i ∈ s, (countThrough (B i) X : ℝ) := by exact_mod_cast h
  simp only [proportion]; rw [←sum_div, ←add_div]; exact div_le_div_of_nonneg_right r (by positivity)

private lemma density_hit {α K : ℝ} (irr : Irrational α) (kp : 0 < K) :
    Tendsto (proportion (Hit α K)) atTop (𝓝 0) := by
  apply quadratic_density_zero (r := 1) (fun _ => α) (fun _ => 1) 0
  · intro L lp
    obtain ⟨h, hp, small⟩ := simultaneous_return (fun _ : Fin 1 => α) lp 0
    refine ⟨h, small, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, one_mul, ne_eq, pow_eq_zero_iff (by decide : 2 ≠ 0)]
    intro z
    apply irr.ne_rational (round ((h : ℝ) * α)) (h : ℤ)
    rw [Int.cast_natCast]; apply (eq_div_iff (by exact_mod_cast hp.ne' : (h : ℝ) ≠ 0)).mpr
    dsimp [discrepancy] at z; linarith
  · intro η ep
    have conv := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) K).pow 2
    have ev : ∀ᶠ n : ℕ in atTop, (K / (n : ℝ)) ^ 2 < η := conv.eventually_lt_const (by simpa using ep)
    filter_upwards [ev] with n small
    rintro ⟨pos, p, h⟩
    have le : |discrepancy α n| ≤ K / n := by rw [discrepancy, abs_sub_comm]; exact (round_le _ p).trans h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, zero_add, one_mul, abs_of_nonneg (sq_nonneg (discrepancy α n))]
    have r := pow_le_pow_left₀ (abs_nonneg _) le 2; rw [sq_abs] at r; exact r.trans_lt small

private lemma progression_density : Tendsto (proportion (fun n => n % 4 = 2)) atTop (𝓝 (1 / 4)) := by
  classical
  have exactCount (X : ℕ) : countThrough (fun n => n % 4 = 2) X = (X + 2) / 4 := by
    let emb (j : ℕ) := 4 * j + 2
    have eq : (range (X + 1)).filter (fun n => n % 4 = 2) = (range ((X + 2) / 4)).image emb := by
      ext n; simp only [mem_filter, mem_range, mem_image]; dsimp only [emb]
      constructor
      · rintro ⟨a, b⟩; exact ⟨n / 4, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    unfold countThrough
    have E : @Finset.filter ℕ (fun n => n % 4 = 2) (Classical.decPred _) (range (X + 1)) = (range ((X + 2) / 4)).image emb := by
      apply Finset.ext; intro n; simpa only [mem_filter] using (Finset.ext_iff.mp eq n)
    rw [E, card_image_of_injective _ (by intro a b h; dsimp [emb] at h; omega), card_range]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / ε)] with X large
  rw [proportion, exactCount, Real.dist_eq, div_sub' (by positivity : (X : ℝ) + 1 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < (X : ℝ) + 1), div_lt_iff₀ (by positivity)]
  have lo : (X : ℝ) ≤ 4 * (((X + 2) / 4 : ℕ) : ℝ) + 2 := by exact_mod_cast (show X ≤ 4 * ((X + 2) / 4) + 2 by omega)
  have hi : 4 * (((X + 2) / 4 : ℕ) : ℝ) ≤ (X : ℝ) + 2 := by exact_mod_cast (show 4 * ((X + 2) / 4) ≤ X + 2 by omega)
  have ex := (div_lt_iff₀ ep).mp large
  rw [abs_lt]; constructor <;> nlinarith only [lo, hi, ex, ep]

private lemma split_proportion (A F : ℕ → Prop) (X : ℕ) :
    proportion (fun n => A n ∧ F n) X + proportion (fun n => A n ∧ ¬F n) X = proportion A X := by
  classical
  rw [proportion, proportion, proportion, ←add_div]; congr 1
  have h := (Finset.filter A (range (X + 1))).card_filter_add_card_filter_not F
  have eq (Q : ℕ → Prop) [DecidablePred Q] : countThrough (fun n => A n ∧ Q n) X = (((range (X + 1)).filter A).filter Q).card := by
    unfold countThrough; apply congrArg Finset.card; ext n; simp [and_assoc]
  rw [eq F, eq (fun n => ¬F n)]
  exact_mod_cast h

private lemma outside_zero {d : ℕ} (hd : 1 ≤ d) (div3 : 3 ∣ d) (F : ℕ → Prop)
    (w : ∀ᶠ n : ℕ in atTop, F n → ∃ t, NearestSupport n d t ∧ GridFails n d t) :
    Tendsto (proportion (fun n => n % 4 ≠ 2 ∧ F n)) atTop (𝓝 0) := by
  classical
  obtain ⟨K, kp, near⟩ := unavoidable_witness hd
  let s := (Finset.Ioo 0 d).filter (fun j => Irrational (extremum d j))
  apply density_covered s _ (fun j => Hit (2 * extremum d j) K)
  · filter_upwards [near, w, eventually_gt_atTop 0] with n nx nw np
    rintro ⟨off, f⟩; obtain ⟨t, ht, hf⟩ := nw f
    obtain ⟨j, lo, hi, irr, ap⟩ := nx (unavoidable_off_progression np hd (by tauto) ht hf)
    exact ⟨j, mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo, hi⟩, irr⟩, ap⟩
  · intro i hi
    have irr := (mem_filter.mp hi).2
    apply density_hit _ kp
    simpa using (irrational_natCast_mul_iff (n := 2) (x := extremum d i)).mpr ⟨by decide, irr⟩

/-- Both proportions in the density law. The first denominator counts only
sizes on the double-tie progression. The second counts all grid sizes. -/
def TieDensityLaw (F : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => (countThrough (fun n => n % 4 = 2 ∧ F n) X : ℝ) / countThrough (fun n => n % 4 = 2) X)
    atTop (𝓝 1) ∧ Tendsto (proportion F) atTop (𝓝 (1 / 4))

private lemma density_from_errors (F : ℕ → Prop)
    (upper : Tendsto (proportion (fun n => n % 4 = 2 ∧ ¬F n)) atTop (𝓝 0))
    (lower : Tendsto (proportion (fun n => n % 4 ≠ 2 ∧ F n)) atTop (𝓝 0)) : TieDensityLaw F := by
  let A (n : ℕ) := n % 4 = 2
  have onP : Tendsto (proportion (fun n => A n ∧ F n)) atTop (𝓝 (1 / 4)) := by
    have E := progression_density.sub upper
    rw [sub_zero] at E
    apply E.congr (fun n => ?_)
    linarith only [split_proportion A F n]
  constructor
  · have h := onP.div progression_density (by norm_num)
    norm_num at h ⊢
    apply h.congr (fun n => ?_)
    dsimp [proportion, A]; field_simp
  · have h := onP.add lower; rw [add_zero] at h
    apply h.congr (fun n => ?_)
    simpa [A, and_comm] using split_proportion F A n

/-- In every degree divisible by three from six on, ties rounded upward
fail with relative density one on the progression and density one quarter overall. -/
theorem upward_tie_density {d : ℕ} (hd : 6 ≤ d) (div3 : 3 ∣ d) :
    TieDensityLaw (fun n => GridFails n d (upward n d)) := by
  obtain ⟨k, eq⟩ := div3
  apply density_from_errors
  · exact quarter_certificates_density_zero hd eq.symm
  · apply outside_zero (by omega : 1 ≤ d) ⟨k, eq⟩
    filter_upwards [eventually_gt_atTop (d ^ 2)] with n hn
    intro h; refine ⟨_, ?_, h⟩
    rw [show upward n d = (fun i => (tNode (n + 1) d i : ℤ)) from funext (upward_canonical n d)]
    exact canonical_support (by omega) hn

/-- The same density law for downward ties, by reflection of every node. -/
theorem downward_tie_density {d : ℕ} (hd : 6 ≤ d) (div3 : 3 ∣ d) :
    TieDensityLaw (fun n => GridFails n d (downward n d)) := by
  obtain ⟨k, eq⟩ := div3
  apply density_from_errors
  · apply density_covered ({()} : Finset Unit) _ (fun _ n => n % 4 = 2 ∧ ¬GridFails n d (upward n d))
    · filter_upwards [eventually_gt_atTop (d ^ 2)] with n hn
      intro h; exact ⟨(), by simp, h.1, fun f => h.2 ((downward_fails_iff (by omega) hn).mpr f)⟩
    · exact fun _ _ => quarter_certificates_density_zero hd eq.symm
  · apply outside_zero (by omega : 1 ≤ d) ⟨k, eq⟩
    filter_upwards [eventually_gt_atTop (d ^ 2)] with n hn
    intro h; refine ⟨upward n d, ?_, (downward_fails_iff (by omega) hn).mp h⟩
    rw [show upward n d = (fun i => (tNode (n + 1) d i : ℤ)) from funext (upward_canonical n d)]
    exact canonical_support (by omega) hn

end
end ApproxDegOr.Nearest
