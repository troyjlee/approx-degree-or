import ApproxDegOr.Rounding.NearestChebyshev
import ApproxDegOr.Rounding.DiophantineCount
import Mathlib.NumberTheory.Niven

/-! # Failure counts and rational ties

Minimize the extrapolated value of the alternating polynomial over the nearest
resolutions. At this minimum, an offending neighbor cannot be the other
choice at a tie. This removes the rational extrema from unavoidable failures.
-/

namespace ApproxDegOr.Nearest

open Finset Real Filter Set
noncomputable section

def GridFails (N d : ℕ) (t : ℕ → ℤ) : Prop :=
  ∃ z : ℤ, 0 ≤ z ∧ z ≤ (N : ℤ) ∧ 1 < |(DP d (fun i => (t i : ℝ))).eval (z : ℝ)|

def Unavoidable (N d : ℕ) : Prop :=
  (∃ t, NearestSupport N d t) ∧ ∀ t, NearestSupport N d t → GridFails N d t

private def objective (N d : ℕ) (t : ℕ → ℤ) := Bval d (fun i => (t i : ℝ)) ((N : ℝ) + 1)

private lemma extent {N d : ℕ} {t : ℕ → ℤ} (ht : NearestSupport N d t) {j : ℕ} (hj : j ≤ d) :
    0 ≤ t j ∧ t j ≤ N := by
  have adj (i : ℕ) (hi : i < d) : (t i : ℝ) < t (i + 1) := by exact_mod_cast ht.2.2.1 i hi
  have lo := chain_le adj (Nat.zero_le j) hj
  have hi := chain_le adj hj (le_refl d)
  rw [ht.1] at lo; rw [ht.2.1] at hi
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

private lemma min_support {N d : ℕ} (ex : ∃ t, NearestSupport N d t) :
    ∃ t, NearestSupport N d t ∧ ∀ u, NearestSupport N d u → objective N d t ≤ objective N d u := by
  classical
  let T (c : Fin (d + 1) → Fin (N + 1)) (i : ℕ) : ℤ :=
    if h : i < d + 1 then (c ⟨i, h⟩).val else 0
  let S := univ.filter (fun c => NearestSupport N d (T c))
  have pack (u : ℕ → ℤ) (hu : NearestSupport N d u) :
      ∃ c ∈ S, objective N d (T c) = objective N d u := by
    let c (i : Fin (d + 1)) : Fin (N + 1) := ⟨(u i.val).toNat, by
      have := extent hu (j := i.val) (by omega); omega⟩
    have agree (i : ℕ) (hi : i ≤ d) : T c i = u i := by
      simp only [T, dif_pos (by omega : i < d + 1), c, Int.toNat_of_nonneg (extent hu hi).1]
    refine ⟨c, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · refine ⟨(agree 0 (by omega)).trans hu.1, (agree d le_rfl).trans hu.2.1, ?_, ?_⟩
      · intro i hi; rw [agree i hi.le, agree (i + 1) (by omega)]; exact hu.2.2.1 i hi
      · intro i hi; rw [agree i hi]; exact hu.2.2.2 i hi
    · unfold objective Bval
      rw [DP_congr (f := fun i => (T c i : ℝ)) (g := fun i => (u i : ℝ))
        (fun i hi => by rw [agree i (by have := mem_range.mp hi; omega)])]
  obtain ⟨u, hu⟩ := ex
  obtain ⟨c, hc, _⟩ := pack u hu
  obtain ⟨b, hb, minimal⟩ := exists_min_image S (fun c => objective N d (T c)) ⟨c, hc⟩
  refine ⟨T b, (mem_filter.mp hb).2, ?_⟩
  intro w hw; obtain ⟨b', hb', eq⟩ := pack w hw
  exact (minimal b' hb').trans_eq eq

lemma rational_quarter {d k : ℕ} (hx : ¬Irrational (extremum d k)) :
    ∃ a : ℤ, 4 * extremum d k = (a : ℝ) := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hx
  have angle : (k : ℝ) * π / d = (((k : ℚ) / d : ℚ) : ℝ) * π := by push_cast; ring
  have c : cos ((k : ℝ) * π / d) = ((1 - 2 * q : ℚ) : ℝ) := by
    unfold extremum at hq; push_cast; linarith
  rcases niven ⟨_, angle⟩ ⟨_, c⟩ with h|h|h|h|h
  all_goals try change cos _ = _ at h
  all_goals unfold extremum; rw [h]
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private lemma exact_of_quarter {x K : ℝ} {N : ℕ} {p : ℤ} (hn : 0 < N) (hK : 2 * K < N)
    (near : |x - (p : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2) (rat : ∃ a : ℤ, 4 * x = (a : ℝ)) :
    2 * (N : ℝ) * x = p := by
  obtain ⟨a, ha⟩ := rat
  have np : (0 : ℝ) < N := by exact_mod_cast hn
  have eq : ((N * a - 2 * p : ℤ) : ℝ) = (4 * (N : ℝ)) * (x - (p : ℝ) / (2 * N)) := by
    push_cast; rw [←ha]; field_simp; ring
  have small : |((N * a - 2 * p : ℤ) : ℝ)| < 1 := by
    rw [eq, abs_mul, abs_of_pos (by positivity : 0 < 4 * (N : ℝ))]
    calc _ ≤ (4 * (N : ℝ)) * (K / (2 * N) ^ 2) := mul_le_mul_of_nonneg_left near (by positivity)
         _ = K / N := by field_simp <;> ring
         _ < 1 := (div_lt_one np).mpr (by
           have pos := (abs_nonneg _).trans near
           have kp := (le_div_iff₀ (by positivity : 0 < (2 * (N : ℝ)) ^ 2)).mp pos
           simp only [zero_mul] at kp
           linarith)
  have z : |(N : ℤ) * a - 2 * p| < 1 := by exact_mod_cast small
  have E : (N : ℤ) * a - 2 * p = 0 := by rw [abs_lt] at z; omega
  have E' : (N : ℝ) * a - 2 * p = 0 := by exact_mod_cast E
  rw [←ha] at E'; linarith

private lemma cheaper_tie {N d k : ℕ} {t : ℕ → ℤ} (ht : NearestSupport N d t)
    (hk : 0 < k) (hkd : k < d) {e : ℤ} (he : e = -1 ∨ e = 1)
    (l : t (k - 1) < t k + e) (u : t k + e < t (k + 1))
    (overshoot : 1 < levelSign d k * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + e))
    (tie : 2 * (N : ℝ) * extremum d k = ((2 * t k + e : ℤ) : ℝ)) :
    ∃ t', NearestSupport N d t' ∧ objective N d t' < objective N d t := by
  let w := Function.update t k (t k + e)
  have eq (i : ℕ) (h : i ≠ k) : w i = t i := Function.update_of_ne h ..
  have wk : w k = t k + e := Function.update_self ..
  have adj (i : ℕ) (hi : i < d) : w i < w (i + 1) := by
    by_cases A : i = k
    · subst i; rw [wk, eq _ (by omega)]; exact u
    by_cases B : i + 1 = k
    · rw [eq _ A, B, wk, show i = k - 1 by omega]; exact l
    rw [eq _ A, eq _ B]; exact ht.2.2.1 i hi
  refine ⟨w, ⟨(eq 0 (by omega)).trans ht.1, (eq d (by omega)).trans ht.2.1, adj, ?_⟩, ?_⟩
  · intro i hi; by_cases ik : i = k
    · subst i; rw [wk]; push_cast at tie ⊢
      rcases he with rfl|rfl <;> norm_num at tie ⊢ <;> rw [abs_le] <;> constructor <;> linarith
    · rw [eq i ik]; exact ht.2.2.2 i hi
  · apply (Bval_lt_iff (t := fun i => (t i : ℝ)) (t' := fun i => (w i : ℝ))
      (fun i hi => by exact_mod_cast ht.2.2.1 i hi) (fun i hi => by exact_mod_cast adj i hi) hk hkd
      (fun i _ hi => by rw [eq i hi]) (n := (N : ℝ) + 1)
      (fun i hi => by exact_mod_cast (show t i < (N : ℤ) + 1 by have := extent ht hi; omega))
      (by rw [wk]; exact_mod_cast l) (by rw [wk]; exact_mod_cast u)).mpr
    rw [wk]; push_cast; exact overshoot

/-- Every unavoidable failure at sufficiently large size yields an irrational
extremum and an odd numerator in the quadratic approximation window. -/
theorem unavoidable_odd_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Unavoidable N d →
      ∃ k : ℕ, 0 < k ∧ k < d ∧ Irrational (extremum d k) ∧
        ∃ p : ℤ, p % 2 = 1 ∧ |extremum d k - (p : ℝ) / (2 * N)| ≤ K / (2 * N) ^ 2 := by
  obtain ⟨K, Kp, H⟩ := failure_witness hd
  refine ⟨K, Kp, ?_⟩
  filter_upwards [H, eventually_gt_atTop ⌈2 * K⌉₊] with N hN hn
  intro fail
  obtain ⟨t, ht, minimal⟩ := min_support fail.1
  obtain ⟨k, hk, hkd, e, he, l, u, ov, near⟩ := hN t ht (fail.2 t ht)
  have np : 0 < N := by omega
  have ceil : 2 * K < N := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
  have irr : Irrational (extremum d k) := by
    by_contra hx
    obtain ⟨w, hw, lt⟩ := cheaper_tie ht hk hkd he l u ov
      (exact_of_quarter np ceil near (rational_quarter hx))
    exact (not_lt_of_ge (minimal w hw)) lt
  exact ⟨k, hk, hkd, irr, 2 * t k + e, by rcases he with rfl|rfl <;> omega, near⟩

/-- Every unavoidable failure supplies a denominator in one of finitely many
irrational approximation windows. -/
theorem unavoidable_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Unavoidable N d →
      ∃ k : ℕ, 0 < k ∧ k < d ∧ Irrational (extremum d k) ∧ Hit (2 * extremum d k) K N := by
  obtain ⟨K, Kp, H⟩ := unavoidable_odd_witness hd
  refine ⟨K, Kp, ?_⟩
  filter_upwards [H, eventually_gt_atTop 0] with N hN np
  intro fail
  obtain ⟨k, hk, hkd, irr, p, _, near⟩ := hN fail
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  refine ⟨k, hk, hkd, irr, np, p, ?_⟩
  have eq : (N : ℝ) * (2 * extremum d k) - p = (2 * N) * (extremum d k - (p : ℝ) / (2 * N)) := by field_simp <;> ring
  change |(N : ℝ) * (2 * extremum d k) - p| ≤ _
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
  calc _ ≤ (2 * (N : ℝ)) * (K / (2 * N) ^ 2) := mul_le_mul_of_nonneg_left near (by positivity)
       _ = K / (2 * N) := by field_simp <;> ring
       _ ≤ K / N := div_le_div_of_nonneg_left Kp.le nr (by linarith)


/-- A finite union of quadratic approximation windows has a subpolynomial
count under the Roth bounds for its irrational extrema. -/
theorem count_from_witnesses {d : ℕ} {P : ℕ → Prop}
    (R : ∀ k, 0 < k → k < d → Irrational (extremum d k) → RothBound (2 * extremum d k))
    (W : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, P N →
      ∃ k : ℕ, 0 < k ∧ k < d ∧ Irrational (extremum d k) ∧ Hit (2 * extremum d k) K N)
    {ε : ℝ} (ep : 0 < ε) [DecidablePred P] :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X → (((range (X + 1)).filter P).card : ℝ) ≤ B * (X : ℝ) ^ ε := by
  classical
  obtain ⟨K, Kp, W⟩ := W
  obtain ⟨N₀, start⟩ := eventually_atTop.mp W
  let I := (Finset.Ioo 0 d).filter (fun k => Irrational (extremum d k))
  have bounds (k : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ X : ℕ, 1 ≤ X → k ∈ I →
      ((hitsUpTo (2 * extremum d k) K X).card : ℝ) ≤ b * (X : ℝ) ^ ε := by
    by_cases h : k ∈ I
    · obtain ⟨i, irr⟩ := mem_filter.mp h
      obtain ⟨lo, hi⟩ := mem_Ioo.mp i
      obtain ⟨B, Bp, hh⟩ := count_hits Kp (R k lo hi irr) ep
      exact ⟨B, Bp, fun X hx _ => hh X hx⟩
    · exact ⟨1, by norm_num, fun _ _ hi => (h hi).elim⟩
  choose b bp hb using bounds
  refine ⟨N₀ + 1 + ∑ k ∈ I, b k, by positivity [sum_nonneg (s := I) (fun i _ => (bp i).le)], ?_⟩
  intro X xp
  let T (k : ℕ) := hitsUpTo (2 * extremum d k) K X
  have sub : (range (X + 1)).filter P ⊆ range N₀ ∪ I.biUnion T := by
    intro n hn
    obtain ⟨hx, h⟩ := mem_filter.mp hn
    by_cases hsmall : n < N₀
    · exact mem_union_left _ (mem_range.mpr hsmall)
    obtain ⟨k, lo, hi, irr, a⟩ := start n (by omega) h
    exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo, hi⟩, irr⟩,
      mem_filter.mpr ⟨hx, a⟩⟩)
  have count := (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le) _))
  rw [card_range] at count
  have cnt : (((range (X + 1)).filter P).card : ℝ) ≤ N₀ + ∑ k ∈ I, ( (T k).card : ℝ) := by exact_mod_cast count
  have ub := sum_le_sum (s := I) (fun k hk => hb k X xp hk)
  rw [←sum_mul] at ub
  have hp := one_le_rpow (show (1 : ℝ) ≤ X by exact_mod_cast xp) ep.le
  have NN : 0 ≤ (N₀ : ℝ) := by positivity
  nlinarith only [cnt, ub, hp, mul_nonneg NN (sub_nonneg.mpr hp)]

/-- The all-tie-resolutions failure count, conditional only on Roth's
irrationality bound at the finitely many irrational extrema. -/
theorem unavoidable_count {d : ℕ} (hd : 1 ≤ d)
    (R : ∀ k, 0 < k → k < d → Irrational (extremum d k) → RothBound (2 * extremum d k))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, 1 ≤ X →
      (@Finset.filter ℕ (fun N => Unavoidable N d) (Classical.decPred _) (range (X + 1))).card ≤
        B * (X : ℝ) ^ ε := by
  classical
  exact count_from_witnesses R (unavoidable_witness hd) ep

end
end ApproxDegOr.Nearest
