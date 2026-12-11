import ApproxDegOr.Rounding.SignCount

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# The pairing criterion, `⇐` direction (`thm:pairing` of [Lee])

If each interior node `t_k` of the oscillating interpolant `D` has a *trapped*
partner — a further root of `D − σ_k` in `[t_k − 1, t_k + 1]` — then `D`
certifies: `|D(z)| ≤ 1` at every integer `z ∈ [0, N]`.

The clean route works with `D² − 1` (degree `2d`), whose roots are all `d+1`
nodes together with all `d−1` interior partners — exactly `2d` of them, with no
parity-of-sign bookkeeping.  For a non-root grid point `z` the count of roots
above `z` is `2·(interior nodes above z) + 1` — odd, because each interior
node/partner pair contributes evenly (no integer lies strictly between a node
and its trapped partner) and the endpoint node `t_d = N` contributes one.  The
sign-counting lemma then gives `D²(z) − 1 < 0`, i.e. `|D(z)| < 1`; at roots
`|D(z)| = 1`.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- Integer nodes at least one step apart satisfy `j − i ≤ t j − t i`. -/
private lemma tchain {d : ℕ} {t : ℕ → ℤ} (hgap : ∀ i, i < d → t i < t (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ d → (j : ℤ) - i ≤ t j - t i := by
  intro i j
  induction j with
  | zero => intro hij _; have : i = 0 := Nat.le_zero.mp hij; subst this; simp
  | succ m ih =>
    intro hij hjd
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · have h1 := ih (by omega) (by omega)
      have h2 := hgap m (by omega)
      push_cast at h1 ⊢
      omega
    · have : i = m + 1 := by omega
      subst this; simp

private lemma neg_one_pow_eq_mod {m n : ℕ} (h : (-1 : ℝ) ^ m = (-1 : ℝ) ^ n) :
    m % 2 = n % 2 := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · rw [Nat.even_iff] at hm hn; omega
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [Nat.odd_iff] at hm hn; omega

/-- **The pairing criterion (`⇐`), with multiplicity.**  Let `D` be a degree-`d`
real polynomial (`d ≥ 1`) with positive leading coefficient, taking the values
`(-1)^{d+k}` at integer nodes `t_0 = 0 < t_1 < ⋯ < t_d = N`.  Suppose every interior node `t_k` has a *trapped partner*
`ρ_k ∈ [t_k−1, t_k+1]` accounting for a second root of `D − (-1)^{d+k}` there:
`(X − t_k)(X − ρ_k) ∣ (D − (-1)^{d+k})`.  (This holds both when `ρ_k` is a
distinct further root and when `ρ_k = t_k` is a double root.)  Then `|D(z)| ≤ 1`
at every integer `z ∈ [0, N]`. -/
theorem pairing_certifies_strict {D : ℝ[X]} {d : ℕ} {t : ℕ → ℤ} {ρ : ℕ → ℝ} {N : ℤ}
    (hd : 1 ≤ d) (hdeg : D.natDegree = d) (hlc : 0 < D.leadingCoeff)
    (hgap : ∀ i, i < d → t i < t (i + 1))
    (ht0 : t 0 = 0) (htd : t d = N)
    (hval : ∀ k, k ≤ d → D.eval ((t k : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k))
    (htrap : ∀ k, 0 < k → k < d →
      ((t k : ℝ) - 1 ≤ ρ k ∧ ρ k ≤ (t k : ℝ) + 1) ∧
        (X - C ((t k : ℤ) : ℝ)) * (X - C (ρ k)) ∣ (D - C ((-1 : ℝ) ^ (d + k)))) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N → |D.eval ((z : ℤ) : ℝ)| ≤ 1 := by
  classical
  have hD0 : D ≠ 0 := fun h => by rw [h] at hlc; simp at hlc
  -- basic node monotonicity facts
  have hmono : ∀ i j, i < j → j ≤ d → t i < t j := by
    intro i j hij hjd
    have h := tchain hgap (le_of_lt hij) hjd
    omega
  -- the polynomial p = D² − 1
  set p : ℝ[X] := D ^ 2 - 1 with hp
  have hpdeg : p.natDegree = 2 * d := by
    rw [hp, show (1 : ℝ[X]) = C 1 from (C_1).symm, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_pow, hdeg]
  have hp0 : p ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hpdeg; omega
  have hplc : 0 < p.leadingCoeff := by
    have h2d : (D ^ 2).natDegree = 2 * d := by rw [Polynomial.natDegree_pow, hdeg]
    have hc : p.leadingCoeff = D.leadingCoeff ^ 2 := by
      change p.coeff p.natDegree = D.leadingCoeff ^ 2
      rw [hpdeg, hp, Polynomial.coeff_sub, show (1 : ℝ[X]) = C 1 from (C_1).symm,
        Polynomial.coeff_C, if_neg (by omega : (2 * d : ℕ) ≠ 0), sub_zero,
        show (D ^ 2).coeff (2 * d) = D.leadingCoeff ^ 2 from by
          rw [show (2 * d : ℕ) = (D ^ 2).natDegree from h2d.symm]
          exact Polynomial.leadingCoeff_pow D 2]
    rw [hc]; exact pow_pos hlc 2
  -- p(x) = D(x)² − 1
  have hpeval : ∀ x : ℝ, p.eval x = (D.eval x) ^ 2 - 1 := by
    intro x; rw [hp]; simp
  -- root characterization: p.IsRoot x ↔ D(x)² = 1
  have hproot : ∀ x : ℝ, p.IsRoot x ↔ (D.eval x) ^ 2 = 1 := by
    intro x; rw [Polynomial.IsRoot, hpeval]; constructor <;> intro h <;> linarith
  -- nodes and interior indices
  set I : Finset ℕ := (range (d + 1)).filter (fun k => 0 < k ∧ k < d) with hI
  -- the two root families
  have hnode_root : ∀ k, k ≤ d → p.IsRoot ((t k : ℤ) : ℝ) := by
    intro k hk; rw [hproot, hval k hk]; rw [← pow_mul]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hσ2 : ∀ k : ℕ, ((-1 : ℝ) ^ (d + k)) ^ 2 = 1 := fun k => by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hpartD : ∀ k, 0 < k → k < d → D.eval (ρ k) = (-1 : ℝ) ^ (d + k) := by
    intro k hk0 hkd
    have h1 : (X - C (ρ k)) ∣ (D - C ((-1 : ℝ) ^ (d + k))) :=
      dvd_trans (dvd_mul_left _ _) (htrap k hk0 hkd).2
    have h2 := Polynomial.dvd_iff_isRoot.mp h1
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h2
    exact h2
  have hpart_root : ∀ k, 0 < k → k < d → p.IsRoot (ρ k) := by
    intro k hk0 hkd
    rw [hproot, hpartD k hk0 hkd, ← pow_mul]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hdvdp : ∀ k, 0 < k → k < d → (X - C ((t k : ℤ) : ℝ)) * (X - C (ρ k)) ∣ p := by
    intro k hk0 hkd
    have hfac : (D - C ((-1 : ℝ) ^ (d + k))) * (D + C ((-1 : ℝ) ^ (d + k))) = p := by
      have h1 : C ((-1 : ℝ) ^ (d + k)) * C ((-1 : ℝ) ^ (d + k)) = 1 := by
        rw [← C_mul, ← sq, hσ2 k, C_1]
      rw [hp]; linear_combination -h1
    exact dvd_trans (htrap k hk0 hkd).2 ⟨_, hfac.symm⟩
  -- same value ⇒ same parity of index
  have hsigma_eq : ∀ a b : ℕ, (-1 : ℝ) ^ (d + a) = (-1 : ℝ) ^ (d + b) → a % 2 = b % 2 := by
    intro a b h; have := neg_one_pow_eq_mod h; omega
  -- distinctness helper: two listed roots with equal underlying value coincide only trivially
  -- node t a vs node t b
  have hnode_inj : Set.InjOn (fun k => ((t k : ℤ) : ℝ)) ↑(range (d + 1)) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have hab2 : ((t a : ℤ) : ℝ) = ((t b : ℤ) : ℝ) := hab
    have hab' : t a = t b := by exact_mod_cast hab2
    by_contra hne
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab' (ne_of_lt (hmono a b h (by omega)))
    · exact hne h
    · exact absurd hab'.symm (ne_of_lt (hmono b a h (by omega)))
  -- window bound: |ρ_k − t_k| ≤ 1 for interior k
  have hρwin : ∀ k, 0 < k → k < d → |ρ k - (t k : ℝ)| ≤ 1 := by
    intro k hk0 hkd
    obtain ⟨⟨h1, h2⟩, _⟩ := htrap k hk0 hkd
    rw [abs_le]; constructor <;> linarith
  -- Two distinct nodes of the same level have an intervening opposite level.
  have separated {a b : ℕ} (hab : a < b) (hbd : b ≤ d) (hp : a % 2 = b % 2) :
      t a < t (a+1) ∧ t (a+1) < t b :=
    ⟨hgap a (by omega), hmono _ _ (by omega) hbd⟩
  have hgap2 {a b : ℕ} (had : a ≤ d) (hbd : b ≤ d) (hp : a % 2 = b % 2) (hne : a ≠ b) :
      2 ≤ |(t a : ℝ) - t b| := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨h1,h2⟩ := separated h hbd hp
      rw [abs_sub_comm, abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (by omega : t a ≤ t b))]
      exact_mod_cast (show 2 ≤ t b - t a by omega)
    · obtain ⟨h1,h2⟩ := separated h had hp.symm
      rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (by omega : t b ≤ t a))]
      exact_mod_cast (show 2 ≤ t a - t b by omega)
  have no_shared {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < d)
      (hr : ρ a = ρ b) : False := by
    have hσ : (-1 : ℝ) ^ (d+a) = (-1 : ℝ) ^ (d+b) := by
      rw [← hpartD a ha (by omega), ← hpartD b (by omega) hb, hr]
    obtain ⟨h1,h2⟩ := separated hab (by omega) (hsigma_eq a b hσ)
    have hl : (t a : ℝ)+1 ≤ t (a+1) := by exact_mod_cast (show t a+1 ≤ t (a+1) by omega)
    have hu : (t (a+1) : ℝ) ≤ (t b : ℝ)-1 := by exact_mod_cast (show t (a+1) ≤ t b-1 by omega)
    have hw := (htrap a ha (by omega)).1.2
    have hw' := (htrap b (by omega) hb).1.1
    have hit : ρ a = (t (a+1) : ℝ) := by linarith
    have hop := hpartD a ha (by omega)
    rw [hit, hval (a+1) (by omega), ← Nat.add_assoc, pow_succ] at hop
    have := hσ2 a
    nlinarith
  have hρ_inj : Set.InjOn ρ ↑I := by
    intro a ha b hb hab
    simp only [hI, coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (no_shared ha.2.1 h hb.2.2 hab)
    · exact h
    · exact False.elim (no_shared hb.2.1 h ha.2.2 hab.symm)
  have hIeq : I = Finset.Ioo 0 d := by
    rw [hI]; ext k; simp only [mem_filter, mem_range, Finset.mem_Ioo]; omega
  have hIcard : I.card = d - 1 := by rw [hIeq, Nat.card_Ioo, Nat.sub_zero]
  -- the root families as multisets (a partner may coincide with its node)
  set nodesMs : Multiset ℝ := (range (d + 1)).val.map (fun k => ((t k : ℤ) : ℝ)) with hnodesMs
  set partsMs : Multiset ℝ := I.val.map ρ with hpartsMs
  set M : Multiset ℝ := nodesMs + partsMs with hM
  have hnodesNodup : nodesMs.Nodup := by
    rw [hnodesMs]
    exact (range (d + 1)).nodup.map_on
      (fun a ha b hb => hnode_inj (Finset.mem_coe.mpr (Finset.mem_val.mp ha))
        (Finset.mem_coe.mpr (Finset.mem_val.mp hb)))
  have hpartsNodup : partsMs.Nodup := by
    rw [hpartsMs]
    exact I.nodup.map_on (fun a ha b hb => hρ_inj (Finset.mem_coe.mpr (Finset.mem_val.mp ha))
      (Finset.mem_coe.mpr (Finset.mem_val.mp hb)))
  have hMcard : Multiset.card M = 2 * d := by
    rw [hM, Multiset.card_add, hnodesMs, hpartsMs, Multiset.card_map, Multiset.card_map]
    change (range (d + 1)).card + I.card = 2 * d
    rw [card_range, hIcard]; omega
  -- M is a sub-multiset of the roots of p
  have hMle : M ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro v
    rw [hM, Multiset.count_add, Polynomial.count_roots]
    have hnc : nodesMs.count v ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodesNodup v
    have hpc : partsMs.count v ≤ 1 := Multiset.nodup_iff_count_le_one.mp hpartsNodup v
    rcases Nat.lt_or_ge (nodesMs.count v + partsMs.count v) 2 with hsmall | hge
    · rcases Nat.eq_zero_or_pos (nodesMs.count v + partsMs.count v) with h0 | hpos
      · omega
      · have hvmem : v ∈ M := by rw [hM, ← Multiset.count_pos, Multiset.count_add]; omega
        have hvroot : p.IsRoot v := by
          rw [hM, Multiset.mem_add, hnodesMs, hpartsMs, Multiset.mem_map, Multiset.mem_map] at hvmem
          rcases hvmem with ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩
          · exact hnode_root j (by have := mem_range.mp (Finset.mem_val.mp hj); omega)
          · obtain ⟨hk0, hkd⟩ : 0 < k ∧ k < d := by
              have hk' := Finset.mem_val.mp hk; simp only [hI, mem_filter, mem_range] at hk'; omega
            exact hpart_root k hk0 hkd
        have := (Polynomial.rootMultiplicity_pos hp0).mpr hvroot
        omega
    · have ha1 : nodesMs.count v = 1 := by omega
      have hb1 : partsMs.count v = 1 := by omega
      obtain ⟨j, hj, hjv⟩ : ∃ j, j ∈ range (d + 1) ∧ ((t j : ℤ) : ℝ) = v := by
        have hmem : v ∈ nodesMs := Multiset.count_pos.mp (by omega)
        rw [hnodesMs, Multiset.mem_map] at hmem
        obtain ⟨j, hj, hjv⟩ := hmem; exact ⟨j, Finset.mem_val.mp hj, hjv⟩
      obtain ⟨k, hk, hkv⟩ : ∃ k, k ∈ I ∧ ρ k = v := by
        have hmem : v ∈ partsMs := Multiset.count_pos.mp (by omega)
        rw [hpartsMs, Multiset.mem_map] at hmem
        obtain ⟨k, hk, hkv⟩ := hmem; exact ⟨k, Finset.mem_val.mp hk, hkv⟩
      have hjd : j ≤ d := by have := mem_range.mp hj; omega
      obtain ⟨hk0, hkd⟩ : 0 < k ∧ k < d := by simp only [hI, mem_filter, mem_range] at hk; omega
      have hval_eq : ((t j : ℤ) : ℝ) = ρ k := by rw [hjv, hkv]
      have hσ : (-1 : ℝ) ^ (d + j) = (-1 : ℝ) ^ (d + k) := by
        rw [← hval j hjd, hval_eq, hpartD k hk0 hkd]
      have hjk : j = k := by
        by_contra hjk
        have h4 := hgap2 hjd (by omega : k ≤ d) (hsigma_eq j k hσ) hjk
        have hw : |ρ k - (t k : ℝ)| ≤ 1 := hρwin k hk0 hkd
        rw [← hval_eq] at hw
        linarith
      subst hjk
      have hρtk : ρ j = ((t j : ℤ) : ℝ) := by rw [hkv, ← hjv]
      have hdvd2 : (X - C v) ^ 2 ∣ p := by
        have h := hdvdp j hk0 hkd
        rw [hρtk, ← sq, hjv] at h; exact h
      have := (Polynomial.le_rootMultiplicity_iff hp0).mpr hdvd2
      omega
  have hroots_eq : M = p.roots :=
    Multiset.eq_of_le_of_card_le hMle (by rw [hMcard, ← hpdeg]; exact Polynomial.card_roots' p)
  have hsplits : p.Splits :=
    Polynomial.splits_iff_card_roots.mpr (by rw [← hroots_eq, hMcard, hpdeg])
  -- the grid bound
  intro z hz0 hzN
  set zR : ℝ := ((z : ℤ) : ℝ) with hzR
  suffices hsq : (D.eval zR) ^ 2 ≤ 1 by
    rw [abs_le]; constructor <;> nlinarith [hsq]
  by_cases hroot : p.IsRoot zR
  · rw [hproot] at hroot; linarith
  · have hzne0 : z ≠ 0 := by
      rintro rfl; exact hroot (by rw [hzR]; simpa [ht0] using hnode_root 0 (by omega))
    have hzneN : z ≠ N := by
      rintro rfl; exact hroot (by rw [hzR, ← htd]; exact hnode_root d (le_refl d))
    have hpair : ∀ k ∈ I, (zR < ρ k) ↔ (zR < ((t k : ℤ) : ℝ)) := by
      intro k hk
      obtain ⟨hk0, hkd⟩ : 0 < k ∧ k < d := by simpa [hIeq, Finset.mem_Ioo] using hk
      have hwin := htrap k hk0 hkd
      have hge : ((t k : ℤ) : ℝ) - 1 ≤ ρ k := hwin.1.1
      have hub : ρ k ≤ ((t k : ℤ) : ℝ) + 1 := hwin.1.2
      have hzρ : zR ≠ ρ k := fun h => hroot (h ▸ hpart_root k hk0 hkd)
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have hz1 : (t k : ℤ) ≤ z := by rw [hzR] at hc; exact_mod_cast hc
        have hz2 : (z : ℤ) < t k + 1 := by
          have h3 : zR < ((t k : ℤ) : ℝ) + 1 := lt_of_lt_of_le h hub
          have h4 : ((z : ℤ) : ℝ) < ((t k + 1 : ℤ) : ℝ) := by rw [hzR] at h3; push_cast at h3 ⊢; linarith
          exact_mod_cast h4
        have hzeq : z = t k := by omega
        exact hroot (by rw [hzR, hzeq]; exact hnode_root k (by omega))
      · intro h
        have hz1 : (z : ℤ) < t k := by rw [hzR] at h; exact_mod_cast h
        have hzle : zR ≤ ((t k : ℤ) : ℝ) - 1 := by
          have h4 : ((z : ℤ) : ℝ) ≤ ((t k - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (z : ℤ) ≤ t k - 1)
          rw [hzR]; push_cast at h4 ⊢; linarith
        rcases eq_or_lt_of_le (le_trans hzle hge) with h' | h'
        · exact absurd h' hzρ
        · exact h'
    have hcard_odd : Odd (p.roots.countP (fun r => zR < r)) := by
      rw [← hroots_eq, hM, Multiset.countP_add, hnodesMs, hpartsMs]
      simp only [Multiset.countP_map]
      have hnodeF : ((range (d + 1)).val.filter (fun k => zR < ((t k : ℤ) : ℝ))).card
          = ((range (d + 1)).filter (fun k => zR < ((t k : ℤ) : ℝ))).card := by
        rw [← Finset.filter_val]; rfl
      have hpartF : (I.val.filter (fun k => zR < ρ k)).card
          = (I.filter (fun k => zR < ((t k : ℤ) : ℝ))).card := by
        rw [← Finset.filter_val]
        exact congrArg Finset.card (Finset.filter_congr hpair)
      rw [hnodeF, hpartF]
      have hsplitI : (range (d + 1)).filter (fun k => zR < ((t k : ℤ) : ℝ))
          = I.filter (fun k => zR < ((t k : ℤ) : ℝ))
            ∪ ({0, d} : Finset ℕ).filter (fun k => zR < ((t k : ℤ) : ℝ)) := by
        rw [← Finset.filter_union]; congr 1
        rw [hIeq]; ext k; simp only [mem_union, Finset.mem_Ioo, mem_insert, mem_singleton,
          mem_range]; omega
      have hID : Disjoint I ({0, d} : Finset ℕ) := by
        rw [hIeq]; simp only [Finset.disjoint_left, Finset.mem_Ioo, mem_insert, mem_singleton]; omega
      have hsplit_disj : Disjoint (I.filter (fun k => zR < ((t k : ℤ) : ℝ)))
          (({0, d} : Finset ℕ).filter (fun k => zR < ((t k : ℤ) : ℝ))) :=
        hID.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbd : (({0, d} : Finset ℕ).filter (fun k => zR < ((t k : ℤ) : ℝ))) = {d} := by
        ext k
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hk | hk, hlt⟩
          · subst hk; rw [ht0] at hlt
            exfalso; revert hlt; rw [hzR]; push_cast
            have : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz0
            intro hlt; linarith
          · exact hk
        · rintro rfl
          refine ⟨Or.inr rfl, ?_⟩
          rw [htd, hzR]; push_cast
          have : (z : ℝ) < (N : ℝ) := by
            have : z < N := lt_of_le_of_ne hzN hzneN
            exact_mod_cast this
          linarith
      rw [hsplitI, Finset.card_union_of_disjoint hsplit_disj, hbd, card_singleton]
      exact ⟨(I.filter (fun k => zR < ((t k : ℤ) : ℝ))).card, by ring⟩
    have hsign := sign_eval hp0 hsplits hroot hplc
    obtain ⟨m, hm⟩ := hcard_odd
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    rw [hm, hpow] at hsign
    have hlt0 : p.eval zR < 0 := by linarith
    rw [hpeval] at hlt0
    linarith

/-- Pairing criterion under the original gap-two hypothesis. -/
theorem pairing_certifies {D : ℝ[X]} {d : ℕ} {t : ℕ → ℤ} {ρ : ℕ → ℝ} {N : ℤ}
    (hd : 1 ≤ d) (hdeg : D.natDegree = d) (hlc : 0 < D.leadingCoeff)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1))
    (ht0 : t 0 = 0) (htd : t d = N)
    (hval : ∀ k, k ≤ d → D.eval ((t k : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k))
    (htrap : ∀ k, 0 < k → k < d →
      ((t k : ℝ) - 1 ≤ ρ k ∧ ρ k ≤ (t k : ℝ) + 1) ∧
        (X - C ((t k : ℤ) : ℝ)) * (X - C (ρ k)) ∣ (D - C ((-1 : ℝ) ^ (d + k)))) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N → |D.eval ((z : ℤ) : ℝ)| ≤ 1 :=
  pairing_certifies_strict hd hdeg hlc (fun i hi => by have := hgap i hi; omega) ht0 htd hval htrap

end ApproxDegOr
