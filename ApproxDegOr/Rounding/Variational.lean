import ApproxDegOr.Rounding.Exchange
import ApproxDegOr.Rounding.Pairing

set_option linter.style.header false
set_option maxHeartbeats 1000000

/-!
# The variational criterion (`thm:variational` of [Lee])

`thm:variational` states that, in the gap-`≥ 2` regime, a support `P` certifies
(`|D_P| ≤ 1` on the grid) **iff** it is a one-node local minimum of the dual
objective `B`.  **Both directions are formalized here.**

* Easy direction (`(i) ⇒ (iii)`, hence `(i) ⇒ (ii)`), `Bval_le_of_certified` /
  `certify_imp_localmin`: needs only the exchange identity.  If the move target
  `u` satisfies `|D_P(u)| ≤ 1`, then `σ_k D_P(u) ≤ 1`, so the move does not
  strictly decrease `B` (`Bval_lt_iff`).  This is the "local implies global"
  foundation of `rem:variational`: since the certified support attains the
  global minimum of `B`, one-node local minimality forces global minimality.

* Hard direction (`(ii) ⇒ (i)`, local minimality implies certification),
  `localmin_imp_certify`: local minimality gives `σ_k D_P(t_k ± 1) ≤ 1` at each
  interior node; `partner_of_bounds` extracts a trapped partner `ρ_k` by the
  intermediate value theorem (the IVT step), and the *with-multiplicity*
  `pairing_certifies` — fed the interpolant's exact degree `d`
  (`DP_natDegree_eq`) and positive leading coefficient (`DP_leadingCoeff_pos`) —
  concludes `|D_P| ≤ 1` on the grid.  The degenerate case `D_P′(t_k) = 0`
  (double root at an interior node) is handled uniformly by the divisibility
  hypothesis `(X − t_k)(X − ρ_k) ∣ (D_P − σ_k)`.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- **Partner extraction (the IVT step of `thm:variational`, `(ii) ⇒ (i)`).**
If a real polynomial `D` takes a value `σ` with `σ² = 1` at `τ` and both
one-step moves satisfy `σ · D(τ ± 1) ≤ 1`, then `D − σ` has a paired root
`ρ ∈ [τ − 1, τ + 1]`:  `(X − τ)(X − ρ) ∣ (D − σ)`.

The polynomial `h := (D − σ)/(X − τ)` satisfies `σ·h(τ − 1) ≥ 0 ≥ σ·h(τ + 1)`
(from the two bounds and `D(τ) = σ`), so by the intermediate value theorem it
has a root `ρ` in `[τ − 1, τ + 1]`.  If `ρ ≠ τ` this is a genuine second root
of `D − σ`; if the IVT lands on `ρ = τ` (exactly the degenerate case
`D′(τ) = 0`) it is the double root `(X − τ)²`.  Either way the product divides,
which is precisely the trapped-partner hypothesis of `pairing_certifies`. -/
lemma partner_of_bounds {D : ℝ[X]} {σ τ : ℝ} (hσ : σ ^ 2 = 1)
    (hnode : D.eval τ = σ)
    (hlo : σ * D.eval (τ - 1) ≤ 1) (hhi : σ * D.eval (τ + 1) ≤ 1) :
    ∃ ρ : ℝ, τ - 1 ≤ ρ ∧ ρ ≤ τ + 1 ∧
      (X - C τ) * (X - C ρ) ∣ (D - C σ) := by
  have hσne : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hσσ : σ * σ = 1 := by rw [← sq]; exact hσ
  -- factor `X - τ` out of `D - σ`
  have hroot : (D - C σ).IsRoot τ := by rw [IsRoot, eval_sub, eval_C, hnode, sub_self]
  obtain ⟨h, hh⟩ := dvd_iff_isRoot.mpr hroot
  have hev : ∀ x : ℝ, D.eval x - σ = (x - τ) * h.eval x := by
    intro x
    have hc := congrArg (eval x) hh
    simpa only [eval_sub, eval_mul, eval_C, eval_X] using hc
  -- signs of `σ·h` at the two endpoints
  have hhi' : σ * h.eval (τ + 1) ≤ 0 := by
    have h1 := hev (τ + 1)
    have hval : h.eval (τ + 1) = D.eval (τ + 1) - σ := by
      rw [show (τ + 1 - τ) = (1 : ℝ) from by ring, one_mul] at h1; linarith
    rw [hval]; nlinarith [hhi, hσσ]
  have hlo' : 0 ≤ σ * h.eval (τ - 1) := by
    have h1 := hev (τ - 1)
    have hval : h.eval (τ - 1) = σ - D.eval (τ - 1) := by
      rw [show (τ - 1 - τ) = (-1 : ℝ) from by ring] at h1; linarith
    rw [hval]; nlinarith [hlo, hσσ]
  -- IVT on `F := C σ * h`
  set F : ℝ[X] := C σ * h with hF
  have hFcont : ContinuousOn (fun x => F.eval x) (Set.Icc (τ - 1) (τ + 1)) :=
    (Polynomial.continuous F).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun x => F.eval x) (τ + 1)) ((fun x => F.eval x) (τ - 1)) :=
    Set.mem_Icc.mpr ⟨by simpa only [hF, eval_mul, eval_C] using hhi',
      by simpa only [hF, eval_mul, eval_C] using hlo'⟩
  obtain ⟨ρ, hρI, hρ0⟩ := intermediate_value_Icc' (by linarith : τ - 1 ≤ τ + 1) hFcont hmem
  rw [Set.mem_Icc] at hρI
  refine ⟨ρ, hρI.1, hρI.2, ?_⟩
  -- `h(ρ) = 0`, so `(X - ρ) ∣ h` and the product divides `(X - τ)·h = D - σ`
  have hhρ : h.eval ρ = 0 := by
    have hz : σ * h.eval ρ = 0 := by simpa only [hF, eval_mul, eval_C] using hρ0
    exact (mul_eq_zero.mp hz).resolve_left hσne
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show h.IsRoot ρ from hhρ)
  rw [hh, hg]; exact ⟨g, by ring⟩

/-! ### Degree and leading coefficient of the oscillating interpolant

To feed `DP` into `pairing_certifies` we need its exact degree `d` and a
positive leading coefficient.  Both come from root counting: the `d+1`
alternating node values force a sign change in each of the `d` gaps, giving `d`
distinct roots, so `natDegree ≥ d`; with `natDegree ≤ d` this is an equality,
and the split form pins the sign of the leading coefficient from
`D_P(t_d) = (-1)^{2d} = 1 > 0`. -/

/-- Between consecutive nodes the interpolant changes sign, so it has a root
strictly inside each gap `(t i, t (i+1))`. -/
lemma DP_root_in_gap {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1))
    {i : ℕ} (hi : i < d) :
    ∃ r : ℝ, t i < r ∧ r < t (i + 1) ∧ (DP d t).eval r = 0 := by
  have hinj := injOn_of_adj hadj
  have hlt : t i < t (i + 1) := hadj i hi
  have hcont : ContinuousOn (fun x => (DP d t).eval x) (Set.Icc (t i) (t (i + 1))) :=
    (Polynomial.continuous _).continuousOn
  have hvi : (DP d t).eval (t i) = (-1 : ℝ) ^ (d + i) := DP_eval_node hinj (by omega)
  have hvi1 : (DP d t).eval (t (i + 1)) = (-1 : ℝ) ^ (d + i + 1) := by
    have h := DP_eval_node hinj (show i + 1 ≤ d by omega)
    rwa [show d + (i + 1) = d + i + 1 from by ring] at h
  rcases Nat.even_or_odd (d + i) with he | ho
  · have s1 : (DP d t).eval (t i) = 1 := by rw [hvi, he.neg_one_pow]
    have s2 : (DP d t).eval (t (i + 1)) = -1 := by rw [hvi1, pow_succ, he.neg_one_pow]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc ((DP d t).eval (t (i + 1))) ((DP d t).eval (t i)) := by
      rw [s1, s2]; exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    obtain ⟨r, hrI, hr0⟩ := intermediate_value_Icc' (le_of_lt hlt) hcont hmem
    simp only [] at hr0
    rw [Set.mem_Icc] at hrI
    refine ⟨r, lt_of_le_of_ne hrI.1 fun h => ?_, lt_of_le_of_ne hrI.2 fun h => ?_, hr0⟩
    · rw [← h, s1] at hr0; norm_num at hr0
    · rw [h, s2] at hr0; norm_num at hr0
  · have s1 : (DP d t).eval (t i) = -1 := by rw [hvi, ho.neg_one_pow]
    have s2 : (DP d t).eval (t (i + 1)) = 1 := by rw [hvi1, pow_succ, ho.neg_one_pow]; norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc ((DP d t).eval (t i)) ((DP d t).eval (t (i + 1))) := by
      rw [s1, s2]; exact Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    obtain ⟨r, hrI, hr0⟩ := intermediate_value_Icc (le_of_lt hlt) hcont hmem
    simp only [] at hr0
    rw [Set.mem_Icc] at hrI
    refine ⟨r, lt_of_le_of_ne hrI.1 fun h => ?_, lt_of_le_of_ne hrI.2 fun h => ?_, hr0⟩
    · rw [← h, s1] at hr0; norm_num at hr0
    · rw [h, s2] at hr0; norm_num at hr0

/-- The `d` gap roots of `DP`, collected as a `Finset` of cardinality `d`, all
strictly below the last node `t d`. -/
lemma DP_roots_finset {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1)) :
    ∃ S : Finset ℝ, S.card = d ∧ (∀ x ∈ S, (DP d t).IsRoot x) ∧ (∀ x ∈ S, x < t d) := by
  have hpr : ∀ i, ∃ r : ℝ, i < d → (t i < r ∧ r < t (i + 1) ∧ (DP d t).eval r = 0) := by
    intro i
    by_cases hi : i < d
    · obtain ⟨r, h1, h2, h3⟩ := DP_root_in_gap hadj hi; exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hr using hpr
  have hmono : ∀ i j, i < j → j < d → r i < r j := by
    intro i j hij hjd
    have h1 := (hr i (by omega)).2.1
    have h2 := (hr j (by omega)).1
    have h3 : t (i + 1) ≤ t j := chain_le hadj (by omega) (by omega)
    linarith
  have hinjr : Set.InjOn r ↑(range d) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    by_contra hne'
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (ne_of_lt (hmono a b h hb))
    · exact hne' h
    · exact absurd hab.symm (ne_of_lt (hmono b a h ha))
  refine ⟨(range d).image r, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hinjr, card_range]
  · intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
    exact (hr i (mem_range.mp hi)).2.2
  · intro x hx; rw [mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
    have hid := mem_range.mp hi
    have h1 := (hr i hid).2.1
    have h2 : t (i + 1) ≤ t d := chain_le hadj (by omega) (by omega)
    linarith

/-- **`DP` has degree exactly `d`.** -/
lemma DP_natDegree_eq {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1)) (hd : 1 ≤ d) :
    (DP d t).natDegree = d := by
  have hinj := injOn_of_adj hadj
  have hne : DP d t ≠ 0 := by
    intro h
    have h0 := DP_eval_node hinj (Nat.zero_le d)
    rw [h, eval_zero] at h0
    exact pow_ne_zero (d + 0) (by norm_num : (-1 : ℝ) ≠ 0) h0.symm
  obtain ⟨S, hSc, hSr, _⟩ := DP_roots_finset hadj
  have hge : d ≤ (DP d t).natDegree :=
    calc d = S.card := hSc.symm
      _ = Multiset.card S.val := rfl
      _ ≤ Multiset.card (DP d t).roots := Multiset.card_le_card (val_le_roots hne hSr)
      _ ≤ (DP d t).natDegree := card_roots' (DP d t)
  exact le_antisymm (DP_natDegree_le hinj) hge

/-- **`DP` has positive leading coefficient.** -/
lemma DP_leadingCoeff_pos {d : ℕ} {t : ℕ → ℝ} (hadj : ∀ i, i < d → t i < t (i + 1)) (hd : 1 ≤ d) :
    0 < (DP d t).leadingCoeff := by
  have hinj := injOn_of_adj hadj
  have hdeg := DP_natDegree_eq hadj hd
  have hne : DP d t ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  obtain ⟨S, hSc, hSr, hSlt⟩ := DP_roots_finset hadj
  have hle : S.val ≤ (DP d t).roots := val_le_roots hne hSr
  have hcard : Multiset.card (DP d t).roots ≤ Multiset.card S.val := by
    rw [show Multiset.card S.val = S.card from rfl, hSc]
    exact le_of_le_of_eq (card_roots' (DP d t)) hdeg
  have hrootseq : S.val = (DP d t).roots := Multiset.eq_of_le_of_card_le hle hcard
  have hsplits : (DP d t).Splits := by
    rw [splits_iff_card_roots, ← hrootseq]
    change Multiset.card S.val = (DP d t).natDegree
    rw [hdeg]; exact hSc
  have hevd : (DP d t).eval (t d) = 1 := by
    rw [DP_eval_node hinj (le_refl d), show d + d = 2 * d from by ring, pow_mul]; norm_num
  have hprodpos : 0 < (Multiset.map (fun r => t d - r) (DP d t).roots).prod := by
    refine Multiset.prod_pos fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    rw [← hrootseq] at hr
    have := hSlt r (Finset.mem_val.mp hr)
    linarith
  have heq := hsplits.eval_eq_prod_roots (t d)
  rw [hevd] at heq
  by_contra hlc
  push_neg at hlc
  nlinarith [heq, hprodpos, hlc]

/-- **The variational criterion, hard direction (`thm:variational`, `(ii) ⇒
(i)`).**  For strictly increasing integer nodes `t_0 = 0 < ⋯ < t_d = N`,
if `t` is a one-node local minimum of `B` — witnessed here by the two unit
moves at each interior node not decreasing `B`, i.e. `σ_k D_P(t_k ± 1) ≤ 1` —
then `D_P` certifies: `|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]`.

Each interior node yields a trapped partner by `partner_of_bounds`, and the
`with`-multiplicity `pairing_certifies` closes the argument (including the
degenerate double-root case `D_P′(t_k) = 0`). -/
theorem localmin_imp_certify_strict {d : ℕ} {t : ℕ → ℤ} {N : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i < t (i + 1))
    (ht0 : t 0 = 0) (htd : t d = N)
    (hbounds : ∀ k, 0 < k → k < d →
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1 ∧
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  classical
  have hadj : ∀ i, i < d → (t i : ℝ) < (t (i + 1) : ℝ) := by
    intro i hi; have := hgap i hi; exact_mod_cast (show t i < t (i + 1) by omega)
  have hinj := injOn_of_adj hadj
  have hσsq : ∀ k : ℕ, ((-1 : ℝ) ^ (d + k)) ^ 2 = 1 := fun k => by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hpart : ∀ k, ∃ ρ : ℝ, 0 < k → k < d →
      (((t k : ℝ) - 1 ≤ ρ ∧ ρ ≤ (t k : ℝ) + 1) ∧
        (X - C ((t k : ℤ) : ℝ)) * (X - C ρ) ∣ (DP d (fun i => (t i : ℝ)) - C ((-1 : ℝ) ^ (d + k)))) := by
    intro k
    by_cases hk : 0 < k ∧ k < d
    · obtain ⟨hk0, hkd⟩ := hk
      have hnode : (DP d (fun i => (t i : ℝ))).eval ((t k : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k) :=
        DP_eval_node hinj (by omega)
      obtain ⟨hb1, hb2⟩ := hbounds k hk0 hkd
      have e1 : ((t k - 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) - 1 := by push_cast; ring
      have e2 : ((t k + 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [e1] at hb1; rw [e2] at hb2
      obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := partner_of_bounds (hσsq k) hnode hb1 hb2
      exact ⟨ρ, fun _ _ => ⟨⟨hρ1, hρ2⟩, hρ3⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose ρ hρ using hpart
  have hval : ∀ k, k ≤ d → (DP d (fun i => (t i : ℝ))).eval ((t k : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k) :=
    fun k hk => DP_eval_node hinj hk
  exact pairing_certifies_strict (D := DP d (fun i => (t i : ℝ))) hd (DP_natDegree_eq hadj hd)
    (DP_leadingCoeff_pos hadj hd) hgap ht0 htd hval (fun k hk0 hkd => hρ k hk0 hkd)

/-- The gap-two version of the unit-move criterion. -/
theorem localmin_imp_certify {d : ℕ} {t : ℕ → ℤ} {N : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1))
    (ht0 : t 0 = 0) (htd : t d = N)
    (hbounds : ∀ k, 0 < k → k < d →
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1 ∧
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1) :
    ∀ z : ℤ, 0 ≤ z → z ≤ N →
      |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 :=
  localmin_imp_certify_strict hd (fun i hi => by have := hgap i hi; omega) ht0 htd hbounds

/-- A single unit move `t_k ↦ t_k + s` (`s = ±1`) that does not decrease `B`
yields the one-sided bound `σ_k D_P(t_k + s) ≤ 1`, directly from the exchange
identity `Bval_lt_iff`. -/
lemma sigma_bound_of_unit_move {d : ℕ} {t : ℕ → ℤ} {n : ℤ}
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) (hnlt : ∀ i, i ≤ d → t i < n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hmin : Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
      Bval d (fun i => ((if i = k then t k + s else t i : ℤ) : ℝ)) (n : ℝ)) :
    (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + s : ℤ) : ℝ) ≤ 1 := by
  set t' : ℕ → ℝ := fun i => ((if i = k then t k + s else t i : ℤ) : ℝ) with ht'
  have hadjZ : ∀ i, i < d →
      (if i = k then t k + s else t i) < (if i + 1 = k then t k + s else t (i + 1)) := by
    intro i hi
    by_cases hik : i = k
    · rw [hik, if_pos rfl, if_neg (show k + 1 ≠ k by omega)]
      have hg := hgap k hkd
      rcases hs with rfl | rfl <;> omega
    · by_cases hik1 : i + 1 = k
      · rw [if_neg hik, if_pos hik1]
        have hg := hgap i hi
        rw [hik1] at hg
        rcases hs with rfl | rfl <;> omega
      · rw [if_neg hik, if_neg hik1]
        have hg := hgap i hi; omega
  have hadj : ∀ i, i < d → (fun i => (t i : ℝ)) i < (fun i => (t i : ℝ)) (i + 1) := by
    intro i hi
    change (t i : ℝ) < (t (i + 1) : ℝ)
    exact_mod_cast (show t i < t (i + 1) by have := hgap i hi; omega)
  have hadj' : ∀ i, i < d → t' i < t' (i + 1) := by
    intro i hi
    change ((if i = k then t k + s else t i : ℤ) : ℝ)
      < ((if i + 1 = k then t k + s else t (i + 1) : ℤ) : ℝ)
    exact_mod_cast hadjZ i hi
  have hagree : ∀ i, i ≤ d → i ≠ k → t' i = (fun i => (t i : ℝ)) i := by
    intro i _ hik
    change ((if i = k then t k + s else t i : ℤ) : ℝ) = (t i : ℝ)
    rw [if_neg hik]
  have hn : ∀ i, i ≤ d → (fun i => (t i : ℝ)) i < (n : ℝ) := by
    intro i hi; change (t i : ℝ) < (n : ℝ); exact_mod_cast hnlt i hi
  have ht'k : t' k = ((t k + s : ℤ) : ℝ) := by simp [ht']
  have hu1 : (fun i => (t i : ℝ)) (k - 1) < t' k := by
    rw [ht'k]; change (t (k - 1) : ℝ) < ((t k + s : ℤ) : ℝ)
    have hg := hgap (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at hg
    exact_mod_cast (show t (k - 1) < t k + s by rcases hs with rfl | rfl <;> omega)
  have hu2 : t' k < (fun i => (t i : ℝ)) (k + 1) := by
    rw [ht'k]; change ((t k + s : ℤ) : ℝ) < (t (k + 1) : ℝ)
    have hg := hgap k hkd
    exact_mod_cast (show t k + s < t (k + 1) by rcases hs with rfl | rfl <;> omega)
  have hiff := Bval_lt_iff hadj hadj' hk0 hkd hagree hn hu1 hu2
  have hnotlt : ¬ (Bval d t' (n : ℝ) < Bval d (fun i => (t i : ℝ)) (n : ℝ)) := not_lt.mpr hmin
  have hle : ¬ (1 < (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval (t' k)) :=
    fun h => hnotlt (hiff.mpr h)
  rw [ht'k] at hle
  exact not_lt.mp hle

/-- **The variational criterion, hard direction in honest `B`-form**
(`thm:variational`, `(ii) ⇒ (i)`).  If `t` is a one-node local minimum of `B` —
each of the `2(d-1)` unit-flip supports `t_k ↦ t_k ± 1` does not decrease `B` —
then `D_P` certifies: `|D_P(z)| ≤ 1` at every integer `z ∈ [0, t_d]`.

Combined with `certify_imp_localmin` (the `(i) ⇒ (iii)` direction), this is the
full biconditional of `thm:variational`: certification `⟺` one-node local
minimality of `B`. -/
theorem localmin_imp_certify_Bval {d : ℕ} {t : ℕ → ℤ} {n : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1))
    (ht0 : t 0 = 0) (hnlt : ∀ i, i ≤ d → t i < n)
    (hmin : ∀ k, 0 < k → k < d → ∀ s : ℤ, s = 1 ∨ s = -1 →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then t k + s else t i : ℤ) : ℝ)) (n : ℝ)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  refine localmin_imp_certify (N := t d) hd hgap ht0 rfl ?_
  intro k hk0 hkd
  refine ⟨?_, ?_⟩
  · have h := sigma_bound_of_unit_move hgap hnlt hk0 hkd (Or.inr rfl)
      (hmin k hk0 hkd (-1) (Or.inr rfl))
    rw [show ((t k - 1 : ℤ) : ℝ) = ((t k + (-1) : ℤ) : ℝ) from by push_cast; ring]
    exact h
  · exact sigma_bound_of_unit_move hgap hnlt hk0 hkd (Or.inl rfl)
      (hmin k hk0 hkd 1 (Or.inl rfl))

/-- **The inward reduction** (`prop:inwardred` of [Lee], abstract
core).  Suppose each interior node `k` carries an *inward direction*
`ε_k ∈ {+1, -1}` such that

* (adjacency) the *outward* unit move `t_k ↦ t_k − ε_k` does not decrease `B`, and
* (one-sided mirror bound, `conj:inward`) the *inward* value satisfies
  `σ_k D_P(t_k + ε_k) ≤ 1`.

Then `P` certifies.  This is the combinatorial content of `prop:inwardred`: an
adjacent-minimal rounding with gaps `≥ 2` supplies the first hypothesis (a
floor/ceil flip is a legal adjacent move) and `conj:inward` the second, with
`ε_k` the direction from `t_k` away from the ideal node `s_k`.  The analytic
input `conj:inward` (proved as `thm:inwardexp` for `n > 3.9 d²`) is taken here
as a hypothesis. -/
theorem inward_reduction {d : ℕ} {t : ℕ → ℤ} {n : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1))
    (ht0 : t 0 = 0) (hnlt : ∀ i, i ≤ d → t i < n)
    (ε : ℕ → ℤ) (hε : ∀ k, 0 < k → k < d → ε k = 1 ∨ ε k = -1)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then t k + (-ε k) else t i : ℤ) : ℝ)) (n : ℝ))
    (hinward : ∀ k, 0 < k → k < d →
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + ε k : ℤ) : ℝ) ≤ 1) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  refine localmin_imp_certify (N := t d) hd hgap ht0 rfl ?_
  intro k hk0 hkd
  have hout := sigma_bound_of_unit_move hgap hnlt hk0 hkd
    (by rcases hε k hk0 hkd with h | h <;> rw [h] <;> decide) (hadjmin k hk0 hkd)
  have hin := hinward k hk0 hkd
  rcases hε k hk0 hkd with h | h
  · rw [h] at hin
    refine ⟨?_, ?_⟩
    · rw [show (t k - 1 : ℤ) = t k + (-ε k) by rw [h]; ring]; exact hout
    · exact hin
  · rw [h] at hin
    refine ⟨?_, ?_⟩
    · rw [show (t k - 1 : ℤ) = t k + (-1 : ℤ) by ring]; exact hin
    · rw [show (t k + 1 : ℤ) = t k + (-ε k) by rw [h]; ring]; exact hout

/-- **Every adjacent-minimal rounding with gaps `≥ 2` certifies**
(`prop:inwardred` of [Lee]), granting the one-sided mirror bound
`conj:inward` as a hypothesis.

Let `t` be a *rounding* of real targets `s`: each interior node is a floor or
ceil of its target (`hround`).  Suppose:

* (adjacency-minimality, `hadjmin`) flipping any single interior node to the
  *other* rounding `⌊s_k⌋ + ⌈s_k⌉ − t_k` does not decrease `B`; and
* (`conj:inward`, `hinward`) the one-sided mirror bound holds on the side of
  `t_k` away from `s_k`: `σ_k D_P(t_k − 1) ≤ 1` when `t_k ≤ s_k` and
  `σ_k D_P(t_k + 1) ≤ 1` when `s_k ≤ t_k` (both when `t_k = s_k`).

Then `P` certifies.  The flip toward `s_k` supplies the near-side bound via the
exchange identity; `conj:inward` supplies the far side; when `s_k ∈ ℤ` the flip
is trivial and `conj:inward` supplies both.  The analytic input `conj:inward`
(`thm:inwardexp`, proved for `n > 3.9 d²`) is taken here as a hypothesis. -/
theorem rounding_certifies {d : ℕ} {t : ℕ → ℤ} {n : ℤ} (s : ℕ → ℝ) (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) (ht0 : t 0 = 0) (hnlt : ∀ i, i ≤ d → t i < n)
    (hround : ∀ k, 0 < k → k < d → t k = ⌊s k⌋ ∨ t k = ⌈s k⌉)
    (hadjmin : ∀ k, 0 < k → k < d →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ)) (n : ℝ))
    (hinward : ∀ k, 0 < k → k < d →
      ((t k : ℝ) ≤ s k →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k - 1 : ℤ) : ℝ) ≤ 1) ∧
      (s k ≤ (t k : ℝ) →
        (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + 1 : ℤ) : ℝ) ≤ 1)) :
    ∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1 := by
  refine localmin_imp_certify (N := t d) hd hgap ht0 rfl ?_
  intro k hk0 hkd
  have hfl : (⌊s k⌋ : ℝ) ≤ s k := Int.floor_le _
  have hce : s k ≤ (⌈s k⌉ : ℝ) := Int.le_ceil _
  have hfc : ⌊s k⌋ ≤ ⌈s k⌉ := Int.floor_le_ceil _
  have hcf : ⌈s k⌉ ≤ ⌊s k⌋ + 1 := Int.ceil_le_floor_add_one _
  obtain ⟨hin1, hin2⟩ := hinward k hk0 hkd
  -- the flip toward `s_k` gives the near-side bound
  have adj_bound : ∀ δ : ℤ, (δ = 1 ∨ δ = -1) → ⌊s k⌋ + ⌈s k⌉ - t k = t k + δ →
      (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval ((t k + δ : ℤ) : ℝ) ≤ 1 := by
    intro δ hδ hfe
    refine sigma_bound_of_unit_move hgap hnlt hk0 hkd hδ ?_
    have h := hadjmin k hk0 hkd
    rwa [show (fun i => ((if i = k then ⌊s k⌋ + ⌈s k⌉ - t k else t i : ℤ) : ℝ))
          = (fun i => ((if i = k then t k + δ else t i : ℤ) : ℝ)) from by funext i; rw [hfe]] at h
  rcases hround k hk0 hkd with hfloor | hceil
  · -- t k = ⌊s k⌋ ≤ s k
    refine ⟨hin1 (by rw [hfloor]; exact_mod_cast hfl), ?_⟩
    rcases (by omega : ⌈s k⌉ = ⌊s k⌋ ∨ ⌈s k⌉ = ⌊s k⌋ + 1) with hc | hc
    · -- s k ∈ ℤ: s k ≤ ⌈s k⌉ = t k, so conj:inward gives the + side
      exact hin2 (by rw [hfloor]; rw [show (⌈s k⌉ : ℤ) = ⌊s k⌋ from hc] at hce; exact hce)
    · -- flip = ⌈s k⌉ = t k + 1
      exact adj_bound 1 (Or.inl rfl) (by omega)
  · -- t k = ⌈s k⌉ ≥ s k
    refine ⟨?_, hin2 (by rw [hceil]; exact_mod_cast hce)⟩
    rcases (by omega : ⌊s k⌋ = ⌈s k⌉ ∨ ⌊s k⌋ = ⌈s k⌉ - 1) with hc | hc
    · -- s k ∈ ℤ: ⌊s k⌋ = t k ≤ s k, so conj:inward gives the − side
      exact hin1 (by rw [hceil]; rw [show (⌊s k⌋ : ℤ) = ⌈s k⌉ from hc] at hfl; exact hfl)
    · -- flip = ⌊s k⌋ = t k − 1
      rw [show (t k - 1 : ℤ) = t k + (-1) by ring]
      exact adj_bound (-1) (Or.inr rfl) (by omega)

/-- **Certification does not decrease `B`** (`thm:variational`, `(i) ⇒ (iii)`,
single move).  If the moved node `t' k` satisfies `|D_P(t' k)| ≤ 1`, then the
one-node move `t ↦ t'` does not strictly decrease the dual objective:
`B_P ≤ B_{P'}`. -/
theorem Bval_le_of_certified {d : ℕ} {t t' : ℕ → ℝ}
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hadj' : ∀ i, i < d → t' i < t' (i + 1))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hagree : ∀ i, i ≤ d → i ≠ k → t' i = t i) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hu1 : t (k - 1) < t' k) (hu2 : t' k < t (k + 1))
    (hcert : |(DP d t).eval (t' k)| ≤ 1) :
    Bval d t n ≤ Bval d t' n := by
  -- σ_k D_P(u) ≤ |D_P(u)| ≤ 1
  have hσ : (-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k) ≤ 1 := by
    have habs : |(-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k)| = |(DP d t).eval (t' k)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc (-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k)
        ≤ |(-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k)| := le_abs_self _
      _ = |(DP d t).eval (t' k)| := habs
      _ ≤ 1 := hcert
  -- the exchange identity forbids a strict decrease
  have hiff := Bval_lt_iff hadj hadj' hk0 hkd hagree hn hu1 hu2
  exact not_lt.mp fun h => (not_lt.mpr hσ) (hiff.mp h)

/-- **Certification implies one-node local minimality on integer moves**
(`thm:variational`, `(i) ⇒ (iii)`).  With integer nodes and a certifying `D_P`
(`|D_P(z)| ≤ 1` on the grid `[0, n-1]`), every legal one-node integer move does
not strictly decrease `B`. -/
theorem certify_imp_localmin {d : ℕ} {t t' : ℕ → ℤ} {n : ℤ}
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hadj' : ∀ i, i < d → t' i < t' (i + 1))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hagree : ∀ i, i ≤ d → i ≠ k → t' i = t i) (hn : ∀ i, i ≤ d → t i < n)
    (h0 : 0 ≤ t 0) (hu1 : t (k - 1) < t' k) (hu2 : t' k < t (k + 1))
    (hcert : ∀ z : ℤ, 0 ≤ z → z ≤ n - 1 →
      |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1) :
    Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤ Bval d (fun i => (t' i : ℝ)) (n : ℝ) := by
  -- the move target lies in the grid, so certification applies to it
  have hlt : ∀ i j, i < j → j ≤ d → t i < t j := by
    intro i j
    induction j with
    | zero => intro hij _; omega
    | succ m ih =>
      intro hij hjd
      rcases Nat.lt_or_ge i m with h | h
      · exact lt_trans (ih h (by omega)) (hadj m (by omega))
      · have him : i = m := by omega
        rw [him]; exact hadj m (by omega)
  have hle : ∀ i j, i ≤ j → j ≤ d → t i ≤ t j := fun i j hij hjd =>
    (eq_or_lt_of_le hij).elim (fun h => h ▸ le_refl _) (fun h => le_of_lt (hlt i j h hjd))
  have hu0 : 0 ≤ t' k := le_trans h0 (le_trans (hle 0 (k - 1) (by omega) (by omega)) (le_of_lt hu1))
  have hukN : t' k ≤ n - 1 := by
    have : t' k < t (k + 1) := hu2
    have : t (k + 1) ≤ t d := hle (k + 1) d (by omega) (le_refl d)
    have hd1 : t d < n := hn d (le_refl d)
    omega
  have hcertk : |(DP d (fun i => (t i : ℝ))).eval (((t' k : ℤ)) : ℝ)| ≤ 1 :=
    hcert (t' k) hu0 hukN
  refine Bval_le_of_certified (t := fun i => (t i : ℝ)) (t' := fun i => (t' i : ℝ))
    (fun i hi => by exact_mod_cast hadj i hi) (fun i hi => by exact_mod_cast hadj' i hi)
    hk0 hkd (fun i hi hik => by exact_mod_cast hagree i hi hik)
    (fun i hi => by exact_mod_cast hn i hi)
    (by exact_mod_cast hu1) (by exact_mod_cast hu2) hcertk

end ApproxDegOr
