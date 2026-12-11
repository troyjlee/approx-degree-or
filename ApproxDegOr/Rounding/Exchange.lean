import ApproxDegOr.Univariate.BestApprox
import Mathlib.LinearAlgebra.Lagrange

set_option linter.style.header false

/-!
# The exchange identity (`lem:exchange` of [Lee])

This begins the "shell" of the eventual-rounded-local-minima theorem: the
algebraic/combinatorial architecture that, given the analytic mirror
localization as a black box, yields `thm:localmin` and `cor:eventual`.

For a strictly increasing node sequence `t 0 < ⋯ < t d` below `n`, the
*oscillating interpolant* `D_P` is the degree-`≤ d` polynomial with
`D_P(t k) = (-1)^{d+k}`, and `B_P := D_P(n)`.  Moving a single interior node
`t k` to `u` with `t (k-1) < u < t (k+1)` changes `B_P` by

  `B_{P'} − B_P = Q_k(n)/|Q_k(u)| · (1 − σ_k D_P(u))`,   `Q_k = ∏_{i≠k}(X − t_i)`,

so `B_{P'} < B_P ⟺ σ_k D_P(u) > 1`.  The proof is purely algebraic: `D_{P'} −
D_P` is a degree-`≤ d` polynomial vanishing at the `d` shared nodes, hence a
scalar multiple of `Q_k`; evaluating the scalar at `u` and the polynomial at
`n`, and reading off `sgn Q_k(u) = σ_k`, gives the identity.
-/

namespace ApproxDegOr

open Polynomial Finset

variable {d : ℕ} {t : ℕ → ℝ}

/-- The oscillating interpolant `D_P`: degree `≤ d`, with `D_P(t k) = (-1)^{d+k}`. -/
noncomputable def DP (d : ℕ) (t : ℕ → ℝ) : ℝ[X] :=
  (Lagrange.interpolate (range (d + 1)) t) (fun k => (-1 : ℝ) ^ (d + k))

/-- `B_P := D_P(n)`. -/
noncomputable def Bval (d : ℕ) (t : ℕ → ℝ) (n : ℝ) : ℝ := (DP d t).eval n

/-- `Q_k(z) = ∏_{i≠k}(z − t_i)`. -/
noncomputable def Qpoly (d k : ℕ) (t : ℕ → ℝ) : ℝ[X] :=
  ∏ i ∈ (range (d + 1)).erase k, (X - C (t i))

/-- Strictly increasing nodes are injective. -/
lemma injOn_of_adj (hadj : ∀ i, i < d → t i < t (i + 1)) :
    Set.InjOn t ↑(range (d + 1)) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (ne_of_lt (chain_lt hadj h (by omega)))
  · exact hne h
  · exact absurd hab.symm (ne_of_lt (chain_lt hadj h (by omega)))

/-- The interpolation property `D_P(t j) = (-1)^{d+j}`. -/
lemma DP_eval_node (hinj : Set.InjOn t ↑(range (d + 1))) {j : ℕ} (hj : j ≤ d) :
    (DP d t).eval (t j) = (-1 : ℝ) ^ (d + j) := by
  rw [DP, Lagrange.eval_interpolate_at_node _ hinj (mem_range.mpr (by omega))]

/-- `D_P` has degree at most `d`. -/
lemma DP_natDegree_le (hinj : Set.InjOn t ↑(range (d + 1))) : (DP d t).natDegree ≤ d := by
  rw [DP]
  by_cases h0 : (Lagrange.interpolate (range (d + 1)) t) (fun k => (-1 : ℝ) ^ (d + k)) = 0
  · simp [h0]
  · have h := Lagrange.degree_interpolate_lt (fun k => (-1 : ℝ) ^ (d + k)) hinj
    rw [card_range] at h
    have hlt := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr h
    omega

lemma Qpoly_natDegree_le (hk : k ≤ d) : (Qpoly d k t).natDegree ≤ d := by
  rw [Qpoly, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  have h1 : ∑ i ∈ (range (d + 1)).erase k, (X - C (t i)).natDegree
      = ((range (d + 1)).erase k).card := by
    rw [sum_congr rfl fun i _ => natDegree_X_sub_C (t i), sum_const, smul_eq_mul, mul_one]
  rw [h1, card_erase_of_mem (mem_range.mpr (by omega : k < d + 1)), card_range]
  omega

/-- `Q_k` vanishes at each shared node. -/
lemma Qpoly_eval_node {i : ℕ} (hik : i ≠ k) (hi : i ≤ d) :
    (Qpoly d k t).eval (t i) = 0 := by
  rw [Qpoly, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hik, mem_range.mpr (by omega)⟩) (by simp)

/-- **Sign of `Q_k(u)`**: `σ_k Q_k(u) > 0` for `t (k-1) < u < t (k+1)`; hence
`Q_k(u) ≠ 0` and `sgn Q_k(u) = (-1)^{d+k}`. -/
lemma sigma_mul_Qpoly_pos (hadj : ∀ i, i < d → t i < t (i + 1))
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {u : ℝ}
    (hu1 : t (k - 1) < u) (hu2 : u < t (k + 1)) :
    0 < (-1 : ℝ) ^ (d + k) * (Qpoly d k t).eval u := by
  have hsplit : (range (d + 1)).erase k = range k ∪ Ico (k + 1) (d + 1) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range k) (Ico (k + 1) (d + 1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]; omega
  have hlow : 0 < ∏ i ∈ range k, (u - t i) := by
    refine prod_pos fun i hi => ?_
    have : t i ≤ t (k - 1) := chain_le hadj (by have := mem_range.mp hi; omega) (by omega)
    linarith
  have hhigh : 0 < ∏ i ∈ Ico (k + 1) (d + 1), (t i - u) := by
    refine prod_pos fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hi
    have : t (k + 1) ≤ t i := chain_le hadj (by omega) (by omega)
    linarith
  have hcast : ∀ i ∈ Ico (k + 1) (d + 1), (u - t i) = (-1) * (t i - u) := fun i _ => by ring
  have hval : (Qpoly d k t).eval u = (-1 : ℝ) ^ (d - k)
      * ((∏ i ∈ range k, (u - t i)) * ∏ i ∈ Ico (k + 1) (d + 1), (t i - u)) := by
    rw [Qpoly, eval_prod]
    have h1 : ∀ i ∈ (range (d + 1)).erase k, (X - C (t i)).eval u = u - t i := fun i _ => by simp
    rw [prod_congr rfl h1, hsplit, prod_union hdisj, prod_congr rfl hcast,
      prod_mul_distrib, prod_const, Nat.card_Ico, show d + 1 - (k + 1) = d - k from by omega]
    ring
  have hsgn : (-1 : ℝ) ^ (d + k) = (-1 : ℝ) ^ (d - k) := by
    rw [show d + k = (d - k) + 2 * k from by omega, pow_add, pow_mul]; norm_num
  rw [hsgn, hval, ← mul_assoc]
  have hsq : (-1 : ℝ) ^ (d - k) * (-1 : ℝ) ^ (d - k) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨d - k, by ring⟩
  rw [hsq, one_mul]
  exact mul_pos hlow hhigh

/-- **The exchange identity** (`lem:exchange`).  Let `t`, `t'` be strictly
increasing node sequences agreeing off the interior index `k`, with `t' k`
between `t (k-1)` and `t (k+1)`, all `t`-nodes below `n`.  Then

  `B_{P'} − B_P = Q_k(n)/|Q_k(t' k)| · (1 − σ_k D_P(t' k))`.

In particular `B_{P'} < B_P ⟺ σ_k D_P(t' k) > 1`. -/
theorem exchange_identity
    (hadj : ∀ i, i < d → t i < t (i + 1)) {t' : ℕ → ℝ}
    (hadj' : ∀ i, i < d → t' i < t' (i + 1)) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hagree : ∀ i, i ≤ d → i ≠ k → t' i = t i) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hu1 : t (k - 1) < t' k) (hu2 : t' k < t (k + 1)) :
    Bval d t' n - Bval d t n
      = (Qpoly d k t).eval n / |(Qpoly d k t).eval (t' k)|
        * (1 - (-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k)) := by
  classical
  set σ : ℝ := (-1 : ℝ) ^ (d + k) with hσdef
  set u : ℝ := t' k with hudef
  have hinj := injOn_of_adj hadj
  have hinj' := injOn_of_adj hadj'
  set D := DP d t with hD
  set D' := DP d t' with hD'
  set Δ := D' - D with hΔdef
  set Qk := Qpoly d k t with hQk
  set Qu := Qk.eval u with hQu
  set Qn := Qk.eval n with hQn
  set A := D.eval u with hA
  -- Q_k is unchanged by the move (shared nodes agree)
  have hQeq : Qpoly d k t' = Qk := by
    rw [Qpoly, hQk, Qpoly]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hik, hir⟩ := mem_erase.mp hi
    rw [hagree i (by have := mem_range.mp hir; omega) hik]
  -- the gap point avoids the shared nodes; sign of Q_k(u)
  have hσQu : 0 < σ * Qu := by
    rw [hσdef, hQu, hQk]; exact sigma_mul_Qpoly_pos hadj hk0 hkd hu1 hu2
  have hQune : Qu ≠ 0 := by intro h; rw [h, mul_zero] at hσQu; exact lt_irrefl 0 hσQu
  have hσsq : σ * σ = 1 := by rw [hσdef, ← pow_add]; exact Even.neg_one_pow ⟨d + k, by ring⟩
  have hσabs : |σ| = 1 := by rw [hσdef, abs_pow, abs_neg, abs_one, one_pow]
  -- values of the two interpolants
  have hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i) := fun i hi =>
    DP_eval_node hinj hi
  have hD'val : ∀ i, i ≤ d → D'.eval (t' i) = (-1 : ℝ) ^ (d + i) := fun i hi =>
    DP_eval_node hinj' hi
  -- the difference is a scalar multiple of Q_k
  set c : ℝ := Δ.eval u / Qu with hc
  have hΔ : Δ = C c * Qk := by
    have hg : Δ - C c * Qk = 0 := by
      set S : Finset ℝ := insert u (((range (d + 1)).erase k).image t) with hS
      have hunotin : u ∉ ((range (d + 1)).erase k).image t := by
        rw [mem_image]; rintro ⟨i, hi, hiu⟩
        obtain ⟨hik, hir⟩ := mem_erase.mp hi
        have hid : i ≤ d := by have := mem_range.mp hir; omega
        rcases lt_or_gt_of_ne hik with h | h
        · have : t i ≤ t (k - 1) := chain_le hadj (by omega) (by omega)
          rw [hiu, hudef] at this; linarith
        · have : t (k + 1) ≤ t i := chain_le hadj (by omega) (by omega)
          rw [hiu, hudef] at this; linarith
      have hSinj : Set.InjOn t ↑((range (d + 1)).erase k) :=
        hinj.mono (by rw [coe_erase]; exact Set.diff_subset)
      have hScard : S.card = d + 1 := by
        rw [hS, card_insert_of_notMem hunotin, card_image_of_injOn hSinj,
          card_erase_of_mem (mem_range.mpr (by omega : k < d + 1)), card_range]
        omega
      have hdeg : (Δ - C c * Qk).natDegree < S.card := by
        rw [hScard]
        refine lt_of_le_of_lt (natDegree_sub_le _ _) (by
          refine Nat.lt_succ_of_le (max_le ?_ ?_)
          · exact le_trans (natDegree_sub_le _ _)
              (max_le (DP_natDegree_le hinj') (DP_natDegree_le hinj))
          · exact le_trans (natDegree_C_mul_le _ _) (Qpoly_natDegree_le (by omega)))
      refine eq_zero_of_forall_eval_zero _ S hdeg ?_
      intro x hx
      rw [hS, mem_insert, mem_image] at hx
      rcases hx with hxu | ⟨i, hi, hix⟩
      · subst hxu
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, ← hQu, hc,
          div_mul_cancel₀ _ hQune, sub_self]
      · obtain ⟨hik, hir⟩ := mem_erase.mp hi
        have hid : i ≤ d := by have := mem_range.mp hir; omega
        subst hix
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have h1 : Δ.eval (t i) = 0 := by
          have hti : t i = t' i := (hagree i hid hik).symm
          rw [hΔdef, Polynomial.eval_sub, hDval i hid, hti, hD'val i hid, sub_self]
        rw [h1, Qpoly_eval_node hik hid, mul_zero, sub_zero]
    exact sub_eq_zero.mp hg
  -- c·Q_k(u) = σ_k − D_P(u)
  have hcQu : c * Qu = σ - A := by
    have h : Δ.eval u = c * Qu := by
      have := congrArg (Polynomial.eval u) hΔ
      rwa [Polynomial.eval_mul, Polynomial.eval_C, ← hQu] at this
    have hD'u : D'.eval u = σ := by rw [hudef, hD'val k (by omega), hσdef]
    rw [← h, hΔdef, Polynomial.eval_sub, hD'u, ← hA]
  -- assemble
  have hbval : Bval d t' n - Bval d t n = c * Qn := by
    simp only [Bval, ← hD, ← hD']
    rw [← Polynomial.eval_sub, ← hΔdef, hΔ, Polynomial.eval_mul, Polynomial.eval_C, ← hQn]
  rw [hbval]
  have haQu : |Qu| = σ * Qu := by
    rw [show σ * Qu = |σ * Qu| from (abs_of_pos hσQu).symm, abs_mul, hσabs, one_mul]
  have h1mσA : 1 - σ * A = σ * (c * Qu) := by rw [hcQu]; linear_combination -hσsq
  have hσne : σ ≠ 0 := by rw [hσdef]; exact pow_ne_zero _ (by norm_num)
  rw [haQu, h1mσA]
  field_simp

/-- The variational reading of the exchange identity: the move `t k ↦ t' k`
strictly decreases `B_P` **iff** `σ_k D_P(t' k) > 1`. -/
theorem Bval_lt_iff
    (hadj : ∀ i, i < d → t i < t (i + 1)) {t' : ℕ → ℝ}
    (hadj' : ∀ i, i < d → t' i < t' (i + 1)) {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hagree : ∀ i, i ≤ d → i ≠ k → t' i = t i) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hu1 : t (k - 1) < t' k) (hu2 : t' k < t (k + 1)) :
    Bval d t' n < Bval d t n ↔ 1 < (-1 : ℝ) ^ (d + k) * (DP d t).eval (t' k) := by
  have hpos : 0 < (Qpoly d k t).eval n / |(Qpoly d k t).eval (t' k)| := by
    have hQn : 0 < (Qpoly d k t).eval n := by
      rw [Qpoly, eval_prod]
      refine prod_pos fun i hi => ?_
      have hik := (mem_erase.mp hi).1
      have hid : i ≤ d := by have := mem_range.mp (mem_erase.mp hi).2; omega
      have := hn i hid
      simp only [eval_sub, eval_X, eval_C]; linarith
    have hQu : (0 : ℝ) < |(Qpoly d k t).eval (t' k)| := by
      rw [abs_pos]
      intro h
      have := sigma_mul_Qpoly_pos hadj hk0 hkd hu1 hu2
      rw [h, mul_zero] at this; exact lt_irrefl 0 this
    positivity
  rw [← sub_neg, exchange_identity hadj hadj' hk0 hkd hagree hn hu1 hu2]
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have hnn : 0 ≤ 1 - (-1) ^ (d + k) * (DP d t).eval (t' k) := by linarith
    linarith [mul_nonneg (le_of_lt hpos) hnn]
  · intro h
    have : (1 : ℝ) - (-1) ^ (d + k) * (DP d t).eval (t' k) < 0 := by linarith
    exact mul_neg_of_pos_of_neg hpos this

end ApproxDegOr
