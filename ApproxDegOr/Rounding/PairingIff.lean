import ApproxDegOr.Rounding.Variational

set_option linter.style.header false

/-!
# The pairing criterion, both directions (`thm:pairing`)

`Pairing.lean` proved the certificate half of `thm:pairing`
(`pairing_certifies`, `⇐`): trapped partners at every interior node force
`|D_P(z)| ≤ 1` on the grid.  This file adds the **forward** direction and
states the full biconditional `pairing_iff`:

  in the gap-`≥ 2` regime, `D_P` certifies **iff** for each interior node
  `t_k` the polynomial `D_P − (−1)^{d+k}` has a further root (with
  multiplicity) in `[t_k − 1, t_k + 1]`.

The forward direction is structural — *every certifying alternation set
carries the pairing, each interior node hugged by a root of the opposite
level set* — and its proof is short: certification gives
`σ_k·D_P(t_k ± 1) ≤ |D_P(t_k ± 1)| ≤ 1` at the two neighbours (interior
nodes sit two steps inside `[0, N]` by the gap condition), and the IVT step
`partner_of_bounds` converts these one-sided bounds into a trapped partner,
uniformly covering the double-root case `D_P′(t_k) = 0`.

Together with `certify_imp_localmin` and `localmin_imp_certify_Bval`
(`thm:variational`), this completes the paper's chain of equivalences:
certification ⟺ trapped pairing ⟺ one-node local minimality of `B_P`.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- Consecutive gaps `≥ 2` compound: `t j − t i ≥ 2(j − i)`.  (A local copy
of `Pairing.lean`'s private `tchain`.) -/
private lemma gap_chain {d : ℕ} {t : ℕ → ℤ} (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ d → 2 * ((j : ℤ) - i) ≤ t j - t i := by
  intro i j
  induction j with
  | zero =>
    intro hij _
    have : i = 0 := Nat.le_zero.mp hij
    subst this
    simp
  | succ m ih =>
    intro hij hjd
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · have h1 := ih (by omega) (by omega)
      have h2 := hgap m (by omega)
      push_cast at h1 ⊢
      omega
    · have : i = m + 1 := by omega
      subst this
      simp

/-- **`thm:pairing`, both directions.**  For integer nodes
`t_0 = 0 < t_1 < ⋯ < t_d = N` with consecutive gaps `≥ 2`, the oscillating
interpolant certifies — `|D_P(z)| ≤ 1` at every integer `z ∈ [0, N]` — **if
and only if** every interior node `t_k` has a trapped partner: a root `ρ_k`
of `D_P − (−1)^{d+k}` (with multiplicity, beyond `t_k` itself) in
`[t_k − 1, t_k + 1]`, in the divisibility form
`(X − t_k)(X − ρ_k) ∣ D_P − (−1)^{d+k}`. -/
theorem pairing_iff {d : ℕ} {t : ℕ → ℤ} {N : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1))
    (ht0 : t 0 = 0) (htd : t d = N) :
    (∀ z : ℤ, 0 ≤ z → z ≤ N →
        |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1)
      ↔ ∀ k, 0 < k → k < d →
          ∃ ρ : ℝ, (t k : ℝ) - 1 ≤ ρ ∧ ρ ≤ (t k : ℝ) + 1 ∧
            (X - C ((t k : ℤ) : ℝ)) * (X - C ρ)
              ∣ (DP d (fun i => (t i : ℝ)) - C ((-1 : ℝ) ^ (d + k))) := by
  have hadj : ∀ i, i < d → (t i : ℝ) < (t (i + 1) : ℝ) := by
    intro i hi
    have := hgap i hi
    exact_mod_cast (show t i < t (i + 1) by omega)
  have hinj := injOn_of_adj hadj
  have hσsq : ∀ k : ℕ, ((-1 : ℝ) ^ (d + k)) ^ 2 = 1 := fun k => by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨d + k, by ring⟩
  constructor
  · -- certification ⟹ trapped partners: the structural forward direction
    intro hcert k hk0 hkd
    -- interior nodes sit two steps inside `[0, N]`
    have hlo : 2 ≤ t k := by
      have h := gap_chain hgap (show 0 ≤ k by omega) (by omega : k ≤ d)
      rw [ht0] at h
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk0
      omega
    have hhi : t k ≤ N - 2 := by
      have h := gap_chain hgap (le_of_lt hkd) (le_refl d)
      rw [htd] at h
      have hk1 : (k : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast hkd
      omega
    have hnode : (DP d (fun i => (t i : ℝ))).eval ((t k : ℤ) : ℝ)
        = (-1 : ℝ) ^ (d + k) := DP_eval_node hinj (by omega)
    -- the two one-sided bounds from the certificate
    have habs1 := hcert (t k - 1) (by omega) (by omega)
    have habs2 := hcert (t k + 1) (by omega) (by omega)
    have e1 : ((t k - 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) - 1 := by push_cast; ring
    have e2 : ((t k + 1 : ℤ) : ℝ) = ((t k : ℤ) : ℝ) + 1 := by push_cast; ring
    rw [e1] at habs1
    rw [e2] at habs2
    have hone : ∀ x : ℝ, |(-1 : ℝ) ^ (d + k) * x| = |x| := by
      intro x
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb1 : (-1 : ℝ) ^ (d + k)
        * (DP d (fun i => (t i : ℝ))).eval (((t k : ℤ) : ℝ) - 1) ≤ 1 :=
      le_trans (le_abs_self _) (le_trans (le_of_eq (hone _)) habs1)
    have hb2 : (-1 : ℝ) ^ (d + k)
        * (DP d (fun i => (t i : ℝ))).eval (((t k : ℤ) : ℝ) + 1) ≤ 1 :=
      le_trans (le_abs_self _) (le_trans (le_of_eq (hone _)) habs2)
    obtain ⟨ρ, h1, h2, h3⟩ := partner_of_bounds (hσsq k) hnode hb1 hb2
    exact ⟨ρ, h1, h2, h3⟩
  · -- trapped partners ⟹ certification: `pairing_certifies`
    intro htrap
    have hval : ∀ k, k ≤ d →
        (DP d (fun i => (t i : ℝ))).eval ((t k : ℤ) : ℝ) = (-1 : ℝ) ^ (d + k) :=
      fun k hk => DP_eval_node hinj hk
    have hpart : ∀ k, ∃ ρ : ℝ, 0 < k → k < d →
        (((t k : ℝ) - 1 ≤ ρ ∧ ρ ≤ (t k : ℝ) + 1) ∧
          (X - C ((t k : ℤ) : ℝ)) * (X - C ρ)
            ∣ (DP d (fun i => (t i : ℝ)) - C ((-1 : ℝ) ^ (d + k)))) := by
      intro k
      by_cases hk : 0 < k ∧ k < d
      · obtain ⟨ρ, h1, h2, h3⟩ := htrap k hk.1 hk.2
        exact ⟨ρ, fun _ _ => ⟨⟨h1, h2⟩, h3⟩⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
    choose ρ hρ using hpart
    exact pairing_certifies hd (DP_natDegree_eq hadj hd) (DP_leadingCoeff_pos hadj hd)
      hgap ht0 htd hval (fun k hk0 hkd => hρ k hk0 hkd)

end ApproxDegOr
