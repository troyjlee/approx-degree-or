import ApproxDegOr.Rounding.Variational
import ApproxDegOr.Rounding.Convexity

/-! # Exact barycentric tests on the neighbors of an integer support -/

namespace ApproxDegOr.Nearest

open Polynomial Finset
noncomputable section

/-- The positive barycentric weights (1/∏_{i≠j}|t_j-t_i|). -/
def weight (d : ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  |Lagrange.nodalWeight (range (d + 1)) t j|

lemma signed_weight {d j : ℕ} {t : ℕ → ℝ} (h : ∀ i, i < d → t i < t (i + 1)) (hj : j ≤ d) :
    Lagrange.nodalWeight (range (d + 1)) t j = (-1 : ℝ) ^ (d + j) * weight d t j := by
  let S := (range (d + 1)).erase j
  let R := Ico (j + 1) (d + 1)
  have split : S = range j ∪ R := by ext i; simp [S, R]; omega
  have dis : Disjoint (range j) R := by simp [R, disjoint_left]; omega
  let l := ∏ i ∈ range j, (t j - t i)⁻¹
  let r := ∏ i ∈ R, (t i - t j)⁻¹
  have hl : 0 < l := prod_pos fun i hi => inv_pos.mpr (sub_pos.mpr (chain_lt h (mem_range.mp hi) hj))
  have hr : 0 < r := prod_pos fun i hi => by
    have hh := mem_Ico.mp (show i ∈ Ico (j + 1) (d + 1) from hi)
    exact inv_pos.mpr (sub_pos.mpr (chain_lt h (by omega) (by omega)))
  have e : Lagrange.nodalWeight (range (d + 1)) t j = (-1 : ℝ) ^ (d + j) * (l * r) := by
    change (∏ i ∈ S, (t j - t i)⁻¹) = _
    rw [split, prod_union dis]
    have cv (i : ℕ) (_ : i ∈ R) : (t j - t i)⁻¹ = (-1) * (t i - t j)⁻¹ := by
      rw [← neg_sub, inv_neg]; ring
    rw [prod_congr rfl cv, prod_mul_distrib, prod_const]
    have hcard : R.card = d - j := by dsimp [R]; rw [Nat.card_Ico]; omega
    rw [hcard, show d + j = d - j + 2 * j by omega, pow_add, pow_mul]
    simp only [neg_one_sq, one_pow, mul_one]; dsimp [l, r]; ring
  rw [weight, e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (mul_pos hl hr)]

/-- The strict signed overshoot at a legal neighbor is decided by one rational sum. -/
theorem signed_neighbor_iff {d k : ℕ} {t : ℕ → ℝ} (h : ∀ i, i < d → t i < t (i + 1))
    (hk : 0 < k) (hkd : k < d) {e : ℝ} (he : e ≠ 0)
    (hl : t (k - 1) < t k + e) (hu : t k + e < t (k + 1)) :
    1 < (-1 : ℝ) ^ (d + k) * (DP d t).eval (t k + e) ↔
    0 < e * ∑ j ∈ (range (d + 1)).filter (fun j => Odd (j + k)), weight d t j / (t k + e - t j) := by
  classical
  let S := range (d + 1)
  let u := t k + e
  let σ (j : ℕ) := (-1 : ℝ) ^ (d + j)
  let W := (Lagrange.nodal S t).eval u
  have nonnode (j : ℕ) (hj : j ∈ S) : u ≠ t j := by
    have hdj : j ≤ d := by simpa [S, Nat.lt_succ_iff] using hj
    rcases lt_trichotomy j k with hjk|rfl|hkj
    · have h1 := chain_le h (show j ≤ k - 1 by omega) (by omega : k - 1 ≤ d)
      dsimp [u]; linarith
    · dsimp [u]; exact fun hh => he (by linarith)
    · have h1 := chain_le h (show k + 1 ≤ j by omega) hdj
      dsimp [u]; linarith
  have σsq (j : ℕ) : σ j * σ j = 1 := by
    dsimp [σ]; rw [← pow_add]; exact Even.neg_one_pow ⟨d + j, rfl⟩
  have interp := Lagrange.eval_interpolate_not_at_node (s := S) σ nonnode
  have sum1 : (1 : ℝ) = W * ∑ j ∈ S, Lagrange.nodalWeight S t j * (u - t j)⁻¹ := by
    have hs : S.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
    have inj : Set.InjOn t (S : Set ℕ) := injOn_of_adj h
    simpa only [Lagrange.interpolate_one inj hs, eval_one, Pi.one_apply, mul_one]
      using Lagrange.eval_interpolate_not_at_node (s := S) (1 : ℕ → ℝ) nonnode
  let A := ∑ j ∈ S.filter (fun j => Odd (j + k)), weight d t j / (u - t j)
  have id : σ k * (DP d t).eval u - 1 = 2 * (σ k * W) * A := by
    change σ k * (Lagrange.interpolate S t σ).eval u - 1 = _
    rw [interp, sum1, show (Lagrange.nodal S t).eval u = W from rfl]
    dsimp [A]; rw [sum_filter]

    have term (j : ℕ) (hj : j ∈ S) :
        σ k * (Lagrange.nodalWeight S t j * (u - t j)⁻¹ * σ j) - Lagrange.nodalWeight S t j * (u - t j)⁻¹ =
          2 * σ k * (if Odd (j + k) then weight d t j / (u - t j) else 0) := by
      have hdj : j ≤ d := by simpa [S, Nat.lt_succ_iff] using hj
      rw [signed_weight h hdj]
      change σ k * (σ j * _ * _ * σ j) - σ j * _ * _ = _
      rcases Nat.even_or_odd (j + k) with even|odd
      · rw [if_neg (Nat.not_odd_iff_even.mpr even)]
        have heq : σ k = σ j := sub_eq_zero.mp (osc_num_eq_zero (d := d) even)
        rw [heq]; linear_combination (weight d t j * (u - t j)⁻¹ * σ j) * (σsq j)
      · rw [if_pos odd]
        have heq : σ k = -σ j := by
          have hh := osc_num_eq_of_odd (d := d) odd; rw [pow_succ] at hh; dsimp [σ]; linarith
        rw [heq, div_eq_mul_inv]
        linear_combination -(weight d t j * (u - t j)⁻¹ * σ j) * (σsq j)
    have sums := sum_congr (s₁ := S) rfl term
    simp only [sum_sub_distrib, ← mul_sum] at sums
    linear_combination W * sums
  have nodal : W = e * (Qpoly d k t).eval u := by
    dsimp [W]; rw [Lagrange.eval_nodal]
    rw [← mul_prod_erase S (fun i => u - t i) (a := k) (mem_range.mpr (by omega))]
    simp only [Qpoly, eval_prod, eval_sub, eval_X, eval_C]
    dsimp [u, S]; ring
  have pos := sigma_mul_Qpoly_pos h hk hkd hl hu
  change 0 < σ k * (Qpoly d k t).eval u at pos
  change 1 < σ k * (DP d t).eval u ↔ 0 < e * A
  rw [← sub_pos, id, nodal, show 2 * (σ k * (e * (Qpoly d k t).eval u)) * A =
    (2 * (σ k * (Qpoly d k t).eval u)) * (e * A) by ring]
  exact mul_pos_iff_of_pos_left (by linarith)

/-- A strictly increasing integer support fails exactly when one legal unit
move satisfies the barycentric sign test. Consecutive grid nodes are allowed. -/
theorem fails_iff_neighbor {d : ℕ} {t : ℕ → ℤ} {N : ℤ} (hd : 1 ≤ d)
    (ha : ∀ i, i < d → t i < t (i + 1)) (h0 : t 0 = 0) (hN : t d = N) :
    let T := fun i => (t i : ℝ)
    (∃ z : ℤ, 0 ≤ z ∧ z ≤ N ∧ 1 < |(DP d T).eval (z : ℝ)|) ↔
    ∃ k : ℕ, 0 < k ∧ k < d ∧ ∃ e : ℤ, (e = -1 ∨ e = 1) ∧ t (k - 1) < t k + e ∧ t k + e < t (k + 1) ∧
      0 < (e : ℝ) * ∑ j ∈ (range (d + 1)).filter (fun j => Odd (j + k)), weight d T j / (T k + e - T j) := by
  dsimp only
  let T := fun i => (t i : ℝ)
  have adj (i : ℕ) (hi : i < d) : T i < T (i + 1) := by dsimp [T]; exact_mod_cast ha i hi
  have sign_bound (k : ℕ) (v : ℝ) : (-1 : ℝ) ^ (d + k) * v ≤ |v| := by
    simpa [abs_mul, abs_pow] using le_abs_self ((-1 : ℝ) ^ (d + k) * v)
  have conv (k : ℕ) (hk : 0 < k) (hk' : k < d) (e : ℤ) (he : e = -1 ∨ e = 1)
      (l : t (k - 1) < t k + e) (u : t k + e < t (k + 1)) := signed_neighbor_iff adj hk hk'
        (e := (e : ℝ)) (by rcases he with rfl|rfl <;> norm_num)
        (by dsimp [T]; exact_mod_cast l) (by dsimp [T]; exact_mod_cast u)
  constructor
  · rintro ⟨z, hz, hz', hf⟩
    by_contra! no
    apply (not_lt_of_ge (localmin_imp_certify_strict hd ha h0 hN ?_ z hz hz')) hf
    intro k hk hk'
    have unit (e : ℤ) (he : e = -1 ∨ e = 1) :
        (-1 : ℝ) ^ (d + k) * (DP d T).eval ((t k + e : ℤ) : ℝ) ≤ 1 := by
      have prev := ha (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at prev
      have next := ha k hk'
      by_cases legal : t (k - 1) < t k + e ∧ t k + e < t (k + 1)
      · have hh := (conv k hk hk' e he legal.1 legal.2).not.mpr
            (not_lt.mpr (no k hk hk' e he legal.1 legal.2))
        push_cast; exact le_of_not_gt hh
      · have block : t k + e = t (k - 1) ∨ t k + e = t (k + 1) := by omega
        rcases block with hh|hh <;> rw [hh] <;> apply (sign_bound k _).trans <;>
          rw [show (t _ : ℝ) = T _ from rfl, DP_eval_node (injOn_of_adj adj) (by omega)] <;>
          simp [abs_pow]
    exact ⟨by simpa [sub_eq_add_neg, T] using unit (-1) (Or.inl rfl), unit 1 (Or.inr rfl)⟩
  · rintro ⟨k, hk, hk', e, he, hl, hu, hs⟩
    have hh := (conv k hk hk' e he hl hu).mpr hs
    have lo := chain_le adj (show 0 ≤ k - 1 by omega) (by omega : k - 1 ≤ d)
    have hi := chain_le adj (show k + 1 ≤ d by omega) (le_refl d)
    change (t 0 : ℝ) ≤ t (k - 1) at lo
    change (t (k + 1) : ℝ) ≤ t d at hi
    rw [h0] at lo; rw [hN] at hi
    have lo' : 0 ≤ t (k - 1) := by exact_mod_cast lo
    have hi' : t (k + 1) ≤ N := by exact_mod_cast hi
    exact ⟨t k + e, by omega, by omega, by push_cast; exact hh.trans_le (sign_bound k _)⟩

end
end ApproxDegOr.Nearest
