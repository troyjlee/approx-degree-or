import ApproxDegOr.Scaling.RoundedWeights
import ApproxDegOr.Scaling.CriticalLimit
import ApproxDegOr.Rounding.Wconstancy

/-! Lagrange interpolation at the left exterior point on arbitrary increasing
supports, its phase correction, and its finite minimax certificate. -/

namespace ApproxDegOr.Scaling
open Polynomial Real Finset Filter Topology
noncomputable section

/-- At −1 the signs of the Lagrange basis are alternately positive and negative. -/
theorem left_interpolation {d : ℕ} {r : ℕ → ℝ} (ha : ∀ k < d, r k < r (k+1))
    (hr : ∀ k ≤ d, 0 ≤ r k) {p : ℝ[X]} (hd : p.natDegree ≤ d) :
    p.eval (-1) = ∑ j ∈ range (d+1), p.eval (r j)*((-1:ℝ)^j*partialWeight r d j) := by
  classical
  let s := range (d+1)
  have hinj : Set.InjOn r (s : Set ℕ) := injOn_of_adj ha
  have hdeg : p.degree < (s.card : WithBot ℕ) := by
    rw [show s.card = d+1 from card_range _]
    exact (degree_le_natDegree (p := p)).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
  have he := congrArg (Polynomial.eval (-1:ℝ)) (Lagrange.eq_interpolate hinj hdeg)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at he
  rw [he]
  apply sum_congr rfl
  intro j hj
  have hjd : j ≤ d := by simpa [s] using hj
  rw [eval_mul,eval_C]
  congr 1
  rw [Lagrange.basis,eval_prod]
  have hh (k : ℕ) (hk : k ∈ s.erase j) :
      (Lagrange.basisDivisor (r j) (r k)).eval (-1) =
      (if k < j then -1 else 1)*((1+r k)/|r k-r j|) := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hk
    have hkd : k ≤ d := by simpa [s] using hm
    simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X]
    split_ifs with h
    · rw [abs_of_neg (sub_neg.mpr (chain_lt ha h hjd))]
      ring
    · rw [abs_of_pos (sub_pos.mpr (chain_lt ha (by omega) hkd)),← neg_sub (r j) (r k),div_neg]
      ring
  rw [prod_congr rfl hh,prod_mul_distrib,partialWeight]
  congr 1
  rw [prod_ite]
  have hfilter : (s.erase j).filter (fun k => k < j) = range j := by
    ext k
    simp [s]
    omega
  simp [hfilter]

theorem partialWeight_nonneg {r : ℕ → ℝ} {J : ℕ} (hr : ∀ k ≤ J, 0 ≤ r k) (j : ℕ) :
    0 ≤ partialWeight r J j := by
  apply prod_nonneg
  intro k hk
  exact div_nonneg (by linarith [hr k (by have := mem_range.mp (mem_erase.mp hk).2; omega)]) (abs_nonneg _)

def reflectPolynomial (N : ℕ) (p : ℝ[X]) : ℝ[X] := p.comp (C (N:ℝ)-X)

theorem reflect_degree (N : ℕ) (p : ℝ[X]) : (reflectPolynomial N p).natDegree ≤ p.natDegree := by
  unfold reflectPolynomial
  apply (natDegree_comp_le ..).trans
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left p.natDegree (show (C (N:ℝ)-X).natDegree ≤ 1 from
    (natDegree_sub_le ..).trans (by simp))

theorem reflect_eval (N : ℕ) (p : ℝ[X]) (x : ℝ) :
    (reflectPolynomial N p).eval x = p.eval ((N:ℝ)-x) := by simp [reflectPolynomial]

theorem exterior_le_weight_sum {n d : ℕ} (hd : d < n) {t : ℕ → ℕ}
    (ha : ∀ k < d, t k < t (k+1)) (hg : ∀ k ≤ d, t k < n) :
    exteriorMax n d ≤ ∑ j ∈ range (d+1), partialWeight (fun k => (t k:ℝ)) d j := by
  obtain ⟨p,hp,hpg,he⟩ := (exteriorMax_attained hd).1
  let N := n-1
  have hn : 1 ≤ n := by omega
  have hn' : (N:ℝ)+1 = n := by simp [N,Nat.cast_sub hn]
  have ha' (k : ℕ) (hk : k < d) : (t k:ℝ) < (t (k+1):ℝ) := by exact_mod_cast ha k hk
  have hi := left_interpolation ha' (fun _ _ => Nat.cast_nonneg _) ((reflect_degree N p).trans hp)
  rw [reflect_eval,sub_neg_eq_add,hn',he] at hi
  rw [hi]
  apply sum_le_sum
  intro j hj
  have htn : t j ≤ N := by have := hg j (by simpa using hj); dsimp [N]; omega
  have h1 := hpg (N-t j) (by dsimp [N]; omega)
  rw [Nat.cast_sub htn] at h1
  rw [reflect_eval]
  have hw := partialWeight_nonneg (fun k (_ : k ≤ d) => Nat.cast_nonneg (α := ℝ) (t k)) j
  have h2 : p.eval ((N:ℝ)-t j)*(-1:ℝ)^j ≤ 1 :=
    (le_abs_self _).trans (by simpa only [abs_mul,abs_neg_one_pow,mul_one] using h1)
  simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right h2 hw

theorem exterior_eq_weight_sum_of_certified {n d : ℕ} (hd : d < n) {t : ℕ → ℕ}
    (ha : ∀ k < d, t k < t (k+1)) (hg : ∀ k ≤ d, t k < n)
    (hs : ∀ k < n, |(DP d (fun j => (t j:ℝ))).eval (k:ℝ)| ≤ 1) :
    exteriorMax n d = ∑ j ∈ range (d+1), partialWeight (fun k => (t k:ℝ)) d j := by
  apply le_antisymm (exterior_le_weight_sum hd ha hg)
  let r := fun j => (t j:ℝ)
  have ha' (k : ℕ) (hk : k < d) : r k < r (k+1) := by dsimp [r]; exact_mod_cast ha k hk
  have hi := injOn_of_adj ha'
  let N := n-1
  have hn : 1 ≤ n := by omega
  let p := C ((-1:ℝ)^d)*reflectPolynomial N (DP d r)
  have hp : p.natDegree ≤ d := (natDegree_C_mul_le ..).trans ((reflect_degree ..).trans (DP_natDegree_le hi))
  have he (x : ℝ) : p.eval x = (-1:ℝ)^d*(DP d r).eval ((N:ℝ)-x) := by simp [p,reflect_eval]
  have hg' (k : ℕ) (hk : k < n) : |p.eval (k:ℝ)| ≤ 1 := by
    rw [he,abs_mul,abs_neg_one_pow,one_mul]
    have hkn : k ≤ N := by dsimp [N]; omega
    simpa only [Nat.cast_sub hkn] using hs (N-k) (by dsimp [N]; omega)
  have hw := left_interpolation ha' (fun _ _ => Nat.cast_nonneg _) (DP_natDegree_le hi)
  have hb := (exteriorMax_attained hd).2 (show p.eval (n:ℝ) ∈ exteriorValues n d from ⟨p,hp,hg',rfl⟩)
  rw [he,show (N:ℝ)-n = -1 by simp [N,Nat.cast_sub hn],hw,mul_sum] at hb
  apply le_trans _ hb
  apply sum_le_sum
  intro j hj
  rw [DP_eval_node hi (by simpa using hj),pow_add]
  have hs (k : ℕ) : (-1:ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  have h := hs d
  have h' := hs j
  dsimp [r]
  nlinarith only [congrArg (fun x : ℝ => x*((-1:ℝ)^j*((-1)^j*partialWeight (fun k => (t k:ℝ)) d j))) h,
    congrArg (fun x : ℝ => x*partialWeight (fun k => (t k:ℝ)) d j) h']

end
end ApproxDegOr.Scaling
