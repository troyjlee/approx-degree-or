import ApproxDegOr.Rounding.PairedChebyshev
import ApproxDegOr.Rounding.PairedMoments
import ApproxDegOr.Rounding.SeparatedGeometry
import ApproxDegOr.Univariate.Sharp

/-!
# Optimal rounding from the signed moments

There are `m = d - 1` interior nodes. A zero of the cardinal moment map gives
two monic level polynomials that differ by a constant. Their signs on the
integer grid certify the *same* rounding that satisfies the distance bound.
-/

namespace ApproxDegOr
open Polynomial Finset
noncomputable section

namespace PairedMoments

def targets (n m : ℕ) (i : Fin m) : ℝ := sNode n (m + 1) (i.val + 1)
def radii (m : ℕ) (i : Fin m) : ℝ := radius (min (i.val + 1) (m - i.val))
def signs (m : ℕ) (i : Fin m) : ℝ := (-1) ^ (m + i.val)

private def extend {m : ℕ} (s : ℕ → ℝ) (c : Fin m → ℝ) (j : ℕ) : ℝ :=
  if h : 0 < j ∧ j ≤ m then c ⟨j - 1, by omega⟩ else s j

private theorem extend_interior {m : ℕ} (s : ℕ → ℝ) (c : Fin m → ℝ) (i : Fin m) :
    extend s c (i.val + 1) = c i := by simp [extend, i.isLt]

/-- The integer-node conclusion before applying the minimax certificate. -/
def CloseCertificate (n d : ℕ) : Prop :=
  ∃ t : ℕ → ℤ, t 0 = 0 ∧ t d = (n : ℤ) - 1 ∧
    (∀ k, k < d → t k < t (k + 1)) ∧
    (∀ k, k ≤ d → |(t k : ℝ) - sNode n d k| ≤ 94 / 100) ∧
    ∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 → |(DP d (fun k ↦ (t k : ℝ))).eval (z : ℝ)| ≤ 1

theorem closeCertificate_of_moment_zero {n m : ℕ} (hd : 2 ≤ m + 1) (hn : m + 1 < n)
    (hsep : 1 ≤ sNode n (m + 1) 1) (c : Fin m → ℝ)
    (hc : ∀ i, |c i - targets n m i| ≤ radii m i)
    (hF : ∀ i, moments (targets n m) (signs m) c i = 0) :
    CloseCertificate n (m + 1) := by
  let s := sNode n (m + 1)
  let e := extend s c
  let l := left ∘ e
  let r := right ∘ e
  let t (k : ℕ) := round (e k)
  let N : ℝ := (n : ℝ) - 1
  have hN : 0 < N := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact sub_pos.mpr h
  have hs0 : s 0 = 0 := sNode_zero ..
  have hsd : s (m + 1) = N := sNode_last _ _ (by omega)
  have he0 : e 0 = 0 := by simpa [e, extend] using hs0
  have hed : e (m + 1) = N := by simpa [e, extend] using hsd
  have hNr : (round N : ℝ) = N := by
    have h : N = ((n : ℤ) - 1 : ℤ) := by dsimp [N]; push_cast; ring
    rw [h, round_intCast]
  have ht0 : t 0 = 0 := by simp [t, he0]
  have htd : t (m + 1) = (n : ℤ) - 1 := by
    apply Int.cast_injective (α := ℝ)
    simp [t, hed, N]
  have hends : r 0 = 0 ∧ l (m + 1) = N := by simp [r, l, he0, hed, left, right, halfWidth, hNr]
  have hwidth (k : ℕ) : |e k - s k| ≤ 44 / 100 := by
    unfold e extend; split_ifs with h
    · let i : Fin m := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      have h' := (hc i).trans (radius_le _)
      simpa [targets, hi, s, i] using h'
    · norm_num
  have hclose (k : ℕ) : |(t k : ℝ) - s k| ≤ 94 / 100 := by
    exact (round_close (hwidth k)).trans (by norm_num)
  have hstep {k : ℕ} (hk : k < m + 1) : 1 ≤ s (k + 1) - s k :=
    hsep.trans (first_le_step (by omega) hk)
  have hinj : Function.Injective (targets n m) := by
    intro i j h
    have hs : Set.InjOn s ↑(range (m + 1 + 1)) := injOn_of_adj (fun k hk ↦ by linarith [hstep hk])
    have eq := hs (x₁ := i.val + 1) (x₂ := j.val + 1) (mem_range.mpr (by omega))
      (mem_range.mpr (by omega)) h
    exact Fin.ext (by omega)
  have hadj (k : ℕ) (hk : k < m + 1) : t k < t (k + 1) := by
    have h1 := abs_le.mp (hclose k)
    have h2 := abs_le.mp (hclose (k + 1))
    suffices (t k : ℝ) < (t (k + 1) : ℝ) by exact_mod_cast this
    by_cases hk0 : k = 0
    · subst k; rw [ht0]; push_cast; linarith [hstep (k := 0) (by omega)]
    by_cases hlast : k + 1 = m + 1
    · rw [hlast, htd]; push_cast; rw [hlast, hsd] at h2
      have h := hstep hk; rw [hlast, hsd] at h; dsimp [N] at h; linarith
    have h := two_first_le_interior_step (by omega : 3 ≤ m + 1) (by omega : 1 ≤ n)
      (by omega : 0 < k) (by omega : k + 1 < m + 1)
    change 2 * s 1 ≤ s (k + 1) - s k at h
    change 1 ≤ s 1 at hsep
    linarith
  have hp (k : ℕ) (hk : 0 < k) (hkd : k < m + 1) :
      ∑ i : Fin m, (-1 : ℝ) ^ (m + i.val) * (l (i.val + 1) ^ k + r (i.val + 1) ^ k -
        2 * s (i.val + 1) ^ k) = 0 := by
    have hdeg : ((X ^ k : ℝ[X]).derivative).degree < (Fintype.card (Fin m) : ℕ) := by
      apply lt_of_le_of_lt degree_le_natDegree
      exact_mod_cast (show ((X ^ k : ℝ[X]).derivative).natDegree < Fintype.card (Fin m) by
        rw [Fintype.card_fin]
        have := natDegree_derivative_le (X ^ k : ℝ[X]); simp only [natDegree_X_pow] at this; omega)
    have h := signed_change_eq_zero hinj (fun i ↦ by
      dsimp [signs]; rw [← pow_mul]; exact Even.neg_one_pow ⟨m + i.val, by omega⟩) hF (X ^ k) hdeg
    simpa only [l, r, Function.comp_apply, e, extend_interior, eval_pow, eval_X, signs, targets, s]
      using h
  have hsum := power_sums_of_change (n := n) l r (hends.1.trans hs0.symm)
    (hends.2.trans hsd.symm) hp
  let A := level l r (m + 1) false
  let B := level l r (m + 1) true
  have hconst : A - B = C ((A - B).coeff 0) := rootProduct_sub_eq_C (fun k hk hkm ↦
    (hsum k hk (by simpa using hkm)).symm)
  let K := (A - B).coeff 0
  have hdiff (z : ℝ) : A.eval z - B.eval z = K := by
    simpa [K] using congrArg (Polynomial.eval z) hconst
  have hBN : B.eval N = 0 := by simp [B, level_succ, hends.2]
  have hAN : 0 < A.eval N := by
    apply lower_pos _ _ _ _ (hends.1.trans_lt hN)
    intro j hj hjd
    have h1 := hstep hjd
    have h2 : s (j + 1) ≤ N := sNode_le n _ hN _
    have h3 := abs_le.mp (hwidth j)
    have h4 := halfWidth_le (e j)
    have h5 : 0 ≤ halfWidth (e j) := abs_nonneg _
    dsimp [l, r, left, right]
    constructor <;> linarith
  have hK : 0 < K := by linarith [hdiff N]
  let D := C K⁻¹ * (A + B)
  have hD (z : ℝ) : D.eval z = (A.eval z + B.eval z) / K := by
    simp [D, div_eq_inv_mul]
  have hDdeg : D.natDegree ≤ m + 1 :=
    (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans
      (max_le (level_degree ..) (level_degree ..)))
  have hnode (k : ℕ) (hk : k ≤ m + 1) : D.eval (t k : ℝ) = (-1 : ℝ) ^ ((m + 1) + k) := by
    let b := decide (Even (m + 1 + k))
    have hh : (level l r (m + 1) b).eval (t k : ℝ) = 0 := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [show (t (m + 1) : ℝ) = l (m + 1) by unfold t; rw [hed, hNr, hends.2]]
        exact hits_left l r (by omega) (le_refl _)
      by_cases hk0 : k = 0
      · subst k; simpa only [ht0, Int.cast_zero, hends.1, b] using hits_right l r hlt
      rcases round_eq_endpoint (e k) with h | h
      · rw [show (t k : ℝ) = l k from h]; exact hits_left l r (by omega) hk
      · rw [show (t k : ℝ) = r k from h]; exact hits_right l r hlt
    rw [hD, div_eq_iff hK.ne']
    by_cases hpar : Even (m + 1 + k)
    · have hB : B.eval (t k : ℝ) = 0 := by simpa [b, hpar, B] using hh
      rw [hpar.neg_one_pow]; linarith [hdiff (t k)]
    · have hA : A.eval (t k : ℝ) = 0 := by simpa [b, hpar, A] using hh
      rw [(Nat.not_even_iff_odd.mp hpar).neg_one_pow]; linarith [hdiff (t k)]
  have hDP := DP_eq_of_natDegree_of_eval (t := fun k ↦ (t k : ℝ))
    (fun i hi ↦ by exact_mod_cast hadj i hi) hDdeg hnode
  refine ⟨t, ht0, htd, hadj, fun k _ ↦ hclose k, fun z hz0 hzN ↦ ?_⟩
  rw [hDP, hD, abs_le, le_div_iff₀ hK, div_le_iff₀ hK]
  have h0 : r 0 ≤ (z : ℝ) := hends.1.le.trans (by exact_mod_cast hz0)
  have hN' : (z : ℝ) ≤ l (m + 1) := by rw [hends.2]; dsimp [N]; exact_mod_cast hzN
  have hp' (j : ℕ) : 0 ≤ ((z : ℝ) - l j) * ((z : ℝ) - r j) := grid_factor_nonneg _ _
  have hA : 0 ≤ A.eval (z : ℝ) := lower_nonneg _ _ _ _ h0 (fun j _ _ ↦ hp' j)
  have hB : B.eval (z : ℝ) ≤ 0 := upper_nonpos _ _ _ (by omega) h0 hN' (fun j _ _ ↦ hp' j)
  constructor <;> linarith [hdiff z]

/-- The two face inequalities of Lemma 6 for the actual Chebyshev moment map. -/
def FaceSigns (n m : ℕ) : Prop :=
  let s := targets n m
  let r := radii m
  ∀ c ∈ Set.Icc (s - r) (s + r), ∀ k,
    (c k = s k - r k → moments s (signs m) c k < 0) ∧
    (c k = s k + r k → 0 < moments s (signs m) c k)

theorem closeCertificate_of_faceSigns {n m : ℕ} (hd : 2 ≤ m + 1) (hn : m + 1 < n)
    (hsep : 1 ≤ sNode n (m + 1) 1) (hface : FaceSigns n m) : CloseCertificate n (m + 1) := by
  let s := targets n m
  let r := radii m
  obtain ⟨c, hb, hz⟩ := exists_zero_of_face_signs
    (lo := s - r) (hi := s + r) (fun k ↦ by
      change s k - r k < s k + r k
      have h : 0 < r k := radius_pos _
      linarith) _ (continuous_moments s (signs m))
    (fun c h k ↦ (hface c h k).1) (fun c h k ↦ (hface c h k).2)
  apply closeCertificate_of_moment_zero hd hn hsep c _ hz
  intro i
  have h1 := hb.1 i
  have h2 := hb.2 i
  change s i - r i ≤ c i at h1
  change c i ≤ s i + r i at h2
  exact abs_le.mpr ⟨by dsimp [s, r] at *; linarith, by dsimp [s, r] at *; linarith⟩

theorem CloseCertificate.optimal {n d : ℕ} (h : CloseCertificate n d) :
    CertifiedOptimalRounding n d := by
  obtain ⟨t, h0, hd, hadj, hc, hgrid⟩ := h
  apply full_of_certifying_rounding hadj h0 hd _ hgrid
  intro k _ hk
  apply round_of_abs_lt_one
  rw [← sNode_sine]
  exact (hc k hk.le).trans_lt (by norm_num)

/-- Degree two: the single cardinal polynomial is `1`, so the moment is the displacement
of the center and the face signs hold trivially. -/
theorem faceSigns_one (n : ℕ) : FaceSigns n 1 := by
  intro c _ k
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  have hb : Lagrange.basis (univ : Finset (Fin 1)) (targets n 1) 0 = 1 := by
    rw [show (univ : Finset (Fin 1)) = {0} from rfl, Lagrange.basis_singleton]
  have hm : moments (targets n 1) (signs 1) c 0 = c 0 - targets n 1 0 := by
    simp only [moments, Fin.sum_univ_one, hb, change, eval_one, intervalIntegral.integral_const,
      smul_eq_mul, mul_one, left, right, signs]
    norm_num
    ring
  have hr : 0 < radii 1 0 := radius_pos _
  constructor <;> intro h <;> rw [hm, h] <;> linarith

/-- Degree one: the endpoints `0` and `N` are the nodes and `D_P(z) = 2z/N - 1`. -/
theorem closeCertificate_one {n : ℕ} (hn : 1 < n) : CloseCertificate n 1 := by
  have hN : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  let t : ℕ → ℤ := fun k ↦ if k = 0 then 0 else (n : ℤ) - 1
  have h0 : ((t 0 : ℤ) : ℝ) = 0 := by simp [t]
  have h1 : ((t 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by simp [t]
  refine ⟨t, by simp [t], by simp [t], fun k hk ↦ ?_, fun k hk ↦ ?_, fun z hz0 hzN ↦ ?_⟩
  · interval_cases k; simp [t]; omega
  · interval_cases k
    · rw [h0, sNode_zero]; norm_num
    · rw [h1, sNode_last _ _ le_rfl]; norm_num
  · rw [DP_one_eq h0 h1 hN]
    apply Done_eval_bound hN (by exact_mod_cast hz0)
    have h : (z : ℝ) ≤ ((n : ℤ) - 1 : ℤ) := by exact_mod_cast hzN
    push_cast at h; exact h

end PairedMoments

/-- The conclusion of `thm:separated` of [Lee]: a strictly increasing certifying
rounding within `47/50` of the extrema, and the optimality statements it implies. -/
def SeparatedOptimalRounding (n d : ℕ) : Prop :=
  CertifiedOptimalRounding n d ∧ PairedMoments.CloseCertificate n d

/-- Reduction of Theorem 1 to its two explicit moment inequalities on each box face. -/
theorem separated_rounding_of_faceSigns {n d : ℕ} (hd : 1 ≤ d) (hn : d < n)
    (hs : 1 ≤ sNode n d 1) (hf : 3 ≤ d → PairedMoments.FaceSigns n (d - 1)) :
    SeparatedOptimalRounding n d := by
  by_cases h1 : d = 1
  · subst d
    have h := PairedMoments.closeCertificate_one hn
    exact ⟨h.optimal, h⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hface : PairedMoments.FaceSigns n m := by
    by_cases h2 : m = 1
    · subst m; exact PairedMoments.faceSigns_one n
    · simpa using hf (by omega)
  have h := PairedMoments.closeCertificate_of_faceSigns (by omega) hn hs hface
  exact ⟨h.optimal, h⟩

/-- A grid certificate realizes the minimum of `B_P` over every support of size
`d + 1`, in particular over the strictly increasing floor/ceiling roundings. -/
theorem certifying_minimizes_BP {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n)
    (hgrid : ∀ z < n, |(DP d (fun k ↦ (t k : ℝ))).eval (z : ℝ)| ≤ 1)
    {P : Finset ℕ} (hP : ∀ z ∈ P, z < n) (hcard : P.card = d + 1) :
    BP n (nodesP d t) ≤ BP n P := by
  have hdeg := gP_natDegree_le (n := n) hadj
  obtain ⟨z, hz, hl⟩ := dual_certificate_bound hP (gP n d t) (by omega)
  have hu := gP_error_le hadj htn hgrid z hz
  have h := hl.trans hu
  have hp : 0 < 1 + BP n P := by linarith [BP_nonneg n P]
  have ht : 0 < 1 + BP n (nodesP d t) := by linarith [BP_nonneg n (nodesP d t)]
  rw [div_le_div_iff₀ hp ht] at h
  linarith

/-- The optimal errors alternate on the chosen support, with the final
opposite error at `n`. -/
theorem certifying_support_errors {n d : ℕ} {t : ℕ → ℕ}
    (hadj : ∀ k < d, t k < t (k + 1)) (htn : ∀ k ≤ d, t k < n) :
    let ε := 2 / (1 + BP n (nodesP d t))
    (∀ k ≤ d, ORu n (t k) - (gP n d t).eval (t k : ℝ) = -ε * (-1 : ℝ) ^ (d + k)) ∧
    ORu n n - (gP n d t).eval (n : ℝ) = ε := by
  refine ⟨fun k hk ↦ ?_, gP_error_eval_n hadj htn⟩
  rw [gP_error_eval_lt (htn k hk),
    DP_eval_node (t := fun i ↦ (t i : ℝ))
      (injOn_of_adj (fun i hi ↦ by exact_mod_cast hadj i hi)) hk]
  ring

end
end ApproxDegOr
