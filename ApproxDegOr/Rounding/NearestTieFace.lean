import ApproxDegOr.Rounding.NearestInfinite
import ApproxDegOr.Rounding.NearestTies

/-! # The cubic obstruction at a reflected pair of half-integers

For a certificate with both ties rounded in the same direction, the signed
cubic coefficient at either tied node must tend uniformly to zero. Reflection
allows both signs to be tested at the same node.
-/

namespace ApproxDegOr.Nearest
open Polynomial Finset Filter Set Topology Real
noncomputable section

def reflected (N d : ℕ) (t : ℕ → ℤ) (j : ℕ) : ℤ := N - t (d - j)

lemma reflected_support {d N : ℕ} (hd : 0 < d) {t : ℕ → ℤ} (ht : NearestSupport N d t) :
    NearestSupport N d (reflected N d t) := by
  refine ⟨by simp [reflected, ht.2.1], by simp [reflected, ht.1], ?_, ?_⟩
  · intro i hi
    have h := ht.2.2.1 (d - (i + 1)) (by omega)
    rw [show d - (i + 1) + 1 = d - i by omega] at h
    exact sub_lt_sub_left h _
  · intro i hi
    have h := ht.2.2.2 (d - i) (by omega)
    rw [extremum_reflect hd hi] at h
    dsimp [reflected]; push_cast
    rw [show (N : ℝ) - t (d - i) - N * extremum d i = -((t (d - i) : ℝ) - N * (1 - extremum d i)) by ring, abs_neg]
    exact h

lemma reflected_fails_iff {d N : ℕ} {t : ℕ → ℤ} (ht : NearestSupport N d t) :
    GridFails N d (reflected N d t) ↔ GridFails N d t := by
  have E (z : ℤ) : |(DP d (fun j => (reflected N d t j : ℝ))).eval (z : ℝ)| =
      |(DP d (fun j => (t j : ℝ))).eval ((N : ℝ) - z)| := by
    rw [DP_reflect (N := (N : ℝ)) (t := fun j => (t j : ℝ))
      (fun i hi => by exact_mod_cast ht.2.2.1 i hi), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simp [reflected]
  constructor
  · rintro ⟨z, lo, hi, h⟩; exact ⟨N - z, by omega, by omega, by simpa using (h.trans_eq (E z))⟩
  · rintro ⟨z, lo, hi, h⟩; exact ⟨N - z, by omega, by omega, by rw [E]; simpa using h⟩

private lemma error_squares {N d : ℕ} {t w : ℕ → ℤ} (ht : NearestSupport N d t)
    (hw : NearestSupport N d w) (j : ℕ) : (errors d N w j) ^ 2 = (errors d N t j) ^ 2 := by
  by_cases hj : j ≤ d
  · simp only [errors, if_pos hj]
    by_cases eq : w j = t j
    · rw [eq]
    obtain ⟨e, _⟩ := distinct_nearest (hw.2.2.2 j hj) (ht.2.2.2 j hj) eq
    have h : (w j : ℝ) - N * extremum d j = -((t j : ℝ) - N * extremum d j) := by linarith
    rw [h, neg_sq]
  · simp [errors, hj]

-- The compact product of error intervals requires elaboration of two product filters.
set_option maxHeartbeats 1000000 in
/-- Uniform convergence to the cubic coefficient on the compact box of errors. -/
lemma uniform_cubic_limit {S : Finset ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (S : Set ℕ))
    {k : ℕ} (hk : k ∈ S) (P : ℝ[X]) (e : ℝ) {η : ℝ} (ηp : 0 < η) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ v : ℕ → ℝ, (∀ j, |v j| ≤ 1 / 2) →
      |remainder S P x k e h v - remainder S P x k e 0 v| < η := by
  let K : Set (ℕ → ℝ) := Set.Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2)
  let F (q : ℝ × (ℕ → ℝ)) := |remainder S P x k e q.1 q.2 - remainder S P x k e 0 q.2|
  have com : IsCompact K := isCompact_Icc
  have tube : {q | F q < η} ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) := by
    apply com.mem_prod_nhdsSet_of_forall
    intro v _; rw [←nhds_prod_eq]
    have C := remainder_continuousAt hx hk P e v
    have fiber : ContinuousAt (fun w : ℕ → ℝ => remainder S P x k e 0 w) v :=
      C.comp (continuousAt_const.prodMk continuousAt_id)
    have C' : ContinuousAt (fun q : ℝ × (ℕ → ℝ) => remainder S P x k e 0 q.2) (0, v) :=
      by
        change ContinuousAt ((fun w : ℕ → ℝ => remainder S P x k e 0 w) ∘ Prod.snd) ((0 : ℝ), v)
        apply ContinuousAt.comp
        · exact fiber
        · exact continuous_snd.continuousAt
    exact (C.sub C').abs.tendsto (Iio_mem_nhds (by simpa [F] using ηp : F (0, v) < η))
  obtain ⟨U, hU, V, hV, inc⟩ := Filter.mem_prod_iff.mp tube
  refine eventually_of_mem hU (fun h hh v hv => inc (Set.mk_mem_prod hh (subset_of_mem_nhdsSet hV ?_)))
  exact ⟨fun j => (abs_le.mp (hv j)).1, fun j => (abs_le.mp (hv j)).2⟩

/-- The unsigned zero-mesh remainder changes sign on switching between the two
half-integer faces. The squared errors of the other coordinates are unchanged. -/
lemma opposite_cubic (S : Finset ℕ) (P : ℝ[X]) (x : ℕ → ℝ) (k : ℕ) {u v : ℕ → ℝ}
    (up : u k = 1 / 2) (down : v k = -(1 / 2)) (sq : ∀ j, (v j) ^ 2 = (u j) ^ 2) :
    remainder S P x k 1 0 v = -remainder S P x k (-1) 0 u := by
  rw [remainder_zero, remainder_zero, up, down]
  have slope (j : ℕ) : cardinalSlope S x k j 0 (-1) = -cardinalSlope S x k j 0 1 := by simp [cardinalSlope, div_eq_mul_inv]
  simp_rw [sq, slope]
  norm_num
  ring

private lemma certificate_side {d k N : ℕ} (hk : 0 < k) (hkd : k < d) (np : 0 < N)
    {t : ℕ → ℤ} (ht : NearestSupport N d t) (cert : ¬GridFails N d t)
    (e : ℤ) (orient : e = -1 ∨ e = 1) (tie : errors d N t k = -(e : ℝ) / 2) :
    levelSign d k * remainder (range (d + 1)) (Tch 2 d) (extremum d) k e (N : ℝ)⁻¹ (errors d N t) ≤ 0 := by
  have adj (i : ℕ) (hi : i < d) : (t i : ℝ) < t (i + 1) := by exact_mod_cast ht.2.2.1 i hi
  have hl := chain_lt adj hk hkd.le
  have hu := chain_lt adj hkd (le_refl d)
  rw [ht.1] at hl; rw [ht.2.1] at hu
  have lo : 0 < t k := by exact_mod_cast hl
  have hi : t k < N := by exact_mod_cast hu
  let D := DP d (fun i => (t i : ℝ))
  have at_z : |D.eval ((t k : ℝ) + e)| ≤ 1 := by
    by_contra! h
    exact cert ⟨t k + e, by rcases orient with rfl|rfl <;> omega, by rcases orient with rfl|rfl <;> omega,
      by simpa [D] using h⟩
  have σ : |levelSign d k| = 1 := by simp [levelSign, abs_pow]
  have b := le_abs_self (levelSign d k * D.eval ((t k : ℝ) + e))
  rw [abs_mul, σ, one_mul] at b
  have E := grid_expansion ht np hk hkd (e : ℝ)
  let R := remainder (range (d + 1)) (Tch 2 d) (extremum d) k (e : ℝ) (N : ℝ)⁻¹ (errors d N t)
  dsimp only at E; rw [tie] at E
  have z : (-(e : ℝ) / 2 + e) ^ 2 - (-(e : ℝ) / 2) ^ 2 = 0 := by ring
  rw [z, mul_zero, zero_add] at E
  change D.eval ((t k : ℝ) + e) - levelSign d k = (N : ℝ)⁻¹ ^ 3 * R at E
  have step : (N : ℝ)⁻¹ ^ 3 * (levelSign d k * R) ≤ 0 := by
    nlinarith only [b.trans at_z, levelSign_sq d k, congrArg (levelSign d k * ·) E]
  exact nonpos_of_mul_nonpos_right step (by positivity : 0 < (N : ℝ)⁻¹ ^ 3)

/-- At a pair of upward ties, certification requires arbitrarily small cubic
coefficient, uniformly in the other nearest rounding choices. -/
theorem tied_certificate_small {d k : ℕ} (hk : 0 < k) (hkd : k < d) {η : ℝ} (ηp : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ → ℤ, NearestSupport N d t → ¬GridFails N d t →
      errors d N t k = 1 / 2 → errors d N t (d - k) = 1 / 2 →
      |remainder (range (d + 1)) (Tch 2 d) (extremum d) k (-1) 0 (errors d N t)| < η := by
  let S := range (d + 1)
  let P := Tch 2 d
  let x := extremum d
  have hd : 0 < d := by omega
  have inj := injOn_of_adj (extremum_adj hd)
  have hS : k ∈ S := mem_range.mpr (by omega)
  have tend : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [tend.eventually (uniform_cubic_limit inj hS P (-1) ηp),
    tend.eventually (uniform_cubic_limit inj hS P 1 ηp), eventually_gt_atTop 0] with N H J npos
  intro t ht cert up mirror
  let w := reflected N d t
  have hw := reflected_support hd ht
  have wc : ¬GridFails N d w := fun h => cert ((reflected_fails_iff ht).mp h)
  have down : errors d N w k = -(1 / 2) := by
    simp only [errors, if_pos hkd.le, w, reflected, Int.cast_sub, Int.cast_natCast]
    simp only [errors, if_pos (Nat.sub_le d k), extremum_reflect hd hkd.le] at mirror
    linarith
  have left := certificate_side hk hkd npos ht cert (-1) (Or.inl rfl) (by simpa using up)
  have right := certificate_side hk hkd npos hw wc 1 (Or.inr rfl) (by change errors d N w k = -((1 : ℤ) : ℝ) / 2; norm_num; linarith)
  have l := H (errors d N t) (errors_bounded ht)
  have r := J (errors d N w) (errors_bounded hw)
  let h := (N : ℝ)⁻¹
  let σ := levelSign d k
  let b := remainder S P x k (-1) 0 (errors d N t)
  let a := remainder S P x k (-1) h (errors d N t)
  let c := remainder S P x k 1 h (errors d N w)
  have flip := opposite_cubic S P x k up down (error_squares ht hw)
  rw [flip] at r
  change |a - b| < η at l
  change |c- -b| < η at r
  norm_num only [Int.cast_neg, Int.cast_one] at left right
  change σ * a ≤ 0 at left
  change σ * c ≤ 0 at right
  change |b| < η
  have pm : σ = -1 ∨ σ = 1 := by have s := levelSign_sq d k; change σ * σ = 1 at s; exact (sq_eq_one_iff.mp (by nlinarith : σ ^ 2 = 1)).symm
  rw [abs_lt] at l r ⊢
  rcases pm with e|e <;> rw [e] at left right <;> constructor <;> linarith

end
end ApproxDegOr.Nearest
