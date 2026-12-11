import ApproxDegOr.Rounding.NearestTieFace
import ApproxDegOr.Rounding.QuadraticDensity

/-! # The quadratic polynomial in the squared errors at a quarter-node tie -/

namespace ApproxDegOr.Nearest
open Real Finset Polynomial Filter
noncomputable section

/-- Coefficient of the squared rounding error at an interior, untied index.
The field-polymorphic formula also lifts the coefficients to the cyclotomic field. -/
def tieWeight {F : Type*} [Field F] (x : ℕ → F) (d k j : ℕ) : F :=
  if 0 < j ∧ j < d ∧ j ≠ k then
    (-(d : F) ^ 2 * (-1) ^ (d + j) / (2 * x j * (1 - x j))) *
    (1 / (x j - x k) * ∏ i ∈ ((range (d + 1)).erase j).erase k, (x k - x i) / (x j - x i))
  else 0

lemma tieWeight_map {F E : Type*} [Field F] [Field E] (ι : F →+* E) (a : ℕ → F) (d k j : ℕ) :
    ι (tieWeight a d k j) = tieWeight (fun i => ι (a i)) d k j := by
  unfold tieWeight; split_ifs <;> simp only [map_mul, map_sub, map_neg, map_div₀, map_one, map_ofNat, map_natCast, map_pow, map_prod, map_zero]

lemma tieWeight_interior {d j k : ℕ} (hj : 0 < j) (hd : j < d) (ne : j ≠ k) :
    tieWeight (extremum d) d k j =
    (taylor (extremum d j) (Tch 2 d)).coeff 2 * cardinalSlope (range (d + 1)) (extremum d) k j 0 1 := by
  obtain ⟨p, q⟩ := extremum_interior hj hd
  have c := curvature hj hd
  dsimp only at c
  have rat : -(d : ℝ) ^ 2 * (-1 : ℝ) ^ (d + j) / (2 * extremum d j * (1 - extremum d j)) =
      (taylor (extremum d j) (Tch 2 d)).coeff 2 := by
    apply (div_eq_iff (by positivity : 2 * extremum d j * (1 - extremum d j) ≠ 0)).mpr
    dsimp [levelSign] at c; linarith only [c]
  simp only [tieWeight, if_pos (show 0 < j ∧ j < d ∧ j ≠ k from ⟨hj, hd, ne⟩), rat, cardinalSlope, zero_mul, add_zero]

def upward (N d : ℕ) (j : ℕ) : ℤ := round ((N : ℝ) * extremum d j)

def downward (N d : ℕ) (j : ℕ) : ℤ := -round (-((N : ℝ) * extremum d j))

lemma upward_canonical (N d i : ℕ) : upward N d i = (tNode (N + 1) d i : ℤ) := by
  have e : sNode (N + 1) d i = (N : ℝ) * extremum d i := by simp [normalized_node]
  have pos : 0 ≤ (N : ℝ) * extremum d i := mul_nonneg (Nat.cast_nonneg _) (by unfold extremum; linarith [cos_le_one ((i : ℝ) * π / d)])
  have ri : 0 ≤ round ((N : ℝ) * extremum d i) := by rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
  unfold tNode upward; rw [e, Int.toNat_of_nonneg ri]

lemma downward_eq_reflected {d : ℕ} (hd : 0 < d) (N j : ℕ) (hj : j ≤ d) :
    downward N d j = reflected N d (upward N d) j := by
  unfold downward reflected upward
  rw [extremum_reflect hd hj, show (N : ℝ) * (1 - extremum d j) = (N : ℝ) + -(N * extremum d j) by ring, round_natCast_add]
  omega

lemma downward_fails_iff {N d : ℕ} (hd : 0 < d) (hn : d ^ 2 < N) :
    GridFails N d (downward N d) ↔ GridFails N d (upward N d) := by
  have ht := canonical_support hd hn
  have up : upward N d = (fun j => (tNode (N + 1) d j : ℤ)) := funext (upward_canonical N d)
  rw [←up] at ht
  have eq := DP_congr (d := d) (f := fun j => (downward N d j : ℝ))
    (g := fun j => (reflected N d (upward N d) j : ℝ)) (fun i hi => by
      rw [downward_eq_reflected hd N i (by have := mem_range.mp hi; omega)])
  unfold GridFails
  rw [eq]; exact reflected_fails_iff ht

lemma quarter_node {d k : ℕ} (hk : 0 < k) (eq : 3 * k = d) : extremum d k = 1 / 4 := by
  unfold extremum
  rw [←eq, Nat.cast_mul, Nat.cast_ofNat, show (k : ℝ) * π / (3 * k) = π / 3 by field_simp]
  rw [cos_pi_div_three]; norm_num

private lemma upward_quarters {N d k : ℕ} (hk : 0 < k) (eq : 3 * k = d) (mod4 : N % 4 = 2) :
    errors d N (upward N d) k = 1 / 2 ∧ errors d N (upward N d) (d - k) = 1 / 2 := by
  have e := quarter_node hk eq
  have m : (N : ℝ) = 4 * (N / 4 : ℕ) + 2 := by exact_mod_cast (show N = 4 * (N / 4) + 2 by omega)
  have atHalf (v : ℝ) (a : ℤ) (hv : v = a + 1 / 2) : (round v : ℝ) - v = 1 / 2 := by
    rw [hv, round_intCast_add]; norm_num
  simp only [errors, if_pos (show k ≤ d by omega), if_pos (Nat.sub_le d k), upward,
    extremum_reflect (show 0 < d by omega) (show k ≤ d by omega), e]
  constructor
  · apply atHalf _ ((N / 4 : ℕ) : ℤ); simp only [Int.cast_natCast]; linarith
  · apply atHalf _ (3 * ((N / 4 : ℕ) : ℤ) + 1); simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one]; linarith

/-- The constant term of the zero-mesh cubic at an upward tie. -/
def tieConstant (d k : ℕ) : ℝ :=
  let S := range (d + 1)
  let x := extremum d
  let P := Tch 2 d
  (-((taylor (x k) P).coeff 3) / 4) -
    ∑ j ∈ S.erase k, ((taylor (x k) P).coeff 2 / 4) * cardinalSlope S x k j 0 1

private lemma tie_expansion {N d k : ℕ} (hk : 0 < k) (hkd : k < d)
    (tie : errors d N (upward N d) k = 1 / 2) :
    remainder (range (d + 1)) (Tch 2 d) (extremum d) k (-1) 0 (errors d N (upward N d)) =
      tieConstant d k + ∑ j : Fin (d + 1), tieWeight (extremum d) d k j * (discrepancy (extremum d j) N) ^ 2 := by
  let S := range (d + 1)
  let x := extremum d
  let v := errors d N (upward N d)
  let a (j : ℕ) := (taylor (x j) (Tch 2 d)).coeff 2
  let l (j : ℕ) := cardinalSlope S x k j 0 1
  have E (j : ℕ) (hj : j ≤ d) : v j = discrepancy (x j) N := by simp [v, errors, hj, upward, discrepancy, x]
  have x0 : x 0 = 0 := by simp [x, extremum]
  have ed : x d = 1 := by simpa [x, extremum] using extremum_reflect (d := d) (j := 0) (by omega) (Nat.zero_le d)
  have ends : discrepancy (x 0) N = 0 ∧ discrepancy (x d) N = 0 := by simp [x0, ed, discrepancy]
  have sgn (j : ℕ) : cardinalSlope S x k j 0 (-1) = -l j := by simp [l, cardinalSlope, div_eq_mul_inv]
  have sumTerm (j : ℕ) (hj : j ∈ S.erase k) :
      (-(v j) ^ 2 * a j + (1 / 2 : ℝ) ^ 2 * a k) * cardinalSlope S x k j 0 (-1) =
      tieWeight x d k j * (discrepancy (x j) N) ^ 2 - (a k / 4) * l j := by
    obtain ⟨ne, hS⟩ := mem_erase.mp hj
    have jd : j ≤ d := by have := mem_range.mp hS; omega
    rw [sgn, E j jd]
    by_cases j0 : j = 0
    · subst j; rw [ends.1]; ring
    by_cases jD : j = d
    · subst j; rw [ends.2]; ring
    rw [tieWeight_interior (by omega : 0 < j) (by omega : j < d) ne]
    dsimp only [a, l, x, S]; ring
  have erased : ∑ j ∈ S.erase k, tieWeight x d k j * (discrepancy (x j) N) ^ 2 =
      ∑ j : Fin (d + 1), tieWeight x d k j * (discrepancy (x j) N) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => tieWeight x d k j * (discrepancy (x j) N) ^ 2) (d + 1), ←sum_erase_add (s := S) (f := fun j => tieWeight x d k j * (discrepancy (x j) N) ^ 2)
      (mem_range.mpr (show k < d + 1 by omega))]; simp [tieWeight]
  rw [remainder_zero, tie]
  change ((1 / 2 + -1 : ℝ) ^ 3 - (1 / 2 : ℝ) ^ 3) * (taylor (x k) (Tch 2 d)).coeff 3 +
    ∑ j ∈ S.erase k, (-(v j) ^ 2 * a j + (1 / 2 : ℝ) ^ 2 * a k) * cardinalSlope S x k j 0 (-1) = _
  rw [sum_congr rfl sumTerm, sum_sub_distrib, erased]
  dsimp only [tieConstant, a, l, x, S]; ring

/-- On the quarter-node progression, certification for upward rounding
forces the explicit quadratic in the rounding errors into every fixed
neighborhood of zero. -/
theorem quarter_certificate_quadratic {d k : ℕ} (hk : 0 < k) (eq : 3 * k = d) {η : ℝ} (yp : 0 < η) :
    ∀ᶠ N : ℕ in atTop, N % 4 = 2 ∧ ¬GridFails N d (upward N d) →
      |tieConstant d k + ∑ j : Fin (d + 1), tieWeight (extremum d) d k j * (discrepancy (extremum d j) N) ^ 2| < η := by
  have hkd : k < d := by omega
  filter_upwards [tied_certificate_small hk hkd yp, eventually_gt_atTop (d ^ 2)] with N bound hn
  rintro ⟨mod4, cert⟩
  have H := canonical_support (by omega : 1 ≤ d) hn
  rw [←show upward N d = (fun j => (tNode (N + 1) d j : ℤ)) from funext (upward_canonical N d)] at H
  obtain ⟨a, b⟩ := upward_quarters hk eq mod4
  simpa only [tie_expansion hk hkd a] using bound _ H cert a b

end
end ApproxDegOr.Nearest
