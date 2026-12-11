import FixedPointTheorems.brouwer
import Mathlib

/-!
# Splitting double roots at grid points

The two ends of a split root vary continuously with its center, including at
half-integers. Face signs for the resulting signed moments give a common zero
in the box of centers, by Brouwer's fixed-point theorem.
-/

namespace ApproxDegOr.PairedMoments

open Finset Polynomial Set
open scoped Interval

noncomputable section

/-- Distance from a center to the integer grid. -/
def halfWidth (c : ℝ) : ℝ := |c - (round c : ℤ)|

def left (c : ℝ) : ℝ := c - halfWidth c
def right (c : ℝ) : ℝ := c + halfWidth c

theorem halfWidth_le (c : ℝ) : halfWidth c ≤ 1 / 2 := abs_sub_round c

theorem continuous_halfWidth : Continuous halfWidth := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  have upper (a b : ℝ) : halfWidth a ≤ |a - b| + halfWidth b :=
    (round_le a (round b)).trans (abs_sub_le a b _)
  constructor
  · linarith [upper y x, abs_sub_comm y x]
  · linarith [upper x y]

theorem continuous_left : Continuous left := continuous_id.sub continuous_halfWidth
theorem continuous_right : Continuous right := continuous_id.add continuous_halfWidth

theorem round_eq_endpoint (c : ℝ) : (round c : ℝ) = left c ∨ (round c : ℝ) = right c := by
  by_cases h : (round c : ℝ) ≤ c
  · left
    simp [left, halfWidth, abs_of_nonneg (sub_nonneg.mpr h)]
  · right
    simp [right, halfWidth, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]

/-- No grid point lies strictly between the two ends, including for a double root. -/
theorem grid_factor_nonneg (c : ℝ) (z : ℤ) :
    0 ≤ ((z : ℝ) - left c) * ((z : ℝ) - right c) := by
  have h := round_le c z
  have hs := (sq_le_sq).mpr h
  unfold left right halfWidth
  nlinarith [sq_abs (c - (round c : ℝ))]

theorem round_close {c s r : ℝ} (h : |c - s| ≤ r) :
    |(round c : ℝ) - s| ≤ 1 / 2 + r := by
  calc
    _ ≤ |(round c : ℝ) - c| + |c - s| := abs_sub_le _ c _
    _ ≤ _ := add_le_add (by rw [abs_sub_comm]; exact halfWidth_le c) h

/-- A continuous vector field with strict opposite signs on each pair of
faces vanishes in the box. This form also works in dimension zero. -/
theorem exists_zero_of_face_signs {ι : Type*} [Finite ι]
    {lo hi : ι → ℝ} (hne : ∀ i, lo i < hi i) (F : (ι → ℝ) → ι → ℝ)
    (hc : Continuous F)
    (hl : ∀ x ∈ Icc lo hi, ∀ i, x i = lo i → F x i < 0)
    (hu : ∀ x ∈ Icc lo hi, ∀ i, x i = hi i → 0 < F x i) :
    ∃ x ∈ Icc lo hi, ∀ i, F x i = 0 := by
  classical
  letI := Fintype.ofFinite ι
  let box := Icc lo hi
  let G (x : box) (i : ι) := max (lo i) (min (hi i) (x.val i - F x.val i))
  have hG (x : box) : G x ∈ box := by
    exact ⟨fun i ↦ le_max_left ..,
      fun i ↦ max_le (hne i).le (min_le_left ..)⟩
  have hcont : Continuous G := continuous_pi fun i ↦ continuous_const.max
    (continuous_const.min (((continuous_apply i).comp continuous_subtype_val).sub
      (((continuous_apply i).comp hc).comp continuous_subtype_val)))
  let g : C(box, box) := ⟨fun x ↦ ⟨G x, hG x⟩, hcont.subtype_mk hG⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point box (convex_Icc ..) isCompact_Icc
    ⟨lo, le_rfl, fun i ↦ (hne i).le⟩ g
  refine ⟨x.val, x.property, fun i ↦ ?_⟩
  have he : max (lo i) (min (hi i) (x.val i - F x.val i)) = x.val i :=
    congrArg (fun y : box ↦ y.val i) hx
  obtain ⟨hlo, hhi⟩ := x.property
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hxhi : x.val i < hi i := lt_of_le_of_ne (hhi i) fun e ↦ (hu _ x.property i e).not_gt hn
    exact (lt_of_lt_of_le (lt_min hxhi (by linarith)) (le_max_right _ _)).ne' he
  · have hxlo : lo i < x.val i := lt_of_le_of_ne (hlo i)
      fun e ↦ (hl _ x.property i e.symm).not_gt hn
    exact (max_lt hxlo ((min_le_right _ _).trans_lt (by linarith))).ne he

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean change of a primitive across one split pair. -/
def change (s c : ℝ) (q : ℝ[X]) : ℝ :=
  ((∫ x in s..left c, q.eval x) + (∫ x in s..right c, q.eval x)) / 2

/-- `sign j` is the level of the original double root at `s j`. -/
def moments (s sign : ι → ℝ) (c : ι → ℝ) (k : ι) : ℝ :=
  ∑ j, (sign k * sign j) * change (s j) (c j) (Lagrange.basis univ s k)

theorem continuous_moments (s sign : ι → ℝ) : Continuous (moments s sign) := by
  apply continuous_pi
  intro k
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  let q := Lagrange.basis univ s k
  have hq : Continuous (fun y : ℝ ↦ ∫ x in s j..y, q.eval x) :=
    intervalIntegral.continuous_primitive q.continuous.intervalIntegrable (s j)
  apply Continuous.div_const
  exact ((hq.comp continuous_left).comp (continuous_apply j)).add
    ((hq.comp continuous_right).comp (continuous_apply j))

private lemma integral_interpolate (s : ι → ℝ) (hs : Function.Injective s)
    (p : ℝ[X]) (hd : p.degree < (Fintype.card ι : ℕ)) (a b : ℝ) :
    (∫ x in a..b, p.eval x) = ∑ k, p.eval (s k) *
      ∫ x in a..b, (Lagrange.basis univ s k).eval x := by
  have hp := Lagrange.eq_interpolate (s := univ) hs.injOn (by simpa using hd)
  conv_lhs => rw [hp, Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C]
  rw [intervalIntegral.integral_finsetSum (s := univ)
    (f := fun k x ↦ p.eval (s k) * (Lagrange.basis univ s k).eval x) (fun k _ ↦
    (continuous_const.mul (Lagrange.basis univ s k).continuous).intervalIntegrable a b)]
  simp_rw [intervalIntegral.integral_const_mul]

/-- Vanishing cardinal moments preserve the signed sums of *every* primitive
whose derivative lies in the interpolation space. -/
theorem signed_change_eq_zero {s sign c : ι → ℝ} (hs : Function.Injective s)
    (hsign : ∀ k, sign k ^ 2 = 1) (hF : ∀ k, moments s sign c k = 0)
    (f : ℝ[X]) (hd : f.derivative.degree < (Fintype.card ι : ℕ)) :
    ∑ j, sign j * (f.eval (left (c j)) + f.eval (right (c j)) - 2 * f.eval (s j)) = 0 := by
  let q := Lagrange.basis univ s
  let w (k : ι) := f.derivative.eval (s k)
  have hprim (a b : ℝ) : f.eval b - f.eval a =
      ∑ k, w k * ∫ x in a..b, (q k).eval x := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ f.hasDerivAt x)
      (f.derivative.continuous.intervalIntegrable a b)]
    exact integral_interpolate s hs _ hd a b
  have hpair (j : ι) :
      f.eval (left (c j)) + f.eval (right (c j)) - 2 * f.eval (s j) =
      ∑ k, 2 * w k * change (s j) (c j) (q k) := by
    rw [show f.eval (left (c j)) + f.eval (right (c j)) - 2 * f.eval (s j) =
      (f.eval (left (c j)) - f.eval (s j)) + (f.eval (right (c j)) - f.eval (s j)) by ring,
      hprim, hprim, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by unfold change; ring
  simp_rw [hpair, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have h := congrArg (fun z : ℝ ↦ 2 * w k * sign k * z) (hF k)
  simp only [moments, mul_sum, mul_zero] at h
  convert h using 1
  apply sum_congr rfl
  intro j _
  dsimp [q]
  linear_combination - (2 * w k * sign j * change (s j) (c j) (Lagrange.basis univ s k)) *
    hsign k

end
end ApproxDegOr.PairedMoments
