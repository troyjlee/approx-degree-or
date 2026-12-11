import ApproxDegOr.Scaling.Profile
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Comparison of positive interpolation weights on a real grid and on its
integer rounding. The uniform exponential factor tends to one as the
quadratic spacing grows. -/

namespace ApproxDegOr.Scaling
open Real Finset Set
noncomputable section

/-- Positive Lagrange weight at the exterior coordinate −1. -/
def partialWeight (r : ℕ → ℝ) (J j : ℕ) : ℝ :=
  ∏ k ∈ (Finset.range (J+1)).erase j, (1+r k)/|r k-r j|

private def invSquare (z : ℤ) : ℝ := 1/(z:ℝ)^2
private def zetaBound : ℝ := ∑' z : ℤ, invSquare z

private theorem summable_invSquare : Summable invSquare := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [invSquare] using hasSum_zeta_two.summable

theorem summable_shift_square (j : ℕ) : Summable (fun k : ℕ => 1/((k:ℝ)-j)^2) := by
  have hi : Function.Injective (fun k : ℕ => (k:ℤ)-j) := by intro a b h; dsimp at h; omega
  simpa only [Function.comp_def,invSquare,Int.cast_sub,Int.cast_natCast] using!
    summable_invSquare.comp_injective hi

private theorem invSquare_sum (s : Finset ℕ) (j : ℕ) :
    ∑ k ∈ s, invSquare ((k:ℤ)-j) ≤ zetaBound := by
  let f := fun k : ℕ => (k:ℤ)-j
  have hinj : Function.Injective f := fun i k h => by dsimp [f] at h; omega
  have h := summable_invSquare.sum_le_tsum (s.image f) (fun z _ => by dsimp [invSquare]; positivity)
  simpa only [sum_image (fun i _ k _ he => hinj he),f,zetaBound] using h

theorem log_gap {x y a B : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hx' : a ≤ x) (hy' : a ≤ y) (hd : |x-y| ≤ B) : |Real.log x-Real.log y| ≤ B/a := by
  have hB := (abs_nonneg _).trans hd
  have hside {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : a ≤ v) (h : u-v ≤ B) :
      Real.log u - Real.log v ≤ B/a := by
    rw [← Real.log_div hu.ne' hv.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu hv)).trans
    rw [show u/v-1 = (u-v)/v by field_simp]
    exact (div_le_div_of_nonneg_right h hv.le).trans (div_le_div_of_nonneg_left hB ha hh)
  rw [abs_le]
  have h := hside hy hx hx' (by linarith [(abs_le.mp hd).1])
  exact ⟨by linarith,hside hx hy hy' (abs_le.mp hd).2⟩

private theorem log_numerator {r b c : ℝ} {k : ℕ} (hc : 0 < c) (hr : 0 ≤ r)
    (hb : c*(k:ℝ)^2 ≤ b) (he : |r-b| ≤ 1) (hz : k = 0 → r = b) :
    |Real.log (1+r)-Real.log (1+b)| ≤ (2/c)*invSquare k := by
  by_cases hk : k = 0
  · rw [hz hk]; simp [hk,invSquare]
  have hkp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have ha : 0 < c*(k:ℝ)^2/2 := by positivity
  have hrl : c*(k:ℝ)^2/2 ≤ 1+r := by linarith [(abs_le.mp he).1]
  have hb0 : 0 ≤ b := (by positivity : 0 ≤ c*(k:ℝ)^2).trans hb
  have ht := log_gap (by linarith : 0 < 1+r) (by linarith : 0 < 1+b) ha hrl (by linarith)
    (B := 1) (by simpa only [add_sub_add_left_eq_sub] using he)
  apply ht.trans_eq
  dsimp [invSquare]
  push_cast
  ring

private theorem log_denominator {r b : ℕ → ℝ} {h : ℝ} (hc : 0 < h) {j k : ℕ}
    (hn : k ≠ j) (hsep : h*((k:ℝ)-j)^2 ≤ |b k-b j|)
    (hd : 1 ≤ |r k-r j|) (ek : |r k-b k| ≤ 1) (ej : |r j-b j| ≤ 1) :
    |Real.log (|r k-r j|) - Real.log (|b k-b j|)| ≤ (6/h)*invSquare ((k:ℤ)-j) := by
  have he : |(r k-r j)-(b k-b j)| ≤ 2 := by
    rw [show (r k-r j)-(b k-b j) = (r k-b k)-(r j-b j) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hsmall : abs (|r k-r j| - |b k-b j|) ≤ 2 := by
    apply (abs_abs_sub_abs_le_abs_sub ..).trans he
  have H : 0 < h*((k:ℝ)-j)^2 := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn)))
  have hlow : h*((k:ℝ)-j)^2/3 ≤ |r k-r j| := by linarith [(abs_le.mp hsmall).1]
  have ht := log_gap (by linarith : 0 < |r k-r j|) (H.trans_le hsep) (by positivity : 0 < h*((k:ℝ)-j)^2/3)
    hlow (by linarith) hsmall
  apply ht.trans_eq
  dsimp [invSquare]
  push_cast
  field_simp [hc.ne', sub_ne_zero.mpr (by exact_mod_cast hn : (k:ℝ) ≠ j)]
  <;> ring

/-- Uniform two-sided weight comparison for quadratically separated ideal nodes.
The constant is absolute, independent of the number of nodes and their indices. -/
theorem rounded_weight_comparison :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {J j : ℕ} {c : ℝ} {r b : ℕ → ℝ}, 0 < c → j ≤ J →
      r 0 = 0 → b 0 = 0 → (∀ k ≤ J, 0 ≤ r k) → (∀ k ≤ J, |r k-b k| ≤ 1) →
      (∀ k ≤ J, ∀ i ≤ J, c*((k:ℝ)-i)^2 ≤ |b k-b i|) →
      (∀ k ≤ J, c*(k:ℝ)^2 ≤ b k) →
      (∀ k ≤ J, ∀ i ≤ J, k ≠ i → 1 ≤ |r k-r i|) →
      partialWeight b J j * Real.exp (-A/c) ≤ partialWeight r J j ∧
      partialWeight r J j ≤ partialWeight b J j * Real.exp (A/c) := by
  have hZ : 0 ≤ zetaBound := tsum_nonneg (fun z => by dsimp [invSquare]; positivity)
  refine ⟨8*zetaBound,by positivity,?_⟩
  intro J j c r b hc hj hr0 hb0 hr he hsep hb hgap
  let s := (Finset.range (J+1)).erase j
  let fac := fun (x : ℕ → ℝ) (k : ℕ) => (1+x k)/|x k-x j|
  have hmem {k : ℕ} (hk : k ∈ s) : k ≤ J ∧ k ≠ j := by simpa [s, and_comm] using hk
  have hp (k : ℕ) (hk : k ∈ s) : 0 < fac r k ∧ 0 < fac b k := by
    obtain ⟨hk',hne⟩ := hmem hk
    have hbk := hb k hk'
    have hd := hsep k hk' j hj
    have hp2 : 0 < c*((k:ℝ)-j)^2 := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne)))
    exact ⟨div_pos (by linarith [hr k hk']) (zero_lt_one.trans_le (hgap k hk' j hj hne)),
      div_pos (by nlinarith [mul_nonneg hc.le (sq_nonneg (k:ℝ))]) (hp2.trans_le hd)⟩
  have hlog (k : ℕ) (hk : k ∈ s) : |Real.log (fac r k)-Real.log (fac b k)| ≤
      (2/c)*invSquare k + (6/c)*invSquare ((k:ℤ)-j) := by
    obtain ⟨hk',hne⟩ := hmem hk
    have hnum := log_numerator hc (hr k hk') (hb k hk') (he k hk') (fun h => h ▸ hr0.trans hb0.symm)
    have hden := log_denominator (r := r) (b := b) hc hne (hsep k hk' j hj) (hgap k hk' j hj hne)
      (he k hk') (he j hj)
    have hbn : 0 ≤ b k := (by positivity : 0 ≤ c*(k:ℝ)^2).trans (hb k hk')
    have hnr : 0 < 1+r k := by linarith [hr k hk']
    have hnb : 0 < 1+b k := by linarith
    have hdr := zero_lt_one.trans_le (hgap k hk' j hj hne)
    have hdb := (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr
      (by exact_mod_cast hne : (k:ℝ) ≠ j)))).trans_le (hsep k hk' j hj)
    dsimp [fac]
    rw [Real.log_div hnr.ne' hdr.ne',Real.log_div hnb.ne' hdb.ne']
    rw [show Real.log (1+r k)-Real.log |r k-r j|-(Real.log (1+b k)-Real.log |b k-b j|) =
      (Real.log (1+r k)-Real.log (1+b k))-(Real.log |r k-r j|-Real.log |b k-b j|) by ring]
    exact (abs_sub ..).trans (add_le_add hnum hden)
  have hsum : |Real.log (partialWeight r J j)-Real.log (partialWeight b J j)| ≤ 8*zetaBound/c := by
    change |Real.log (∏ k ∈ s, fac r k) - Real.log (∏ k ∈ s, fac b k)| ≤ _
    rw [Real.log_prod (fun k hk => (hp k hk).1.ne'),Real.log_prod (fun k hk => (hp k hk).2.ne'),← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hlog).trans ?_)
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h0 := invSquare_sum s 0
    simp only [Nat.cast_zero,sub_zero] at h0
    calc
      _ ≤ 2/c*zetaBound+6/c*zetaBound := by gcongr; exact invSquare_sum s j
      _ = _ := by ring
  have hp' : 0 < partialWeight r J j ∧ 0 < partialWeight b J j :=
    ⟨prod_pos (fun k hk => (hp k hk).1),prod_pos (fun k hk => (hp k hk).2)⟩
  constructor
  · rw [← Real.exp_log hp'.2,← Real.exp_add,← Real.exp_log hp'.1,Real.exp_le_exp]
    rw [neg_div]
    linarith [(abs_le.mp hsum).1]
  · rw [← Real.exp_log hp'.1,← Real.exp_log hp'.2,← Real.exp_add,Real.exp_le_exp]
    linarith [(abs_le.mp hsum).2]

end
end ApproxDegOr.Scaling
