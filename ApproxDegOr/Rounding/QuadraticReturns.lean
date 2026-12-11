import ApproxDegOr.Rounding.QuadraticDensity
import Mathlib.Analysis.Complex.Basic

/-! # Small simultaneous returns and algebraic conjugacy

An automorphism changing the nodes in a direction with nonzero quadratic
coefficient ensures that every sufficiently large return has nonzero
coefficient. Only the rounded integers are divided by the return time before
taking the limit. The automorphism is applied to exact field identities.
-/

namespace ApproxDegOr.Nearest
open Finset Filter Real Topology
noncomputable section

/-- Simultaneous Dirichlet approximation with an arbitrary lower bound on the return time. -/
theorem simultaneous_return {r : ℕ} (x : Fin r → ℝ) {L : ℕ} (lpos : 0 < L) (M : ℕ) :
    ∃ h : ℕ, M < h ∧ ∀ j, (L : ℝ) * |discrepancy (x j) h| ≤ 1 := by
  classical
  let y (a : ℕ) (j : Fin r) := ((a * (M + 1) : ℕ) : ℝ) * x j
  let bin (a : ℕ) (j : Fin r) : Fin L := ⟨⌊(L : ℝ) * Int.fract (y a j)⌋₊,
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg L) (Int.fract_nonneg _))).mpr
      (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (y a j)) (by exact_mod_cast lpos : (0 : ℝ) < L))⟩
  obtain ⟨a, b, ab, eq⟩ : ∃ a b : ℕ, a < b ∧ bin a = bin b := by
    obtain ⟨a, b, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite bin
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a, b, h, eq⟩
    · exact ⟨b, a, h, eq.symm⟩
  let h := (b - a) * (M + 1)
  refine ⟨h, by dsimp [h]; nlinarith [Nat.mul_le_mul_right (M + 1) (show 1 ≤ b - a by omega)], ?_⟩
  intro j
  have floors : ⌊(L : ℝ) * Int.fract (y a j)⌋₊ = ⌊(L : ℝ) * Int.fract (y b j)⌋₊ := congrArg Fin.val (congrFun eq j)
  have approx (t : ℕ) : (⌊(L : ℝ) * Int.fract (y t j)⌋₊ : ℝ) ≤ (L : ℝ) * Int.fract (y t j) ∧
      (L : ℝ) * Int.fract (y t j) < (⌊(L : ℝ) * Int.fract (y t j)⌋₊ : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), Nat.lt_floor_add_one _⟩
  have ba := approx a; have bb := approx b; rw [floors] at ba
  let z := ⌊y b j⌋-⌊y a j⌋
  have de : (h : ℝ) * x j - z = Int.fract (y b j) - Int.fract (y a j) := by
    simp only [h, z, Int.fract, y, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Int.cast_sub, Nat.cast_sub ab.le]; ring
  have near : |discrepancy (x j) h| ≤ |Int.fract (y b j) - Int.fract (y a j)| := by
    rw [discrepancy, abs_sub_comm, ←de]; exact round_le _ _
  apply (mul_le_mul_of_nonneg_left near (Nat.cast_nonneg L)).trans
  have id (v : ℝ) : (L : ℝ) * |v| = |(L : ℝ) * v| := by simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
  rw [id, abs_le]
  constructor <;> nlinarith only [ba.1, ba.2, bb.1, bb.2]

private lemma round_ratio (x : ℝ) :
    Tendsto (fun h : ℕ => (round ((h : ℝ) * x) : ℝ) / (h : ℝ)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / ε),
    eventually_gt_atTop 0] with h bound hp
  have hr : (0 : ℝ) < h := by exact_mod_cast hp
  rw [Real.dist_eq, div_sub' hr.ne', abs_div, abs_of_pos hr, div_lt_iff₀ hr]
  have a := abs_discrepancy x h
  have b := (div_lt_iff₀ ep).mp bound
  dsimp [discrepancy] at a; linarith

/-- A nonzero coefficient along a field conjugate produces small return
steps with nonzero coefficient for arbitrarily long blocks. -/
theorem conjugate_returns {F : Type*} [Field F] [CharZero F] (ι : F →+* ℂ)
    (σ : F ≃+* F) {r : ℕ} (x c : Fin r → ℝ) (a b : Fin r → F)
    (ha : ∀ j, ι (a j) = (x j : ℂ)) (hb : ∀ j, ι (b j) = (c j : ℂ))
    (dir : (∑ j, b j * (σ (a j) - a j) ^ 2) ≠ 0) :
    ∀ L : ℕ, 0 < L → ∃ h : ℕ, (∀ j, (L : ℝ) * |discrepancy (x j) h| ≤ 1) ∧
      (∑ j, c j * (discrepancy (x j) h) ^ 2) ≠ 0 := by
  let Z := ∑ j, b j * (σ (a j) - a j) ^ 2
  let q (h : ℕ) (j : Fin r) : ℚ := (round ((h : ℝ) * x j) : ℚ) / h
  let G (h : ℕ) := ∑ j, ι (σ.symm (b j)) * ((q h j : ℂ) - ι (σ.symm (a j))) ^ 2
  have lim : Tendsto G atTop (𝓝 (ι (σ.symm Z))) := by
    have l (j : Fin r) : Tendsto (fun h => (q h j : ℂ)) atTop (𝓝 (x j : ℂ)) := by
      simpa [q, Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (round_ratio (x j))
    have s := tendsto_finsetSum (s := univ) (fun j (_ : j ∈ (univ : Finset (Fin r))) =>
      (tendsto_const_nhds (x := ι (σ.symm (b j)))).mul (((l j).sub (tendsto_const_nhds (x := ι (σ.symm (a j))))).pow 2))
    simpa [Z, G, ha] using s
  have zn : ι (σ.symm Z) ≠ 0 := by
    exact (map_ne_zero_iff ι ι.injective).mpr ((map_ne_zero_iff σ.symm σ.symm.injective).mpr dir)
  obtain ⟨M, nonzero⟩ := eventually_atTop.mp (lim.eventually_ne zn)
  intro L Lp
  obtain ⟨h, hm, small⟩ := simultaneous_return x Lp M
  refine ⟨h, small, ?_⟩
  intro hz
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have dr (j : Fin r) : (q h j : ℝ) - x j = discrepancy (x j) h / h := by
    dsimp [discrepancy, q]; push_cast; field_simp
  have e : (∑ j, c j * ((q h j : ℝ) - x j) ^ 2) = 0 := by
    simp_rw [dr, div_pow, ←mul_div_assoc]; rw [←sum_div, hz, zero_div]
  have f : (∑ j, b j * ((q h j : F) - a j) ^ 2) = 0 := by
    apply ι.injective
    simp only [map_sum, map_mul, map_pow, map_sub, map_ratCast, ha, hb, map_zero]
    exact_mod_cast e
  apply nonzero h hm.le
  have E := congrArg (fun z : F => ι (σ.symm z)) f
  simpa [G] using E

end
end ApproxDegOr.Nearest
