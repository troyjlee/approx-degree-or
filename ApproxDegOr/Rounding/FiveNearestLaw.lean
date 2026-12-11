import ApproxDegOr.Rounding.FiveFailureTest
import ApproxDegOr.Univariate.Chebyshev

set_option linter.style.header false

/-! # Nearest rounding fails exactly in three Fibonacci–Lucas families -/

namespace ApproxDegOr.FiveFailure

open Real

/-- Failure of the alternating polynomial on the project's nearest-integer support. -/
def NearestFails (n d : ℕ) : Prop :=
  ∃ z : ℤ, 0 ≤ z ∧ z < (n : ℤ) ∧
    1 < |(DP d (fun i => ((tNode n d i : ℕ) : ℝ))).eval (z : ℝ)|

private lemma round_window {N : ℤ} (hn : 0 < N) (c : ℤ) :
    let y := (N : ℝ) * ((c : ℝ) - sqrt 5) / 8
    Window N (c * N - 8 * round y) ∧ round ((N : ℝ) - y) = N - round y := by
  dsimp only
  let y := (N : ℝ) * ((c : ℝ) - sqrt 5) / 8
  have hs : Irrational (sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p := 5) (by norm_num)
  have hir := (hs.intCast_mul (ne_of_gt hn)).ne_int
  have dist := round_eq_iff.mp (rfl : round y = round y)
  have h1 := dist.1
  have h2 := dist.2
  have h1' : (round y : ℝ) - 1 / 2 < y := by
    apply lt_of_le_of_ne h1
    intro he
    apply hir (c * N - 8 * round y + 4)
    push_cast; dsimp [y] at he; linarith
  constructor
  · unfold Window
    change (((c * N - 8 * round y : ℤ) : ℝ) - 4 < _ ∧ _ < ((c * N - 8 * round y : ℤ) : ℝ) + 4)
    push_cast; dsimp [y] at h1' h2 ⊢; constructor <;> linarith
  · apply round_eq_iff.mpr
    change _ ≤ (N : ℝ) - y ∧ (N : ℝ) - y < _
    push_cast; constructor <;> linarith

private lemma nodes {n : ℕ} (hn : 7 ≤ n) :
    let N : ℤ := (n : ℤ) - 1
    let t := round ((N : ℝ) * (3 - sqrt 5) / 8)
    let u := round ((N : ℝ) * (5 - sqrt 5) / 8)
    Window N (3 * N - 8 * t) ∧ Window N (5 * N - 8 * u) ∧
    ∀ i, i ≤ 5 → ((tNode n 5 i : ℕ) : ℝ) = (fiveNodes N t u i : ℝ) := by
  dsimp only
  set N : ℤ := (n : ℤ) - 1 with hN
  have ep : (N : ℝ) = (n : ℝ) - 1 := by rw [hN]; push_cast; ring
  have NZ : 0 < N := by omega
  have NR : (0 : ℝ) < (n : ℝ) - 1 := by rw [← ep]; exact_mod_cast NZ
  have h3 := round_window NZ 3
  have h5 := round_window NZ 5
  norm_num only [Int.cast_ofNat] at h3 h5
  refine ⟨h3.1, h5.1, ?_⟩
  have hs (i : ℕ) : sNode n 5 i = (N : ℝ) * sin (i * π / 10) ^ 2 := by
    rw [sNode, sin_sq_eq, ep]
    norm_num only [Nat.cast_ofNat]; rw [show 2 * ((i : ℝ) * π / 10) = i * π / 5 by ring]; ring
  intro i hi
  rw [tNode_cast n 5 i (sNode_nonneg n 5 NR i), hs]
  interval_cases i
  · norm_num
  · norm_num only [Nat.cast_one, one_mul, sin_sq_target_one, fiveNodes_one]
    rw [mul_div_assoc']
  · rw [show ((2 : ℕ) : ℝ) * π / 10 = π / 5 by norm_num; ring, sin_sq_target_two, fiveNodes_two]
    rw [mul_div_assoc']
  · rw [show ((3 : ℕ) : ℝ) * π / 10 = 3 * π / 10 by norm_num, sin_sq_target_three,
      show (N : ℝ) * ((3 + sqrt 5) / 8) = N - (N * (5 - sqrt 5) / 8 : ℝ) by ring, h5.2, fiveNodes_three]
  · rw [show ((4 : ℕ) : ℝ) * π / 10 = 2 * π / 5 by norm_num; ring, sin_sq_target_four,
      show (N : ℝ) * ((5 + sqrt 5) / 8) = N - (N * (3 - sqrt 5) / 8 : ℝ) by ring, h3.2, fiveNodes_four]
  · rw [show ((5 : ℕ) : ℝ) * π / 10 = π / 2 by norm_num; ring, sin_pi_div_two]
    simp

/-- Nearest rounding in degree five fails exactly at the three sizes in
the paper, with a strictly positive index in each family. -/
theorem nearest_fails_iff_fibonacci_lucas {n : ℕ} (hn : 7 ≤ n) :
    NearestFails n 5 ↔ ∃ m : ℕ, 1 ≤ m ∧
      ((n : ℤ) = 1 + 2 * (Nat.fib (6 * m + 1) : ℤ) ∨ (n : ℤ) = 1 + lucas (6 * m + 2) ∨
       (n : ℤ) = 1 + (Nat.fib (6 * m + 5) : ℤ)) := by
  set N : ℤ := (n : ℤ) - 1 with hN
  obtain ⟨hw, hw', he⟩ := nodes hn
  let t := round ((N : ℝ) * (3 - sqrt 5) / 8)
  let u := round ((N : ℝ) * (5 - sqrt 5) / 8)
  have hp : DP 5 (fun i => ((tNode n 5 i : ℕ) : ℝ)) =
      DP 5 (fun i => (fiveNodes N t u i : ℝ)) :=
    DP_congr (fun i hi => he i (by have := Finset.mem_range.mp hi; omega))
  have iffNorm : NearestFails n 5 ↔ ∃ x, NormPoint x N := by
    rw [← fails_iff_norm (t := t) (u := u) (by omega : 6 ≤ N) hw hw']
    unfold NearestFails
    rw [hp]
    constructor <;> rintro ⟨z, hz, hz', hv⟩ <;> exact ⟨z, hz, by omega, hv⟩
  rw [iffNorm]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := (point_iff_orbit x N).mp hx
    have hm' : 1 ≤ m := by
      by_contra! h
      have : m = 0 := by omega
      subst m; simp only [orbit, Prod.mk.injEq] at hm; omega
    obtain ⟨a, b, c⟩ := orbit_fibonacci_lucas m
    rw [a, b, c] at hm
    simp only [Prod.mk.injEq] at hm
    exact ⟨m, hm', by omega⟩
  · rintro ⟨m, _, hm⟩
    obtain ⟨a, b, c⟩ := orbit_fibonacci_lucas m
    rcases hm with h|h|h
    · refine ⟨2 * lucas (6 * m + 1), (point_iff_orbit _ _).mpr ⟨m, Or.inl ?_⟩⟩
      rw [a]; exact Prod.ext rfl (by dsimp only; omega)
    · refine ⟨5 * (Nat.fib (6 * m + 2) : ℤ), (point_iff_orbit _ _).mpr ⟨m, Or.inr (Or.inl ?_)⟩⟩
      rw [b]; exact Prod.ext rfl (by dsimp only; omega)
    · refine ⟨lucas (6 * m + 5), (point_iff_orbit _ _).mpr ⟨m, Or.inr (Or.inr ?_)⟩⟩
      rw [c]; exact Prod.ext rfl (by dsimp only; omega)

end ApproxDegOr.FiveFailure
