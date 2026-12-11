import ApproxDegOr.Rounding.FiveNearestLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The logarithmic counting law for the three degree-five failure families -/

namespace ApproxDegOr.FiveFailure

open Real Finset
noncomputable section

private def seed (i : Fin 3) : ℤ × ℤ := ![(2, 2), (5, 3), (11, 5)] i
private def size (p : ℕ × Fin 3) : ℕ := 1 + (orbit (seed p.2) (p.1 + 1)).2.toNat
private def unit : ℝ := 9 + 4 * sqrt 5

private lemma one_lt_unit : 1 < unit := by dsimp [unit]; linarith [sqrt_nonneg 5]

private lemma orbit_point (i : Fin 3) (m : ℕ) :
    NormPoint (orbit (seed i) m).1 (orbit (seed i) m).2 := by
  induction m with
  | zero => fin_cases i <;> decide
  | succ m ih => exact step_point ih

private lemma embeddings (s : ℤ × ℤ) (m : ℕ) :
    ((orbit s m).1 : ℝ) + sqrt 5 * ((orbit s m).2 : ℝ) =
      ((s.1 : ℝ) + sqrt 5 * (s.2 : ℝ)) * unit ^ m := by
  induction m with
  | zero => simp [orbit]
  | succ m ih =>
    simp only [orbit, step, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    dsimp [unit] at *
    linear_combination (9 + 4 * sqrt 5) * ih - 4 * ((orbit s m).2 : ℝ) * (sq_sqrt (by norm_num : (0 : ℝ) ≤ 5))

private lemma size_bin (p : ℕ × Fin 3) :
    unit ^ (p.1 + 1) < (size p : ℝ) ∧ (size p : ℝ) < unit ^ (p.1 + 2) := by
  let q := orbit (seed p.2) (p.1 + 1)
  have point : NormPoint q.1 q.2 := orbit_point p.2 (p.1 + 1)
  obtain ⟨hx, hn, _, hm⟩ := point
  have norm : q.1 ^ 2 - 5 * q.2 ^ 2 < 0 := by
    change (q.2 % 2 = 1 ∧ _) ∨ (q.2 % 4 = 2 ∧ _) at hm
    rcases hm with ⟨_, h|h⟩|⟨_, h⟩ <;> omega
  change 0 < q.1 at hx
  change 0 < q.2 at hn
  have norm' : (q.1 : ℝ) ^ 2 - 5 * (q.2 : ℝ) ^ 2 < 0 := by exact_mod_cast norm
  have root : (sqrt 5) ^ 2 = 5 := sq_sqrt (by norm_num)
  have rootL : 2 < sqrt 5 := by nlinarith [sqrt_nonneg 5]
  have rootU : sqrt 5 < 3 := by nlinarith [sqrt_nonneg 5]
  have hx' : (0 : ℝ) < q.1 := by exact_mod_cast hx
  have hn' : (0 : ℝ) < q.2 := by exact_mod_cast hn
  have sq : (sqrt 5 * (q.2 : ℝ)) ^ 2 = 5 * (q.2 : ℝ) ^ 2 := by rw [mul_pow, root]
  have he : (q.1 : ℝ) < sqrt 5 * q.2 := by
    by_contra! hh
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (q.1 : ℝ) + sqrt 5 * q.2 by positivity),
      norm', sq]
  have size' : (size p : ℝ) = 1 + (q.2 : ℝ) := by
    exact_mod_cast (show (size p : ℤ) = 1 + q.2 by
      dsimp [size]; push_cast; rw [Int.toNat_of_nonneg hn.le])
  rw [size', show p.1 + 2 = (p.1 + 1) + 1 by omega, pow_succ]
  have e := embeddings (seed p.2) (p.1 + 1)
  change (q.1 : ℝ) + sqrt 5 * q.2 = _ at e
  let T := unit ^ (p.1 + 1)
  have hT : 1 ≤ T := one_le_pow₀ one_lt_unit.le
  have si (i : Fin 3) :
      2 * sqrt 5 ≤ ((seed i).1 : ℝ) + sqrt 5 * (seed i).2 ∧
      ((seed i).1 : ℝ) + sqrt 5 * (seed i).2 ≤ 12 * sqrt 5 := by
    fin_cases i <;> norm_num [seed] <;> constructor <;> linarith
  obtain ⟨sl, su⟩ := si p.2
  have l := mul_le_mul_of_nonneg_right sl (le_trans (by norm_num) hT)
  have u := mul_le_mul_of_nonneg_right su (le_trans (by norm_num) hT)
  change (q.1 : ℝ) + sqrt 5 * q.2 = _ * T at e
  change T < _ ∧ _ < T * unit
  have lo : T < q.2 := by
    apply lt_of_mul_lt_mul_left (a := sqrt 5) _ (by positivity)
    linarith
  have up : (q.2 : ℝ) < 12 * T := by
    apply lt_of_mul_lt_mul_left (a := sqrt 5) _ (by positivity)
    linarith
  dsimp [unit] at ⊢
  constructor <;> nlinarith only [lo, up, hT,
    mul_nonneg (sub_nonneg.mpr rootL.le) (show 0 ≤ T by linarith)]

private lemma same_block {i j : Fin 3} (hij : i < j) (m : ℕ) :
    (orbit (seed i) m).1 < (orbit (seed j) m).1 ∧
    (orbit (seed i) m).2 < (orbit (seed j) m).2 := by
  induction m with
  | zero => fin_cases i <;> fin_cases j <;> first | decide | exact False.elim (by norm_num at hij)
  | succ m ih => simp only [orbit, step]; omega

private lemma size_injective : Function.Injective size := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  obtain ⟨la, ua⟩ := size_bin (a, i)
  obtain ⟨lb, ub⟩ := size_bin (b, j)
  have h' : (size (a, i) : ℝ) = size (b, j) := by exact_mod_cast h
  have step_le (m n : ℕ) (hmn : m < n) : unit ^ (m + 2) ≤ unit ^ (n + 1) :=
    pow_le_pow_right₀ one_lt_unit.le (by omega)
  have eqm : a = b := by
    rcases lt_trichotomy a b with hh|hh|hh
    · exact False.elim (by linarith [step_le a b hh])
    · exact hh
    · exact False.elim (by linarith [step_le b a hh])
  subst b
  have posi := (orbit_point i (a + 1)).2.1
  have posj := (orbit_point j (a + 1)).2.1
  dsimp [size] at h
  have h' : i = j := by
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · have := (same_block h₁ (a + 1)).2; omega
    · exact h₁
    · have := (same_block h₁ (a + 1)).2; omega
  rw [h']

private lemma valid_iff (n : ℕ) : 7 ≤ n ∧ NearestFails n 5 ↔ ∃ p, size p = n := by
  constructor
  · rintro ⟨hn, h⟩
    obtain ⟨m, hm, hs⟩ := (nearest_fails_iff_fibonacci_lucas hn).mp h
    obtain ⟨a, b, c⟩ := orbit_fibonacci_lucas m
    have eqm : m - 1 + 1 = m := by omega
    rcases hs with h|h|h
    · exact ⟨(m - 1, 0), by simp only [size, eqm, show seed 0 = (2, 2) by decide, a]; omega⟩
    · exact ⟨(m - 1, 1), by simp only [size, eqm, show seed 1 = (5, 3) by decide, b]; omega⟩
    · exact ⟨(m - 1, 2), by simp only [size, eqm, show seed 2 = (11, 5) by decide, c]; omega⟩
  · rintro ⟨⟨m, i⟩, rfl⟩
    obtain ⟨l, _⟩ := size_bin (m, i)
    have hl : 9 ≤ unit ^ (m + 1) :=
      calc 9 ≤ unit := by dsimp [unit]; linarith [sqrt_nonneg 5]
           _ = unit ^ 1 := by ring
           _ ≤ _ := pow_le_pow_right₀ one_lt_unit.le (by omega)
    have hn' : (7 : ℝ) ≤ size (m, i) := by linarith
    have hn : 7 ≤ size (m, i) := by exact_mod_cast hn'
    refine ⟨hn, (nearest_fails_iff_fibonacci_lucas hn).mpr ⟨m + 1, by omega, ?_⟩⟩
    obtain ⟨a, b, c⟩ := orbit_fibonacci_lucas (m + 1)
    rcases i with ⟨i, bound⟩
    interval_cases i
    · change (size (m, 0) : ℤ) = _ ∨ _; left; simp only [size, show seed 0 = (2, 2) by decide, a]; omega
    · change (size (m, 1) : ℤ) = _ ∨ (size (m, 1) : ℤ) = _ ∨ _; right; left
      have := (orbit_point 1 (m + 1)).2.1
      simp only [show seed 1 = (5, 3) by decide, b] at this
      simp only [size, show seed 1 = (5, 3) by decide, b]; omega
    · change (size (m, 2) : ℤ) = _ ∨ (size (m, 2) : ℤ) = _ ∨ (size (m, 2) : ℤ) = _; right; right; simp only [size, show seed 2 = (11, 5) by decide, c]; omega

/-- The actual failing sizes up to (X), including both endpoints. -/
noncomputable def failureSet (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X + 1)).filter (fun n => 7 ≤ n ∧ NearestFails n 5)

private def blocks (m : ℕ) := ((range m) ×ˢ (univ : Finset (Fin 3))).image size

private lemma blocks_card (m : ℕ) : (blocks m).card = 3 * m := by
  simp [blocks, card_image_of_injective _ size_injective, Nat.mul_comm]

/-- The counting asymptotic, with an absolute additive error bound of six. -/
theorem logarithmic_count (X : ℕ) (hX : 1 ≤ X) :
    |((failureSet X).card : ℝ) - log X / (2 * log ((1 + sqrt 5) / 2))| ≤ 6 := by
  classical
  let y := log X / log unit
  let m := ⌊y⌋₊
  have lx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have xp : (0 : ℝ) < X := by linarith
  have lu := log_pos one_lt_unit
  have hy : 0 ≤ y := div_nonneg (log_nonneg lx) lu.le
  have hm : (m : ℝ) ≤ y := Nat.floor_le hy
  have hm' : y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have lower : unit ^ m ≤ (X : ℝ) := by
    apply (log_le_log_iff (pow_pos (by linarith [one_lt_unit]) _) xp).mp
    rw [log_pow]; exact (le_div_iff₀ lu).mp hm
  have upper : (X : ℝ) < unit ^ (m + 1) := by
    apply (log_lt_log_iff xp (pow_pos (by linarith [one_lt_unit]) _)).mp
    rw [log_pow, Nat.cast_succ]; exact (div_lt_iff₀ lu).mp hm'
  have low : blocks (m - 1) ⊆ failureSet X := by
    intro n hn
    obtain ⟨⟨a, i⟩, hp, rfl⟩ := mem_image.mp hn
    have ha := mem_range.mp (mem_product.mp hp).1
    have l := (size_bin (a, i)).2
    have hpow : unit ^ (a + 2) ≤ unit ^ m := pow_le_pow_right₀ one_lt_unit.le (by omega)
    have hx : size (a, i) ≤ X := by exact_mod_cast (l.le.trans (hpow.trans lower))
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (valid_iff _).mpr ⟨_, rfl⟩⟩
  have high : failureSet X ⊆ blocks m := by
    intro n hn
    obtain ⟨nx, hn⟩ := mem_filter.mp hn
    obtain ⟨⟨a, i⟩, rfl⟩ := (valid_iff n).mp hn
    have l := (size_bin (a, i)).1
    have hx := mem_range.mp nx
    have hxr : (size (a, i) : ℝ) ≤ X := by exact_mod_cast (show size (a, i) ≤ X by omega)
    have ha : a < m := by
      by_contra! h
      have hl : unit ^ (m + 1) ≤ unit ^ (a + 1) := pow_le_pow_right₀ one_lt_unit.le (by omega)
      linarith
    exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨mem_range.mpr ha, mem_univ _⟩, rfl⟩
  have cl := card_le_card low
  have cu := card_le_card high
  rw [blocks_card] at cl cu
  have l : 3 * (m : ℝ) - 3 ≤ (failureSet X).card := by
    exact_mod_cast (show 3 * (m : ℤ) - 3 ≤ ((failureSet X).card : ℤ) by omega)
  have u : ((failureSet X).card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast cu
  let φ := (1 + sqrt 5) / 2
  have hφ : 1 < φ := by
    dsimp [φ]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_nonneg 5]
  have hφ2 : φ ^ 2 = φ + 1 := by
    dsimp [φ]; linear_combination (1 / 4 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have pow6 : φ ^ 6 = unit := by
    calc φ ^ 6 = (φ ^ 2) ^ 3 := by ring
         _ = 8 * φ + 5 := by rw [hφ2]; linear_combination (φ + 4) * hφ2
         _ = unit := by dsimp [φ, unit]; ring
  have heq : log X / (2 * log φ) = 3 * y := by
    dsimp [y]; rw [←pow6, log_pow]
    field_simp [ne_of_gt (log_pos hφ)]; ring
  change |_ - log X / (2 * log φ)| ≤ 6
  rw [heq, abs_le]; constructor <;> linarith


/-- The first three failures are (27,48,90), in the unrestricted range. -/
theorem first_three {n : ℕ} (hn : 7 ≤ n) (hi : n < 467) :
    NearestFails n 5 ↔ n = 27 ∨ n = 48 ∨ n = 90 := by
  constructor
  · intro h
    obtain ⟨⟨m, i⟩, rfl⟩ := (valid_iff n).mp ⟨hn, h⟩
    have h0 : m = 0 := by
      by_contra! hm
      have mono (i : Fin 3) (a : ℕ) :
          (orbit (seed i) a).2 < (orbit (seed i) (a + 1)).2 := by
        obtain ⟨hx, hy, _⟩ := orbit_point i a; simp only [orbit, step]; omega
      have ge : (orbit (seed i) 2).2 ≤ (orbit (seed i) (m + 1)).2 :=
        (strictMono_nat_of_lt_succ (mono i)).monotone (by omega)
      have least : 466 ≤ (orbit (seed i) 2).2 := by fin_cases i <;> decide
      dsimp [size] at hi; omega
    subst m; fin_cases i <;> decide
  · rintro (rfl|rfl|rfl)
    · exact ((valid_iff 27).mpr ⟨(0, 0), by decide⟩).2
    · exact ((valid_iff 48).mpr ⟨(0, 1), by decide⟩).2
    · exact ((valid_iff 90).mpr ⟨(0, 2), by decide⟩).2

/-- The two exact overshoots displayed in the manuscript. -/
theorem first_two_values :
    (DP 5 (fun i => (fiveNodes 26 2 9 i : ℝ))).eval 3 = 4885 / 4862 ∧
    (DP 5 (fun i => (fiveNodes 47 4 16 i : ℝ))).eval 5 = 26233 / 26226 := by
  have h := eval_cleared (N := 26) (t := 2) (u := 9) (by decide) (by decide) (by decide) (by decide) 3
  have h' := eval_cleared (N := 47) (t := 4) (u := 16) (by decide) (by decide) (by decide) (by decide) 5
  norm_num [Kfive, Qtil, Etil] at h h'
  constructor <;> linarith

/-- At the first degree-five failure in the range `d ≤ √(n/2)`, the
overshoot occurs at the right neighbor of the first rounded node. -/
theorem first_square_root_range_value :
    (DP 5 (fun i => (fiveNodes 89 8 31 i : ℝ))).eval 9 = 4334479 / 4333499 := by
  have h := eval_cleared (N := 89) (t := 8) (u := 31) (by decide) (by decide)
    (by decide) (by decide) 9
  norm_num [Kfive, Qtil, Etil] at h
  linarith

end
end ApproxDegOr.FiveFailure
