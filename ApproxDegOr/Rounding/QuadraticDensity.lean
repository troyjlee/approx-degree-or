import Mathlib.Tactic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Small values of quadratic functions of nearest-rounding errors

On a short progression whose step has small errors, finitely many integer
carry vectors suffice. For each carry vector the values are those of a
quadratic in the progression index. Three sufficiently small values are
incompatible with a nonzero quadratic coefficient.
-/

namespace ApproxDegOr.Nearest
open Finset Filter Real Topology
noncomputable section

def discrepancy (x : ℝ) (n : ℕ) : ℝ := (round ((n : ℝ) * x) : ℝ) - n * x

lemma abs_discrepancy (x : ℝ) (n : ℕ) : |discrepancy x n| ≤ 1 / 2 := by
  rw [discrepancy, abs_sub_comm]; exact abs_sub_round _

def countThrough (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((range (X + 1)).filter P).card

private lemma three_values {A B C : ℝ} (hA : A ≠ 0) {L : ℕ} (Lpos : 0 < L)
    {i j k : ℕ} (hi : i < L) (hj : j < L) (hk : k < L)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let F (z : ℕ) := A * (z : ℝ) ^ 2 + B * z + C
    let η := |A| / (4 * L)
    ¬(|F i| < η ∧ |F j| < η ∧ |F k| < η) := by
  dsimp only
  rintro ⟨fi, fj, fk⟩
  let F (z : ℕ) := A * (z : ℝ) ^ 2 + B * z + C
  have E : A * ((i : ℝ) - j) * ((i : ℝ) - k) * ((j : ℝ) - k) =
      F i * ((j : ℝ) - k) - F j * ((i : ℝ) - k) + F k * ((i : ℝ) - j) := by dsimp [F]; ring
  have sep {a b : ℕ} (ne : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]; linarith only [(show (a : ℝ) + 1 ≤ b by exact_mod_cast h)]
    · rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast h))]; linarith only [(show (b : ℝ) + 1 ≤ a by exact_mod_cast h)]
  have size {a b : ℕ} (ha : a < L) (hb : b < L) : |(a : ℝ) - b| ≤ L := by
    rw [abs_le]; have ap : (0 : ℝ) ≤ a := by positivity
    have bp : (0 : ℝ) ≤ b := by positivity
    have ar : (a : ℝ) ≤ L := by exact_mod_cast ha.le
    have br : (b : ℝ) ≤ L := by exact_mod_cast hb.le
    constructor <;> linarith
  have amin : |A| ≤ |A * ((i : ℝ) - j) * ((i : ℝ) - k) * ((j : ℝ) - k)| := by
    simp only [abs_mul]; exact (le_mul_of_one_le_right (abs_nonneg _) (sep hij)).trans
      ((le_mul_of_one_le_right (by positivity) (sep hik)).trans (le_mul_of_one_le_right (by positivity) (sep hjk)))
  let η := |A| / (4 * L)
  have bound (z a b : ℕ) (fz : |F z| < η) (ha : a < L) (hb : b < L) : |F z * ((a : ℝ) - b)| ≤ η * L := by
    rw [abs_mul]; exact mul_le_mul fz.le (size ha hb) (abs_nonneg _) (by dsimp [η]; positivity)
  rw [E] at amin
  have tri := (abs_add_le (F i * ((j : ℝ) - k) - F j * ((i : ℝ) - k)) (F k * ((i : ℝ) - j))).trans
    (add_le_add_left (abs_sub _ _) _)
  have simpη : η * (L : ℝ) = |A| / 4 := by dsimp [η]; field_simp
  have bi := bound i j k fi hj hk; have bj := bound j i k fj hi hk; have bk := bound k i j fk hi hj
  rw [simpη] at bi bj bk
  linarith only [amin.trans tri, bi, bj, bk, abs_pos.mpr hA]

private lemma block_bound {r : ℕ} (x c : Fin r → ℝ) (C : ℝ) {h L : ℕ} (Lp : 0 < L)
    (small : ∀ j, (L : ℝ) * |discrepancy (x j) h| ≤ 1)
    (nz : (∑ j, c j * (discrepancy (x j) h) ^ 2) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ,
      ((range L).filter (fun i => |C + ∑ j, c j * (discrepancy (x j) (m + i * h)) ^ 2| < η)).card ≤
        2 * 5 ^ r := by
  classical
  let A := ∑ j, c j * (discrepancy (x j) h) ^ 2
  let η := |A| / (4 * L)
  refine ⟨η, by dsimp [η]; positivity [abs_pos.mpr nz], ?_⟩
  intro m
  let carry (i : ℕ) (j : Fin r) : ℤ := round (((m + i * h : ℕ) : ℝ) * x j) - round ((m : ℝ) * x j) - i * round ((h : ℝ) * x j)
  have eval (i : ℕ) (j : Fin r) : discrepancy (x j) (m + i * h) = discrepancy (x j) m + carry i j + i * discrepancy (x j) h := by
    dsimp [discrepancy, carry]; push_cast; ring
  have carry_bound (i : ℕ) (hi : i < L) (j : Fin r) : -2 ≤ carry i j ∧ carry i j ≤ 2 := by
    have be := abs_le.mp (abs_discrepancy (x j) (m + i * h))
    have bm := abs_le.mp (abs_discrepancy (x j) m)
    have ih : |(i : ℝ) * discrepancy (x j) h| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]; exact
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (abs_nonneg _)).trans (small j)
    have bounds := abs_le.mp ih
    have lb : (-2 : ℝ) ≤ carry i j := by linarith only [bounds.2, be.1, bm.2, eval i j]
    have ub : (carry i j : ℝ) ≤ 2 := by linarith only [bounds.1, be.2, bm.1, eval i j]
    exact ⟨by exact_mod_cast lb, by exact_mod_cast ub⟩
  let state (i : ℕ) (j : Fin r) : Fin 5 := ⟨(carry i j + 2).toNat % 5, Nat.mod_lt _ (by decide)⟩
  have recover {i : ℕ} (hi : i < L) (j : Fin r) : ((state i j).val : ℤ) - 2 = carry i j := by
    obtain ⟨lo, up⟩ := carry_bound i hi j
    dsimp [state]; omega
  let bad := (range L).filter (fun i => |C + ∑ j, c j * (discrepancy (x j) (m + i * h)) ^ 2| < η)
  have fibers (b : Fin r → Fin 5) : (bad.filter (fun i => state i = b)).card ≤ 2 := by
    by_contra! many
    obtain ⟨i, j, k, bi, bj, bk, ij, ik, jk⟩ := two_lt_card_iff.mp many
    let u (j : Fin r) := discrepancy (x j) m + ((b j).val : ℝ) - 2
    let B := ∑ j, 2 * c j * u j * discrepancy (x j) h
    let D := C + ∑ j, c j * (u j) ^ 2
    have near {i : ℕ} (hit : i ∈ bad.filter (fun i => state i = b)) : i < L ∧ |A * (i : ℝ) ^ 2 + B * i + D| < η := by
      obtain ⟨hb, st⟩ := mem_filter.mp hit
      obtain ⟨hi, small⟩ := mem_filter.mp hb
      have il := mem_range.mp hi
      have v (j : Fin r) : discrepancy (x j) (m + i * h) = u j + i * discrepancy (x j) h := by
        have bnd := recover il j
        rw [st] at bnd
        have rr : ((b j).val : ℝ) - 2 = carry i j := by exact_mod_cast bnd
        dsimp [u]; linarith only [eval i j, rr]
      refine ⟨il, ?_⟩
      convert small using 2
      dsimp only [A, B, D]
      rw [sum_mul, sum_mul]
      simp_rw [v]; rw [show (∑ j, c j * discrepancy (x j) h ^ 2 * (i : ℝ) ^ 2) +
          (∑ j, 2 * c j * u j * discrepancy (x j) h * i) + (C + ∑ j, c j * u j ^ 2) =
          C + ((∑ j, c j * discrepancy (x j) h ^ 2 * (i : ℝ) ^ 2) + (∑ j, 2 * c j * u j * discrepancy (x j) h * i) + (∑ j, c j * u j ^ 2)) by ring]
      rw [←sum_add_distrib, ←sum_add_distrib]; congr 1; apply sum_congr rfl; intro j _; ring
    obtain ⟨il, ive⟩ := near bi; obtain ⟨jl, jve⟩ := near bj; obtain ⟨kl, kve⟩ := near bk
    exact three_values nz (B := B) (C := D) Lp il jl kl ij ik jk ⟨ive, jve, kve⟩
  have cnt := sum_le_sum (s := univ) (fun b (_ : b ∈ (univ : Finset (Fin r → Fin 5))) => fibers b)
  rw [sum_card_fiberwise_eq_card_filter] at cnt
  simpa [bad, mul_comm] using cnt

/-- If the quadratic term is nonzero on arbitrarily small return steps,
its shrinking sublevel sets contain a density-zero set of indices. -/
theorem quadratic_density_zero {r : ℕ} (x c : Fin r → ℝ) (C : ℝ) (P : ℕ → Prop)
    (steps : ∀ L : ℕ, 0 < L → ∃ h : ℕ, (∀ j, (L : ℝ) * |discrepancy (x j) h| ≤ 1) ∧
      (∑ j, c j * (discrepancy (x j) h) ^ 2) ≠ 0)
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      P n → |C + ∑ j, c j * (discrepancy (x j) n) ^ 2| < η) :
    Tendsto (fun X : ℕ => (countThrough P X : ℝ) / ((X : ℝ) + 1)) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let K := 2 * 5 ^ r
  obtain ⟨L, lL⟩ := exists_nat_gt (max 1 (2 * (K : ℝ) / ε))
  have LL : 1 < (L : ℝ) := (le_max_left ..).trans_lt lL
  have lpos : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  have kr : 2 * (K : ℝ) < L * ε := (div_lt_iff₀ ep).mp ((le_max_right ..).trans_lt lL)
  obtain ⟨h, sh, nz⟩ := steps L lpos
  obtain ⟨η, yp, block⟩ := block_bound x c C lpos sh nz
  obtain ⟨M, start⟩ := eventually_atTop.mp (small η yp)
  let off := M + L * h
  have early := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 * (off : ℝ) / ε)
  filter_upwards [early] with X hx
  let T := (range (X + 1)).filter (fun n => P n ∧ off ≤ n)
  let Q (m i : ℕ) := |C + ∑ j, c j * (discrepancy (x j) (m + i * h)) ^ 2| < η
  have shift (i : ℕ) (hi : i ∈ range L) : T.card ≤ ((range (X + 1)).filter (fun m => Q m i)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n - i * h)
    · intro n hn; obtain ⟨xr, hp, lo⟩ := mem_filter.mp hn
      have ineq : i * h ≤ L * h := Nat.mul_le_mul_right _ (mem_range.mp hi).le
      have eq : n - i * h + i * h = n := by dsimp [off] at lo; omega
      refine mem_filter.mpr ⟨mem_range.mpr (by change n - i * h < X + 1; have := mem_range.mp xr; omega), ?_⟩
      dsimp [Q]; rw [eq]; exact start n (by dsimp [off] at lo; omega) hp
    · intro a ha b hb eq
      have aa := (mem_filter.mp ha).2.2; have bb := (mem_filter.mp hb).2.2
      have ineq : i * h ≤ L * h := Nat.mul_le_mul_right _ (mem_range.mp hi).le
      dsimp [off] at aa bb; dsimp only at eq; omega
  have low := sum_le_sum (s := range L) shift
  simp only [card_filter, Finset.sum_const, card_range, smul_eq_mul] at low
  rw [sum_comm] at low
  have upp := sum_le_sum (s := range (X + 1)) (fun m _ => block m)
  simp only [card_filter, Finset.sum_const, card_range, smul_eq_mul] at upp
  change _ ≤ (X + 1) * K at upp
  have finite : L * T.card ≤ (X + 1) * K := low.trans upp
  have inc : (range (X + 1)).filter P ⊆ range off ∪ T := by
    intro n hn; by_cases ho : off ≤ n
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2, ho⟩)
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have total := (card_le_card inc).trans (Finset.card_union_le ..); rw [card_range] at total
  have tot : (countThrough P X : ℝ) ≤ off + T.card := by exact_mod_cast total
  have fin : (L : ℝ) * T.card ≤ ((X : ℝ) + 1) * K := by exact_mod_cast finite
  have dx : (0 : ℝ) < (X : ℝ) + 1 := by positivity
  have left := (div_lt_iff₀ ep).mp hx
  have right : (T.card : ℝ) < ((X : ℝ) + 1) * ε / 2 := by
    apply (mul_lt_mul_iff_right₀ (show (0 : ℝ) < L by exact_mod_cast lpos)).mp
    nlinarith only [fin, mul_lt_mul_of_pos_left kr dx]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ dx]
  nlinarith only [tot, left, right, ep]

end
end ApproxDegOr.Nearest
