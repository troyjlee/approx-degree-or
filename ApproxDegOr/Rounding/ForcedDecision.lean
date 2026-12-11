import ApproxDegOr.Rounding.ForcedCells
import ApproxDegOr.Rounding.ForcedScore

/-! # A maximum positive score forces the other integer in every certifying rounding -/

namespace ApproxDegOr.Forced
open Finset Polynomial
noncomputable section

variable {n d : ℕ} {c : Cells} {I : Finset ℕ} {f : ℝ[X]}

/-- Properties of any normalized certifying polynomial, independent of its chosen support. -/
structure Witness (c : Cells) (n d : ℕ) (f : ℝ[X]) : Prop where
  degree : f.natDegree ≤ d
  grid : ∀ z < n, |f.eval (z : ℝ)| ≤ 1
  contact : ∀ k ≤ d, f.eval (c.near k : ℝ) = signAt d k ∨ f.eval (c.other k : ℝ) = signAt d k

def Fixed (c : Cells) (d : ℕ) (I : Finset ℕ) (f : ℝ[X]) : Prop :=
  ∀ j ≤ d, j ∉ I → f.eval (c.realAt I j) = signAt d j

lemma active_index (hI : I ⊆ c.active d) {k : ℕ} (hk : k ∈ I) :
    0 < k ∧ k < d ∧ c.near k ≠ c.other k := by
  obtain ⟨mi, ne⟩ := mem_filter.mp (hI hk)
  exact ⟨(mem_Ico.mp mi).1, (mem_Ico.mp mi).2, ne⟩

lemma adjacent (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) :
    ∀ i < d, c.realAt I i < c.realAt I (i + 1) := by
  intro i hi
  exact_mod_cast (hc.ordered hd h (Nat.lt_succ_self i) hi (c.at_mem I i) (c.at_mem I (i + 1)))

lemma other_away (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    (hI : I ⊆ c.active d) {k : ℕ} (hk : k ∈ I) :
    ∀ j ∈ nodes d, (c.other k : ℝ) ≠ c.realAt I j := by
  intro j hj
  have hjd : j ≤ d := by simpa [nodes] using hj
  have ⟨_, hkd, ne⟩ := active_index hI hk
  rcases lt_trichotomy j k with e|rfl|e
  · exact ne_of_gt (by exact_mod_cast hc.ordered hd h e hkd.le (c.at_mem I j) (Or.inr rfl))
  · simpa [Cells.realAt, Cells.atSet, hk] using ne.symm
  · exact ne_of_lt (by exact_mod_cast hc.ordered hd h e hjd (Or.inr rfl) (c.at_mem I j))

lemma deficit_facts (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1) (w : Witness c n d f)
    {j : ℕ} (hj : j ≤ d) :
    0 ≤ deficit d (c.realAt I) f j ∧
    (deficit d (c.realAt I) f j = 0 ↔ f.eval (c.realAt I j) = signAt d j) := by
  have g := w.grid _ (hc.grid (by have := size_nat hd h; omega) hj (c.at_mem I j))
  change |f.eval (c.realAt I j)| ≤ 1 at g
  obtain ⟨l, r⟩ := abs_le.mp g
  have a := adjacent (I := I) hc hd h
  rw [deficit_eq a hj]
  have pos := weight_pos a hj
  rcases neg_one_pow_eq_or ℝ (d + j) with e|e <;>
    simp only [signAt, e, one_mul, neg_one_mul, sub_neg_eq_add]
  · exact ⟨mul_nonneg pos.le (by linarith), by
      rw [mul_eq_zero, or_iff_right pos.ne']; constructor <;> intro <;> linarith⟩
  · exact ⟨mul_nonneg pos.le (by linarith), by
      rw [mul_eq_zero, or_iff_right pos.ne']; constructor <;> intro <;> linarith⟩

lemma residual_facts (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    (hI : I ⊆ c.active d) (w : Witness c n d f) {k : ℕ} (hk : k ∈ I) :
    residual d k (c.realAt I) (c.other k) f ≤ 0 ∧
    (0 < deficit d (c.realAt I) f k → residual d k (c.realAt I) (c.other k) f = 0) := by
  obtain ⟨hk0, hkd, _⟩ := active_index hI hk
  have a := adjacent (I := I) hc hd h
  have lo : c.realAt I (k - 1) < (c.other k : ℝ) := by
    exact_mod_cast hc.ordered hd h (show k - 1 < k by omega) hkd.le (c.at_mem I _) (Or.inr rfl)
  have hi : (c.other k : ℝ) < c.realAt I (k + 1) := by
    exact_mod_cast hc.ordered hd h (Nat.lt_succ_self k) hkd (Or.inr rfl) (c.at_mem I _)
  have pos := sigma_mul_Qpoly_pos a hk0 hkd lo hi
  have g := abs_le.mp (w.grid _ (hc.grid (by have := size_nat hd h; omega) hkd.le (Or.inr rfl)))
  constructor
  · unfold residual signAt
    rcases neg_one_pow_eq_or ℝ (d + k) with e|e <;> rw [e] at pos ⊢
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [g.2]) (by linarith)
    · exact div_nonpos_of_nonneg_of_nonpos (by linarith [g.1]) (by linarith)
  · intro ep
    have ne := mt (deficit_facts (I := I) hc hd h w hkd.le).2.mpr ep.ne'
    have H := (w.contact k hkd.le).resolve_left (by simpa [Cells.realAt, Cells.atSet, hk] using ne)
    simp [residual, H]

private lemma side_budget {J : Finset ℕ} {E a : ℕ → ℝ} {M : ℝ}
    (hM : 0 < M) (bounds : ∀ j ∈ J, 0 ≤ E j ∧ E j ≤ M)
    (half : ∑ j ∈ J, 1 / |a j| < 1 / 2) :
    0 ≤ ∑ j ∈ J, E j / |a j| ∧ (∑ j ∈ J, E j / |a j|) < M / 2 := by
  refine ⟨sum_nonneg fun j hj => div_nonneg (bounds j hj).1 (abs_nonneg _), ?_⟩
  calc
    _ ≤ ∑ j ∈ J, M * (1 / |a j|) := sum_le_sum fun j hj => by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (bounds j hj).2 (abs_nonneg _)
    _ < M / 2 := by rw [← mul_sum]; linarith [mul_lt_mul_of_pos_left half hM]

/-- The off-diagonal part of the interpolation identity has magnitude less than M/2. -/
theorem interference (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    (hI : I ⊆ c.active d) {k : ℕ} (hk : k ∈ I) {E : ℕ → ℝ} {M : ℝ} (hM : 0 < M)
    (bounds : ∀ i ∈ I, 0 ≤ E i ∧ E i ≤ M) :
    |((c.other k : ℝ) - c.realAt I k)*
      ∑ j ∈ I.erase k, E j / ((c.other k : ℝ) - c.realAt I j)| < M / 2 := by
  let x : ℝ := c.other k
  let a := fun j => x - c.realAt I j
  let L := (I.erase k).filter (· < k)
  let R := (I.erase k).filter (fun j => ¬j < k)
  obtain ⟨hk0, hkd, _⟩ := active_index hI hk
  have hn : 1 < n := by have := size_nat hd h; omega
  have close := hc.node_close hn hkd.le (Or.inr rfl : c.Member k (c.other k))
  have A (j : ℕ) (hj : j ∈ I) : 0 < j ∧ j < d ∧ |c.realAt I j - sNode n d j| ≤ 1 / 2 := by
    obtain ⟨j0, jd, _⟩ := active_index hI hj
    exact ⟨j0, jd, by simpa [Cells.realAt, Cells.atSet, hj] using hc.near_close hn jd.le⟩
  have lsub : L ⊆ I := fun j hj => (mem_erase.mp (mem_filter.mp hj).1).2
  have rsub : R ⊆ I := fun j hj => (mem_erase.mp (mem_filter.mp hj).1).2
  have ltL (j : ℕ) (hj : j ∈ L) : j < k := (mem_filter.mp hj).2
  have ltR (j : ℕ) (hj : j ∈ R) : k < j := by
    obtain ⟨he, hne⟩ := mem_filter.mp hj; have := (mem_erase.mp he).1; omega
  have bl := side_budget (a := a) hM (fun j hj => bounds j (lsub hj))
    (one_side h hk0 hkd close L (fun j hj => A j (lsub hj)) (Or.inl ltL))
  have br := side_budget (a := a) hM (fun j hj => bounds j (rsub hj))
    (one_side h hk0 hkd close R (fun j hj => A j (rsub hj)) (Or.inr ltR))
  have split : (∑ j ∈ I.erase k, E j / a j) =
      (∑ j ∈ L, E j / |a j|) - ∑ j ∈ R, E j / |a j| := by
    rw [← sum_filter_add_sum_filter_not (I.erase k) (· < k) (fun j => E j / a j),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl; intro j hj
      have pos : c.realAt I j < x := by
        dsimp [x, Cells.realAt]
        exact_mod_cast hc.ordered hd h (ltL _ hj) hkd.le (c.at_mem I _) (Or.inr rfl)
      rw [abs_of_pos (show 0 < a j from sub_pos.mpr pos)]
    · apply sum_congr rfl; intro j hj
      have neg : x < c.realAt I j := by
        dsimp [x, Cells.realAt]
        exact_mod_cast hc.ordered hd h (ltR _ hj) (A j (rsub hj)).2.1.le
          (Or.inr rfl) (c.at_mem I _)
      rw [abs_of_neg (show a j < 0 from sub_neg.mpr neg), div_neg, neg_neg]
  change |(x - c.realAt I k)* ∑ j ∈ I.erase k, E j / a j| < _
  rw [abs_mul, split]
  have move : |x - c.realAt I k| ≤ 1 := by
    simpa [x, Cells.realAt, Cells.atSet, hk] using hc.move_le_one hkd.le
  apply (mul_le_mul_of_nonneg_right move (abs_nonneg _)).trans_lt
  rw [one_mul, abs_lt]; constructor <;> linarith [bl.1, bl.2, br.1, br.2]

private lemma centered (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    (hI : I ⊆ c.active d) (w : Witness c n d f) (fixed : Fixed c d I f)
    {k : ℕ} (hk : k ∈ I) {M : ℝ} (hM : 0 < M)
    (upper : ∀ j ∈ nodes d, deficit d (c.realAt I) f j ≤ M) :
    |score d k (c.realAt I) (c.other k) - residual d k (c.realAt I) (c.other k) f -
      deficit d (c.realAt I) f k| < M / 2 := by
  let E := deficit d (c.realAt I) f
  let a := fun j => (c.other k : ℝ) - c.realAt I j
  have S : I ⊆ nodes d := fun j hj => mem_range.mpr (by have := (active_index hI hj).2.1; omega)
  have away := other_away hc hd h hI hk
  have une := sub_ne_zero.mpr (away k (S hk))
  have dec := score_decomposition (adjacent hc hd h) (active_index hI hk).2.1.le away w.degree
  have sub : (∑ j ∈ I, E j / a j) = ∑ j ∈ nodes d, E j / a j := by
    apply sum_subset S; intro j hj hji
    have jd : j ≤ d := by simpa [nodes] using hj
    rw [show E j = 0 from (deficit_facts hc hd h w jd).2.mpr (fixed j jd hji), zero_div]
  change _ = _ + a k * ∑ j ∈ nodes d, E j / a j at dec
  rw [← sub, ← (I.add_sum_erase (fun j => E j / a j) hk), mul_add,
    show a k * (E k / a k) = E k by field_simp [show a k ≠ 0 from une]] at dec
  have est := interference hc hd h hI hk (E := E) hM (fun j hj =>
    ⟨(deficit_facts hc hd h w (active_index hI hj).2.1.le).1, upper j (S hj)⟩)
  rw [dec]
  convert est using 1
  dsimp [E, a]; ring_nf

/-- A positive maximum forces a noncontact at the current node. If a noncontact
exists, at least one score is positive. Both conclusions include ties. -/
theorem decision (hc : c.Valid n d) (hd : 1 ≤ d) (h : d ^ 2 ≤ n - 1)
    (hI : I ⊆ c.active d) (w : Witness c n d f) (fixed : Fixed c d I f) :
    (∀ p ∈ I, (∀ j ∈ I, score d j (c.realAt I) (c.other j) ≤ score d p (c.realAt I) (c.other p)) →
      0 < score d p (c.realAt I) (c.other p) →
      f.eval (c.near p : ℝ) ≠ signAt d p ∧ f.eval (c.other p : ℝ) = signAt d p) ∧
    ((∀ j ∈ I, score d j (c.realAt I) (c.other j) ≤ 0) → DP d (c.realAt I) = f) := by
  let E := deficit d (c.realAt I) f
  obtain ⟨q, hq, upper⟩ := (nodes d).exists_max_image E ⟨0, mem_range.mpr (by omega)⟩
  have qd : q ≤ d := by simpa [nodes] using hq
  by_cases pos : 0 < E q
  · have qin : q ∈ I := by
      by_contra no
      exact pos.ne' ((deficit_facts hc hd h w qd).2.mpr (fixed q qd no))
    have high := (abs_lt.mp (centered hc hd h hI w fixed qin pos upper)).1
    rw [(residual_facts hc hd h hI w qin).2 pos] at high
    change - (E q / 2) < _ - 0 - E q at high
    constructor
    · intro p hp mx _
      have pd := (active_index hI hp).2.1.le
      have bad : f.eval (c.near p : ℝ) ≠ signAt d p := by
        intro eq
        have ep := (deficit_facts (I := I) hc hd h w pd).2.mpr
          (by simpa [Cells.realAt, Cells.atSet, hp] using eq)
        have low := (abs_lt.mp (centered hc hd h hI w fixed hp pos upper)).2
        rw [ep] at low
        have non := (residual_facts hc hd h hI w hp).1
        change _ < E q / 2 at low
        linarith [mx q qin]
      exact ⟨bad, (w.contact p pd).resolve_left bad⟩
    · intro stop; exfalso; linarith [stop q qin]
  · have eq (j : ℕ) (hj : j ≤ d) : f.eval (c.realAt I j) = signAt d j := by
      apply (deficit_facts hc hd h w hj).2.mp
      exact le_antisymm ((upper j (mem_range.mpr (by omega))).trans (le_of_not_gt pos))
        (deficit_facts hc hd h w hj).1
    have poly : f = DP d (c.realAt I) := Lagrange.eq_interpolate_of_eval_eq _
      (injOn_of_adj (adjacent hc hd h)) (degree_grid w.degree)
      (fun j hj => eq j (by simpa [nodes] using hj))
    refine ⟨?_, fun _ => poly.symm⟩
    intro p hp _ high
    change 0 < residual d p (c.realAt I) (c.other p) (DP d (c.realAt I)) at high
    rw [← poly] at high
    exact False.elim ((not_lt_of_ge (residual_facts hc hd h hI w hp).1) high)

end
end ApproxDegOr.Forced
