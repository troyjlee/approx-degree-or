import ApproxDegOr.Rounding.SeparatedTheorem

set_option linter.style.header false

/-! # Optimal error and the finite family of floor/ceiling supports -/

namespace ApproxDegOr
open Finset Polynomial
noncomputable section

/-- Increasing integer nodes with fixed endpoints and a floor/ceiling choice at each extremum. -/
def FloorCeilRounding (n d : ℕ) (t : ℕ → ℕ) : Prop :=
  t 0 = 0 ∧ t d + 1 = n ∧ (∀ k < d, t k < t (k + 1)) ∧
    ∀ k, 0 < k → k < d → (t k : ℤ) = ⌊sNode n d k⌋ ∨ (t k : ℤ) = ⌈sNode n d k⌉

private def chosenNodes (n d : ℕ) (bits : Fin (d - 1) → Bool) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k < d then
    (if bits ⟨k - 1, by omega⟩ then ⌈sNode n d k⌉ else ⌊sNode n d k⌋).toNat
  else if k = 0 then 0 else n - 1

/-- The distinct supports of all strictly increasing floor/ceiling roundings. -/
def floorCeilSupports (n d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (univ.filter (fun b ↦ FloorCeilRounding n d (chosenNodes n d b))).image
    (fun b ↦ nodesP d (chosenNodes n d b))

theorem mem_floorCeilSupports {n d : ℕ} {P : Finset ℕ} :
    P ∈ floorCeilSupports n d ↔ ∃ t, FloorCeilRounding n d t ∧ nodesP d t = P := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    exact ⟨_, (mem_filter.mp hb).2, he⟩
  · rintro ⟨t, ⟨h0, hd, ha, hr⟩, rfl⟩
    let b (i : Fin (d - 1)) := decide ((t (i.val + 1) : ℤ) = ⌈sNode n d (i.val + 1)⌉)
    have he (k : ℕ) (hk : k ≤ d) : chosenNodes n d b k = t k := by
      unfold chosenNodes
      by_cases h : 0 < k ∧ k < d
      · rw [dif_pos h]
        have e : k - 1 + 1 = k := by omega
        change Int.toNat (if decide ((t (k - 1 + 1) : ℤ) = ⌈sNode n d (k - 1 + 1)⌉)
          then ⌈sNode n d k⌉ else ⌊sNode n d k⌋) = t k
        rw [e]
        by_cases hz : (t k : ℤ) = ⌈sNode n d k⌉
        · rw [if_pos (by simpa using hz), ← hz]; simp
        · simp [hz, ← (hr k h.1 h.2).resolve_right hz]
      · rw [dif_neg h]
        by_cases h' : k = 0
        · subst k; simp [h0]
        · rw [if_neg h']; have e : k = d := by omega
          rw [e]; omega
    apply mem_image.mpr
    refine ⟨b, mem_filter.mpr ⟨mem_univ _, he 0 (by omega) |>.trans h0, ?_, ?_, ?_⟩, ?_⟩
    · rw [he d le_rfl]; exact hd
    · intro k hk; rw [he k hk.le, he (k + 1) (by omega)]; exact ha k hk
    · intro k hk hkd; rw [he k hkd.le]; exact hr k hk hkd
    · unfold nodesP
      exact image_congr (fun k hk ↦ he _ (by have := mem_range.mp hk; omega))

theorem card_floorCeilSupports (n d : ℕ) : (floorCeilSupports n d).card ≤ 2 ^ (d - 1) := by
  classical
  unfold floorCeilSupports
  apply card_image_le.trans
  exact (card_le_card (filter_subset ..)).trans (by simp)

/-- One support carries the certificate and the uniform distance estimate simultaneously. -/
theorem separated_support {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      ∀ z < n, |(DP d (fun i ↦ (t i : ℝ))).eval (z : ℝ)| ≤ 1 := by
  obtain ⟨z, h0, hN, ha, hc, hgrid⟩ := (separated_rounding hd hn hs).2
  let t (k : ℕ) := (z k).toNat
  have hpos (k : ℕ) (hk : k ≤ d) : 0 ≤ z k := by
    induction k with
    | zero => rw [h0]
    | succ k ih => exact (ih (by omega)).trans (ha k (by omega)).le
  have hcast (k : ℕ) (hk : k ≤ d) : (t k : ℤ) = z k := Int.toNat_of_nonneg (hpos k hk)
  have hreal (k : ℕ) (hk : k ≤ d) : (t k : ℝ) = (z k : ℝ) := by exact_mod_cast hcast k hk
  refine ⟨t, ⟨by simp [t, h0], by have := hcast d le_rfl; omega, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk; have h := ha k hk
    have := hcast k hk.le; have := hcast (k + 1) (by omega); omega
  · intro k _ hk; rw [hcast k hk.le]
    exact round_of_abs_lt_one ((hc k hk.le).trans_lt (by norm_num))
  · intro k hk; rw [hreal k hk]; exact (hc k hk).trans (by norm_num)
  · intro i hi
    have hD := DP_congr (d := d) (f := fun k ↦ (t k : ℝ)) (g := fun k ↦ (z k : ℝ))
      (fun k hk ↦ hreal k (by have := mem_range.mp hk; omega))
    rw [hD]; exact hgrid i (by positivity) (by omega)

/-- Best uniform approximation error to the signed univariate OR on the integer grid. -/
def orMinimaxError (n d : ℕ) : ℝ :=
  sInf {ε : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
    ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ ε}

/-- The optimal error alternates on the same close support that attains the finite minimum. -/
theorem separated_minimizer {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    ∃ t, FloorCeilRounding n d t ∧
      (∀ k ≤ d, |(t k : ℝ) - sNode n d k| ≤ 47 / 50) ∧
      IsLeast ((BP n) '' (floorCeilSupports n d : Set (Finset ℕ))) (BP n (nodesP d t)) ∧
      (let ε := 2 / (1 + BP n (nodesP d t))
       orMinimaxError n d = ε ∧
       (∀ k ≤ d, ORu n (t k) - (gP n d t).eval (t k : ℝ) = -ε * (-1 : ℝ) ^ (d + k)) ∧
       ORu n n - (gP n d t).eval (n : ℝ) = ε) := by
  obtain ⟨t, ht, hclose, hgrid⟩ := separated_support hd hn hs
  have htn {u : ℕ → ℕ} (hu : FloorCeilRounding n d u) (k : ℕ) (hk : k ≤ d) : u k < n := by
    have h := chain_le (w := fun i ↦ (u i : ℝ))
      (fun i hi ↦ by exact_mod_cast hu.2.2.1 i hi) hk le_rfl
    have hh : u k ≤ u d := by exact_mod_cast h
    have := hu.2.1; omega
  let ε := 2 / (1 + BP n (nodesP d t))
  have he : IsLeast {a : ℝ | ∃ q : ℝ[X], q.natDegree ≤ d ∧
      ∀ z ∈ range (n + 1), |ORu n z - q.eval (z : ℝ)| ≤ a} ε := by
    refine ⟨⟨gP n d t, gP_natDegree_le ht.2.2.1, gP_error_le ht.2.2.1 (htn ht) hgrid⟩, ?_⟩
    rintro a ⟨q, hq, hb⟩
    obtain ⟨i, hi, hval⟩ := (value_halves_of_certified ht.2.2.1 (htn ht) hgrid).1 q hq
    exact hval.trans (hb _ hi)
  refine ⟨t, ht, hclose, ⟨⟨_, mem_floorCeilSupports.mpr ⟨t, ht, rfl⟩, rfl⟩, ?_⟩,
    he.csInf_eq, certifying_support_errors ht.2.2.1 (htn ht)⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨u, hu, rfl⟩ := mem_floorCeilSupports.mp hP
  exact certifying_minimizes_BP ht.2.2.1 (htn ht) hgrid (nodesP_lt (htn hu)) (card_nodesP hu.2.2.1)

/-- The minimum formula of Theorem 3. The finite set is nonempty and its infimum
is attained by the support in `separated_minimizer`. -/
theorem separated_minimax_formula {n d : ℕ} (hd : 1 ≤ d) (hn : d < n) (hs : 1 ≤ sNode n d 1) :
    orMinimaxError n d = 2 / (1 + sInf ((BP n) '' (floorCeilSupports n d : Set (Finset ℕ)))) := by
  obtain ⟨_, _, _, hB, herr, _⟩ := separated_minimizer hd hn hs
  rwa [hB.csInf_eq]

/-- The explicit finite minimum over the strictly increasing floor/ceiling supports. -/
theorem separated_minimax_finset {n d : ℕ} (hd : 1 ≤ d) (hn : d < n)
    (hs : 1 ≤ sNode n d 1) :
    let values := (floorCeilSupports n d).image (BP n)
    ∃ hv : values.Nonempty, orMinimaxError n d = 2 / (1 + values.min' hv) := by
  classical
  let values := (floorCeilSupports n d).image (BP n)
  obtain ⟨t, _, _, hB, herr, _⟩ := separated_minimizer hd hn hs
  have he : (values : Set ℝ) = (BP n) '' (floorCeilSupports n d : Set (Finset ℕ)) := coe_image
  rw [← he] at hB
  have hv : values.Nonempty := ⟨_, hB.1⟩
  refine ⟨hv, ?_⟩
  rw [(values.min'_eq_iff hv _).mpr hB]
  exact herr

/-- The equivalent cosine formulation of first-gap separation. -/
theorem first_gap_iff_cos (n d : ℕ) :
    1 ≤ sNode n d 1 ↔ 2 ≤ ((n : ℝ) - 1) * (1 - Real.cos (Real.pi / d)) := by
  simp only [sNode, Nat.cast_one, one_mul]
  constructor <;> intro h <;> linarith only [h]

end
end ApproxDegOr
