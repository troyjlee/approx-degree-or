import ApproxDegOr.Rounding.OneTwoCase
import ApproxDegOr.PropExact

set_option linter.style.header false
-- `show` is used to reduce node evaluations by defeq.
set_option linter.style.show false

/-!
# `thm:main` of [Lee]: the rounding theorem for every `d ≥ 1`

This file completes `lem:cert` and assembles the small-degree cases and the
threshold construction into the paper's main theorem.

**`lem:cert`, remaining clauses.**  `Exact.lean` formalized the value part
(matching lower and upper bounds `2/(1+B_P)`).  Here, with
`g_P := 2/(1+B_P)·D_P − 1` (`gP`, in the `±1`-valued `ORu` convention):

* `gP_error_le` — under the certificate `|D_P(z)| ≤ 1`, the polynomial `g_P`
  itself achieves error ≤ `ε_P = 2/(1+B_P)` at every grid point (the upper
  witness, now explicit);
* `gP_eq_of_error_le` — **uniqueness**: any polynomial of degree ≤ `d`
  achieving error ≤ `ε_P` everywhere on the grid *is* `g_P`.  Both are best
  approximations (the optimum is `ε_P` by the value part), and best
  approximations on a grid of `≥ d+2` points are unique
  (`best_approx_unique`);
* `gP_equioscillates` — the optimal error alternates as `∓ε_P` along `P` and
  equals `+ε_P` at `n`: the points of `P ∪ {n}` are equioscillation points;
* `gP_not_best_of_violation` — **converse**: if `|D_P(z₀)| > 1` at some grid
  integer, then `g_P` is *not* a best approximation — some polynomial of
  degree ≤ `d` has strictly smaller worst-case error.  Proof: a best
  approximation exists (`exists_best_approx`); if it were no better than
  `g_P`, then `g_P` would be best with sup-error `M > ε_P`, so its error
  would `M`-equioscillate at `d+2` points (`exists_alternation_of_best`);
  the point `n` cannot be among them (the error there is `ε_P < M`), and on
  `[0, n−1]` the error is `−ε_P·D_P`, so `D_P` would strictly alternate in
  sign at `d+2` increasing points — impossible for degree ≤ `d`
  (`no_strict_alternation`).

**`thm:main`** (`main_theorem`): for every `d ≥ 1` and `n − 1 ≥ 3.9d²` there
is a strictly increasing floor/ceil rounding `P` of the Chebyshev targets
with `|D_P(z)| ≤ 1` at every integer `z ∈ [0, n−1]`; consequently `g_P` is
the unique best degree-`d` approximation of `OR_n` and
`α_d(OR_n) = 2/(1+B_P)` exactly (`CertifiedOptimalRounding`).  The proof
combines the `d = 1, 2` constructions (`one_certifies`, `two_certifies` —
which in fact give every `n > d`: `one_conjecture_full`,
`two_conjecture_full`) with the threshold construction
(`exists_certifying_rounding`) for `d ≥ 3`.  (The paper's further remark
that for `d ≥ 3` *every* adjacent-minimal rounding certifies is
`main_certifies` in `KMain.lean`.)  `main_theorem_eventual` is the
for-all-large-`n` form, for every `d ≥ 1`.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-! ## The optimal polynomial `g_P` -/

/-- The optimal polynomial `g_P = 2/(1+B_P)·D_P − 1` of `lem:cert`, in the
`±1`-valued `ORu` convention. -/
noncomputable def gP (n d : ℕ) (t : ℕ → ℕ) : ℝ[X] :=
  C (2 / (1 + BP n (nodesP d t))) * DP d (fun i => ((t i : ℕ) : ℝ)) - 1

lemma BP_nonneg (n : ℕ) (P : Finset ℕ) : 0 ≤ BP n P := by
  rw [BP]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

variable {n d : ℕ} {t : ℕ → ℕ}

lemma gP_natDegree_le (hadj : ∀ k, k < d → t k < t (k + 1)) :
    (gP n d t).natDegree ≤ d := by
  have hadjR : ∀ i, i < d → ((t i : ℕ) : ℝ) < ((t (i + 1) : ℕ) : ℝ) := by
    intro i hi
    exact_mod_cast hadj i hi
  have hinj : Set.InjOn (fun i => ((t i : ℕ) : ℝ)) ↑(Finset.range (d + 1)) :=
    injOn_of_adj (t := fun i => ((t i : ℕ) : ℝ)) hadjR
  rw [gP]
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans (natDegree_C_mul_le _ _) (DP_natDegree_le hinj)
  · simp

/-- Below `n`, the error of `g_P` is `−ε_P·D_P`. -/
lemma gP_error_eval_lt {z : ℕ} (hz : z < n) :
    ORu n z - (gP n d t).eval (z : ℝ)
      = -(2 / (1 + BP n (nodesP d t))
          * (DP d (fun i => ((t i : ℕ) : ℝ))).eval (z : ℝ)) := by
  rw [ORu, if_neg (by omega : z ≠ n), gP, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  ring

/-- At `n`, the error of `g_P` is exactly `ε_P = 2/(1+B_P)`. -/
lemma gP_error_eval_n (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n) :
    ORu n n - (gP n d t).eval ((n : ℕ) : ℝ) = 2 / (1 + BP n (nodesP d t)) := by
  have hb0 : 0 ≤ BP n (nodesP d t) := BP_nonneg n _
  have hb1 : (0 : ℝ) < 1 + BP n (nodesP d t) := by linarith
  rw [ORu, if_pos rfl, gP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one, ← BP_eq_DP_eval hadj htn]
  field_simp [ne_of_gt hb1]
  ring

/-! ## `lem:cert`: the remaining clauses -/

/-- **`lem:cert`, explicit upper half**: under the certificate, `g_P` itself
has error at most `ε_P` at every grid point. -/
lemma gP_error_le (hadj : ∀ k, k < d → t k < t (k + 1)) (htn : ∀ k, k ≤ d → t k < n)
    (hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1) :
    ∀ z ∈ Finset.range (n + 1),
      |ORu n z - (gP n d t).eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t)) := by
  have hb0 : 0 ≤ BP n (nodesP d t) := BP_nonneg n _
  have hb1 : (0 : ℝ) < 1 + BP n (nodesP d t) := by linarith
  have hε : (0 : ℝ) < 2 / (1 + BP n (nodesP d t)) := div_pos two_pos hb1
  intro z hz
  rcases eq_or_ne z n with rfl | hzn
  · rw [gP_error_eval_n hadj htn]
    exact le_of_eq (abs_of_pos hε)
  · have hz' : z < n := by have := Finset.mem_range.mp hz; omega
    rw [gP_error_eval_lt hz', abs_neg, abs_mul, abs_of_pos hε]
    calc 2 / (1 + BP n (nodesP d t))
          * |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)|
        ≤ 2 / (1 + BP n (nodesP d t)) * 1 :=
          mul_le_mul_of_nonneg_left (hosc z hz') hε.le
      _ = 2 / (1 + BP n (nodesP d t)) := mul_one _

/-- **`lem:cert`, equioscillation**: the error of `g_P` alternates as
`∓ε_P` along the nodes and equals `+ε_P` at `n` — the points of `P ∪ {n}`
are equioscillation points of the optimal error. -/
lemma gP_equioscillates (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n) :
    (∀ k, k ≤ d → ORu n (t k) - (gP n d t).eval ((t k : ℕ) : ℝ)
        = -((-1 : ℝ) ^ (d + k) * (2 / (1 + BP n (nodesP d t))))) ∧
    ORu n n - (gP n d t).eval ((n : ℕ) : ℝ) = 2 / (1 + BP n (nodesP d t)) := by
  refine ⟨fun k hk => ?_, gP_error_eval_n hadj htn⟩
  have hadjR : ∀ i, i < d → ((t i : ℕ) : ℝ) < ((t (i + 1) : ℕ) : ℝ) := by
    intro i hi
    exact_mod_cast hadj i hi
  have hinj : Set.InjOn (fun i => ((t i : ℕ) : ℝ)) ↑(Finset.range (d + 1)) :=
    injOn_of_adj (t := fun i => ((t i : ℕ) : ℝ)) hadjR
  have hnode : (DP d (fun i => ((t i : ℕ) : ℝ))).eval ((t k : ℕ) : ℝ)
      = (-1 : ℝ) ^ (d + k) := DP_eval_node hinj hk
  rw [gP_error_eval_lt (htn k hk), hnode]
  ring

/-- **`lem:cert`, uniqueness**: under the certificate, every polynomial of
degree ≤ `d` achieving error ≤ `ε_P` at every grid point *is* `g_P`; since
the optimum is `ε_P`, this says `g_P` is the **unique best** degree-`d`
approximation of `OR_n`. -/
theorem gP_eq_of_error_le (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n)
    (hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1)
    {q : ℝ[X]} (hqd : q.natDegree ≤ d)
    (hq : ∀ z ∈ Finset.range (n + 1),
      |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) :
    q = gP n d t := by
  classical
  obtain ⟨hlow, -⟩ := value_halves_of_certified hadj htn hosc
  -- `d < n`, so the grid has at least `d + 2` points
  have hkey : ∀ k, k ≤ d → k ≤ t k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ m ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hadj m (by omega)
      omega
  have hdn : d < n := lt_of_le_of_lt (hkey d le_rfl) (htn d le_rfl)
  -- the grid as a real finset
  set Xn : Finset ℝ := (Finset.range (n + 1)).image (fun z : ℕ => (z : ℝ)) with hXndef
  have hXn : Xn.Nonempty :=
    ⟨((0 : ℕ) : ℝ), mem_image_of_mem _ (mem_range.mpr (by omega))⟩
  have hmemXn : ∀ z ∈ Finset.range (n + 1), ((z : ℕ) : ℝ) ∈ Xn := fun z hz =>
    mem_image_of_mem _ hz
  have hXncard : Xn.card = n + 1 := by
    rw [hXndef, Finset.card_image_of_injOn (fun a _ b _ h => Nat.cast_injective h),
      card_range]
  -- every polynomial has sup-error ≥ ε_P …
  have hsup_ge : ∀ p : ℝ[X], p.natDegree ≤ d →
      2 / (1 + BP n (nodesP d t))
        ≤ Xn.sup' hXn fun x => |fOR n x - p.eval x| := by
    intro p hp
    obtain ⟨z, hz, hzb⟩ := hlow p hp
    calc 2 / (1 + BP n (nodesP d t)) ≤ |ORu n z - p.eval (z : ℝ)| := hzb
      _ = |fOR n ((z : ℕ) : ℝ) - p.eval ((z : ℕ) : ℝ)| := by rw [fOR_cast]
      _ ≤ _ := Finset.le_sup' (fun x => |fOR n x - p.eval x|) (hmemXn z hz)
  -- … and a polynomial achieving ≤ ε_P on the grid has sup-error ≤ ε_P
  have hsup_le : ∀ p : ℝ[X],
      (∀ z ∈ Finset.range (n + 1),
        |ORu n z - p.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) →
      (Xn.sup' hXn fun x => |fOR n x - p.eval x|)
        ≤ 2 / (1 + BP n (nodesP d t)) := by
    intro p hp
    refine Finset.sup'_le _ _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [fOR_cast]
    exact hp z hz
  -- both `q` and `g_P` are best approximations, hence equal
  exact best_approx_unique Xn hXn (fOR n) d (by rw [hXncard]; omega)
    q (gP n d t) hqd (gP_natDegree_le hadj)
    (fun p hp => le_trans (hsup_le q hq) (hsup_ge p hp))
    (fun p hp => le_trans (hsup_le _ (gP_error_le hadj htn hosc)) (hsup_ge p hp))

set_option maxHeartbeats 800000 in
-- The proof carries the grid, best-approximation, and alternation context
-- through several `sup'` manipulations; the accumulated context needs extra
-- heartbeats.
/-- **`lem:cert`, converse**: if the certificate fails at some grid integer,
`g_P` is *not* a best approximation — some polynomial of degree ≤ `d` has
strictly smaller worst-case error on the grid. -/
theorem gP_not_best_of_violation (hadj : ∀ k, k < d → t k < t (k + 1))
    (htn : ∀ k, k ≤ d → t k < n) {z₀ : ℕ} (hz₀n : z₀ < n)
    (hviol : 1 < |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z₀ : ℕ) : ℝ)|) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∃ E : ℝ,
      (∀ z ∈ Finset.range (n + 1), |ORu n z - p.eval (z : ℝ)| ≤ E) ∧
      ∃ z₁ ∈ Finset.range (n + 1),
        E < |ORu n z₁ - (gP n d t).eval ((z₁ : ℕ) : ℝ)| := by
  classical
  have hb0 : 0 ≤ BP n (nodesP d t) := BP_nonneg n _
  have hb1 : (0 : ℝ) < 1 + BP n (nodesP d t) := by linarith
  have hε : (0 : ℝ) < 2 / (1 + BP n (nodesP d t)) := div_pos two_pos hb1
  have hadjR : ∀ i, i < d → ((t i : ℕ) : ℝ) < ((t (i + 1) : ℕ) : ℝ) := by
    intro i hi
    exact_mod_cast hadj i hi
  have hinj : Set.InjOn (fun i => ((t i : ℕ) : ℝ)) ↑(Finset.range (d + 1)) :=
    injOn_of_adj (t := fun i => ((t i : ℕ) : ℝ)) hadjR
  have hDdeg : (DP d (fun i => ((t i : ℕ) : ℝ))).natDegree ≤ d := DP_natDegree_le hinj
  have hgdeg : (gP n d t).natDegree ≤ d := gP_natDegree_le hadj
  have hkey : ∀ k, k ≤ d → k ≤ t k := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ m ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hadj m (by omega)
      omega
  have hdn : d < n := lt_of_le_of_lt (hkey d le_rfl) (htn d le_rfl)
  -- the grid as a real finset
  set Xn : Finset ℝ := (Finset.range (n + 1)).image (fun z : ℕ => (z : ℝ)) with hXndef
  have hXn : Xn.Nonempty :=
    ⟨((0 : ℕ) : ℝ), mem_image_of_mem _ (mem_range.mpr (by omega))⟩
  have hmemXn : ∀ z ∈ Finset.range (n + 1), ((z : ℕ) : ℝ) ∈ Xn := fun z hz =>
    mem_image_of_mem _ hz
  have hXncard : Xn.card = n + 1 := by
    rw [hXndef, Finset.card_image_of_injOn (fun a _ b _ h => Nat.cast_injective h),
      card_range]
  set M : ℝ := Xn.sup' hXn fun x => |fOR n x - (gP n d t).eval x| with hMdef
  -- the violation pushes `g_P`'s sup-error strictly above `ε_P`
  have hεM : 2 / (1 + BP n (nodesP d t)) < M := by
    have h1 : |fOR n ((z₀ : ℕ) : ℝ) - (gP n d t).eval ((z₀ : ℕ) : ℝ)|
        = 2 / (1 + BP n (nodesP d t))
          * |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z₀ : ℕ) : ℝ)| := by
      rw [fOR_cast, gP_error_eval_lt hz₀n, abs_neg, abs_mul, abs_of_pos hε]
    have h2 := Finset.le_sup' (fun x => |fOR n x - (gP n d t).eval x|)
      (hmemXn z₀ (mem_range.mpr (by omega)))
    rw [← hMdef, h1] at h2
    have h3 := mul_lt_mul_of_pos_left hviol hε
    rw [mul_one] at h3
    linarith
  -- a best approximation, and its sup-error
  obtain ⟨qs, hqsd, hbest⟩ := exists_best_approx Xn hXn (fOR n) d
    (by rw [hXncard]; omega)
  set Es : ℝ := Xn.sup' hXn fun x => |fOR n x - qs.eval x| with hEsdef
  have hEsM : Es ≤ M := by
    have h := hbest (gP n d t) hgdeg
    rwa [← hMdef] at h
  -- strictness: otherwise `g_P` is best and `D_P` strictly alternates
  have hEslt : Es < M := by
    rcases lt_or_eq_of_le hEsM with h | hEq
    · exact h
    · exfalso
      have hgbest : ∀ p : ℝ[X], p.natDegree ≤ d →
          (Xn.sup' hXn fun x => |fOR n x - (gP n d t).eval x|)
            ≤ Xn.sup' hXn fun x => |fOR n x - p.eval x| := by
        intro p hp
        have h := hbest p hp
        rw [hEq, hMdef] at h
        exact h
      have hM0 : (0 : ℝ) < Xn.sup' hXn fun x => |fOR n x - (gP n d t).eval x| := by
        rw [← hMdef]
        exact lt_trans hε hεM
      obtain ⟨w, hwX, hwmono, hwmax, hwalt⟩ :=
        exists_alternation_of_best Xn hXn (fOR n) d (gP n d t) hgdeg hgbest hM0
      -- integer preimages of the alternation points
      have hpre : ∃ ζ : ℕ → ℕ, ∀ i, i ≤ d + 1 → ζ i < n + 1 ∧ w i = ((ζ i : ℕ) : ℝ) := by
        have h1 : ∀ i, i ≤ d + 1 → ∃ z : ℕ, z < n + 1 ∧ w i = (z : ℝ) := by
          intro i hi
          obtain ⟨z, hz, hzw⟩ := mem_image.mp (hwX i hi)
          exact ⟨z, mem_range.mp hz, hzw.symm⟩
        choose ζ h2 h3 using h1
        exact ⟨fun i => if h : i ≤ d + 1 then ζ i h else 0,
          fun i hi => by simp only [dif_pos hi]; exact ⟨h2 i hi, h3 i hi⟩⟩
      obtain ⟨ζ, hζ⟩ := hpre
      -- no alternation point is `n`: the error there is `ε_P < M`
      have hζn : ∀ i, i ≤ d + 1 → ζ i < n := by
        intro i hi
        rcases Nat.lt_or_ge (ζ i) n with h | h
        · exact h
        · exfalso
          have hin : ζ i = n := by have := (hζ i hi).1; omega
          have h1 := hwmax i hi
          rw [← hMdef, (hζ i hi).2, hin, fOR_cast, gP_error_eval_n hadj htn,
            abs_of_pos hε] at h1
          linarith
      -- so on all of them the error is `−ε_P·D_P`, and `D_P` alternates
      refine no_strict_alternation (g := DP d (fun i => ((t i : ℕ) : ℝ))) (m := d)
        hDdeg hwmono ?_
      have herr : ∀ j, j ≤ d + 1 →
          fOR n (w j) - (gP n d t).eval (w j)
            = -(2 / (1 + BP n (nodesP d t))
                * (DP d (fun i => ((t i : ℕ) : ℝ))).eval (w j)) := by
        intro j hj
        rw [(hζ j hj).2, fOR_cast]
        exact gP_error_eval_lt (hζn j hj)
      intro i hi
      have h := hwalt i hi
      rw [herr i (by omega), herr (i + 1) (by omega)] at h
      nlinarith [h, mul_pos hε hε]
  -- the best approximation strictly beats `g_P`
  obtain ⟨x₁, hx₁mem, hx₁eq⟩ := Finset.exists_mem_eq_sup' hXn
    (fun x => |fOR n x - (gP n d t).eval x|)
  rw [← hMdef] at hx₁eq
  obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hx₁mem
  refine ⟨qs, hqsd, Es, ?_, z₁, hz₁, ?_⟩
  · intro z hz
    have h1 := Finset.le_sup' (fun x => |fOR n x - qs.eval x|) (hmemXn z hz)
    rw [← hEsdef] at h1
    rwa [fOR_cast] at h1
  · calc Es < M := hEslt
      _ = |fOR n ((z₁ : ℕ) : ℝ) - (gP n d t).eval ((z₁ : ℕ) : ℝ)| := hx₁eq
      _ = |ORu n z₁ - (gP n d t).eval ((z₁ : ℕ) : ℝ)| := by rw [fOR_cast]

/-! ## `thm:main`: the assembled statement -/

/-- **The conclusion of `thm:main` at `(n, d)`**: a strictly increasing
floor/ceil rounding `t` of the Chebyshev targets with exact endpoints whose
oscillating interpolant certifies (`|D_P(z)| ≤ 1` at every grid integer), so
that `g_P = 2/(1+B_P)·D_P − 1` is the unique best degree-`d` approximation of
`OR_n` and `α_d(OR_n) = 2/(1+B_P)` exactly: `g_P` has degree ≤ `d` and error
≤ `ε_P` everywhere, every degree-`d` polynomial has error ≥ `ε_P` somewhere,
and any degree-`d` polynomial with error ≤ `ε_P` everywhere is `g_P`. -/
def CertifiedOptimalRounding (n d : ℕ) : Prop :=
  ∃ t : ℕ → ℕ,
    (∀ k, k < d → t k < t (k + 1)) ∧ t 0 = 0 ∧ t d + 1 = n ∧
    (∀ k, 0 < k → k < d →
      ((t k : ℤ) = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
       (t k : ℤ) = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉)) ∧
    (∀ z : ℕ, z < n →
      |(DP d (fun i => ((t i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1) ∧
    (gP n d t).natDegree ≤ d ∧
    (∀ z ∈ Finset.range (n + 1),
      |ORu n z - (gP n d t).eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) ∧
    (∀ q : ℝ[X], q.natDegree ≤ d →
      ∃ z ∈ Finset.range (n + 1),
        2 / (1 + BP n (nodesP d t)) ≤ |ORu n z - q.eval (z : ℝ)|) ∧
    (∀ q : ℝ[X], q.natDegree ≤ d →
      (∀ z ∈ Finset.range (n + 1),
        |ORu n z - q.eval (z : ℝ)| ≤ 2 / (1 + BP n (nodesP d t))) →
      q = gP n d t)

/-- The full conclusion subsumes the value form. -/
theorem full_imp_value {n d : ℕ} (h : CertifiedOptimalRounding n d) :
    RoundingConjectureValue n d := by
  obtain ⟨t, hmono, h0, hd1, hround, hcert, hgdeg, hup, hlow, huniq⟩ := h
  exact ⟨t, h0, hd1, hround, hlow, gP n d t, hgdeg, hup⟩

set_option maxHeartbeats 1000000 in
-- The single proof assembles the whole certification-to-optimality chain; the
-- accumulated context needs extra heartbeats.
/-- **From a certifying rounding to the full conclusion.**  Same interface as
`value_of_certifying_rounding`, with the strengthened conclusion: explicit
`g_P`, uniqueness, and exact error. -/
theorem full_of_certifying_rounding {n d : ℕ} {tz : ℕ → ℤ}
    (hgapZ : ∀ i, i < d → tz i < tz (i + 1)) (htz0 : tz 0 = 0)
    (htzd : tz d = (n : ℤ) - 1)
    (hroundz : ∀ k, 0 < k → k < d →
      tz k = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
      tz k = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉)
    (hcert : ∀ z : ℤ, 0 ≤ z → z ≤ (n : ℤ) - 1 →
      |(DP d (fun i => (tz i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1) :
    CertifiedOptimalRounding n d := by
  set N : ℤ := (n : ℤ) - 1 with hNdef
  have hkey : ∀ i j : ℕ, i + j ≤ d → tz i ≤ tz (i + j) := by
    intro i j
    induction j with
    | zero => intro _; simp
    | succ m ih =>
      intro hij
      have h1 := ih (by omega)
      have h2 := hgapZ (i + m) (by omega)
      rw [show i + (m + 1) = i + m + 1 from by omega]
      omega
  have hnn : ∀ k, k ≤ d → 0 ≤ tz k := by
    intro k hk
    have h := hkey 0 k (by omega)
    rw [htz0] at h
    simpa using h
  -- the `ℕ`-valued node sequence
  set t' : ℕ → ℕ := fun k => (tz k).toNat with ht'def
  have hcast : ∀ k, k ≤ d → ((t' k : ℕ) : ℤ) = tz k := by
    intro k hk
    show ((tz k).toNat : ℤ) = tz k
    exact Int.toNat_of_nonneg (hnn k hk)
  have hadj : ∀ k, k < d → t' k < t' (k + 1) := by
    intro k hk
    have h2 := hgapZ k hk
    have hc1 := hcast k (by omega)
    have hc2 := hcast (k + 1) (by omega)
    omega
  have htn : ∀ k, k ≤ d → t' k < n := by
    intro k hk
    have h1 := hkey k (d - k) (by omega)
    rw [show k + (d - k) = d from by omega] at h1
    have hc := hcast k hk
    omega
  -- the oscillating interpolant, transported to `ℕ` nodes
  have hDeq : DP d (fun i => ((t' i : ℕ) : ℝ)) = DP d (fun i => (tz i : ℝ)) :=
    DP_congr fun i hi => by
      have hid : i ≤ d := by have := Finset.mem_range.mp hi; omega
      exact_mod_cast hcast i hid
  have hosc : ∀ z : ℕ, z < n →
      |(DP d (fun i => ((t' i : ℕ) : ℝ))).eval ((z : ℕ) : ℝ)| ≤ 1 := by
    intro z hz
    rw [hDeq]
    have h1 : (0 : ℤ) ≤ (z : ℤ) := Int.natCast_nonneg z
    have h2 : (z : ℤ) ≤ N := by omega
    simpa using hcert (z : ℤ) h1 h2
  -- endpoints and rounding data
  have ht'0 : t' 0 = 0 := by
    show (tz 0).toNat = 0
    rw [htz0]
    rfl
  have ht'd1 : t' d + 1 = n := by
    have hc := hcast d (le_refl d)
    omega
  have hround' : ∀ k, 0 < k → k < d →
      ((t' k : ℕ) : ℤ) = ⌊((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌋ ∨
      ((t' k : ℕ) : ℤ) = ⌈((n : ℝ) - 1) * Real.sin (k * Real.pi / (2 * d)) ^ 2⌉ := by
    intro k hk0 hkd
    rw [hcast k hkd.le]
    exact hroundz k hk0 hkd
  -- the full `lem:cert` package
  obtain ⟨hlow, -⟩ := value_halves_of_certified hadj htn hosc
  exact ⟨t', hadj, ht'0, ht'd1, hround', hosc, gP_natDegree_le hadj,
    gP_error_le hadj htn hosc, hlow,
    fun q hqd hq => gP_eq_of_error_le hadj htn hosc hqd hq⟩

/-- **`prop:smalld`, `d = 1`, full form**: for every `n ≥ 2`. -/
theorem one_conjecture_full {n : ℕ} (hn : 2 ≤ n) : CertifiedOptimalRounding n 1 := by
  have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine full_of_certifying_rounding (d := 1) (tz := oneNodes ((n : ℤ) - 1))
    (fun i hi => ?_) rfl rfl (fun k hk0 hk1 => absurd hk1 (by omega)) ?_
  · interval_cases i
    show (0 : ℤ) < (n : ℤ) - 1
    omega
  · intro z hz0 hzN
    exact one_certifies (by omega) z hz0 hzN

/-- **`prop:smalld`, `d = 2`, full form**: for every `n ≥ 3`. -/
theorem two_conjecture_full {n : ℕ} (hn : 3 ≤ n) : CertifiedOptimalRounding n 2 := by
  have hn3 : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hv01 : 2 * ((n : ℤ) / 2) - ((n : ℤ) - 1) = 0 ∨
      2 * ((n : ℤ) / 2) - ((n : ℤ) - 1) = 1 := by omega
  have hv : (2 * ((n : ℤ) / 2) - ((n : ℤ) - 1)) ^ 2 ≤ 1 := by
    rcases hv01 with h | h <;> rw [h] <;> norm_num
  refine full_of_certifying_rounding (d := 2)
    (tz := twoNodes ((n : ℤ) - 1) ((n : ℤ) / 2))
    (fun i hi => ?_) rfl rfl (fun k hk0 hk2 => ?_) ?_
  · interval_cases i
    · show (0 : ℤ) < (n : ℤ) / 2
      omega
    · show (n : ℤ) / 2 < (n : ℤ) - 1
      omega
  · have hk1 : k = 1 := by omega
    subst hk1
    have hsin : Real.sin (((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ))) ^ 2
        = 1 / 2 := by
      rw [show ((1 : ℕ) : ℝ) * Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 from by
          push_cast; ring,
        Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [twoNodes_one]
    refine round_of_abs_lt_one ?_
    rw [hsin, abs_lt]
    rcases hv01 with h | h
    · have hr : 2 * (((n : ℤ) / 2 : ℤ) : ℝ) - ((n : ℝ) - 1) = 0 := by
        have := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at this
        linarith
      constructor <;> linarith
    · have hr : 2 * (((n : ℤ) / 2 : ℤ) : ℝ) - ((n : ℝ) - 1) = 1 := by
        have := congrArg (fun x : ℤ => (x : ℝ)) h
        push_cast at this
        linarith
      constructor <;> linarith
  · intro z hz0 hzN
    exact two_certifies (by omega) (by omega) hv z hz0 hzN

/-- **`thm:main` of [Lee]**: for every `d ≥ 1` and
`n − 1 ≥ 3.9d²` there is a strictly increasing floor/ceil rounding `P` of
the Chebyshev targets with `|D_P(z)| ≤ 1` at every integer `z ∈ [0, n−1]`;
consequently `g_P = 2/(1+B_P)·D_P − 1` is the unique best degree-`d`
approximation of `OR_n`, and `α_d(OR_n) = 2/(1+B_P)` exactly.
(For `d = 1, 2` the companion results `one_conjecture_full` and
`two_conjecture_full` hold for every `n > d`, with no size restriction.) -/
theorem main_theorem {n d : ℕ} (hd : 1 ≤ d)
    (hn : 39 / 10 * (d : ℝ) ^ 2 ≤ (n : ℝ) - 1) :
    CertifiedOptimalRounding n d := by
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · interval_cases d
    · -- `d = 1`
      refine one_conjecture_full ?_
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by norm_num at hn; linarith
      exact_mod_cast h2
    · -- `d = 2`
      refine two_conjecture_full ?_
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by norm_num at hn; linarith
      exact_mod_cast h3
  · -- `d ≥ 3`: the threshold construction
    have hNr : (((n : ℤ) - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
    obtain ⟨tz, htz0, htzd, hroundz, hcert⟩ :=
      exists_certifying_rounding (d := d) (N := (n : ℤ) - 1) hd3
        (by rw [hNr]; exact hn)
    have hgapZ : ∀ i, i < d → tz i + 2 ≤ tz (i + 1) :=
      rounding_gaps (s := fun k => (((n : ℤ) - 1 : ℤ) : ℝ) *
          Real.sin (k * Real.pi / (2 * d)) ^ 2)
        (fun k => rfl) hd3 (by rw [hNr]; exact hn) htz0 htzd hroundz
    refine full_of_certifying_rounding (fun i hi => by have := hgapZ i hi; omega)
      htz0 htzd (fun k hk0 hkd => ?_) hcert
    have h := hroundz k hk0 hkd
    rwa [hNr] at h

/-- **`thm:main`, eventual form**: for every fixed `d ≥ 1`, the full
conclusion — certifying rounding, explicit unique best `g_P`, exact error —
holds for all but finitely many `n` (explicitly, all `n ≥ 4d² + 2`). -/
theorem main_theorem_eventual {d : ℕ} (hd : 1 ≤ d) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → CertifiedOptimalRounding n d := by
  refine ⟨4 * d ^ 2 + 2, fun n hn => main_theorem hd ?_⟩
  have h1 : ((4 * d ^ 2 + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at h1
  nlinarith [sq_nonneg (d : ℝ)]

end ApproxDegOr
