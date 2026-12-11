import ApproxDegOr.PropExact
import ApproxDegOr.Rounding.SeparatedSupports
import ApproxDegOr.Univariate.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The finite extremal problem in the original grid coordinate. Reflection sends
the exterior point `n` to `-1` and the other points to `0,…,n-1`. -/

namespace ApproxDegOr.Scaling

open Polynomial Finset Real Filter Topology

noncomputable section

/-- All uniform error bounds achieved on the sign-valued OR grid. -/
def errorBounds (n d : ℕ) : Set ℝ :=
  {e | ∃ q : ℝ[X], q.natDegree ≤ d ∧ ∀ z ≤ n, |ORu n z - q.eval (z : ℝ)| ≤ e}

/-- The existing minimax error, expressed with an inclusive upper grid endpoint. -/
theorem orMinimaxError_eq_sInf (n d : ℕ) : orMinimaxError n d = sInf (errorBounds n d) := by
  simp only [orMinimaxError, errorBounds, Finset.mem_range, Nat.lt_succ_iff]

/-- Exterior evaluations of degree-bounded polynomials bounded by one on the grid. -/
def exteriorValues (n d : ℕ) : Set ℝ :=
  {v | ∃ p : ℝ[X], p.natDegree ≤ d ∧ (∀ z < n, |p.eval (z : ℝ)| ≤ 1) ∧ p.eval (n : ℝ) = v}

def exteriorMax (n d : ℕ) : ℝ := sSup (exteriorValues n d)

theorem exists_best_error {n d : ℕ} (hd : d < n) :
    0 < orMinimaxError n d ∧ IsLeast (errorBounds n d) (orMinimaxError n d) := by
  obtain ⟨P, _, _, hlo, q, hqd, hhi⟩ := prop_exact n d hd
  let e := 2 / (1 + BP n P)
  have he : 0 < e := by
    have hb : 0 ≤ BP n P := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [e]
    positivity
  have hm : IsLeast (errorBounds n d) e := by
    constructor
    · exact ⟨q, hqd, fun z hz => hhi z (by simpa using hz)⟩
    · rintro t ⟨p, hpd, hp⟩
      obtain ⟨z, hz, h⟩ := hlo p hpd
      exact h.trans (hp z (by simpa using hz))
  simpa only [orMinimaxError_eq_sInf, hm.csInf_eq] using And.intro he hm

private lemma normalize_degree (p : ℝ[X]) (d : ℕ) (h : p.natDegree ≤ d) (a b : ℝ) :
    (C a * p + C b).natDegree ≤ d := by
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans h) (by simp))

/-- The exterior supremum is attained. Its value is recovered from the optimal OR error. -/
theorem greatest_exterior {n d : ℕ} (hd : d < n) :
    IsGreatest (exteriorValues n d) (2 / orMinimaxError n d - 1) := by
  obtain ⟨he, hbest⟩ := exists_best_error hd
  let e := orMinimaxError n d
  have he' : 0 < e := he
  have upper : ∀ v ∈ exteriorValues n d, v ≤ 2 / e - 1 := by
    rintro v ⟨p, hp, hgrid, hev⟩
    by_contra! h
    have hv : 2 / e < 1 + v := by linarith
    have hv' : 0 < 1 + v := (by positivity : 0 < 2 / e).trans hv
    let t := 2 / (1 + v)
    have ht : 0 < t := div_pos (by norm_num) hv'
    have htv : t * (1 + v) = 2 := div_mul_cancel₀ _ hv'.ne'
    have hmem : t ∈ errorBounds n d := by
      refine ⟨C t * p + C (-1), normalize_degree p d hp _ _, ?_⟩
      intro z hz
      simp only [eval_add, eval_mul, eval_C]
      rcases lt_or_eq_of_le hz with hzn | rfl
      · rw [ORu, if_neg hzn.ne]
        rw [show -1 - (t * p.eval (z : ℝ) + -1) = -(t * p.eval (z : ℝ)) by ring,
          abs_neg, abs_mul, abs_of_pos ht]
        simpa using mul_le_mul_of_nonneg_left (hgrid z hzn) ht.le
      · rw [ORu, if_pos rfl, hev, show 1 - (t * v + -1) = t by linarith, abs_of_pos ht]
    have hlo := hbest.2 hmem
    change e ≤ 2 / (1 + v) at hlo
    have := (div_lt_iff₀ he').mp hv
    nlinarith [(le_div_iff₀ hv').mp hlo]
  obtain ⟨q, hq, herr⟩ := hbest.1
  let p := C (1/e) * q + C (1/e)
  have evalp (x : ℝ) : p.eval x = (q.eval x + 1) / e := by simp [p]; ring
  have hp : p.eval (n : ℝ) ∈ exteriorValues n d := by
    refine ⟨p, normalize_degree q d hq _ _, ?_, rfl⟩
    intro z hz
    have h := herr z hz.le
    rw [ORu, if_neg hz.ne] at h
    rw [evalp, abs_div, abs_of_pos he', div_le_one he']
    rwa [show -1 - q.eval (z : ℝ) = -(q.eval (z : ℝ) + 1) by ring, abs_neg] at h
  have hn := herr n le_rfl
  simp only [ORu, ite_true] at hn
  have heq : p.eval (n : ℝ) = 2/e - 1 := by
    refine le_antisymm (upper _ hp) ?_
    rw [evalp]
    have hlast : 1 - q.eval (n : ℝ) ≤ e := (abs_le.mp hn).2
    field_simp [he'.ne']
    linarith
  exact ⟨heq ▸ hp, upper⟩

theorem finite_error_identity {n d : ℕ} (hd : d < n) :
    orMinimaxError n d = 2 / (1 + exteriorMax n d) := by
  rw [exteriorMax, (greatest_exterior hd).csSup_eq]
  have he := (exists_best_error hd).1.ne'
  field_simp
  ring

theorem exteriorMax_attained {n d : ℕ} (hd : d < n) :
    IsGreatest (exteriorValues n d) (exteriorMax n d) := by
  rw [exteriorMax, (greatest_exterior hd).csSup_eq]
  exact greatest_exterior hd

theorem one_le_exteriorMax {n d : ℕ} (hd : d < n) : 1 ≤ exteriorMax n d :=
  (exteriorMax_attained hd).2 ⟨1, by simp, by simp, by simp⟩

/-- Passage from any exterior limit to the error of the actual finite OR problems. -/
theorem tendsto_orError_of_exterior {n d : ℕ → ℕ} {M : ℝ}
    (hd : ∀ᶠ k in atTop, d k < n k)
    (hM : Tendsto (fun k => exteriorMax (n k) (d k)) atTop (𝓝 M)) :
    Tendsto (fun k => orMinimaxError (n k) (d k)) atTop (𝓝 (2/(1+M))) := by
  have hm : 1 ≤ M := le_of_tendsto_of_tendsto tendsto_const_nhds hM
    (hd.mono fun k hk => one_le_exteriorMax hk)
  exact (tendsto_const_nhds.div (tendsto_const_nhds.add hM) (by linarith)).congr'
    (hd.mono fun k hk => (finite_error_identity hk).symm)

end

end ApproxDegOr.Scaling
