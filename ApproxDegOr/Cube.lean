import Mathlib

set_option linter.style.header false

/-!
# Lower bound on the approximate degree of OR via LP duality

The "dual polynomial" method.

Structure:
* Part A  — `no_approx_of_dualWitness` : the WEAK-DUALITY certificate lemma.
            Fully proved. This is all the "LP duality" a lower bound needs.
* Part B  — `dualWitness_of_univariate` : symmetrization reduction
            (multivariate witness  ←  univariate signed measure on `{0,…,n}`).
* Part B' — `OR_univariate_witness` : the explicit certificate from [Lee]
            (rounded-Chebyshev alternation set, divided-difference dual).
* headline — `approxDegree_OR_lower` : chains the three.

Part A and the OR function live here; Parts B, B' and the headline are proved
in `Bridge.lean`, the `Univariate/` files, and `Headline.lean`.
-/

open scoped BigOperators
open MvPolynomial

variable {n : ℕ}

/-- Embed a Boolean point into ℝⁿ as a 0/1 vector. -/
def toReal (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

/-- Evaluate a real multivariate polynomial at a Boolean point of the cube. -/
noncomputable def evalB (p : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) : ℝ :=
  MvPolynomial.eval (toReal x) p

/-- `p` ε-approximates `f` pointwise on the Boolean cube. -/
def Approximates (p : MvPolynomial (Fin n) ℝ) (f : (Fin n → Bool) → ℝ) (ε : ℝ) : Prop :=
  ∀ x, |evalB p x - f x| ≤ ε

/-- A dual witness certifying `approxDegₑ(f) > d`.  These are exactly the three
    dual-LP conditions (orthogonality to low degree; positive correlation over the
    ℓ¹ mass).  Normalization `‖ψ‖₁ = 1` is *not* forced: it is folded into the
    correlation inequality, which keeps the lemma robust. -/
structure DualWitness (f : (Fin n → Bool) → ℝ) (ε : ℝ) (d : ℕ) where
  ψ : (Fin n → Bool) → ℝ
  /-- ψ is orthogonal to every polynomial of total degree ≤ d. -/
  orth : ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d →
           ∑ x, ψ x * evalB p x = 0
  /-- ψ correlates with f beyond the ε-fraction of its ℓ¹ mass. -/
  wellCorrelated : ε * (∑ x, |ψ x|) < ∑ x, ψ x * f x

/-!  ## Part A — weak duality certificate (proved) -/

/-- **The certificate lemma.**  A dual witness rules out *every* degree-≤ d
    polynomial ε-approximation of `f`.  This is the entire "duality" content of an
    approximate-degree lower bound, and it needs only weak duality — a one-line
    inequality, no strong-duality / LP-solvability machinery. -/
theorem no_approx_of_dualWitness
    {f : (Fin n → Bool) → ℝ} {ε : ℝ} {d : ℕ}
    (W : DualWitness f ε d) :
    ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d → ¬ Approximates p f ε := by
  intro p hp happrox
  -- ∑ ψ·(f − p̂) = ∑ ψ·f − ∑ ψ·p̂ = ∑ ψ·f  (orthogonality kills the p̂ term).
  have hsplit : ∑ x, W.ψ x * (f x - evalB p x) = ∑ x, W.ψ x * f x := by
    have horth := W.orth p hp
    calc ∑ x, W.ψ x * (f x - evalB p x)
        = ∑ x, (W.ψ x * f x - W.ψ x * evalB p x) := by
            refine Finset.sum_congr rfl ?_; intro x _; ring
      _ = (∑ x, W.ψ x * f x) - ∑ x, W.ψ x * evalB p x := Finset.sum_sub_distrib _ _
      _ = ∑ x, W.ψ x * f x := by rw [horth, sub_zero]
  -- |∑ ψ·(f − p̂)| ≤ ∑ |ψ|·|f − p̂| ≤ ε · ∑ |ψ|.
  have hbound : ∑ x, W.ψ x * (f x - evalB p x) ≤ ε * ∑ x, |W.ψ x| := by
    calc ∑ x, W.ψ x * (f x - evalB p x)
        ≤ ∑ x, |W.ψ x * (f x - evalB p x)| := Finset.sum_le_sum (fun x _ => le_abs_self _)
      _ = ∑ x, |W.ψ x| * |f x - evalB p x| := by
            refine Finset.sum_congr rfl ?_; intro x _; rw [abs_mul]
      _ ≤ ∑ x, |W.ψ x| * ε := by
            refine Finset.sum_le_sum ?_; intro x _
            have hx : |f x - evalB p x| ≤ ε := by
              rw [abs_sub_comm]; exact happrox x
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = ε * ∑ x, |W.ψ x| := by rw [← Finset.sum_mul, mul_comm]
  -- ε·‖ψ‖₁ < ∑ ψ·f = ∑ ψ·(f − p̂) ≤ ε·‖ψ‖₁ : contradiction.
  have hcorr := W.wellCorrelated
  rw [← hsplit] at hcorr
  linarith

/-!  ## The OR function -/

/-- OR as a {0,1}-valued function on the cube: 0 at the all-false point, else 1. -/
def ORf (x : Fin n → Bool) : ℝ := if (∃ i, x i) then 1 else 0

/-!  ## Where the rest of the proof lives

  Part B (the symmetrization reduction) is proved in `ApproxDegOr/Bridge.lean`
  as `ApproxDegOr.dualWitness_of_univariate`, and the headline theorem — with
  the corrected hypothesis `ε < 1/2` (the `ε < 1` version originally stated
  here is FALSE: the constant polynomial `1/2` is a `1/2`-approximation of
  `ORf`) and an explicit `c(ε) = (1−2ε)/(10(1−ε))` — is proved in
  `ApproxDegOr/Headline.lean` as `ApproxDegOr.approxDegree_OR_lower`, using
  the explicit rounded-Chebyshev certificate of
  `ApproxDegOr/Univariate/{Certificate,RoundedNodes,Chebyshev}.lean` in place
  of Špalek's perfect-squares witness.
-/
