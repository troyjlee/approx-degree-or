import ApproxDegOr.Upper

set_option linter.style.header false

/-!
# A machine-checked exact value: `α₁(OR₄) = 3/4`

Smoke test that the formal definitions match the paper's numerics
(`cor:closedforms` of [Lee]): for `n = 4`, `d = 1` the
alternation set `P = {0, 3}` (the rounded Chebyshev points: `s₀ = 0`,
`s₁ = 3`) has `B_P = |L₀(4)| + |L₁(4)| = 1/3 + 4/3 = 5/3`, so the certificate
bound is `2/(1+5/3) = 3/4`; and the Chebyshev upper bound at `(4,1)` is also
`2/(1 + T₁(5/3)) = 3/4` since here `a = b` (`s₀, s₁` are integers).  Together:
the optimal ±1-error of degree-1 approximation of `OR₄` is **exactly** `3/4`.
-/

namespace ApproxDegOr

open Polynomial Finset

/-- Lower half: every degree-1 polynomial misses `OR₄` by at least `3/4`. -/
theorem or4_deg1_lower (q : ℝ[X]) (hq : q.natDegree ≤ 1) :
    ∃ z ∈ range 5, (3 : ℝ) / 4 ≤ |ORu 4 z - q.eval (z : ℝ)| := by
  have hPn : ∀ p ∈ ({0, 3} : Finset ℕ), p < 4 := by decide
  have hcard : ({0, 3} : Finset ℕ).card = 2 := by decide
  have hq2 : q.natDegree < ({0, 3} : Finset ℕ).card := by
    rw [hcard]
    omega
  have h := dual_certificate_bound hPn q hq2
  have hBP : BP 4 ({0, 3} : Finset ℕ) = 5 / 3 := by
    rw [BP, show ({0, 3} : Finset ℕ) = insert 0 {3} from rfl,
      sum_insert (by decide), sum_singleton, Lval, Lval,
      show (insert 0 ({3} : Finset ℕ)).erase 0 = {3} from by decide,
      show (insert 0 ({3} : Finset ℕ)).erase 3 = {0} from by decide,
      prod_singleton, prod_singleton]
    norm_num
  rw [hBP] at h
  have h34 : (2 : ℝ) / (1 + 5 / 3) = 3 / 4 := by norm_num
  rw [h34] at h
  exact h

/-- Upper half: some degree-1 polynomial approximates `OR₄` within `3/4`
everywhere.  Together with `or4_deg1_lower`: `α₁(OR₄) = 3/4` exactly, matching
`cor:closedforms` of [Lee]. -/
theorem or4_deg1_upper :
    ∃ q : ℝ[X], q.natDegree ≤ 1 ∧ ∀ z ∈ range 5, |ORu 4 z - q.eval (z : ℝ)| ≤ 3 / 4 := by
  obtain ⟨q, hqd, hq⟩ := cheb_upper_bound' 4 1 (by norm_num)
  have heval : (Tch 4 1).eval ((4 : ℕ) : ℝ) = 5 / 3 := by
    rw [Tch_eval]
    norm_num [Polynomial.Chebyshev.T_one]
  refine ⟨q, hqd, fun z hz => ?_⟩
  have h := hq z hz
  rw [heval] at h
  have h34 : (2 : ℝ) / (1 + 5 / 3) = 3 / 4 := by norm_num
  rw [h34] at h
  exact h

end ApproxDegOr
