import ApproxDegOr.Rounding.NearestChebyshev
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Galois conjugates of normalized Chebyshev extrema -/

namespace ApproxDegOr.Nearest
open Polynomial Real IntermediateField
noncomputable section

-- Elaborating simultaneous casts through an intermediate field and its embeddings.
set_option maxHeartbeats 1000000 in
/-- Every power coprime to `2d` induces the simultaneous substitution
`xⱼ ↦ x_{qj}` in the number field containing the normalized extrema. -/
theorem cyclotomic_nodes {d q : ℕ} (hd : 0 < d) (hq : q.Coprime (2 * d)) :
    ∃ K : IntermediateField ℚ ℂ, ∃ σ : K ≃+* K, ∃ a : ℕ → K,
      (∀ j, (a j : ℂ) = (extremum d j : ℂ)) ∧
      ∀ j, ((σ (a j) : K) : ℂ) = (extremum d (q * j) : ℂ) := by
  let ζ := Complex.exp (2 * π * Complex.I / (2 * d : ℕ))
  have nz : 2 * d ≠ 0 := by omega
  have prim : IsPrimitiveRoot ζ (2 * d) := Complex.isPrimitiveRoot_exp _ nz
  let K := ℚ⟮ζ⟯
  let z : K := ⟨ζ, mem_adjoin_simple_self _ _⟩
  letI : NeZero (2 * d) := ⟨nz⟩
  letI : IsCyclotomicExtension {2 * d} ℚ K := by
    change IsCyclotomicExtension {2 * d} ℚ (ℚ⟮ζ⟯).toSubalgebra
    have integral : IsIntegral ℚ ζ := IsIntegral.of_pow (n := 2 * d) (by omega) (by rw [prim.pow_eq_one]; exact isIntegral_one)
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic integral.isAlgebraic]
    exact prim.adjoin_isCyclotomicExtension ℚ
  have zprim : IsPrimitiveRoot z (2 * d) := IsPrimitiveRoot.of_map_of_injective (f := K.val) prim K.val.injective
  have pprim := zprim.pow_of_coprime q hq
  let P := zprim.powerBasis ℚ
  let Q := pprim.powerBasis ℚ
  have minEq : minpoly ℚ P.gen = minpoly ℚ Q.gen := by
    have irr := cyclotomic.irreducible_rat (Nat.pos_of_ne_zero nz)
    simp only [P, Q, IsPrimitiveRoot.powerBasis_gen]
    exact (zprim.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans (pprim.minpoly_eq_cyclotomic_of_irreducible irr)
  let σ := P.equivOfMinpoly Q minEq
  have mapz : σ z = z ^ q := by simpa [P, Q, σ] using P.equivOfMinpoly_gen Q minEq
  let a (j : ℕ) : K := (1 - (z ^ j + (z ^ j)⁻¹) / 2) / 2
  have hz (j : ℕ) : ζ ^ j = Complex.exp ((((j : ℝ) * π / d : ℝ) : ℂ) * Complex.I) := by
    dsimp only [ζ]; rw [←Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have cosval (j : ℕ) : (ζ ^ j + (ζ ^ j)⁻¹) / 2 = (cos ((j : ℝ) * π / d) : ℂ) := by
    rw [hz, Complex.ofReal_cos]; apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    rw [mul_comm _ 2, Complex.two_cos, neg_mul, Complex.exp_neg]
  have value (j : ℕ) : (a j : ℂ) = (extremum d j : ℂ) := by
    change K.val ((1 - (z ^ j + (z ^ j)⁻¹) / 2) / 2) = (((1 - cos ((j : ℝ) * π / d)) / 2 : ℝ) : ℂ)
    simp only [map_div₀, map_sub, map_one, map_ofNat, map_add, map_pow, map_inv₀, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    change (1 - (ζ ^ j + (ζ ^ j)⁻¹) / 2) / 2 = (1 - (cos ((j : ℝ) * π / d) : ℂ)) / 2
    rw [cosval]
  refine ⟨K, σ.toRingEquiv, a, value, ?_⟩
  intro j; rw [←value]
  apply congrArg (fun y : K => (y : ℂ))
  change σ ((1 - (z ^ j + (z ^ j)⁻¹) / 2) / 2) = (1 - (z ^ (q * j) + (z ^ (q * j))⁻¹) / 2) / 2
  simp only [map_div₀, map_sub, map_one, map_ofNat, map_add, map_pow, map_inv₀, mapz, pow_mul]

end
end ApproxDegOr.Nearest
