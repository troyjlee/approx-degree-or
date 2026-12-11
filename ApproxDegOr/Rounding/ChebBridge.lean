import ApproxDegOr.Rounding.Mirror
import ApproxDegOr.Rounding.Perturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

set_option linter.style.header false

/-!
# The Chebyshev bridge: `eq:onesided` in trigonometric form

`mirror_onesided_geom` (Mirror.lean) proves `eq:onesided` for an *abstract*
comparison polynomial `T`.  The assembly `sharp_headline` (SharpThreshold.lean)
consumes it in *trigonometric* form: deficiency `1 - cos(dΔ)`, penalties
`1 - cos(dφ_i)`.  This file supplies the bridge:

* `Tsharp N d = T_d(2x/N - 1)` — the Chebyshev polynomial rescaled to `[0, N]`,
  normalized so that `σ_i · T̃(s_i) = 1` at the exact nodes
  (`σ_i = (-1)^{d+i}`, matching the `D_P(t_i) = (-1)^{d+i}` convention);
* `Tsharp_eval_angle` : `σ_i · T̃(x(θ_i + ψ)) = cos(dψ)` with `θ_i = iπ/d`,
  `x(θ) = (N/2)(1-cos θ)` (= `xNode`, Perturbation.lean) — so nodes
  parametrized by angular displacements `φ_i` give penalties `1 - cos(dφ_i)`
  and the mirror point `w = x(θ_k - Δ)` gives deficiency `1 - cos(dΔ)`;
* `onesided_trig` — `eq:onesided` with all coefficients in `cos` form, ready
  for `sharp_headline`'s `honesided` hypothesis.
-/

namespace ApproxDegOr

open Real Finset Polynomial

/-- `cos(mπ) = (-1)^m` for `m : ℕ`. -/
lemma cos_nat_pi (m : ℕ) : Real.cos (m * Real.pi) = (-1 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * Real.pi = (n : ℝ) * Real.pi + Real.pi from by push_cast; ring,
      Real.cos_add_pi, ih, pow_succ]
    ring

/-- **The sharp-regime comparison polynomial** `T̃ = T_d(2x/N - 1)`, the
Chebyshev polynomial rescaled to `[0, N]` with `T̃(N) = 1`. -/
noncomputable def Tsharp (N : ℝ) (d : ℕ) : ℝ[X] :=
  (Chebyshev.T ℝ d).comp (C (2 / N) * X - 1)

lemma natDegree_Tsharp_le (N : ℝ) (d : ℕ) : (Tsharp N d).natDegree ≤ d := by
  have hT : (Chebyshev.T ℝ (d : ℤ)).natDegree = d := by
    rw [Chebyshev.natDegree_T]
    simp
  have hlin : (C (2 / N) * X - 1 : ℝ[X]).natDegree ≤ 1 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · simp
  calc (Tsharp N d).natDegree
      ≤ (Chebyshev.T ℝ (d : ℤ)).natDegree * (C (2 / N) * X - 1 : ℝ[X]).natDegree :=
        natDegree_comp_le
    _ ≤ d * 1 := Nat.mul_le_mul (le_of_eq hT) hlin
    _ = d := mul_one d

/-- `T̃(x(θ)) = cos(d(π - θ))`. -/
lemma Tsharp_eval_xNode {N : ℝ} (hN : N ≠ 0) (d : ℕ) (θ : ℝ) :
    (Tsharp N d).eval (xNode N θ) = Real.cos (d * (Real.pi - θ)) := by
  rw [Tsharp, eval_comp]
  have h1 : (C (2 / N) * X - 1 : ℝ[X]).eval (xNode N θ) = Real.cos (Real.pi - θ) := by
    rw [Real.cos_pi_sub]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, xNode]
    field_simp
    ring
  rw [h1, Polynomial.Chebyshev.T_real_cos]
  push_cast
  ring_nf

/-- **The key sign-normalized evaluation**: at the perturbed angle
`θ_i + ψ` (`θ_i = iπ/d`), `σ_i · T̃(x(θ_i + ψ)) = cos(dψ)`. -/
lemma Tsharp_eval_angle {N : ℝ} (hN : N ≠ 0) {d : ℕ} (hd : 0 < d) {i : ℕ} (hid : i ≤ d)
    (ψ : ℝ) :
    (-1 : ℝ) ^ (d + i) * (Tsharp N d).eval (xNode N (i * Real.pi / d + ψ))
      = Real.cos (d * ψ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Tsharp_eval_xNode hN,
    show (d : ℝ) * (Real.pi - ((i : ℝ) * Real.pi / d + ψ))
      = ((d - i : ℕ) : ℝ) * Real.pi - (d : ℝ) * ψ from by
        rw [Nat.cast_sub hid]; field_simp; ring,
    Real.cos_sub, cos_nat_pi, Real.sin_nat_mul_pi]
  have hpow : (-1 : ℝ) ^ (d + i) * (-1 : ℝ) ^ (d - i) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨d, by omega⟩
  linear_combination Real.cos ((d : ℝ) * ψ) * hpow

/-- **The Chebyshev bridge** (`eq:onesided`, trigonometric form).  With the
oscillating interpolant `D` (`D(t_i) = σ_i = (-1)^{d+i}`), nodes parametrized
by angular displacements `t_i = x(θ_i + φ_i)` (`φ_d = 0`: the top endpoint is
exact), and the mirror point `w = x(θ_k - Δ)` trapped in `(t_{k-1}, t_k)`:

`σ_k D(w) - 1 ≤ -(1 - cos(dΔ)) + (1 - cos(dφ_k))·L_k(w)
                + ∑_{k<i<d} (1 - cos(dφ_i))·|L_i(w)|` —

exactly the `honesided` input of `sharp_headline`. -/
theorem onesided_trig {d : ℕ} {N : ℝ} (hd : 0 < d) (hN : N ≠ 0)
    {t : ℕ → ℝ} {φ : ℕ → ℝ} {D : ℝ[X]}
    (hadj : ∀ i, i < d → t i < t (i + 1)) (hDdeg : D.natDegree ≤ d)
    (hDval : ∀ i, i ≤ d → D.eval (t i) = (-1 : ℝ) ^ (d + i))
    (ht : ∀ i, i ≤ d → t i = xNode N (i * Real.pi / d + φ i)) (hφd : φ d = 0)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d) {Δ w : ℝ}
    (hw : w = xNode N (k * Real.pi / d - Δ))
    (hwlo : t (k - 1) < w) (hwhi : w < t k) :
    (-1 : ℝ) ^ (d + k) * D.eval w - 1
      ≤ -(1 - Real.cos (d * Δ))
        + (1 - Real.cos (d * φ k)) * (Lagrange.basis (range (d + 1)) t k).eval w
        + ∑ i ∈ Ico (k + 1) d,
            (1 - Real.cos (d * φ i)) * |(Lagrange.basis (range (d + 1)) t i).eval w| := by
  have hTt : ∀ i, i ≤ d →
      (-1 : ℝ) ^ (d + i) * (Tsharp N d).eval (t i) = Real.cos (d * φ i) := by
    intro i hid
    rw [ht i hid]
    exact Tsharp_eval_angle hN hd hid (φ i)
  have hTw : (-1 : ℝ) ^ (d + k) * (Tsharp N d).eval w = Real.cos (d * Δ) := by
    rw [hw, show (k : ℝ) * Real.pi / d - Δ = (k : ℝ) * Real.pi / d + (-Δ) from by ring,
      Tsharp_eval_angle hN hd hkd.le (-Δ), mul_neg, Real.cos_neg]
  have hη : ∀ i, i ≤ d → 0 ≤ 1 - (-1 : ℝ) ^ (d + i) * (Tsharp N d).eval (t i) := by
    intro i hid
    rw [hTt i hid]
    linarith [Real.cos_le_one ((d : ℝ) * φ i)]
  have hηd : (1 : ℝ) - (-1 : ℝ) ^ (d + d) * (Tsharp N d).eval (t d) = 0 := by
    rw [hTt d le_rfl, hφd]
    simp
  have hmain := mirror_onesided_geom hadj hDdeg (natDegree_Tsharp_le N d) hDval hk0 hkd
    hwlo hwhi hη hηd
  rw [hTw, hTt k hkd.le] at hmain
  have hsum : ∑ i ∈ Ico (k + 1) d,
      (1 - (-1 : ℝ) ^ (d + i) * (Tsharp N d).eval (t i))
        * |(Lagrange.basis (range (d + 1)) t i).eval w|
      = ∑ i ∈ Ico (k + 1) d,
      (1 - Real.cos (d * φ i)) * |(Lagrange.basis (range (d + 1)) t i).eval w| := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := by simp only [mem_Ico] at hi; omega
    rw [hTt i hid]
  rw [hsum] at hmain
  exact hmain

end ApproxDegOr
