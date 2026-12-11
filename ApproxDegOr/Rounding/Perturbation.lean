import ApproxDegOr.Rounding.TwoSidedSum
import ApproxDegOr.Rounding.Deficiency

set_option linter.style.header false

/-!
# Node positions and perturbation bounds (Step 4 of `thm:inwardexp`)

With `x(θ) = (N/2)(1 - cos θ)` (so `s_i = x(θ_i)`), Step 4 controls the angle
`ψ` of a perturbed node `y = x(θ+ψ)` in terms of its displacement
`c = |y - x(θ)|`.  The backbone is the exact difference formula

  `x(β) - x(α) = N sin((α+β)/2) sin((β-α)/2)`   (`eq:xdiff`, `xNode_sub`),

reused throughout Steps 4-6.  From it:

* `perturb_upper` — `c ≤ N(|sin θ|/2·|ψ| + ψ²/4)` (the `ξ`-expansion bound);
* `perturb_lower_disp` — given an a-priori `|ψ| ≤ B`, `c ≤ |ψ|·N(|sin θ|/2 + B/4)`,
  i.e. the `eq:psi` *lower* bound `|ψ| ≥ c/(N(|sin θ|/2 + B/4))`;
* `perturb_apriori` — given `|sin(θ+ψ/2)| ≥ L` and `|ψ| ≤ π`,
  `N·L/π·|ψ| ≤ c`, i.e. the `eq:psi` *upper* (a-priori) bound `|ψ| ≤ π c/(N L)`.

The tight displacement constants of `eq:psi` are then obtained by the quadratic
bootstrap: `perturb_lower_c` gives the geometric `c`-lower-bound (using
`Real.sin_gt_sub_cube`), `master_ineq` turns it into `x(1 - xc/(2Nλ²) - 1/1000) ≤ 2`
(`x := Nλ|ψ|/c`), `psi_refine` is the arithmetic bootstrap, and `psi_upper` /
`psi_lower` conclude `1.91 c/(Nλ) ≤ |ψ| ≤ 2.104 c/(Nλ)` in the regime
`Nλ² ≥ 729/16`, `c ≤ 2` (matching the paper's `2.10`/`1.91`).
-/

namespace ApproxDegOr

open Real

/-- `x(θ) = (N/2)(1 - cos θ)`, the rescaled Chebyshev node position;
`s_i = x(θ_i)`, `x̃(x(θ)) = (-1)^d cos(dθ)`. -/
noncomputable def xNode (N θ : ℝ) : ℝ := N / 2 * (1 - Real.cos θ)

/-- **eq:xdiff.**  `x(β) - x(α) = N sin((α+β)/2) sin((β-α)/2)`. -/
lemma xNode_sub (N α β : ℝ) :
    xNode N β - xNode N α = N * Real.sin ((α + β) / 2) * Real.sin ((β - α) / 2) := by
  unfold xNode
  rw [show N / 2 * (1 - Real.cos β) - N / 2 * (1 - Real.cos α)
      = N / 2 * (Real.cos α - Real.cos β) from by ring, Real.cos_sub_cos,
    show (α - β) / 2 = -((β - α) / 2) from by ring, Real.sin_neg]
  ring

/-- Perturbation form: with `y = x(θ + ψ)`,
`y - x(θ) = N sin(θ + ψ/2) sin(ψ/2)`. -/
lemma xNode_perturb (N θ ψ : ℝ) :
    xNode N (θ + ψ) - xNode N θ = N * Real.sin (θ + ψ / 2) * Real.sin (ψ / 2) := by
  rw [xNode_sub, show (θ + (θ + ψ)) / 2 = θ + ψ / 2 from by ring,
    show (θ + ψ - θ) / 2 = ψ / 2 from by ring]

/-- The paper's expansion bound (drives the displacement lower bound):
`|x(θ+ψ) - x(θ)| ≤ N(|sin θ|/2 * |ψ| + ψ^2/4)`. -/
lemma perturb_upper (N θ ψ : ℝ) (hN : 0 ≤ N) :
    |xNode N (θ + ψ) - xNode N θ| ≤ N * (|Real.sin θ| / 2 * |ψ| + ψ ^ 2 / 4) := by
  have hexp : xNode N (θ + ψ) - xNode N θ
      = N / 2 * (Real.sin θ * Real.sin ψ + Real.cos θ * (1 - Real.cos ψ)) := by
    unfold xNode; rw [Real.cos_add]; ring
  rw [hexp, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ N / 2 by linarith)]
  have hb : |Real.sin θ * Real.sin ψ + Real.cos θ * (1 - Real.cos ψ)|
      ≤ |Real.sin θ| * |ψ| + ψ ^ 2 / 2 := by
    calc |Real.sin θ * Real.sin ψ + Real.cos θ * (1 - Real.cos ψ)|
        ≤ |Real.sin θ * Real.sin ψ| + |Real.cos θ * (1 - Real.cos ψ)| := abs_add_le _ _
      _ = |Real.sin θ| * |Real.sin ψ| + |Real.cos θ| * |1 - Real.cos ψ| := by rw [abs_mul, abs_mul]
      _ ≤ |Real.sin θ| * |ψ| + 1 * (ψ ^ 2 / 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)) ?_
          refine mul_le_mul (Real.abs_cos_le_one _) ?_ (abs_nonneg _) (by norm_num)
          rw [abs_of_nonneg (by linarith [Real.cos_le_one ψ] : (0:ℝ) ≤ 1 - Real.cos ψ)]
          exact one_sub_cos_le ψ
      _ = |Real.sin θ| * |ψ| + ψ ^ 2 / 2 := by ring
  calc N / 2 * |Real.sin θ * Real.sin ψ + Real.cos θ * (1 - Real.cos ψ)|
      ≤ N / 2 * (|Real.sin θ| * |ψ| + ψ ^ 2 / 2) := mul_le_mul_of_nonneg_left hb (by linarith)
    _ = N * (|Real.sin θ| / 2 * |ψ| + ψ ^ 2 / 4) := by ring

/-- **eq:psi lower bound.**  Given an a-priori bound `|ψ| ≤ B`, the displacement
`c = |x(θ+ψ) - x(θ)|` obeys `c ≤ |ψ| · N(|sin θ|/2 + B/4)`, i.e.
`|ψ| ≥ c / (N(|sin θ|/2 + B/4))`. -/
lemma perturb_lower_disp (N θ ψ B : ℝ) (hN : 0 ≤ N) (hB : |ψ| ≤ B) :
    |xNode N (θ + ψ) - xNode N θ| ≤ |ψ| * (N * (|Real.sin θ| / 2 + B / 4)) := by
  have h := perturb_upper N θ ψ hN
  have hψ2 : ψ ^ 2 / 4 ≤ |ψ| * (B / 4) := by
    have : |ψ| * |ψ| ≤ |ψ| * B := mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    nlinarith [sq_abs ψ, this]
  calc |xNode N (θ + ψ) - xNode N θ|
      ≤ N * (|Real.sin θ| / 2 * |ψ| + ψ ^ 2 / 4) := h
    _ ≤ N * (|Real.sin θ| / 2 * |ψ| + |ψ| * (B / 4)) := by
        apply mul_le_mul_of_nonneg_left _ hN; linarith [hψ2]
    _ = |ψ| * (N * (|Real.sin θ| / 2 + B / 4)) := by ring

/-- Abs-Jordan: `(2/π)|x| ≤ |sin x|` for `|x| ≤ π/2`. -/
lemma abs_sin_ge_jordan {x : ℝ} (hx : |x| ≤ Real.pi / 2) : 2 / Real.pi * |x| ≤ |Real.sin x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h hx
  · have hnx : 0 ≤ -x := by linarith
    have hnx2 : -x ≤ Real.pi / 2 := by rw [abs_of_neg h] at hx; linarith
    have hsinnonpos : Real.sin x ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi hnx (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    have hsinabs : |Real.sin x| = Real.sin (-x) := by
      rw [Real.sin_neg]; exact abs_of_nonpos hsinnonpos
    rw [hsinabs, abs_of_neg h]; exact Real.mul_le_sin hnx hnx2

/-- **eq:psi a-priori (upper) bound.**  If `|sin(θ+ψ/2)| ≥ L ≥ 0` and `|ψ| ≤ π`,
then `N·L/π·|ψ| ≤ c = |x(θ+ψ) - x(θ)|`, i.e. `|ψ| ≤ π c/(N L)`. -/
lemma perturb_apriori (N θ ψ L : ℝ) (hN : 0 ≤ N) (hL0 : 0 ≤ L)
    (hL : L ≤ |Real.sin (θ + ψ / 2)|) (hψ : |ψ| ≤ Real.pi) :
    N * L / Real.pi * |ψ| ≤ |xNode N (θ + ψ) - xNode N θ| := by
  rw [xNode_perturb, abs_mul, abs_mul, abs_of_nonneg hN]
  have hjor : 2 / Real.pi * |ψ / 2| ≤ |Real.sin (ψ / 2)| :=
    abs_sin_ge_jordan (by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith [abs_nonneg ψ])
  have hjor' : 1 / Real.pi * |ψ| ≤ |Real.sin (ψ / 2)| := by
    rw [show 1 / Real.pi * |ψ| = 2 / Real.pi * |ψ / 2| from by
      rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring]
    exact hjor
  have hpi := Real.pi_pos
  calc N * L / Real.pi * |ψ| = N * L * (1 / Real.pi * |ψ|) := by ring
    _ ≤ N * |Real.sin (θ + ψ / 2)| * |Real.sin (ψ / 2)| := by
        have h1 : N * L ≤ N * |Real.sin (θ + ψ / 2)| := mul_le_mul_of_nonneg_left hL hN
        have hNL0 : 0 ≤ N * L := mul_nonneg hN hL0
        nlinarith [h1, hjor', hNL0, abs_nonneg (Real.sin (ψ / 2)), mul_nonneg hN (abs_nonneg (Real.sin (θ + ψ / 2)))]


/-- Pure-arithmetic bootstrap behind eq:psi's tight upper constant: from the
master inequality `x(1 - xA - 1/1000) ≤ 2` with `A ≤ A₀` and an a-priori
`x ≤ B₀`, one gets `x ≤ 2/(1 - B₀A₀ - 1/1000)`. -/
lemma psi_refine {x A A₀ B₀ : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hAA : A ≤ A₀)
    (hB : x ≤ B₀) (hmaster : x * (1 - x * A - 1 / 1000) ≤ 2)
    (hm : 0 < 1 - B₀ * A₀ - 1 / 1000) :
    x ≤ 2 / (1 - B₀ * A₀ - 1 / 1000) := by
  rw [le_div_iff₀ hm]
  have hxA : x * A ≤ B₀ * A₀ :=
    le_trans (mul_le_mul_of_nonneg_left hAA hx) (mul_le_mul_of_nonneg_right hB (le_trans hA hAA))
  nlinarith [hmaster, mul_nonneg hx (sub_nonneg.mpr hxA)]



/-- Reverse triangle for the midpoint sine: `|sin(θ+ψ/2)| ≥ |sin θ| - |ψ|/2`. -/
lemma sin_mid_ge (θ ψ : ℝ) : |Real.sin θ| - |ψ| / 2 ≤ |Real.sin (θ + ψ / 2)| := by
  have h1 : |Real.sin θ| - |Real.sin (θ + ψ / 2)| ≤ |Real.sin θ - Real.sin (θ + ψ / 2)| :=
    abs_sub_abs_le_abs_sub _ _
  have h2 : |Real.sin θ - Real.sin (θ + ψ / 2)| ≤ |ψ| / 2 := by
    rw [abs_sub_comm]
    have := Real.abs_sin_sub_sin_le (θ + ψ / 2) θ
    rwa [show θ + ψ / 2 - θ = ψ / 2 from by ring, abs_div,
      show |(2:ℝ)| = 2 from by norm_num] at this
  linarith

/-- Cubic lower bound: `|sin(ψ/2)| ≥ (|ψ|/2)(1 - ψ²/24)`. -/
lemma abs_sin_half_ge {ψ : ℝ} (hψpos : 0 < |ψ|) (hψπ : |ψ| ≤ Real.pi) :
    |ψ| / 2 * (1 - ψ ^ 2 / 24) ≤ |Real.sin (ψ / 2)| := by
  have habs : |Real.sin (ψ / 2)| = Real.sin (|ψ| / 2) := by
    rcases le_or_gt 0 ψ with h | h
    · have hψp : ψ ≤ Real.pi := le_of_abs_le hψπ
      rw [abs_of_nonneg h,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · have hb1 : (-Real.pi : ℝ) ≤ ψ := (abs_le.mp hψπ).1
      have hsinneg : Real.sin (ψ / 2) ≤ 0 := by
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi
          (show (0:ℝ) ≤ -(ψ / 2) by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos; linarith
      rw [abs_of_neg h, show (-ψ) / 2 = -(ψ / 2) from by ring, Real.sin_neg,
        abs_of_nonpos hsinneg]
  rw [habs]
  have hcube := Real.sin_gt_sub_cube (show (0:ℝ) < |ψ| / 2 by linarith)
  nlinarith [hcube, sq_abs ψ]

/-- **Geometric `c`-lower-bound** (input to eq:psi's upper constant):
`c = |x(θ+ψ)-x(θ)| ≥ N(|sin θ| - |ψ|/2)·(|ψ|/2)(1 - ψ²/24)`. -/
lemma perturb_lower_c {N θ ψ : ℝ} (hN : 0 ≤ N) (hψpos : 0 < |ψ|) (hψπ : |ψ| ≤ Real.pi)
    (hψ2L : |ψ| / 2 ≤ |Real.sin θ|) :
    N * (|Real.sin θ| - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24))
      ≤ |xNode N (θ + ψ) - xNode N θ| := by
  rw [xNode_perturb, abs_mul, abs_mul, abs_of_nonneg hN]
  have hs1 : |Real.sin θ| - |ψ| / 2 ≤ |Real.sin (θ + ψ / 2)| := sin_mid_ge θ ψ
  have hs2 : |ψ| / 2 * (1 - ψ ^ 2 / 24) ≤ |Real.sin (ψ / 2)| := abs_sin_half_ge hψpos hψπ
  have hnn1 : 0 ≤ |Real.sin θ| - |ψ| / 2 := by linarith
  have hψ2 : ψ ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_abs ψ, hψπ, abs_nonneg ψ]
  have h124 : 0 ≤ 1 - ψ ^ 2 / 24 := by nlinarith [hψ2, Real.pi_lt_four]
  have hnn2 : 0 ≤ |ψ| / 2 * (1 - ψ ^ 2 / 24) := mul_nonneg (by positivity) h124
  calc N * (|Real.sin θ| - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24))
      ≤ N * |Real.sin (θ + ψ / 2)| * |Real.sin (ψ / 2)| := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hs1 hN) hs2 hnn2
        exact mul_nonneg hN (le_trans hnn1 hs1)



/-- **The master quadratic inequality** of eq:psi: with `x = Nλ|ψ|/c` and the
geometric `c`-lower-bound, `x(1 - x·c/(2Nλ²) - 1/1000) ≤ 2`. -/
lemma master_ineq {N lam ψ c : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hc : 0 < c)
    (hψ2 : |ψ| / 2 ≤ lam) (hψsm : ψ ^ 2 ≤ 24 / 1000)
    (hcl : N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) ≤ c) :
    (N * lam * |ψ| / c) * (1 - (N * lam * |ψ| / c) * (c / (2 * N * lam ^ 2)) - 1 / 1000) ≤ 2 := by
  have hne : c ≠ 0 := ne_of_gt hc
  have hNne : N ≠ 0 := ne_of_gt hN
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  rw [show (N * lam * |ψ| / c) * (1 - (N * lam * |ψ| / c) * (c / (2 * N * lam ^ 2)) - 1 / 1000)
      = (N * lam * |ψ| - N * |ψ| ^ 2 / 2 - N * lam * |ψ| / 1000) / c from by field_simp]
  rw [div_le_iff₀ hc]
  have hψabs : 0 ≤ |ψ| := abs_nonneg ψ
  nlinarith [hcl, hψsm, hψabs, hlam,
    mul_nonneg (mul_nonneg (mul_nonneg hN.le hψabs) (sub_nonneg.mpr hψ2))
      (by linarith [hψsm] : (0:ℝ) ≤ 24 / 1000 - ψ ^ 2)]



/-- **eq:psi tight upper constant** (`c ≤ 2` case).  With the geometric
`c`-lower-bound, the regime `Nλ² ≥ 729/16`, and the a-priori `x ≤ 2.2`
(`x := Nλ|ψ|/c`), the quadratic bootstrap gives `x ≤ 2.104`, i.e.
`|ψ| ≤ 2.104 c/(Nλ)` — the paper's `2.10 c/(Nλ)`. -/
lemma psi_upper {N lam ψ c : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hc : 0 < c)
    (hψ2 : |ψ| / 2 ≤ lam) (hψsm : ψ ^ 2 ≤ 24 / 1000)
    (hcl : N * (lam - |ψ| / 2) * (|ψ| / 2 * (1 - ψ ^ 2 / 24)) ≤ c)
    (hNlam2 : 729 / 16 ≤ N * lam ^ 2) (hcle : c ≤ 2)
    (hap : N * lam * |ψ| / c ≤ 2.2) :
    N * lam * |ψ| / c ≤ 2.104 := by
  have hx0 : 0 ≤ N * lam * |ψ| / c := by positivity
  have hAc : c / (2 * N * lam ^ 2) ≤ 16 / 729 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hNlam2, hcle]
  have hm : (0:ℝ) < 1 - 2.2 * (16 / 729) - 1 / 1000 := by norm_num
  refine le_trans (psi_refine hx0 (by positivity) hAc hap ?_ hm) (by norm_num)
  exact master_ineq hN hlam hc hψ2 hψsm hcl



/-- **eq:psi tight lower constant.**  Given the displacement bound
`c ≤ |ψ|·N(λ/2 + B/4)` (from `perturb_lower_disp`) with an upper bound
`B ≤ 2.104 c/(Nλ)` and the regime `Nλ² ≥ 729/16`, `c ≤ 2`, one gets
`|ψ| ≥ 1.91 c/(Nλ)`. -/
lemma psi_lower {N lam ψ c B : ℝ} (hN : 0 < N) (hlam : 0 < lam) (_hc : 0 < c)
    (hcd : c ≤ |ψ| * (N * (lam / 2 + B / 4)))
    (hBval : B ≤ 2.104 * c / (N * lam))
    (hNlam2 : 729 / 16 ≤ N * lam ^ 2) (hcle : c ≤ 2) :
    1.91 * c / (N * lam) ≤ |ψ| := by
  have hψabs : 0 ≤ |ψ| := abs_nonneg ψ
  have hd : (0:ℝ) < N * lam := by positivity
  have hh : B * (N * lam) ≤ 2.104 * c := (le_div_iff₀ hd).mp hBval
  have hBlam : B ≤ 0.0942 * lam := by nlinarith [hh, hNlam2, hcle, hd, hlam]
  have hkey : (0:ℝ) ≤ lam - 1.91 * (lam / 2 + B / 4) := by nlinarith [hBlam, hlam]
  refine (div_le_iff₀ hd).mpr ?_
  nlinarith [hcd, mul_nonneg (mul_nonneg hψabs hN.le) hkey]

end ApproxDegOr
