import ApproxDegOr.Rounding.NeighborTest
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Topology.Order.Compact

/-! # Uniform expansion of a neighboring interpolation value

All remainders are explicit continuous functions of the mesh and rounding
errors at mesh zero. The perturbation of the Lagrange basis contributes one
extra factor of the mesh because the other basis functions vanish at the node.
-/

namespace ApproxDegOr.Nearest

open Finset Polynomial Set Filter Topology
noncomputable section

def shiftedNodes (x : ℕ → ℝ) (h : ℝ) (v : ℕ → ℝ) (j : ℕ) := x j + h * v j

def secondTail (p : ℝ[X]) (x : ℝ) := (taylor x p).divX.divX

def thirdTail (p : ℝ[X]) (x : ℝ) := (secondTail p x).divX

private lemma shift_eval (p : ℝ[X]) (z : ℝ) :
    p.eval z = p.coeff 0 + z * p.divX.eval z := by
  have e := congrArg (eval z) p.X_mul_divX_add
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using e.symm

theorem taylor_second (p : ℝ[X]) (x z : ℝ) :
    p.eval (x + z) = p.eval x + z * p.derivative.eval x + z ^ 2 * (secondTail p x).eval z := by
  have h := shift_eval (taylor x p) z
  rw [taylor_eval, add_comm z x, taylor_coeff_zero] at h
  have h' := shift_eval (taylor x p).divX z
  rw [coeff_divX, taylor_coeff_one] at h'
  dsimp [secondTail]; linear_combination h + z * h'

theorem taylor_third (p : ℝ[X]) (x z : ℝ) :
    p.eval (x + z) = p.eval x + z * p.derivative.eval x + z ^ 2 * (taylor x p).coeff 2 +
      z ^ 3 * (thirdTail p x).eval z := by
  have h := shift_eval (secondTail p x) z
  simp only [secondTail, coeff_divX, Nat.reduceAdd] at h
  dsimp [thirdTail, secondTail]
  linear_combination (norm := (simp only [secondTail]; ring)) taylor_second p x z + z ^ 2 * h

/-- The cardinal polynomial at node (k+e), after removing its factor (h).
Here (j≠k) and (y) denotes the perturbed list of nodes. -/
def cardinalSlope (S : Finset ℕ) (y : ℕ → ℝ) (k j : ℕ) (h e : ℝ) :=
  e / (y j - y k) * ∏ i ∈ (S.erase j).erase k, (y k + h * e - y i) / (y j - y i)

private lemma cardinal_eval {S : Finset ℕ} {k j : ℕ} (hk : k ∈ S) (hjk : k ≠ j)
    (y : ℕ → ℝ) (h e : ℝ) :
    (Lagrange.basis S y j).eval (y k + h * e) = h * cardinalSlope S y k j h e := by
  have hke : k ∈ S.erase j := mem_erase.mpr ⟨hjk, hk⟩
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  rw [← mul_prod_erase (S.erase j)
    (fun i => (y j - y i)⁻¹ * (y k + h * e - y i)) hke]
  simp only [cardinalSlope, div_eq_mul_inv, mul_comm (y k + h * e - _)]
  ring

private def dataError (p : ℝ[X]) (x v : ℕ → ℝ) (h : ℝ) (j : ℕ) :=
  -(v j) ^ 2 * (secondTail p (x j)).eval (h * v j)

/-- The coefficient multiplying (h^3) in the signed-neighbor expansion,
before multiplying by the sign of the extremum. -/
def remainder (S : Finset ℕ) (p : ℝ[X]) (x : ℕ → ℝ) (k : ℕ) (e h : ℝ) (v : ℕ → ℝ) :=
  (v k + e) ^ 3 * (thirdTail p (x k)).eval (h * (v k + e)) -
    (v k) ^ 3 * (thirdTail p (x k)).eval (h * v k) +
    ∑ j ∈ S.erase k, (dataError p x v h j - dataError p x v h k) *
      cardinalSlope S (shiftedNodes x h v) k j h e

/-- An exact expansion at any mesh with distinct perturbed nodes. It applies
when endpoint errors vanish and the remaining data points are stationary. -/
theorem neighbor_expansion {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) (p : ℝ[X])
    (x v : ℕ → ℝ) (h e : ℝ) (hj : Set.InjOn (shiftedNodes x h v) (S : Set ℕ))
    (hp : p.degree < S.card) (hs : ∀ j ∈ S, v j * p.derivative.eval (x j) = 0)
    (hk' : p.derivative.eval (x k) = 0) :
    let y := shiftedNodes x h v
    let D := Lagrange.interpolate S y (fun j => p.eval (x j))
    D.eval (y k + h * e) - p.eval (x k) =
      h ^ 2 * (taylor (x k) p).coeff 2 * ((v k + e) ^ 2 - (v k) ^ 2) + h ^ 3 * remainder S p x k e h v := by
  dsimp only
  let y := shiftedNodes x h v
  let u := y k + h * e
  let L (j : ℕ) := (Lagrange.basis S y j).eval u
  let b := dataError p x v h
  have E (j : ℕ) (hjs : j ∈ S) : p.eval (x j) - p.eval (y j) = h ^ 2 * b j := by
    change p.eval (x j) - p.eval (x j + h * v j) = _
    rw [taylor_second]; dsimp [b, dataError]; linear_combination -h * (hs j hjs)
  have total : ∑ j ∈ S, L j = 1 := by
    simpa only [eval_finsetSum, eval_one] using congrArg (eval u) (Lagrange.sum_basis hj ⟨k, hk⟩)
  have interp (f : ℕ → ℝ) : (Lagrange.interpolate S y f).eval u = ∑ j ∈ S, f j * L j := by
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, L]
  have pc : p.eval u = ∑ j ∈ S, p.eval (y j) * L j := by
    calc p.eval u = (Lagrange.interpolate S y (fun j => p.eval (y j))).eval u :=
          congrArg (eval u) (Lagrange.eq_interpolate hj hp)
      _ = _ := interp _
  have correction :
      (Lagrange.interpolate S y (fun j => p.eval (x j))).eval u - p.eval u - h ^ 2 * b k =
      h ^ 3 * ∑ j ∈ S.erase k, (b j - b k) * cardinalSlope S y k j h e := by
    rw [interp, pc, ← sum_sub_distrib]
    have delta := sum_congr (s₁ := S) rfl (fun j hj => show p.eval (x j) * L j - p.eval (y j) * L j =
        h ^ 2 * (b j * L j) by linear_combination (L j) * (E j hj))
    rw [delta, ← mul_sum]
    have c : ∑ j ∈ S, b j * L j - b k = ∑ j ∈ S.erase k, (b j - b k) * L j := by
      calc _ = ∑ j ∈ S, (b j - b k) * L j := by
              simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, total, mul_one]
           _ = _ := by
              rw [← sum_erase_add (s := S) (f := fun j => (b j - b k) * L j) hk]
              simp
    have c' := sum_congr (s₁ := S.erase k) rfl (fun j hj => show (b j - b k) * L j =
        h * ((b j - b k) * cardinalSlope S y k j h e) by
      dsimp [L, u]; rw [cardinal_eval hk (mem_erase.mp hj).1.symm]; ring)
    rw [← mul_sub, c, c', ← mul_sum]; ring
  have H := taylor_third p (x k) (h * (v k + e))
  have H' := taylor_third p (x k) (h * v k)
  rw [hk', mul_zero, add_zero] at H H'
  have hu : x k + h * (v k + e) = u := by dsimp [u, y, shiftedNodes]; ring
  rw [hu] at H
  change p.eval (y k) = _ at H'
  dsimp only [remainder]
  change (Lagrange.interpolate S y _).eval u - _ = _
  linear_combination correction + H - H'-(E k hk)


/-- The cubic coefficient on the zero-mesh face of the error box. -/
theorem remainder_zero (S : Finset ℕ) (p : ℝ[X]) (x : ℕ → ℝ) (k : ℕ) (e : ℝ) (v : ℕ → ℝ) :
    remainder S p x k e 0 v =
      ((v k + e) ^ 3 - (v k) ^ 3) * (taylor (x k) p).coeff 3 +
      ∑ j ∈ S.erase k, (-(v j) ^ 2 * (taylor (x j) p).coeff 2 +
        (v k) ^ 2 * (taylor (x k) p).coeff 2) * cardinalSlope S x k j 0 e := by
  have h : shiftedNodes x 0 v = x := by funext j; simp [shiftedNodes]
  simp only [remainder, dataError, thirdTail, secondTail, zero_mul, ←coeff_zero_eq_eval_zero, coeff_divX,
    Nat.reduceAdd, h, neg_mul, sub_neg_eq_add]
  ring

/-- Continuity at zero mesh is uniform in all the bounded rounding errors. -/
theorem remainder_continuousAt {S : Finset ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (S : Set ℕ))
    {k : ℕ} (hk : k ∈ S) (p : ℝ[X]) (e : ℝ) (v : ℕ → ℝ) :
    ContinuousAt (fun q : ℝ × (ℕ → ℝ) => remainder S p x k e q.1 q.2) (0, v) := by
  have node (j : ℕ) : Continuous (fun q : ℝ × (ℕ → ℝ) => shiftedNodes x q.1 q.2 j) := by
    dsimp [shiftedNodes]; fun_prop
  have err (j : ℕ) : Continuous (fun q : ℝ × (ℕ → ℝ) => dataError p x q.2 q.1 j) := by
    dsimp [dataError]; fun_prop
  unfold remainder
  apply ContinuousAt.add
  · fun_prop
  · apply tendsto_finsetSum
    intro j hj
    obtain ⟨hjk, hjS⟩ := mem_erase.mp hj
    apply ((err j).continuousAt.sub (err k).continuousAt).mul
    unfold cardinalSlope
    apply ContinuousAt.mul
    · apply continuousAt_const.div ((node j).continuousAt.sub (node k).continuousAt)
      simpa [shiftedNodes, sub_ne_zero] using (fun he => hjk (hx hjS hk he) : x j ≠ x k)
    · apply tendsto_finsetProd
      intro i hi
      obtain ⟨_, hi'⟩ := mem_erase.mp hi
      obtain ⟨hij, hiS⟩ := mem_erase.mp hi'
      apply ContinuousAt.div
      · exact ((node k).continuousAt.add (continuous_fst.continuousAt.mul continuousAt_const)).sub
          (node i).continuousAt
      · exact (node j).continuousAt.sub (node i).continuousAt
      · simpa [shiftedNodes, sub_ne_zero] using (fun he => hij (hx hjS hiS he).symm : x j ≠ x i)

/-- A bound on the whole nearest-rounding box for all sufficiently small meshes. -/
theorem uniform_remainder {S : Finset ℕ} {x : ℕ → ℝ} (hx : Set.InjOn x (S : Set ℕ))
    {k : ℕ} (hk : k ∈ S) (p : ℝ[X]) (e : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ h in 𝓝 (0 : ℝ), ∀ v : ℕ → ℝ, (∀ j, |v j| ≤ 1 / 2) →
      |remainder S p x k e h v| ≤ M := by
  let K : Set (ℕ → ℝ) := Set.Icc (fun _ => -(1 / 2)) (fun _ => 1 / 2)
  have compact : IsCompact K := isCompact_Icc
  let F (q : ℝ × (ℕ → ℝ)) := |remainder S p x k e q.1 q.2|
  have cont (v : ℕ → ℝ) : ContinuousAt F (0, v) := (remainder_continuousAt hx hk p e v).abs
  have c0 : Continuous fun v => F (0, v) := continuous_iff_continuousAt.mpr fun v =>
    (cont v).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨B, hB⟩ := compact.bddAbove_image c0.continuousOn
  let M := max 0 B + 1
  have hM (v) (hv : v ∈ K) : F (0, v) < M := by
    have := hB (Set.mem_image_of_mem _ hv); dsimp [M]; linarith [le_max_right (0 : ℝ) B]
  have tube : {q | F q < M} ∈ (𝓝 (0 : ℝ)) ×ˢ (𝓝ˢ K) := by
    apply compact.mem_prod_nhdsSet_of_forall
    intro v hv; rw [← nhds_prod_eq]
    exact (cont v).tendsto (Iio_mem_nhds (hM v hv))
  obtain ⟨U, hU, V, hV, sub⟩ := Filter.mem_prod_iff.mp tube
  refine ⟨M, by dsimp [M]; positivity, eventually_of_mem hU ?_⟩
  intro h hh v hv
  have hvK : v ∈ K := ⟨fun j => (abs_le.mp (hv j)).1, fun j => (abs_le.mp (hv j)).2⟩
  exact (sub (Set.mk_mem_prod hh (subset_of_mem_nhdsSet hV hvK))).le

end
end ApproxDegOr.Nearest
