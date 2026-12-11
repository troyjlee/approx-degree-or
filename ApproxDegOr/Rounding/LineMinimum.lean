import ApproxDegOr.Rounding.Convexity
import ApproxDegOr.Rounding.Variational

set_option linter.style.header false

/-!
# Adjacent minimality controls the whole line (`lem:convex` ⇒ `cor:ray` applied)

The payoff of coordinatewise strict convexity: testing the two *unit* moves at
an interior node controls every single-coordinate move.

* `Bval_line_min` (real nodes): if neither unit move `t_k ↦ t_k ± 1` decreases
  `B_P`, then no move to any `v` with `|v − t_k| ≥ 1` inside the gap does.
* `adjacentmin_imp_move_min` (integer nodes): adjacent minimality at `k`
  implies minimality against *every* integer relocation of `t_k` in the gap —
  one flip controls the whole line.
* `adjacentmin_ray_strict`: adjacent minimality pins the entire outward sides,
  `σ_k D_P(v) < 1` strictly beyond unit distance on either side
  (the sentence after `cor:ray` in [Lee]).
* `certify_iff_adjacentmin`: for gap-`≥ 2` integer configurations,
  certification `|D_P| ≤ 1` on `[0, t_d]` is *equivalent* to adjacent
  minimality — the two-sided closure of `thm:variational` `(i) ⇔ (iii)`.
-/

namespace ApproxDegOr

open Polynomial Finset

variable {d : ℕ} {t : ℕ → ℝ}

/-- **One flip controls the whole line** (real form).  If neither unit move at
the interior node `k` decreases `B_P`, then no move to any point of the open
gap at distance `≥ 1` from `t_k` does. -/
theorem Bval_line_min (hadj : ∀ i, i < d → t i < t (i + 1)) {k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) {n : ℝ} (hn : ∀ i, i ≤ d → t i < n)
    (hminus : Bval d t n ≤ Bval d (Function.update t k (t k - 1)) n)
    (hplus : Bval d t n ≤ Bval d (Function.update t k (t k + 1)) n)
    {v : ℝ} (hv1 : t (k - 1) < v) (hv2 : v < t (k + 1))
    (hside : v ≤ t k - 1 ∨ t k + 1 ≤ v) :
    Bval d t n ≤ Bval d (Function.update t k v) n := by
  rcases hside with h | h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · exact hminus
    · exact le_of_lt (Bval_ray_left hadj hk0 hkd hn hminus hv1 hlt)
  · rcases eq_or_lt_of_le h with rfl | hlt
    · exact hplus
    · exact le_of_lt (Bval_ray_right hadj hk0 hkd hn hplus hlt hv2)

/-- **Adjacent minimality controls every integer move** (`cor:ray` packaged for
roundings).  With integer nodes and gaps `≥ 2`, if the two unit moves at the
interior node `k` do not decrease `B_P`, then no relocation of `t_k` to any
integer position in the open gap does. -/
theorem adjacentmin_imp_move_min {d : ℕ} {t : ℕ → ℤ} {n : ℤ}
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) (hnlt : ∀ i, i ≤ d → t i < n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hmin : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then t k + s else t i : ℤ) : ℝ)) (n : ℝ))
    {v : ℤ} (hv1 : t (k - 1) < v) (hv2 : v < t (k + 1)) :
    Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
      Bval d (fun i => ((if i = k then v else t i : ℤ) : ℝ)) (n : ℝ) := by
  rcases eq_or_ne v (t k) with rfl | hne
  · -- the trivial move
    have hid : (fun i => ((if i = k then t k else t i : ℤ) : ℝ)) = fun i => (t i : ℝ) := by
      funext i
      rcases eq_or_ne i k with rfl | h
      · rw [if_pos rfl]
      · rw [if_neg h]
    rw [hid]
  · have hadjR : ∀ i, i < d → ((t i : ℤ) : ℝ) < ((t (i + 1) : ℤ) : ℝ) := by
      intro i hi
      exact_mod_cast (show t i < t (i + 1) by have := hgap i hi; omega)
    have hnR : ∀ i, i ≤ d → ((t i : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
      intro i hi
      exact_mod_cast hnlt i hi
    have hminus : Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (Function.update (fun i => (t i : ℝ)) k ((t k : ℝ) - 1)) (n : ℝ) := by
      have h := hmin (-1) (Or.inr rfl)
      rwa [show (fun i => ((if i = k then t k + (-1) else t i : ℤ) : ℝ))
          = Function.update (fun i => (t i : ℝ)) k ((t k : ℝ) - 1) from by
        funext i
        rcases eq_or_ne i k with rfl | hik
        · rw [if_pos rfl, Function.update_self]; push_cast; ring
        · rw [if_neg hik, Function.update_of_ne hik]] at h
    have hplus : Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (Function.update (fun i => (t i : ℝ)) k ((t k : ℝ) + 1)) (n : ℝ) := by
      have h := hmin 1 (Or.inl rfl)
      rwa [show (fun i => ((if i = k then t k + 1 else t i : ℤ) : ℝ))
          = Function.update (fun i => (t i : ℝ)) k ((t k : ℝ) + 1) from by
        funext i
        rcases eq_or_ne i k with rfl | hik
        · rw [if_pos rfl, Function.update_self]; push_cast; ring
        · rw [if_neg hik, Function.update_of_ne hik]] at h
    have hvfun : (fun i => ((if i = k then v else t i : ℤ) : ℝ))
        = Function.update (fun i => (t i : ℝ)) k (v : ℝ) := by
      funext i
      rcases eq_or_ne i k with rfl | h
      · rw [if_pos rfl, Function.update_self]
      · rw [if_neg h, Function.update_of_ne h]
    have hside : (v : ℝ) ≤ ((t k : ℤ) : ℝ) - 1 ∨ ((t k : ℤ) : ℝ) + 1 ≤ (v : ℝ) := by
      rcases (by omega : v ≤ t k - 1 ∨ t k + 1 ≤ v) with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    rw [hvfun]
    exact Bval_line_min hadjR hk0 hkd hnR hminus hplus
      (show ((t (k - 1) : ℤ) : ℝ) < (v : ℝ) by exact_mod_cast hv1)
      (show (v : ℝ) < ((t (k + 1) : ℤ) : ℝ) by exact_mod_cast hv2) hside

/-- **Adjacent minimality pins the entire outward sides**: if the two unit
moves at the interior node `k` do not decrease `B_P`, then `σ_k D_P(v) < 1`
strictly beyond unit distance from `t_k` on *either* side of the gap. -/
theorem adjacentmin_ray_strict {d : ℕ} {t : ℕ → ℤ} {n : ℤ}
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) (hnlt : ∀ i, i ≤ d → t i < n)
    {k : ℕ} (hk0 : 0 < k) (hkd : k < d)
    (hmin : ∀ s : ℤ, s = 1 ∨ s = -1 →
      Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
        Bval d (fun i => ((if i = k then t k + s else t i : ℤ) : ℝ)) (n : ℝ))
    {v : ℝ} (hv1 : ((t (k - 1) : ℤ) : ℝ) < v) (hv2 : v < ((t (k + 1) : ℤ) : ℝ))
    (hside : v < (t k : ℝ) - 1 ∨ (t k : ℝ) + 1 < v) :
    (-1 : ℝ) ^ (d + k) * (DP d (fun i => (t i : ℝ))).eval v < 1 := by
  have hadjR : ∀ i, i < d → ((t i : ℤ) : ℝ) < ((t (i + 1) : ℤ) : ℝ) := by
    intro i hi
    exact_mod_cast (show t i < t (i + 1) by have := hgap i hi; omega)
  have hnR : ∀ i, i ≤ d → ((t i : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
    intro i hi
    exact_mod_cast hnlt i hi
  rcases hside with h | h
  · have hout := sigma_bound_of_unit_move hgap hnlt hk0 hkd (Or.inr rfl)
      (hmin (-1) (Or.inr rfl))
    have hcast : ((t k + (-1) : ℤ) : ℝ) = (t k : ℝ) - 1 := by
      rw [Int.cast_add, Int.cast_neg, Int.cast_one]
      ring
    have hout' : (-1 : ℝ) ^ (d + k)
        * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) - 1) ≤ 1 := by
      rwa [hcast] at hout
    exact DP_ray_left hadjR hk0 hkd hnR hout' hv1 h
  · have hout := sigma_bound_of_unit_move hgap hnlt hk0 hkd (Or.inl rfl)
      (hmin 1 (Or.inl rfl))
    have hcast : ((t k + 1 : ℤ) : ℝ) = (t k : ℝ) + 1 := by
      rw [Int.cast_add, Int.cast_one]
    have hout' : (-1 : ℝ) ^ (d + k)
        * (DP d (fun i => (t i : ℝ))).eval ((t k : ℝ) + 1) ≤ 1 := by
      rwa [hcast] at hout
    exact DP_ray_right hadjR hk0 hkd hnR hout' h hv2

/-- **Certification is equivalent to adjacent minimality** (`thm:variational`
`(i) ⇔ (iii)`, closed both ways).  For integer nodes `t_0 = 0 < ⋯ < t_d` with
gaps `≥ 2`, all below `n`: `|D_P| ≤ 1` on the grid `[0, t_d]` iff no unit move
at an interior node decreases `B_P`.  Together with
`adjacentmin_imp_move_min`, either condition controls every one-node move. -/
theorem certify_iff_adjacentmin {d : ℕ} {t : ℕ → ℤ} {n : ℤ} (hd : 1 ≤ d)
    (hgap : ∀ i, i < d → t i + 2 ≤ t (i + 1)) (ht0 : t 0 = 0)
    (hnlt : ∀ i, i ≤ d → t i < n) :
    (∀ z : ℤ, 0 ≤ z → z ≤ t d → |(DP d (fun i => (t i : ℝ))).eval ((z : ℤ) : ℝ)| ≤ 1)
      ↔ ∀ k, 0 < k → k < d → ∀ s : ℤ, s = 1 ∨ s = -1 →
          Bval d (fun i => (t i : ℝ)) (n : ℝ) ≤
            Bval d (fun i => ((if i = k then t k + s else t i : ℤ) : ℝ)) (n : ℝ) := by
  constructor
  · intro hcert k hk0 hkd s hs
    -- monotonicity of the node sequence
    have hmono : ∀ j : ℕ, j ≤ d → ∀ i : ℕ, i ≤ j → t i ≤ t j := by
      intro j
      induction j with
      | zero =>
        intro _ i hi
        rw [show i = 0 from by omega]
      | succ m ih =>
        intro hmd i hi
        rcases Nat.lt_or_ge i (m + 1) with h | h
        · have h1 := ih (by omega) i (by omega)
          have h2 := hgap m (by omega)
          omega
        · rw [show i = m + 1 from by omega]
    have h1 : t (k - 1) + 2 ≤ t k := by
      have h := hgap (k - 1) (by omega)
      rwa [show k - 1 + 1 = k from by omega] at h
    have h2 : t k + 2 ≤ t (k + 1) := hgap k hkd
    -- the moved node stays in the certified grid
    have hz0 : 0 ≤ t k + s := by
      have h3 := hmono (k - 1) (by omega) 0 (by omega)
      rw [ht0] at h3
      rcases hs with rfl | rfl <;> omega
    have hzd : t k + s ≤ t d := by
      have h3 := hmono d (le_refl d) (k + 1) (by omega)
      rcases hs with rfl | rfl <;> omega
    -- sortedness of the flipped configuration
    have hadjZ : ∀ i, i < d →
        (if i = k then t k + s else t i) < (if i + 1 = k then t k + s else t (i + 1)) := by
      intro i hi
      rcases eq_or_ne i k with rfl | hik
      · rw [if_pos rfl, if_neg (by omega)]
        have h3 := hgap i hi
        rcases hs with rfl | rfl <;> omega
      · rw [if_neg hik]
        rcases eq_or_ne (i + 1) k with hik1 | hik1
        · rw [if_pos hik1]
          have h3 : t i + 2 ≤ t k := by rw [← hik1]; exact hgap i hi
          rcases hs with rfl | rfl <;> omega
        · rw [if_neg hik1]
          have h3 := hgap i hi
          omega
    have hck : |(DP d (fun i => (t i : ℝ))).eval
        (((if k = k then t k + s else t k : ℤ) : ℝ))| ≤ 1 := by
      rw [if_pos rfl]
      exact hcert (t k + s) hz0 hzd
    refine Bval_le_of_certified (t := fun i => (t i : ℝ))
      (t' := fun i => ((if i = k then t k + s else t i : ℤ) : ℝ))
      (fun i hi => by exact_mod_cast (show t i < t (i + 1) by have := hgap i hi; omega))
      (fun i hi => by exact_mod_cast hadjZ i hi)
      hk0 hkd
      (fun i _ hik => by rw [if_neg hik])
      (fun i hi => by exact_mod_cast hnlt i hi)
      ?_ ?_ hck
    · show ((t (k - 1) : ℤ) : ℝ) < ((if k = k then t k + s else t k : ℤ) : ℝ)
      rw [if_pos rfl]
      have h3 : t (k - 1) < t k + s := by rcases hs with rfl | rfl <;> omega
      exact_mod_cast h3
    · show ((if k = k then t k + s else t k : ℤ) : ℝ) < ((t (k + 1) : ℤ) : ℝ)
      rw [if_pos rfl]
      have h3 : t k + s < t (k + 1) := by rcases hs with rfl | rfl <;> omega
      exact_mod_cast h3
  · intro hmin
    exact localmin_imp_certify_Bval hd hgap ht0 hnlt hmin

end ApproxDegOr
