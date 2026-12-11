import ApproxDegOr.Scaling.ContactWeights
import ApproxDegOr.Scaling.Truncation
import ApproxDegOr.Scaling.Profile

namespace ApproxDegOr.Scaling
open Filter Real Topology
noncomputable section

def contactPrefactor (v : ℝ) := π^2/(4*v^3)*(Real.sinh (π/√v)/(π/√v))
private def K : ℝ := 3+π^2/12
def lowerContactWeight (j : ℕ) : ℝ :=
  max 0 (1-K/(j:ℝ)^2)/(1+1/(j:ℝ)^2)*Real.exp (-denominatorDeviation j)
def upperContactWeight (j : ℕ) : ℝ :=
  (1+K/(j:ℝ)^2)*Real.exp (denominatorDeviation j)

theorem contactPrefactor_pos {v : ℝ} (hv : 0 < v) : 0 < contactPrefactor v := by
  have hτ : 0 < π/√v := by positivity
  have h := Real.sinh_pos_iff.2 hτ
  dsimp [contactPrefactor]; positivity

theorem contactPrefactor_continuousAt {v : ℝ} (hv : 0 < v) : ContinuousAt contactPrefactor v := by
  unfold contactPrefactor
  fun_prop (disch := positivity)

theorem contactWeight_limits :
    Tendsto lowerContactWeight atTop (𝓝 1) ∧ Tendsto upperContactWeight atTop (𝓝 1) := by
  have hi (a : ℝ) : Tendsto (fun j : ℕ => a/(j:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hl := (((tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := (1:ℝ))).sub (hi K))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (hi 1)) (by norm_num)).mul denominatorDeviation_limit.neg.exp
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).add (hi K)).mul denominatorDeviation_limit.exp
  change Tendsto (fun j => _) atTop (𝓝 1) ∧ Tendsto (fun j => _) atTop (𝓝 1)
  exact ⟨by simpa [lowerContactWeight,Real.exp_eq_exp_ℝ] using hl,by simpa [upperContactWeight,Real.exp_eq_exp_ℝ] using hu⟩

/-- Relative bounds whose dependence on the index and on the whole rounding
has been separated. The error factor at a zero displacement is harmless. -/
theorem contact_term_bounds {v : ℝ} (hv : 1 < v) {r : ℕ → ℕ} (hr : QuadraticRounding v r) (j : ℕ) :
    let P := ((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^4
    let N := numeratorDeviation v r
    contactPrefactor v*Real.exp (-N)*(lowerContactWeight j*P) ≤ phaseLoss (π/√v) r j*infiniteWeight r j ∧
    phaseLoss (π/√v) r j*infiniteWeight r j ≤ contactPrefactor v*Real.exp N*(upperContactWeight j*P) := by
  dsimp only
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [phaseLoss,hr.zero]
  have hv0 := zero_lt_one.trans hv
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hx : 0 < (j:ℝ)^2 := by positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let x := (j:ℝ)^2
  let ratio := v*x/(1+v*x)
  have hratlo : 1/(1+1/x) ≤ ratio := by
    rw [div_le_div_iff₀ (by dsimp [x]; positivity) (by dsimp [x]; positivity)]
    have hxp : 0 < x := hx
    have he : v*x*(1+1/x) = v*x+v := by field_simp
    rw [he]; linarith
  have hrathi : ratio ≤ 1 := by dsimp [ratio,x]; rw [div_le_one (by positivity)]; linarith
  have hrat0 : 0 ≤ ratio := by dsimp [ratio,x]; positivity
  obtain ⟨q,hq,hphase,herr⟩ := hr.phase_factor hv hj
  have heq : |q-1| ≤ K/x := herr.trans (div_le_div_of_nonneg_left hK hx (le_mul_of_one_le_left hx.le hv.le))
  have hql : max 0 (1-K/x) ≤ q := max_le hq (by linarith [(abs_le.mp heq).1])
  have hqu : q ≤ 1+K/x := by linarith [(abs_le.mp heq).2]
  have hl0 := le_max_left 0 (1-K/x)
  let N := numeratorDeviation v r
  let B := denominatorDeviation j
  let w := 2*(Real.sinh (π/√v)/(π/√v))/(1+v*x)
  let P := ((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^4
  let phase := π^2/(8*v^2)*((r j:ℝ)-v*(j:ℝ)^2)^2/(j:ℝ)^2
  have hid : phase*w = contactPrefactor v*P*ratio := by
    dsimp [phase,w,contactPrefactor,P,ratio,x]; field_simp; ring
  have hphase0 : 0 ≤ phase := by dsimp [phase]; positivity
  have hP : 0 ≤ contactPrefactor v*P := mul_nonneg (contactPrefactor_pos hv0).le (by dsimp [P]; positivity)
  obtain ⟨hwl,hwu⟩ := contact_weight_bounds hv hr hj
  change w*Real.exp (-(N+B)) ≤ infiniteWeight r j at hwl
  change infiniteWeight r j ≤ w*Real.exp (N+B) at hwu
  change phaseLoss (π/√v) r j = phase*q at hphase
  rw [hphase]
  constructor
  · have hbound := mul_le_mul_of_nonneg_left hwl (mul_nonneg hphase0 hq)
    rw [show phase*q*(w*Real.exp (-(N+B))) = (phase*w)*(q*Real.exp (-(N+B))) by ring,hid] at hbound
    apply le_trans _ hbound
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hql hratlo
      (by dsimp [x]; positivity) hq) hP) (Real.exp_pos (-(N+B))).le
    rw [neg_add,Real.exp_add] at *
    dsimp only [lowerContactWeight,N,B,P,x] at *
    convert hh using 1 <;> ring
  · have hbound := mul_le_mul_of_nonneg_left hwu (mul_nonneg hphase0 hq)
    rw [show phase*q*(w*Real.exp (N+B)) = (phase*w)*(q*Real.exp (N+B)) by ring,hid] at hbound
    apply hbound.trans
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hqu hrathi hrat0
      (by dsimp [x]; positivity)) hP) (Real.exp_pos (N+B)).le
    rw [Real.exp_add] at *
    dsimp only [upperContactWeight,N,B,P,x] at *
    convert hh using 1 <;> ring

end
end ApproxDegOr.Scaling
