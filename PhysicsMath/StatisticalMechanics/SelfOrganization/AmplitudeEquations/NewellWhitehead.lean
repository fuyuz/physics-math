module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Equation

/-!
# The equation of Newell, Whitehead and Segel

The amplitude equation `∂_T A = A + 4 ∂_X² A - 3 |A|² A` of the pattern `e^{ix}` slightly above
the onset of the Swift–Hohenberg equation `∂ₜu = εu - (1 + ∂ₓ²)²u - u³`; its derivation is in
`SwiftHohenbergAmplitude`.

## Physical assumptions
None; the equation is a model that describes the system (an input). The existence of solutions is
a hypothesis.

## Main definitions
- `IsNewellWhiteheadSegelSolution`

## Main results
- `isNewellWhiteheadSegelSolution_iff_ginzburgLandau`: a change of scale gives the equation of
  Ginzburg and Landau
- `isNewellWhiteheadSegelSolution_roll_iff`: the rolls `R e^{iqX}`, `3R² = 1 - 4q²`
- `tendsto_linear_growth_band`: the band of patterns of the amplitude equation is the band of
  growing modes of the Swift–Hohenberg equation to leading order

## References
- A. C. Newell, J. A. Whitehead, *Finite bandwidth, finite amplitude convection*,
  J. Fluid Mech. **38**, 279 (1969), doi 10.1017/S0022112069000176
- L. A. Segel, *Distant side-walls cause slow amplitude modulation of cellular convection*,
  J. Fluid Mech. **38**, 203 (1969), doi 10.1017/S0022112069000127
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {A : ℝ → ℝ → ℂ} {q R : ℝ}

/-- `A(T, X)` solves the **equation of Newell, Whitehead and Segel**
`∂_T A = A + 4 ∂_X² A - 3 |A|² A`. -/
structure IsNewellWhiteheadSegelSolution (A : ℝ → ℝ → ℂ) : Prop where
  /-- `A` is twice continuously differentiable in space. -/
  contDiff_x : ∀ T, ContDiff ℝ 2 (A T)
  /-- The equation. -/
  equation : ∀ T X, HasDerivAt (fun s => A s X)
    (A T X + 4 * iteratedDeriv 2 (A T) X - 3 * normSq (A T X) * A T X) T

/-! ### Change of scale and rolls -/

/-- **A change of scale** turns the equation of Newell, Whitehead and Segel into that of Ginzburg
and Landau. -/
theorem isNewellWhiteheadSegelSolution_iff_ginzburgLandau :
    IsNewellWhiteheadSegelSolution A
      ↔ IsGinzburgLandauSolution 0 0 (fun t x => (√3 : ℝ) * A t (2 * x)) := by
  have r : ((√3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have r2 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have scale : ∀ T, ContDiff ℝ 2 (A T) → ∀ X : ℝ,
      iteratedDeriv 2 (fun x => (√3 : ℝ) * A T (2 * x)) X
        = (√3 : ℝ) * (4 * iteratedDeriv 2 (A T) (2 * X)) := by
    intro T h X
    rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_smul h (2 : ℝ)) X]
    norm_num [real_smul]
  have rhs : ∀ T, ContDiff ℝ 2 (A T) → ∀ X : ℝ,
      (√3 : ℝ) * A T (2 * X)
          + (1 + I * (0 : ℝ)) * iteratedDeriv 2 (fun x => (√3 : ℝ) * A T (2 * x)) X
          - (1 + I * (0 : ℝ)) * normSq ((√3 : ℝ) * A T (2 * X)) * ((√3 : ℝ) * A T (2 * X))
        = (√3 : ℝ) * (A T (2 * X) + 4 * iteratedDeriv 2 (A T) (2 * X)
          - 3 * normSq (A T (2 * X)) * A T (2 * X)) := by
    intro T h X
    rw [scale T h, map_mul, normSq_ofReal,
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    push_cast
    ring
  constructor
  · intro h
    refine ⟨fun T => contDiff_const.mul ((h.contDiff_x T).comp
      (contDiff_const.mul contDiff_id)), fun T X => ?_⟩
    rw [rhs T (h.contDiff_x T)]
    exact (h.equation T (2 * X)).const_mul _
  · intro h
    have c : ∀ T, ContDiff ℝ 2 (A T) := fun T => by
      have e : A T = fun y => ((√3 : ℝ) : ℂ)⁻¹ * ((√3 : ℝ) * A T (2 * (y / 2))) :=
        funext fun y => by rw [inv_mul_cancel_left₀ r, mul_div_cancel₀ y two_ne_zero]
      rw [e]
      exact contDiff_const.mul ((h.contDiff_x T).comp (contDiff_id.div_const 2))
    refine ⟨c, fun T X => ?_⟩
    have h1 := (h.equation T (X / 2)).const_mul ((√3 : ℝ) : ℂ)⁻¹
    rw [rhs T (c T), mul_div_cancel₀ X two_ne_zero, inv_mul_cancel_left₀ r] at h1
    simpa only [inv_mul_cancel_left₀ r] using h1

/-- **Rolls**: `R e^{iqX}` solves the equation exactly if `R = 0` or `3R² = 1 - 4q²`. In the
variables of the Swift–Hohenberg equation this is the wave number `k = 1 + √ε q`, so patterns
exist for `k` between `1 - √ε/2` and `1 + √ε/2`. -/
theorem isNewellWhiteheadSegelSolution_roll_iff :
    IsNewellWhiteheadSegelSolution (fun _ X => (R : ℂ) * exp (I * (q * X : ℝ)))
      ↔ R = 0 ∨ 3 * R ^ 2 = 1 - 4 * q ^ 2 := by
  have e : (fun t x : ℝ => ((√3 : ℝ) : ℂ) * ((R : ℂ) * exp (I * (q * (2 * x) : ℝ))))
      = fun _ x => ((√3 * R : ℝ) : ℂ) * exp (I * ((2 * q) * x : ℝ)) := by
    funext t x
    rw [show q * (2 * x) = 2 * q * x by ring, ofReal_mul (√3) R]
    ring
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [isNewellWhiteheadSegelSolution_iff_ginzburgLandau, e,
    isGinzburgLandauSolution_realPlaneWave_iff, mul_eq_zero, or_iff_right h3, mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), mul_pow]
  norm_num

/-- **The two bands agree to leading order**: at the wave number `k = 1 + √ε q/2`, which
corresponds to the wave number `q` of the rescaled equation of Ginzburg and Landau, the growth
rate `ε - (1 - k²)²` of the linear Swift–Hohenberg mode, divided by `ε`, tends to `1 - q²`. -/
theorem tendsto_linear_growth_band (q : ℝ) :
    Tendsto (fun ε => (ε - (1 ^ 2 - (1 + √ε * q / 2) ^ 2) ^ 2) / ε) (𝓝[>] 0)
      (𝓝 (1 - q ^ 2)) := by
  have lim : Tendsto (fun ε => 1 - q ^ 2 * (1 + √ε * q / 4) ^ 2) (𝓝[>] 0)
      (𝓝 (1 - q ^ 2)) := by
    have c : Continuous fun ε => 1 - q ^ 2 * (1 + √ε * q / 4) ^ 2 := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have s := Real.sq_sqrt hε.le
  have s0 := (Real.sqrt_pos.2 hε).ne'
  generalize √ε = r at s s0 ⊢
  subst s
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.SelfOrganization
