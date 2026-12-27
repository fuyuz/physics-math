module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Classification
public import PhysicsMath.Electromagnetism.GaugeSymmetry.TotalDerivative

/-!
# Maxwell's equations from symmetries and stationary action

Gauge symmetry, restricted Lorentz symmetry and the superposition principle give
`ℒ = α F_μν F^μν + β ε^μνρσ F_μν F_ρσ`. The second term does not contribute to the action, so for
`α ≠ 0` the principle of stationary action gives the vacuum Maxwell equations. Parity symmetry is
not needed.

## Physical assumptions
As in `Postulates.lean`: locality and homogeneity (built into `LagrangianDensity`), gauge symmetry,
restricted Lorentz symmetry, the superposition principle and the principle of stationary action.

In addition `α ≠ 0` is needed. It does not follow from the symmetries: `α = 0` is allowed by all of
them, but then every `C²` potential is stationary, so such a density describes no dynamics.

## Main results
- `isStationary_invariantDensity_iff`: for `α ≠ 0`, the stationary potentials of
  `α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` are those of `Maxwell.IsStationary 0`
- `isStationary_maxwell_iff`: the same for `-¼ F_μν F^μν`
- `isStationary_invariantDensity_zero`: for `α = 0` every `C²` potential is stationary
- `maxwell_of_symmetries`: the vacuum Maxwell equations from the symmetries and stationary action

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §27, §30
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.GaugeSymmetry

open Maxwell (Potential SolvesMaxwell)

variable {A a : Potential} {α β : ℝ}

/-- Along a potential field, `α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` is `-4 α` times the vacuum
density `-¼ F_μν F^μν` of `Maxwell/`, plus the pseudoscalar term. -/
theorem densityAlong_invariantDensity (α β : ℝ) (A : Potential) (x : FourVector) :
    densityAlong (invariantDensity α β) A x
      = -4 * α * Maxwell.lagrangianDensity A 0 x + β * pseudoscalarAlong A x := by
  have h : scalarInvariant (fieldStrength (potentialDeriv A x))
      = ∑ μ, ∑ ν, Maxwell.fieldStrength A x μ ν * Maxwell.fieldStrengthUp A x μ ν := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [fieldStrength_potentialDeriv, Matrix.of_apply, Maxwell.fieldStrengthUp]
    ring
  simp only [densityAlong, invariantDensity, pseudoscalarAlong, h, Maxwell.lagrangianDensity,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  ring

/-- The change of the action of `α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` is `-4 α` times that of the
vacuum action of `Maxwell/`: the `β` term does not contribute. -/
theorem integral_densityAlong_add_sub (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ 2 a)
    (has : HasCompactSupport a) (α β : ℝ) :
    ∫ x, (densityAlong (invariantDensity α β) (A + a) x - densityAlong (invariantDensity α β) A x)
      = -4 * α *
        ∫ x, (Maxwell.lagrangianDensity (A + a) 0 x - Maxwell.lagrangianDensity A 0 x) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le one_le_two
  have hM : Integrable fun x =>
      Maxwell.lagrangianDensity (A + a) 0 x - Maxwell.lagrangianDensity A 0 x := by
    have h := Maxwell.lagrangianDensity_add_smul_sub (J := 0) (hA.differentiable two_ne_zero)
      (ha.differentiable two_ne_zero) 1
    simp only [one_smul, one_mul, one_pow] at h
    simp only [h]
    exact (Maxwell.integrable_linearVariation hA continuous_const ha1 has).add
      (Maxwell.integrable_quadraticVariation ha1 has)
  have hP := integrable_pseudoscalarAlong_add_sub hA ha has
  have h : ∀ x, densityAlong (invariantDensity α β) (A + a) x
        - densityAlong (invariantDensity α β) A x
      = -4 * α * (Maxwell.lagrangianDensity (A + a) 0 x - Maxwell.lagrangianDensity A 0 x)
        + β * (pseudoscalarAlong (A + a) x - pseudoscalarAlong A x) := fun x => by
    rw [densityAlong_invariantDensity, densityAlong_invariantDensity]
    ring
  simp only [h]
  rw [integral_add (hM.const_mul _) (hP.const_mul _), integral_const_mul, integral_const_mul,
    integral_pseudoscalarAlong_add_sub hA ha has, mul_zero, add_zero]

/-- The function of `ε` differentiated in `IsStationary`, for `invariantDensity`. -/
theorem actionChange_invariantDensity (hA : ContDiff ℝ 2 A) (ha : ContDiff ℝ ∞ a)
    (has : HasCompactSupport a) (α β : ℝ) :
    (fun ε : ℝ => ∫ x, (densityAlong (invariantDensity α β) (A + ε • a) x
        - densityAlong (invariantDensity α β) A x))
      = fun ε : ℝ => -4 * α *
        ∫ x, (Maxwell.lagrangianDensity (A + ε • a) 0 x - Maxwell.lagrangianDensity A 0 x) :=
  funext fun ε => integral_densityAlong_add_sub hA
    ((ha.of_le (WithTop.coe_le_coe.2 le_top)).const_smul ε) (has.smul_left (f := fun _ => ε)) α β

/-- **For `α ≠ 0`** the potentials that make the action of
`α F_μν F^μν + β ε^μνρσ F_μν F_ρσ` stationary are those that make the vacuum action of `Maxwell/`
stationary. -/
theorem isStationary_invariantDensity_iff (hα : α ≠ 0) (β : ℝ) (A : Potential) :
    IsStationary (invariantDensity α β) A ↔ Maxwell.IsStationary 0 A := by
  have hα' : -4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
  constructor
  · intro h
    refine ⟨h.contDiff, continuous_const, fun a ha has => ?_⟩
    have hd := h.stationary a ha has
    rw [actionChange_invariantDensity h.contDiff ha has] at hd
    simpa only [inv_mul_cancel_left₀ hα', mul_zero] using hd.const_mul (-4 * α)⁻¹
  · intro h
    refine ⟨h.contDiff, fun a ha has => ?_⟩
    rw [actionChange_invariantDensity h.contDiff ha has]
    simpa only [mul_zero] using (h.stationary a ha has).const_mul (-4 * α)

/-- The general principle of stationary action agrees with that of `Maxwell/` for the density
`-¼ F_μν F^μν`. -/
theorem isStationary_maxwell_iff (A : Potential) :
    IsStationary (invariantDensity (-(1 / 4)) 0) A ↔ Maxwell.IsStationary 0 A :=
  isStationary_invariantDensity_iff (by norm_num) 0 A

/-- **For `α = 0` every `C²` potential is stationary**: the density `β ε^μνρσ F_μν F_ρσ` describes
no dynamics. -/
theorem isStationary_invariantDensity_zero (β : ℝ) (hA : ContDiff ℝ 2 A) :
    IsStationary (invariantDensity 0 β) A := by
  refine ⟨hA, fun a ha has => ?_⟩
  rw [actionChange_invariantDensity hA ha has]
  simpa only [mul_zero, zero_mul] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- **Maxwell's equations from symmetries and stationary action.** A density with gauge symmetry,
restricted Lorentz symmetry and the superposition principle is
`α F_μν F^μν + β ε^μνρσ F_μν F_ρσ`. If `α ≠ 0`, its stationary potentials are exactly the `C²`
solutions of the vacuum Maxwell equations `∂_μ F^μν = 0`. If `α = 0`, every `C²` potential is
stationary, so the density describes no dynamics. -/
theorem maxwell_of_symmetries {ℒ : LagrangianDensity} (hg : GaugeInvariance ℒ)
    (hl : RestrictedLorentzSymmetry ℒ) (hs : Superposition ℒ) :
    ∃ α β : ℝ, ℒ = invariantDensity α β ∧
      (α ≠ 0 → ∀ A, IsStationary ℒ A ↔ SolvesMaxwell 0 A) ∧
      (α = 0 → ∀ A, ContDiff ℝ 2 A → IsStationary ℒ A) := by
  obtain ⟨α, β, rfl⟩ := (classification ℒ).1 ⟨hg, hl, hs⟩
  refine ⟨α, β, rfl, fun hα A => ?_, fun hα A hA => ?_⟩
  · rw [isStationary_invariantDensity_iff hα, Maxwell.isStationary_iff_solvesMaxwell]
  · subst hα
    exact isStationary_invariantDensity_zero β hA

end PhysicsMath.Electromagnetism.GaugeSymmetry
