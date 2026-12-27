module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.FluidDynamics.Ideal.Calculus
public import PhysicsMath.FluidDynamics.Ideal.Euler

/-!
# Hydrostatics

A fluid at rest with constant density under gravity has a pressure that falls linearly with the
height, and every such pressure holds the fluid at rest. The height is `x₃`.

## Physical assumptions
- `IsIdealStress` (`Postulates.lean`) and the equation of motion `SolvesMomentum`.
- The density is a constant `ρ₀`, and the body force is a uniform gravity `g` in the
  direction `-x₃`.

Nothing here forces the pressure to be independent of the time: the value `p₀` at the height zero
can be any continuously differentiable function of the time. For a steady pressure it is a constant.

## Main results
- `IsIdealStress.hydrostatic_iff`: at rest ↔ `p = p₀(t) - ρ₀ g x₃`
- `IsIdealStress.hydrostatic_steady`: `p = p₀ - ρ₀ g x₃` if the pressure is steady

## Not covered
- Boundaries, such as a free surface or the walls of a container.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §3
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Ideal

/-- A uniform gravity: the acceleration `g` of free fall in the direction `-x₃`. -/
def gravity (g : ℝ) : VectorField := fun _ => ![0, 0, -g]

variable {p : ScalarField} {σ : TensorField} {ρ₀ g : ℝ}

/-- The gradient of the pressure `p₀(t) - ρ₀ g x₃`. -/
theorem partialDeriv_hydrostaticPressure {p₀ : ℝ → ℝ} (hp₀ : ContDiff ℝ 1 p₀) (i : Fin 3)
    (x : Event) :
    partialDeriv i.succ (fun y : Event => p₀ (y 0) - ρ₀ * g * y 3) x = ![0, 0, -(ρ₀ * g)] i := by
  have h := ((hp₀.differentiable one_ne_zero (x 0)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).const_mul (ρ₀ * g))
  unfold partialDeriv
  erw [h.fderiv]
  fin_cases i <;> simp

/-- **Hydrostatics**: an ideal fluid of constant density `ρ₀` can be at rest under gravity exactly
if its pressure is `p₀(t) - ρ₀ g x₃`. -/
theorem IsIdealStress.hydrostatic_iff (h : IsIdealStress p σ) :
    SolvesMomentum (fun _ => ρ₀) 0 σ (gravity g) ↔
      ∃ p₀ : ℝ → ℝ, ContDiff ℝ 1 p₀ ∧ ∀ x : Event, p x = p₀ (x 0) - ρ₀ * g * x 3 := by
  rw [h.solvesMomentum_iff]
  have hrest : ∀ (x : Event) (i : Fin 3),
      materialDeriv (0 : VectorField) (fun y => (0 : VectorField) y i) x = 0 := by
    intro x i
    simp [materialDeriv]
  constructor
  · intro he
    let q : ScalarField := fun x => p x + ρ₀ * g * x 3
    have hq : ContDiff ℝ 1 q :=
      he.contDiff_pressure.add (contDiff_const.mul (contDiff_pi.1 contDiff_id (3 : Fin 4)))
    have hgrad : ∀ (i : Fin 3) (x : Event), partialDeriv i.succ q x = 0 := by
      intro i x
      have hb := he.eq x i
      rw [hrest, mul_zero] at hb
      have h1 := ((he.contDiff_pressure.differentiable one_ne_zero x).hasFDerivAt).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).const_mul (ρ₀ * g))
      have h2 : partialDeriv i.succ q x
          = partialDeriv i.succ p x + ρ₀ * g * (Pi.single i.succ 1 : Event) 3 := by
        unfold partialDeriv
        erw [h1.fderiv]
        simp
      rw [h2]
      fin_cases i <;> simp [gravity] at hb ⊢ <;> linarith
    refine ⟨fun t => q (event t 0), hq.comp ?_, fun x => ?_⟩
    · refine contDiff_pi.2 fun κ => ?_
      refine Fin.cases ?_ (fun i => ?_) κ
      · exact contDiff_id
      · exact contDiff_const
    · have hd : ∀ y : Fin 3 → ℝ, HasFDerivAt (fun z => q (event (x 0) z))
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) y := by
        intro y
        have hc : HasFDerivAt (fun z : Fin 3 → ℝ => event (x 0) z)
            (ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin 3 → ℝ) →L[ℝ] ℝ) 0
              fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) y := by
          refine hasFDerivAt_pi.2 fun κ => ?_
          refine Fin.cases ?_ (fun i => ?_) κ
          · exact hasFDerivAt_const _ _
          · exact hasFDerivAt_apply (𝕜 := ℝ) i y
        refine ((hq.differentiable one_ne_zero _).hasFDerivAt.comp y hc).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun w => ?_
        rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum, Fin.sum_univ_succ]
        simp [hgrad]
      have hc := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun y => (hd y).differentiableAt)
        (fun y => (hd y).fderiv) (Fin.tail x) 0
      have hx : event (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
      simp only [hx] at hc
      change p x = q (event (x 0) 0) - ρ₀ * g * x 3
      rw [← hc]
      simp [q]
  · rintro ⟨p₀, hp₀, hp⟩
    obtain rfl : p = fun x => p₀ (x 0) - ρ₀ * g * x 3 := funext hp
    refine ⟨contDiff_const, ?_, fun x i => ?_⟩
    · exact (hp₀.comp (contDiff_pi.1 contDiff_id (0 : Fin 4))).sub
        (contDiff_const.mul (contDiff_pi.1 contDiff_id (3 : Fin 4)))
    · rw [hrest, mul_zero, partialDeriv_hydrostaticPressure hp₀]
      fin_cases i <;> simp [gravity]

/-- **Hydrostatic pressure**: in a fluid at rest with constant density and a steady pressure,
`p = p₀ - ρ₀ g x₃` with a constant `p₀`. -/
theorem IsIdealStress.hydrostatic_steady (h : IsIdealStress p σ)
    (hm : SolvesMomentum (fun _ => ρ₀) 0 σ (gravity g)) (hp : IsSteady p) :
    ∃ p₀ : ℝ, ∀ x : Event, p x = p₀ - ρ₀ * g * x 3 := by
  obtain ⟨q, -, hq⟩ := h.hydrostatic_iff.1 hm
  refine ⟨q 0, fun x => ?_⟩
  have hx : event (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  have h0 := hp (x 0) 0 (Fin.tail x)
  rw [hx, hq (event 0 _)] at h0
  exact h0

end PhysicsMath.FluidDynamics.Ideal
