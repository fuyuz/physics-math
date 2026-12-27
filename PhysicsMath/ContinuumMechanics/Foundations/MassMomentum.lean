module

public import PhysicsMath.ContinuumMechanics.Foundations.BalanceLaw
public import PhysicsMath.ContinuumMechanics.Foundations.Equations
public import PhysicsMath.Mathematics.ProductRule

/-!
# The continuity equation and Cauchy's equation of motion

For smooth fields the balance of mass and of momentum are equivalent to differential equations.

## Physical assumptions
- Conservation of mass (`IsMassConserved`) and balance of momentum (`IsMomentumBalanced`).

## Main results
- `isMassConserved_iff`: conservation of mass is the continuity equation
- `isMomentumBalanced_iff`: with conservation of mass, the balance of momentum is Cauchy's equation
  of motion

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2, §7, §15
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics

variable {ρ : ScalarField} {v b : VectorField} {σ : TensorField}

/-- The mass flux `ρ v` of smooth fields is smooth. -/
theorem contDiff_massFlux (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 fun x j => ρ x * v x j :=
  contDiff_pi.2 fun j => hρ.mul (contDiff_pi.1 hv j)

/-- The momentum flux `ρ v_i v_j - σ_ij` of smooth fields is smooth. -/
theorem contDiff_momentumFlux (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j) (i : Fin 3) :
    ContDiff ℝ 1 fun x j => ρ x * v x i * v x j - σ x i j :=
  contDiff_pi.2 fun j => ((hρ.mul (contDiff_pi.1 hv i)).mul (contDiff_pi.1 hv j)).sub (hσ i j)

/-- **Conservation of mass is the continuity equation** for continuously differentiable density and
velocity. -/
theorem isMassConserved_iff (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v) :
    IsMassConserved ρ v ↔ SolvesContinuity ρ v := by
  rw [IsMassConserved,
    isBalanced_iff (s := 0) hρ (contDiff_massFlux hρ hv) continuous_const]
  exact ⟨fun h => ⟨hρ, hv, h⟩, fun h => h.eq⟩

/-- The momentum equation in conservation form is `v_i` times the continuity equation plus Cauchy's
equation of motion. This is an identity of smooth fields. -/
theorem momentum_identity (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j) (x : Event) (i : Fin 3) :
    partialDeriv 0 (fun y => ρ y * v y i) x
        + divergence (fun y j => ρ y * v y i * v y j - σ y i j) x
      = v x i * (partialDeriv 0 ρ x + divergence (fun y j => ρ y * v y j) x)
        + (ρ x * materialDeriv v (fun y => v y i) x - tensorDivergence σ x i) := by
  have dρ : DifferentiableAt ℝ ρ x := hρ.differentiable one_ne_zero x
  have dv : ∀ k, DifferentiableAt ℝ (fun y => v y k) x := fun k =>
    (contDiff_pi.1 hv k).differentiable one_ne_zero x
  have dσ : ∀ k l, DifferentiableAt ℝ (fun y => σ y k l) x := fun k l =>
    (hσ k l).differentiable one_ne_zero x
  have dρv : ∀ k, DifferentiableAt ℝ (fun y => ρ y * v y k) x := fun k => dρ.mul (dv k)
  have flux : ∀ j : Fin 3, partialDeriv j.succ (fun y => ρ y * v y i * v y j - σ y i j) x
      = v x i * partialDeriv j.succ (fun y => ρ y * v y j) x
        + ρ x * v x j * partialDeriv j.succ (fun y => v y i) x
        - partialDeriv j.succ (fun y => σ y i j) x := by
    intro j
    rw [partialDeriv_sub ((dρv i).fun_mul (dv j)) (dσ i j), partialDeriv_mul (dρv i) (dv j),
      partialDeriv_mul dρ (dv i), partialDeriv_mul dρ (dv j)]
    ring
  simp only [divergence, tensorDivergence, materialDeriv, flux, partialDeriv_mul dρ (dv i),
    Fin.sum_univ_three]
  ring

/-- **The balance of momentum is Cauchy's equation of motion** for continuously differentiable fields
that conserve mass, with a continuous body force. -/
theorem isMomentumBalanced_iff (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 1 v)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j) (hb : Continuous b)
    (hmass : IsMassConserved ρ v) :
    IsMomentumBalanced ρ v σ b ↔ SolvesMomentum ρ v σ b := by
  have hc := ((isMassConserved_iff hρ hv).1 hmass).eq
  have hbal : ∀ i, IsBalanced (fun x => ρ x * v x i) (fun x j => ρ x * v x i * v x j - σ x i j)
      (fun x => ρ x * b x i)
      ↔ ∀ x, ρ x * materialDeriv v (fun y => v y i) x
          = tensorDivergence σ x i + ρ x * b x i := by
    intro i
    rw [isBalanced_iff (s := fun x => ρ x * b x i) (hρ.mul (contDiff_pi.1 hv i))
      (contDiff_momentumFlux hρ hv hσ i) (hρ.continuous.mul ((continuous_apply i).comp hb))]
    refine forall_congr' fun x => ?_
    rw [momentum_identity hρ hv hσ, hc, mul_zero, zero_add, sub_eq_iff_eq_add']
  exact ⟨fun h => ⟨hv, hσ, fun x i => (hbal i).1 (h i) x⟩,
    fun h i => (hbal i).2 fun x => h.eq x i⟩

end PhysicsMath.ContinuumMechanics
