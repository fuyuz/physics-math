module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.FluidDynamics.Sound.Acoustics
public import PhysicsMath.Mathematics.MixedDerivative
public import PhysicsMath.Mathematics.TransportLine

/-!
# From Euler's equation to the equations of sound

Take a family of flows of an ideal fluid with the equation of state `p = P(ρ)`, with `ρ = ρ₀` and
`v = 0` at `ε = 0`. The derivatives `ρ₁ = ∂_ε ρ`, `v₁ = ∂_ε v` at `ε = 0` obey
`∂_t ρ₁ + ρ₀ ∇·v₁ = 0` and `ρ₀ ∂_t v₁ = -c²∇ρ₁` with `c² = P'(ρ₀)`: the linear equations of
sound follow from the equations of the fluid.

## Physical assumptions
- The equation of continuity (`SolvesContinuity`) and Euler's equation (`SolvesEuler`) without a
  body force.
- The equation of state `p = P(ρ)`, with `P` continuously differentiable at `ρ₀` (an input that
  describes the fluid).

## Inputs
The family of flows, jointly `C²` in the parameter and the event.

## Main definitions
- `IsSoundFamily P ρ₀ U ρ v`, `firstDensity`, `firstVelocity`

## Main results
- `IsSoundFamily.continuity_first`, `IsSoundFamily.euler_first`: the linear equations
- `IsSoundFamily.solvesAcousticsOn`: with `c² = P'(ρ₀)` and `p₁ = c²ρ₁`
- `IsSoundFamily.wave_density`: `∂_t² ρ₁ = c² Δρ₁` for a `C³` family

## Not covered
The error of the linear approximation, and whether a family exists for given initial values.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §64
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Ideal
open scoped Topology ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- A **family of flows around a fluid at rest**: for every `ε` in `U` a solution of the equations
of an ideal fluid with the pressure `P(ρ)`, and the fluid at rest with the density `ρ₀` for
`ε = 0`. -/
structure IsSoundFamily (P : ℝ → ℝ) (ρ₀ : ℝ) (U : Set ℝ) (ρ : ℝ → ScalarField)
    (v : ℝ → VectorField) : Prop where
  isOpen : IsOpen U
  zero_mem : (0 : ℝ) ∈ U
  contDiffOn_density : ContDiffOn ℝ 2 (fun q : ℝ × Event => ρ q.1 q.2) (U ×ˢ univ)
  contDiffOn_velocity : ∀ i, ContDiffOn ℝ 2 (fun q : ℝ × Event => v q.1 q.2 i) (U ×ˢ univ)
  /-- The equation of state is differentiable at the density at rest. -/
  contDiffAt_pressure : ContDiffAt ℝ 1 P ρ₀
  continuity : ∀ ε ∈ U, SolvesContinuity (ρ ε) (v ε)
  euler : ∀ ε ∈ U, SolvesEuler (ρ ε) (v ε) (fun x => P (ρ ε x)) 0
  density_zero : ∀ x, ρ 0 x = ρ₀
  velocity_zero : ∀ x, v 0 x = 0

/-- The density of first order, `ρ₁ = ∂_ε ρ` at `ε = 0`. -/
noncomputable def firstDensity (ρ : ℝ → ScalarField) : ScalarField :=
  fun x => deriv (fun ε => ρ ε x) 0

/-- The velocity of first order, `v₁ = ∂_ε v` at `ε = 0`. -/
noncomputable def firstVelocity (v : ℝ → VectorField) : VectorField :=
  fun x i => deriv (fun ε => v ε x i) 0

namespace IsSoundFamily

variable {P : ℝ → ℝ} {ρ₀ c : ℝ} {U : Set ℝ} {ρ : ℝ → ScalarField} {v : ℝ → VectorField}

/-- A `C²` family and its derivatives are differentiable in the parameter at `0`, and the
derivative in the parameter commutes with the partial derivatives. -/
private theorem param {F : ℝ → ScalarField} (hU : IsOpen U) (h0 : (0 : ℝ) ∈ U)
    (hF : ContDiffOn ℝ 2 (fun q : ℝ × Event => F q.1 q.2) (U ×ˢ univ)) (x : Event) :
    HasDerivAt (fun ε => F ε x) (deriv (fun ε => F ε x) 0) 0 ∧
      ∀ μ, HasDerivAt (fun ε => partialDeriv μ (F ε) x)
        (partialDeriv μ (fun y => deriv (fun ε => F ε y) 0) x) 0 := by
  have hW : IsOpen (U ×ˢ (univ : Set Event)) := hU.prod isOpen_univ
  have hm : ((0 : ℝ), x) ∈ U ×ˢ (univ : Set Event) := ⟨h0, mem_univ x⟩
  refine ⟨?_, fun μ => hasDerivAt_fderiv_param hW hF hm _⟩
  have h := (hF.contDiffAt (hW.mem_nhds hm)).differentiableAt two_ne_zero
  exact (h.comp (0 : ℝ) (f := fun ε : ℝ => (ε, x))
    (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

private theorem slice (h : IsSoundFamily P ρ₀ U ρ v) {ε : ℝ} (hε : ε ∈ U) (x : Event) :
    DifferentiableAt ℝ (ρ ε) x ∧ ∀ i, DifferentiableAt ℝ (fun y => v ε y i) x :=
  ⟨(h.continuity ε hε).contDiff_density.differentiable one_ne_zero x, fun i =>
    differentiableAt_pi.1 ((h.continuity ε hε).contDiff_velocity.differentiable one_ne_zero x) i⟩

private theorem partialDeriv_rest (h : IsSoundFamily P ρ₀ U ρ v) (μ : Fin 4) (x : Event) :
    partialDeriv μ (ρ 0) x = 0 ∧ ∀ i, partialDeriv μ (fun y => v 0 y i) x = 0 := by
  have h1 : ρ 0 = fun _ => ρ₀ := funext h.density_zero
  have h2 : ∀ i : Fin 3, (fun y => v 0 y i) = fun _ => 0 := fun i => funext fun y => by
    rw [h.velocity_zero]
    rfl
  exact ⟨by rw [h1, partialDeriv_const], fun i => by rw [h2, partialDeriv_const]⟩

/-- **Conservation of mass to first order**: `∂_t ρ₁ + ρ₀ ∇·v₁ = 0`. -/
theorem continuity_first (h : IsSoundFamily P ρ₀ U ρ v) (x : Event) :
    partialDeriv 0 (firstDensity ρ) x + ρ₀ * spatialDiv (firstVelocity v) x = 0 := by
  have hρ := param (F := ρ) h.isOpen h.zero_mem h.contDiffOn_density x
  have hv := fun i => param (F := fun ε y => v ε y i) h.isOpen h.zero_mem
    (h.contDiffOn_velocity i) x
  have heq : (fun ε => partialDeriv 0 (ρ ε) x + ∑ i : Fin 3,
        (v ε x i * partialDeriv i.succ (ρ ε) x
          + ρ ε x * partialDeriv i.succ (fun y => v ε y i) x)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds h.zero_mem] with ε hε
    rw [← (h.continuity ε hε).eq x, spatialDiv]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [partialDeriv_mul (h.slice hε x).1 ((h.slice hε x).2 i)]
    ring
  have hder := (hρ.2 0).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ =>
    ((hv i).1.mul (hρ.2 i.succ)).add (hρ.1.mul ((hv i).2 i.succ)))
  have h0 := hder.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq)
  simp only [h.velocity_zero, Pi.zero_apply, (h.partialDeriv_rest _ x).1, partialDeriv_const,
    h.density_zero, mul_zero, zero_mul, zero_add, ← Finset.mul_sum] at h0
  unfold spatialDiv firstDensity firstVelocity
  exact h0

/-- **Euler's equation to first order**: `ρ₀ ∂_t v₁ = -P'(ρ₀) ∇ρ₁`. -/
theorem euler_first (h : IsSoundFamily P ρ₀ U ρ v) (x : Event) (i : Fin 3) :
    ρ₀ * partialDeriv 0 (fun y => firstVelocity v y i) x
      = -(deriv P ρ₀ * partialDeriv i.succ (firstDensity ρ) x) := by
  have hρ := param (F := ρ) h.isOpen h.zero_mem h.contDiffOn_density x
  have hv := fun j => param (F := fun ε y => v ε y j) h.isOpen h.zero_mem
    (h.contDiffOn_velocity j) x
  have hρ0 : ContinuousAt (fun ε => ρ ε x) 0 := hρ.1.continuousAt
  have hP : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ P (ρ ε x) := by
    have h1 : ∀ᶠ r in 𝓝 ρ₀, DifferentiableAt ℝ P r :=
      (h.contDiffAt_pressure.eventually (by simp)).mono fun r hr => hr.differentiableAt one_ne_zero
    exact hρ0.eventually (p := fun r => DifferentiableAt ℝ P r) (by
      simp only [h.density_zero]
      exact h1)
  have heq : (fun ε => ρ ε x * (partialDeriv 0 (fun y => v ε y i) x
        + ∑ j : Fin 3, v ε x j * partialDeriv j.succ (fun y => v ε y i) x))
      =ᶠ[𝓝 0] fun ε => -(deriv P (ρ ε x) * partialDeriv i.succ (ρ ε) x) := by
    filter_upwards [h.isOpen.mem_nhds h.zero_mem, hP] with ε hε hPε
    have he := (h.euler ε hε).eq x i
    have hchain : partialDeriv i.succ (fun y => P (ρ ε y)) x
        = deriv P (ρ ε x) * partialDeriv i.succ (ρ ε) x := by
      have h1 := (hPε.hasDerivAt.comp_hasFDerivAt x (h.slice hε x).1.hasFDerivAt).fderiv
      rw [partialDeriv, show (fun y => P (ρ ε y)) = P ∘ ρ ε from rfl, h1]
      rfl
    simp only [materialDeriv, Pi.zero_apply, mul_zero, add_zero] at he
    rw [he, hchain]
  -- the left side
  have hL := hρ.1.mul (((hv i).2 0).fun_add (HasDerivAt.fun_sum (u := Finset.univ)
    fun (j : Fin 3) _ => (hv j).1.mul ((hv i).2 j.succ)))
  -- the right side: a continuous factor times one that vanishes at `ε = 0`
  have hg : ContinuousAt (fun ε => deriv P (ρ ε x)) 0 := by
    have h1 : ContinuousAt (deriv P) ρ₀ := by
      have h2 := (h.contDiffAt_pressure.fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))
      simpa only [fderiv_apply_one_eq_deriv] using h2
    exact ContinuousAt.comp_of_eq h1 hρ0 (h.density_zero x)
  have hR := (hasDerivAt_mul_of_eq_zero hg (hρ.2 i.succ) (h.partialDeriv_rest _ x).1).fun_neg
  have h0 := (hL.unique (hR.congr_of_eventuallyEq heq))
  simp only [h.velocity_zero, Pi.zero_apply, partialDeriv_const, Pi.mul_apply, h.density_zero,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero] at h0
  unfold firstDensity firstVelocity
  exact h0

/-- The fields of first order are continuously differentiable to the order of the family minus
one. -/
theorem contDiff_first {n : ℕ} (h : IsSoundFamily P ρ₀ U ρ v)
    (hρ : ContDiffOn ℝ (n + 1) (fun q : ℝ × Event => ρ q.1 q.2) (U ×ˢ univ))
    (hv : ∀ i, ContDiffOn ℝ (n + 1) (fun q : ℝ × Event => v q.1 q.2 i) (U ×ˢ univ)) :
    ContDiff ℝ n (firstDensity ρ) ∧ ContDiff ℝ n (firstVelocity v) :=
  ⟨contDiff_deriv_param (F := ρ) h.isOpen hρ h.zero_mem, contDiff_pi.2 fun i =>
    contDiff_deriv_param (F := fun ε y => v ε y i) h.isOpen (hv i) h.zero_mem⟩

/-- **The equations of sound follow from those of the fluid**: the velocity of first order and the
pressure `p₁ = c²ρ₁`, with `c² = P'(ρ₀)`, solve them. -/
theorem solvesAcousticsOn (h : IsSoundFamily P ρ₀ U ρ v) (hc : c ^ 2 = deriv P ρ₀) :
    SolvesAcousticsOn ρ₀ c univ (fun x => c ^ 2 * firstDensity ρ x) (firstVelocity v) := by
  have h1 := h.contDiff_first (n := 1) h.contDiffOn_density h.contDiffOn_velocity
  have hρ : Differentiable ℝ (firstDensity ρ) := h1.1.differentiable one_ne_zero
  refine ⟨fun x _ => (hρ x).const_mul _, fun x _ => h1.2.differentiable one_ne_zero x,
    fun x _ => ?_, fun x _ i => ?_⟩
  · rw [partialDeriv_const_mul _ (hρ x)]
    linear_combination c ^ 2 * h.continuity_first x
  · rw [partialDeriv_const_mul _ (hρ x), hc]
    exact h.euler_first x i

/-- **The wave equation** `∂_t² ρ₁ = c² Δρ₁` for a three times continuously differentiable
family. -/
theorem wave_density (h : IsSoundFamily P ρ₀ U ρ v) (hc : c ^ 2 = deriv P ρ₀) (hc0 : c ≠ 0)
    (hρ : ContDiffOn ℝ 3 (fun q : ℝ × Event => ρ q.1 q.2) (U ×ˢ univ))
    (hv : ∀ i, ContDiffOn ℝ 3 (fun q : ℝ × Event => v q.1 q.2 i) (U ×ˢ univ)) (x : Event) :
    partialDeriv 0 (partialDeriv 0 (firstDensity ρ)) x
      = c ^ 2 * spatialLaplacian (firstDensity ρ) x := by
  have h2 := h.contDiff_first (n := 2) hρ hv
  have hw := (h.solvesAcousticsOn hc).wave isOpen_univ (contDiff_const.mul h2.1).contDiffOn
    h2.2.contDiffOn (mem_univ x)
  have hd : Differentiable ℝ (firstDensity ρ) := h2.1.differentiable two_ne_zero
  have hd' : ∀ μ, Differentiable ℝ (partialDeriv μ (firstDensity ρ)) := fun μ =>
    (contDiff_partialDeriv (n := 1) h2.1).differentiable one_ne_zero
  have e : ∀ μ, partialDeriv μ (fun y => c ^ 2 * firstDensity ρ y)
      = fun y => c ^ 2 * partialDeriv μ (firstDensity ρ) y :=
    fun μ => funext fun y => partialDeriv_const_mul _ (hd y)
  simp only [spatialLaplacian, e, partialDeriv_const_mul _ (hd' _ x), ← Finset.mul_sum] at hw
  exact mul_left_cancel₀ (pow_ne_zero 2 hc0) hw

end IsSoundFamily

/-- Example: the uniform flows with the density `ρ₀ + ε` and the velocity `ε u` form a family. -/
example {P : ℝ → ℝ} {ρ₀ : ℝ} (hP : ContDiffAt ℝ 1 P ρ₀) (u : Fin 3 → ℝ) :
    IsSoundFamily P ρ₀ univ (fun ε _ => ρ₀ + ε) (fun ε _ i => ε * u i) := by
  refine ⟨isOpen_univ, mem_univ 0, (contDiff_const.add contDiff_fst).contDiffOn,
    fun i => (contDiff_fst.mul contDiff_const).contDiffOn, hP, fun ε _ => ?_, fun ε _ => ?_,
    fun _ => add_zero _, fun _ => funext fun i => zero_mul _⟩
  · refine ⟨contDiff_const, contDiff_const, fun x => ?_⟩
    simp [spatialDiv]
  · refine ⟨contDiff_const, contDiff_const, fun x i => ?_⟩
    simp [materialDeriv]

end PhysicsMath.FluidDynamics.Sound
