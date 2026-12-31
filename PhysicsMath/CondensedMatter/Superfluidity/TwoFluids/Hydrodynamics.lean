module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.FluidDynamics.Sound.Acoustics

/-!
# Linear hydrodynamics of two fluids

Tisza and Landau describe a superfluid as two fluids that interpenetrate: a superfluid part of
the density `ρ_s` with the velocity `v_s`, which carries no entropy, and a normal part of the
density `ρ_n` with the velocity `v_n`. For small disturbances of a fluid at rest, with the total
density `ρ = ρ_s + ρ_n`, the entropy per mass `σ` and the disturbances `δρ, δσ, δp, δT`:

* `∂δρ/∂t + ∇·j = 0` with `j = ρ_s v_s + ρ_n v_n` (mass),
* `ρ ∂δσ/∂t + σ ∂δρ/∂t + ρσ ∇·v_n = 0` (entropy, carried by the normal part),
* `∂j/∂t = -∇δp` (momentum),
* `∂v_s/∂t = σ ∇δT - ∇δp/ρ` (the superfluid part).

Smooth solutions obey `∂_t² δρ = Δ δp` and `∂_t² δσ = (ρ_s/ρ_n) σ² Δ δT`. With the linear equation
of state `δρ = ρ_p δp - α δT`, `δσ = -(α/ρ²) δp + (c_p/T) δT` (the two `α` agree by Maxwell's
relation) longitudinal plane waves of the speed `u` exist exactly if

`(u² ρ_p - 1)(u² c_p/T - (ρ_s/ρ_n) σ²) = u⁴ α²/ρ²`.

If `ρ_p > 0` and `c_v = c_p - Tα²/(ρ²ρ_p) > 0`, there are two such speeds. For `α = 0` they are
**first sound** `u² = 1/ρ_p`, a wave of the pressure at constant temperature in which both fluids
move together, and **second sound** `u² = (ρ_s/ρ_n) σ² T/c_p`, a wave of the temperature at
constant pressure without a flow of mass.

## Physical assumptions (inputs and approximations)
- The linearized equations of the two fluids (`SolvesTwoFluidOn`), without dissipation, for small
  velocities. They are an input.
No new postulate.

## Main definitions
- `SolvesTwoFluidOn`

## Main results
- `SolvesTwoFluidOn.density_wave`, `SolvesTwoFluidOn.entropy_wave`
- `SolvesTwoFluidOn.partialDeriv_pressure_of_static`: a superfluid at rest means
  `∇δp = ρσ ∇δT`

The plane waves of these equations are in `Sounds.lean`.

## Not covered
Viscosity and the conduction of heat, third and fourth sound, transverse motion, boundaries,
nonlinear terms.

## References
- L. Tisza, *Transport Phenomena in Helium II*, Nature **141**, 913 (1938), doi 10.1038/141913a0
- L. Landau, *Theory of the Superfluidity of Helium II*, Phys. Rev. **60**, 356 (1941),
  doi 10.1103/PhysRev.60.356
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.FluidDynamics.Sound Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- The **linear equations of two fluids** on the set `s` of events, for the densities `ρs`, `ρn`
of the superfluid and the normal part and the entropy `σ` per mass of the fluid at rest, and the
disturbances `ρ` of the density, `S` of the entropy per mass, `p` of the pressure, `T` of the
temperature, and the velocities `vs`, `vn`. -/
structure SolvesTwoFluidOn (ρs ρn σ : ℝ) (s : Set Event) (ρ S p T : ScalarField)
    (vs vn : VectorField) : Prop where
  differentiable_density : ∀ x ∈ s, DifferentiableAt ℝ ρ x
  differentiable_entropy : ∀ x ∈ s, DifferentiableAt ℝ S x
  differentiable_pressure : ∀ x ∈ s, DifferentiableAt ℝ p x
  differentiable_temperature : ∀ x ∈ s, DifferentiableAt ℝ T x
  differentiable_superfluid : ∀ x ∈ s, DifferentiableAt ℝ vs x
  differentiable_normal : ∀ x ∈ s, DifferentiableAt ℝ vn x
  /-- Conservation of mass: `∂_t ρ + ∇·(ρ_s v_s + ρ_n v_n) = 0`. -/
  mass : ∀ x ∈ s, partialDeriv 0 ρ x + spatialDiv (fun y i => ρs * vs y i + ρn * vn y i) x = 0
  /-- Conservation of entropy, which only the normal part carries. -/
  entropy : ∀ x ∈ s, (ρs + ρn) * partialDeriv 0 S x + σ * partialDeriv 0 ρ x
    + (ρs + ρn) * σ * spatialDiv vn x = 0
  /-- Conservation of momentum: `∂_t j = -∇p`. -/
  momentum : ∀ x ∈ s, ∀ i : Fin 3,
    partialDeriv 0 (fun y => ρs * vs y i + ρn * vn y i) x = -partialDeriv i.succ p x
  /-- The superfluid part is driven by the gradient of the chemical potential:
  `∂_t v_s = σ∇T - ∇p/ρ`. -/
  superfluid : ∀ x ∈ s, ∀ i : Fin 3, partialDeriv 0 (fun y => vs y i) x
    = σ * partialDeriv i.succ T x - partialDeriv i.succ p x / (ρs + ρn)

variable {ρs ρn σ : ℝ} {s : Set Event} {ρ S p T : ScalarField} {vs vn : VectorField} {x : Event}

/-- A superfluid at rest means `∇δp = ρσ ∇δT` (the fountain effect). -/
theorem SolvesTwoFluidOn.partialDeriv_pressure_of_static
    (h : SolvesTwoFluidOn ρs ρn σ s ρ S p T vs vn) (hρ : ρs + ρn ≠ 0) (hx : x ∈ s) (i : Fin 3)
    (hv : partialDeriv 0 (fun y => vs y i) x = 0) :
    partialDeriv i.succ p x = (ρs + ρn) * σ * partialDeriv i.succ T x := by
  have := h.superfluid x hx i
  rw [hv, eq_comm, sub_eq_zero, eq_div_iff hρ] at this
  rw [← this]
  ring

private theorem differentiableAt_flow (h : SolvesTwoFluidOn ρs ρn σ s ρ S p T vs vn) (a b : ℝ)
    {y : Event} (hy : y ∈ s) (i : Fin 3) :
    DifferentiableAt ℝ (fun z => a * vs z i + b * vn z i) y :=
  ((differentiableAt_pi.1 (h.differentiable_superfluid y hy) i).const_mul a).add
    ((differentiableAt_pi.1 (h.differentiable_normal y hy) i).const_mul b)

/-- For smooth fields, the time derivative of `∇·(a v_s + b v_n)` is the divergence of the time
derivative. -/
private theorem partialDeriv_zero_spatialDiv (hs : IsOpen s) (hvs : ContDiffOn ℝ 2 vs s)
    (hvn : ContDiffOn ℝ 2 vn s) (hx : x ∈ s) (a b : ℝ) :
    partialDeriv 0 (spatialDiv fun y i => a * vs y i + b * vn y i) x
      = ∑ i : Fin 3, partialDeriv i.succ (partialDeriv 0 fun y => a * vs y i + b * vn y i) x := by
  have hc : ∀ i, ContDiffAt ℝ 2 (fun y => a * vs y i + b * vn y i) x := fun i =>
    (contDiffAt_const.mul (contDiffAt_pi.1 (hvs.contDiffAt (hs.mem_nhds hx)) i)).add
      (contDiffAt_const.mul (contDiffAt_pi.1 (hvn.contDiffAt (hs.mem_nhds hx)) i))
  have he : (spatialDiv fun y i => a * vs y i + b * vn y i)
      = fun y => ∑ i : Fin 3, partialDeriv i.succ (fun z => a * vs z i + b * vn z i) y := rfl
  rw [he, partialDeriv_sum fun i _ => differentiableAt_partialDeriv_of_contDiffAt (hc i) _]
  exact Finset.sum_congr rfl fun i _ => partialDeriv_comm_of_contDiffAt (hc i) 0 i.succ

/-- **The wave equation of the density** `∂_t² δρ = Δ δp`. -/
theorem SolvesTwoFluidOn.density_wave (h : SolvesTwoFluidOn ρs ρn σ s ρ S p T vs vn)
    (hs : IsOpen s) (hvs : ContDiffOn ℝ 2 vs s)
    (hvn : ContDiffOn ℝ 2 vn s) (hx : x ∈ s) :
    partialDeriv 0 (partialDeriv 0 ρ) x = spatialLaplacian p x := by
  have hmass : partialDeriv 0 ρ
      =ᶠ[𝓝 x] fun y => -spatialDiv (fun z i => ρs * vs z i + ρn * vn z i) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact eq_neg_of_add_eq_zero_left (h.mass y hy)
  rw [partialDeriv_congr_of_eventuallyEq hmass 0, partialDeriv_neg,
    partialDeriv_zero_spatialDiv hs hvs hvn hx, spatialLaplacian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (partialDeriv 0 fun y => ρs * vs y i + ρn * vn y i)
      =ᶠ[𝓝 x] fun y => -partialDeriv i.succ p y := by
    filter_upwards [hs.mem_nhds hx] with y hy using h.momentum y hy i
  rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_neg, neg_neg]

/-- **The wave equation of the entropy** `∂_t² δσ = (ρ_s/ρ_n) σ² Δ δT`: second sound. -/
theorem SolvesTwoFluidOn.entropy_wave (h : SolvesTwoFluidOn ρs ρn σ s ρ S p T vs vn)
    (hρ : ρs + ρn ≠ 0) (hρn : ρn ≠ 0) (hs : IsOpen s)
    (hS : ContDiffOn ℝ 2 S s) (hT : ContDiffOn ℝ 2 T s) (hvs : ContDiffOn ℝ 2 vs s)
    (hvn : ContDiffOn ℝ 2 vn s) (hx : x ∈ s) :
    partialDeriv 0 (partialDeriv 0 S) x = ρs / ρn * σ ^ 2 * spatialLaplacian T x := by
  -- `ρ ∂_t S = σ ρ_s ∇·(v_s - v_n)`
  have key : ∀ y ∈ s, (ρs + ρn) * partialDeriv 0 S y
      = σ * ρs * spatialDiv (fun z i => 1 * vs z i + (-1) * vn z i) y := by
    intro y hy
    have hv : ∀ i, DifferentiableAt ℝ (fun z => vs z i) y := fun i =>
      differentiableAt_pi.1 (h.differentiable_superfluid y hy) i
    have hw : ∀ i, DifferentiableAt ℝ (fun z => vn z i) y := fun i =>
      differentiableAt_pi.1 (h.differentiable_normal y hy) i
    have hlin : ∀ a b : ℝ, spatialDiv (fun z i => a * vs z i + b * vn z i) y
        = a * spatialDiv vs y + b * spatialDiv vn y := by
      intro a b
      simp only [spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_add ((hv i).const_mul a) ((hw i).const_mul b),
        partialDeriv_const_mul _ (hv i), partialDeriv_const_mul _ (hw i)]
    have h1 := h.mass y hy
    have h2 := h.entropy y hy
    rw [hlin] at h1 ⊢
    linear_combination h2 - σ * h1
  have he : (fun y => (ρs + ρn) * partialDeriv 0 S y)
      =ᶠ[𝓝 x] fun y => σ * ρs * spatialDiv (fun z i => 1 * vs z i + (-1) * vn z i) y := by
    filter_upwards [hs.mem_nhds hx] with y hy using key y hy
  have hSx : ContDiffAt ℝ 2 S x := hS.contDiffAt (hs.mem_nhds hx)
  have hTx : ContDiffAt ℝ 2 T x := hT.contDiffAt (hs.mem_nhds hx)
  have hdiv : DifferentiableAt ℝ (spatialDiv fun z i => 1 * vs z i + (-1) * vn z i) x := by
    have hc : ∀ i, ContDiffAt ℝ 2 (fun z => 1 * vs z i + (-1) * vn z i) x := fun i =>
      (contDiffAt_const.mul (contDiffAt_pi.1 (hvs.contDiffAt (hs.mem_nhds hx)) i)).add
        (contDiffAt_const.mul (contDiffAt_pi.1 (hvn.contDiffAt (hs.mem_nhds hx)) i))
    exact DifferentiableAt.fun_sum fun i _ =>
      differentiableAt_partialDeriv_of_contDiffAt (hc i) _
  have h0 := partialDeriv_congr_of_eventuallyEq he 0
  rw [partialDeriv_const_mul _ (differentiableAt_partialDeriv_of_contDiffAt hSx _),
    partialDeriv_const_mul _ hdiv, partialDeriv_zero_spatialDiv hs hvs hvn hx] at h0
  -- `∂_t (v_s - v_n) = (ρ σ/ρ_n) ∇T`
  have hrel : ∀ i : Fin 3, (partialDeriv 0 fun y => 1 * vs y i + (-1) * vn y i)
      =ᶠ[𝓝 x] fun y => (ρs + ρn) * σ / ρn * partialDeriv i.succ T y := by
    intro i
    filter_upwards [hs.mem_nhds hx] with y hy
    have hv := differentiableAt_pi.1 (h.differentiable_superfluid y hy) i
    have hw := differentiableAt_pi.1 (h.differentiable_normal y hy) i
    have h1 := h.momentum y hy i
    have h2 := h.superfluid y hy i
    rw [partialDeriv_add (hv.const_mul ρs) (hw.const_mul ρn), partialDeriv_const_mul _ hv,
      partialDeriv_const_mul _ hw] at h1
    rw [partialDeriv_add (hv.const_mul 1) (hw.const_mul (-1)), partialDeriv_const_mul _ hv,
      partialDeriv_const_mul _ hw]
    have h3 : partialDeriv i.succ p y
        = (ρs + ρn) * (σ * partialDeriv i.succ T y - partialDeriv 0 (fun z => vs z i) y) := by
      rw [h2]
      field_simp
      ring
    rw [h3] at h1
    field_simp
    linear_combination -h1
  have hsum : ∑ i : Fin 3, partialDeriv i.succ
        (partialDeriv 0 fun y => 1 * vs y i + (-1) * vn y i) x
      = (ρs + ρn) * σ / ρn * spatialLaplacian T x := by
    rw [spatialLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_congr_of_eventuallyEq (hrel i),
      partialDeriv_const_mul _ (differentiableAt_partialDeriv_of_contDiffAt hTx _)]
  rw [hsum] at h0
  refine mul_left_cancel₀ hρ (h0.trans ?_)
  ring

end PhysicsMath.CondensedMatter.Superfluidity
