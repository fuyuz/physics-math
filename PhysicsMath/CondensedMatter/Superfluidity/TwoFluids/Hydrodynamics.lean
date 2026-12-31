module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.FluidDynamics.Sound.Acoustics

/-!
# Linear hydrodynamics of two fluids: first and second sound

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
- A linear equation of state with constant coefficients.
No new postulate.

## Main definitions
- `SolvesTwoFluidOn`, `twoFluidPressureWave`: the plane waves

## Main results
- `SolvesTwoFluidOn.density_wave`, `SolvesTwoFluidOn.entropy_wave`
- `SolvesTwoFluidOn.partialDeriv_pressure_of_static`: a superfluid at rest means
  `∇δp = ρσ ∇δT`
- `exists_planeWave_iff`: the dispersion relation
- `exists_two_soundSpeeds`, `firstSound`, `secondSound`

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

/-! ### Plane waves -/

private theorem partialDeriv_planeWave {n : Fin 3 → ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (u A : ℝ) (x : Event) :
    DifferentiableAt ℝ (fun y => A * planeWavePressure u n f y) x ∧
      partialDeriv 0 (fun y => A * planeWavePressure u n f y) x
        = -u * (A * deriv f (∑ i, n i * x i.succ - u * x 0)) ∧
      ∀ i : Fin 3, partialDeriv i.succ (fun y => A * planeWavePressure u n f y) x
        = n i * (A * deriv f (∑ i, n i * x i.succ - u * x 0)) := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h1 : HasFDerivAt (fun y : Event => ∑ i : Fin 3, n i * y i.succ)
      (∑ i : Fin 3, n i • ContinuousLinearMap.proj (R := ℝ) i.succ) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i.succ x).const_mul (n i)
  have h : HasFDerivAt (fun y => A * planeWavePressure u n f y) _ x :=
    ((hf _).hasDerivAt.comp_hasFDerivAt x (h1.sub (h0.const_mul u))).const_mul A
  refine ⟨h.differentiableAt, ?_, fun i => ?_⟩
  · rw [partialDeriv, h.fderiv]
    simp [Fin.succ_ne_zero]
    ring
  · rw [partialDeriv, h.fderiv]
    simp [Pi.single_apply, Fin.succ_inj, (Fin.succ_ne_zero i).symm]
    ring

/-- The **plane wave** of the two fluids in the direction `n` with the speed `u` and the profile
`f`: the amplitudes `P` of the pressure, `Θ` of the temperature, `a` and `b` of the velocities of
the superfluid and the normal part, with the density and the entropy of the equation of state. -/
def IsTwoFluidPlaneWave (ρs ρn σ ρp α cp T₀ u : ℝ) (n : Fin 3 → ℝ) (f : ℝ → ℝ)
    (P Θ a b : ℝ) : Prop :=
  SolvesTwoFluidOn ρs ρn σ Set.univ
    (fun x => ρp * (P * planeWavePressure u n f x) - α * (Θ * planeWavePressure u n f x))
    (fun x => -(α / (ρs + ρn) ^ 2) * (P * planeWavePressure u n f x)
      + cp / T₀ * (Θ * planeWavePressure u n f x))
    (fun x => P * planeWavePressure u n f x) (fun x => Θ * planeWavePressure u n f x)
    (fun x i => a * n i * planeWavePressure u n f x)
    (fun x i => b * n i * planeWavePressure u n f x)

variable {ρp α cp T₀ u P Θ a b : ℝ} {n : Fin 3 → ℝ} {f : ℝ → ℝ}

/-- The amplitudes solve the equations if they obey these four linear equations. -/
theorem isTwoFluidPlaneWave_of_amplitudes (hn : ∑ i, n i ^ 2 = 1) (hf : Differentiable ℝ f)
    (hmass : u * (ρp * P - α * Θ) = ρs * a + ρn * b)
    (hent : u * ((ρs + ρn) * (-(α / (ρs + ρn) ^ 2) * P + cp / T₀ * Θ) + σ * (ρp * P - α * Θ))
      = (ρs + ρn) * σ * b)
    (hmom : u * (ρs * a + ρn * b) = P) (hsup : u * a = P / (ρs + ρn) - σ * Θ) :
    IsTwoFluidPlaneWave ρs ρn σ ρp α cp T₀ u n f P Θ a b := by
  have hρ : (fun x => ρp * (P * planeWavePressure u n f x)
      - α * (Θ * planeWavePressure u n f x))
      = fun x => (ρp * P - α * Θ) * planeWavePressure u n f x := by
    funext x
    ring
  have hS : (fun x => -(α / (ρs + ρn) ^ 2) * (P * planeWavePressure u n f x)
      + cp / T₀ * (Θ * planeWavePressure u n f x))
      = fun x => (-(α / (ρs + ρn) ^ 2) * P + cp / T₀ * Θ) * planeWavePressure u n f x := by
    funext x
    ring
  have hflow : ∀ (A B : ℝ) (i : Fin 3), (fun x => A * (a * n i * planeWavePressure u n f x)
      + B * (b * n i * planeWavePressure u n f x))
      = fun x => (n i * (A * a + B * b)) * planeWavePressure u n f x := by
    intro A B i
    funext x
    ring
  have hdiv : ∀ (c : ℝ) (x : Event),
      spatialDiv (fun y i => n i * c * planeWavePressure u n f y) x
        = c * deriv f (∑ i, n i * x i.succ - u * x 0) := by
    intro c x
    have h : ∀ i : Fin 3, partialDeriv i.succ (fun y => n i * c * planeWavePressure u n f y) x
        = n i ^ 2 * (c * deriv f (∑ i, n i * x i.succ - u * x 0)) := fun i => by
      rw [(partialDeriv_planeWave hf u (n i * c) x).2.2 i]
      ring
    simp only [spatialDiv, h, ← Finset.sum_mul, hn, one_mul]
  have hd := fun (A : ℝ) (x : Event) => (partialDeriv_planeWave (n := n) hf u A x).1
  unfold IsTwoFluidPlaneWave
  rw [hρ, hS]
  refine ⟨fun x _ => hd _ x, fun x _ => hd _ x, fun x _ => hd _ x, fun x _ => hd _ x,
    fun x _ => differentiableAt_pi.2 fun i => hd _ x,
    fun x _ => differentiableAt_pi.2 fun i => hd _ x, fun x _ => ?_, fun x _ => ?_,
    fun x _ i => ?_, fun x _ i => ?_⟩
  · have h : (fun (y : Event) i => ρs * (a * n i * planeWavePressure u n f y)
        + ρn * (b * n i * planeWavePressure u n f y))
        = fun y i => n i * (ρs * a + ρn * b) * planeWavePressure u n f y := by
      funext y i
      exact congrFun (hflow ρs ρn i) y
    rw [h, hdiv, (partialDeriv_planeWave hf u _ x).2.1]
    linear_combination (-deriv f (∑ i, n i * x i.succ - u * x 0)) * hmass
  · have h : (fun (y : Event) i => b * n i * planeWavePressure u n f y)
        = fun y i => n i * b * planeWavePressure u n f y := by
      funext y i
      ring
    rw [h, hdiv, (partialDeriv_planeWave hf u _ x).2.1, (partialDeriv_planeWave hf u _ x).2.1]
    linear_combination (-deriv f (∑ i, n i * x i.succ - u * x 0)) * hent
  · rw [hflow, (partialDeriv_planeWave hf u _ x).2.1, (partialDeriv_planeWave hf u _ x).2.2 i]
    linear_combination (-(n i) * deriv f (∑ i, n i * x i.succ - u * x 0)) * hmom
  · rw [(partialDeriv_planeWave hf u _ x).2.1, (partialDeriv_planeWave hf u _ x).2.2 i,
      (partialDeriv_planeWave hf u _ x).2.2 i]
    linear_combination (-(n i) * deriv f (∑ i, n i * x i.succ - u * x 0)) * hsup

/-- Conversely, a plane wave with a profile that is not constant obeys the four linear
equations. -/
theorem IsTwoFluidPlaneWave.amplitudes (h : IsTwoFluidPlaneWave ρs ρn σ ρp α cp T₀ u n f P Θ a b)
    (hn : ∑ i, n i ^ 2 = 1) (hf : Differentiable ℝ f) (hf' : ∃ z, deriv f z ≠ 0) :
    u * (ρp * P - α * Θ) = ρs * a + ρn * b ∧
      u * ((ρs + ρn) * (-(α / (ρs + ρn) ^ 2) * P + cp / T₀ * Θ) + σ * (ρp * P - α * Θ))
        = (ρs + ρn) * σ * b ∧
      u * (ρs * a + ρn * b) = P ∧ u * a = P / (ρs + ρn) - σ * Θ := by
  obtain ⟨z, hz⟩ := hf'
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra h0
    rw [not_exists] at h0
    simp [fun i => not_not.1 (h0 i)] at hn
  -- an event at which the phase is `z`
  set x : Event := Fin.cons 0 fun j => z * n j with hx
  have hz' : ∑ j : Fin 3, n j * x j.succ - u * x 0 = z := by
    simp only [hx, Fin.cons_succ, Fin.cons_zero, mul_zero, sub_zero]
    rw [show ∑ j, n j * (z * n j) = z * ∑ j, n j ^ 2 by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, hn, mul_one]
  have hρ : (fun x => ρp * (P * planeWavePressure u n f x)
      - α * (Θ * planeWavePressure u n f x))
      = fun x => (ρp * P - α * Θ) * planeWavePressure u n f x := by
    funext x
    ring
  have hS : (fun x => -(α / (ρs + ρn) ^ 2) * (P * planeWavePressure u n f x)
      + cp / T₀ * (Θ * planeWavePressure u n f x))
      = fun x => (-(α / (ρs + ρn) ^ 2) * P + cp / T₀ * Θ) * planeWavePressure u n f x := by
    funext x
    ring
  have hflow : (fun (y : Event) (i : Fin 3) => ρs * (a * n i * planeWavePressure u n f y)
      + ρn * (b * n i * planeWavePressure u n f y))
      = fun y i => n i * (ρs * a + ρn * b) * planeWavePressure u n f y := by
    funext y i
    ring
  have hb : (fun (y : Event) (i : Fin 3) => b * n i * planeWavePressure u n f y)
      = fun y i => n i * b * planeWavePressure u n f y := by
    funext y i
    ring
  have hdiv : ∀ c : ℝ, spatialDiv (fun y i => n i * c * planeWavePressure u n f y) x
      = c * deriv f z := by
    intro c
    have h : ∀ i : Fin 3, partialDeriv i.succ (fun y => n i * c * planeWavePressure u n f y) x
        = n i ^ 2 * (c * deriv f z) := fun i => by
      rw [(partialDeriv_planeWave hf u (n i * c) x).2.2 i, hz']
      ring
    simp only [spatialDiv, h, ← Finset.sum_mul, hn, one_mul]
  have hD := fun A : ℝ => (partialDeriv_planeWave (n := n) hf u A x).2
  simp only [hz'] at hD
  unfold IsTwoFluidPlaneWave at h
  rw [hρ, hS] at h
  have h1 := h.mass x trivial
  have h2 := h.entropy x trivial
  have h3 := h.momentum x trivial i
  have h4 := h.superfluid x trivial i
  have h3' : (fun y => ρs * (a * n i * planeWavePressure u n f y)
      + ρn * (b * n i * planeWavePressure u n f y))
      = fun y => (n i * (ρs * a + ρn * b)) * planeWavePressure u n f y :=
    funext fun y => congrFun (congrFun hflow y) i
  rw [hflow, hdiv, (hD _).1] at h1
  rw [hb, hdiv, (hD _).1, (hD _).1] at h2
  rw [h3', (hD _).1, (hD _).2 i] at h3
  rw [(hD _).1, (hD _).2 i, (hD _).2 i] at h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_right_cancel₀ hz (by linear_combination -h1)
  · exact mul_right_cancel₀ hz (by linear_combination -h2)
  · exact mul_right_cancel₀ (mul_ne_zero hi hz) (by linear_combination -h3)
  · exact mul_right_cancel₀ (mul_ne_zero hi hz) (by linear_combination -h4)

/-- **The dispersion relation of the two sounds**: a plane wave that is not zero exists exactly if
`(u²ρ_p - 1)(u² c_p/T - (ρ_s/ρ_n)σ²) = u⁴α²/ρ²`. -/
theorem exists_planeWave_iff (hρ : ρs + ρn ≠ 0) (hρn : ρn ≠ 0) (hu : u ≠ 0)
    (hn : ∑ i, n i ^ 2 = 1) (hf : Differentiable ℝ f) (hf' : ∃ z, deriv f z ≠ 0) :
    (∃ P Θ a b : ℝ, (P, Θ, a, b) ≠ 0 ∧ IsTwoFluidPlaneWave ρs ρn σ ρp α cp T₀ u n f P Θ a b)
      ↔ (u ^ 2 * ρp - 1) * (u ^ 2 * (cp / T₀) - ρs / ρn * σ ^ 2)
        = u ^ 4 * α ^ 2 / (ρs + ρn) ^ 2 := by
  set κ := ρs / ρn * σ ^ 2 with hκ
  set r := ρs + ρn with hr
  constructor
  · rintro ⟨P, Θ, a, b, h0, hw⟩
    obtain ⟨h1, h2, h3, h4⟩ := hw.amplitudes hn hf hf'
    rw [← hr] at h2 h4
    -- the two wave equations
    have e1 : (u ^ 2 * ρp - 1) * P = u ^ 2 * α * Θ := by
      linear_combination u * h1 + h3
    have e2 : (u ^ 2 * (cp / T₀) - κ) * Θ = u ^ 2 * α / r ^ 2 * P := by
      have h6 : ρn * (u * (b - a)) = r * σ * Θ := by
        have h7 : u * (ρn * (b - a)) = u * (ρs * a + ρn * b - r * a) := by
          rw [hr]
          ring
        have h8 : u * (r * a) = P - r * σ * Θ := by
          rw [mul_left_comm, h4]
          field_simp
        linear_combination h7 + h3 - h8
      have h9 : u * (r * (-(α / r ^ 2) * P + cp / T₀ * Θ)) = σ * ρs * (b - a) := by
        have : r * b - (ρs * a + ρn * b) = ρs * (b - a) := by
          rw [hr]
          ring
        linear_combination h2 - σ * h1 + σ * this
      have h5 : u ^ 2 * (r * (-(α / r ^ 2) * P + cp / T₀ * Θ)) * ρn = σ ^ 2 * ρs * r * Θ := by
        linear_combination u * ρn * h9 + σ * ρs * h6
      have h10 : (u ^ 2 * (cp / T₀) - κ) * Θ - u ^ 2 * α / r ^ 2 * P
          = (u ^ 2 * (r * (-(α / r ^ 2) * P + cp / T₀ * Θ)) * ρn - σ ^ 2 * ρs * r * Θ)
            / (r * ρn) := by
        rw [hκ]
        field_simp
        ring
      rw [h5, sub_self, zero_div, sub_eq_zero] at h10
      exact h10
    have hne : P ≠ 0 ∨ Θ ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have ha : a = 0 := by
        have : u * a = 0 := by rw [h4]; simp
        exact (mul_eq_zero.1 this).resolve_left hu
      have hb : b = 0 := by
        have : ρn * b = 0 := by
          rw [ha] at h1
          linear_combination -h1
        exact (mul_eq_zero.1 this).resolve_left hρn
      exact h0 (by rw [ha, hb]; rfl)
    have d1 : ((u ^ 2 * ρp - 1) * (u ^ 2 * (cp / T₀) - κ) - u ^ 4 * α ^ 2 / r ^ 2) * P = 0 := by
      linear_combination (u ^ 2 * (cp / T₀) - κ) * e1 + u ^ 2 * α * e2
    have d2 : ((u ^ 2 * ρp - 1) * (u ^ 2 * (cp / T₀) - κ) - u ^ 4 * α ^ 2 / r ^ 2) * Θ = 0 := by
      linear_combination (u ^ 2 * ρp - 1) * e2 + u ^ 2 * α / r ^ 2 * e1
    rw [← sub_eq_zero]
    rcases hne with h | h
    · exact (mul_eq_zero.1 d1).resolve_right h
    · exact (mul_eq_zero.1 d2).resolve_right h
  · intro hdet
    -- a solution of the two linear equations for `P` and `Θ`
    obtain ⟨P, Θ, hne, e1, e2⟩ : ∃ P Θ : ℝ, (P ≠ 0 ∨ Θ ≠ 0)
        ∧ (u ^ 2 * ρp - 1) * P = u ^ 2 * α * Θ
        ∧ (u ^ 2 * (cp / T₀) - κ) * Θ = u ^ 2 * α / r ^ 2 * P := by
      by_cases h1 : u ^ 2 * α ≠ 0 ∨ u ^ 2 * ρp - 1 ≠ 0
      · refine ⟨u ^ 2 * α, u ^ 2 * ρp - 1, h1, by ring, ?_⟩
        linear_combination hdet
      · rw [not_or, not_not, not_not] at h1
        have hα : α = 0 := (mul_eq_zero.1 h1.1).resolve_left (pow_ne_zero 2 hu)
        by_cases h2 : u ^ 2 * (cp / T₀) - κ = 0
        · exact ⟨0, 1, Or.inr one_ne_zero, by rw [hα]; ring, by rw [h2, hα]; ring⟩
        · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h1.2]; ring, by rw [hα]; ring⟩
    set a := (P / r - σ * Θ) / u with ha
    set b := (P / u - ρs * a) / ρn with hb
    have h3 : u * (ρs * a + ρn * b) = P := by
      rw [hb]
      field_simp
      ring
    have h4 : u * a = P / r - σ * Θ := by
      rw [ha, mul_div_cancel₀ _ hu]
    have h1 : u * (ρp * P - α * Θ) = ρs * a + ρn * b := by
      refine mul_left_cancel₀ hu ?_
      rw [h3]
      linear_combination e1
    refine ⟨P, Θ, a, b, fun h => ?_, isTwoFluidPlaneWave_of_amplitudes hn hf h1 ?_ h3 h4⟩
    · have hP : P = 0 := congrArg Prod.fst h
      have hΘ : Θ = 0 := congrArg (fun q => q.2.1) h
      exact hne.elim (· hP) (· hΘ)
    rw [← hr]
    have h6 : ρn * (u * (b - a)) = r * σ * Θ := by
      have h8 : u * (r * a) = P - r * σ * Θ := by
        rw [mul_left_comm, h4]
        field_simp
      have h7 : u * (ρn * (b - a)) = u * (ρs * a + ρn * b - r * a) := by
        rw [hr]
        ring
      linear_combination h7 + h3 - h8
    have h9 : u * (r * (-(α / r ^ 2) * P + cp / T₀ * Θ)) = σ * ρs * (b - a) := by
      refine mul_left_cancel₀ hu (mul_left_cancel₀ hρn ?_)
      have e3 : u ^ 2 * (r * (-(α / r ^ 2) * P + cp / T₀ * Θ)) * ρn
          = σ * ρs * (r * σ * Θ) := by
        rw [hκ] at e2
        field_simp at e2 ⊢
        linear_combination e2
      linear_combination e3 - σ * ρs * h6
    have : r * b - (ρs * a + ρn * b) = ρs * (b - a) := by
      rw [hr]
      ring
    linear_combination h9 + σ * h1 - σ * this

/-! ### The two speeds -/

/-- **There are two speeds of sound.** For `ρ_p > 0` and a positive heat capacity at constant
volume `c_v = c_p - Tα²/(ρ²ρ_p)` the dispersion relation has two positive solutions `u² = X`
(with multiplicity), with the given sum and product. -/
theorem exists_two_soundSpeeds {r κ cv : ℝ} (hρp : 0 < ρp) (hT : 0 < T₀) (hκ : 0 < κ)
    (hcv : 0 < cv) (hcvdef : cv = cp - T₀ * α ^ 2 / (r ^ 2 * ρp)) :
    ∃ X₁ X₂ : ℝ, 0 < X₁ ∧ 0 < X₂ ∧ X₁ + X₂ = cp / (cv * ρp) + κ * T₀ / cv
      ∧ X₁ * X₂ = κ * T₀ / (cv * ρp)
      ∧ ∀ X, (X * ρp - 1) * (X * (cp / T₀) - κ) = X ^ 2 * α ^ 2 / r ^ 2 ↔ X = X₁ ∨ X = X₂ := by
  set A := ρp * cv / T₀ with hA
  set B := ρp * κ + cp / T₀ with hB
  have hA0 : 0 < A := div_pos (mul_pos hρp hcv) hT
  have hdet : ∀ X, (X * ρp - 1) * (X * (cp / T₀) - κ) - X ^ 2 * α ^ 2 / r ^ 2
      = A * X ^ 2 - B * X + κ := by
    intro X
    have : A = ρp * (cp / T₀) - α ^ 2 / r ^ 2 := by
      rw [hA, hcvdef]
      field_simp
    rw [this, hB]
    ring
  have hcp : 0 < cp := by
    have : 0 ≤ T₀ * α ^ 2 / (r ^ 2 * ρp) :=
      div_nonneg (mul_nonneg hT.le (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hρp.le)
    linarith [hcvdef]
  have hB0 : 0 < B := add_pos (mul_pos hρp hκ) (div_pos hcp hT)
  have hdisc : 0 ≤ B ^ 2 - 4 * A * κ := by
    have h : B ^ 2 - 4 * A * κ = (ρp * κ - cp / T₀) ^ 2 + 4 * κ * (α ^ 2 / r ^ 2) := by
      have : A = ρp * (cp / T₀) - α ^ 2 / r ^ 2 := by
        rw [hA, hcvdef]
        field_simp
      rw [this, hB]
      ring
    rw [h]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  set D := √(B ^ 2 - 4 * A * κ) with hD
  have hD2 : D ^ 2 = B ^ 2 - 4 * A * κ := Real.sq_sqrt hdisc
  have hDB : D < B := by
    rw [hD, Real.sqrt_lt' hB0]
    have := mul_pos hA0 hκ
    linarith
  have hsum : (B + D) / (2 * A) + (B - D) / (2 * A) = B / A := by
    field_simp
    ring
  have hprod : (B + D) / (2 * A) * ((B - D) / (2 * A)) = κ / A := by
    field_simp
    linear_combination -hD2
  refine ⟨(B + D) / (2 * A), (B - D) / (2 * A),
    div_pos (add_pos_of_pos_of_nonneg hB0 (Real.sqrt_nonneg _)) (mul_pos two_pos hA0),
    div_pos (sub_pos.2 hDB) (mul_pos two_pos hA0), ?_, ?_, fun X => ?_⟩
  · rw [hsum, hA, hB]
    have := hρp.ne'
    have := hT.ne'
    have := hcv.ne'
    field_simp
    ring
  · rw [hprod, hA]
    field_simp
  · have h : A * X ^ 2 - B * X + κ = A * ((X - (B + D) / (2 * A)) * (X - (B - D) / (2 * A))) := by
      have h1 : A * ((X - (B + D) / (2 * A)) * (X - (B - D) / (2 * A)))
          = A * X ^ 2 - A * ((B + D) / (2 * A) + (B - D) / (2 * A)) * X
            + A * ((B + D) / (2 * A) * ((B - D) / (2 * A))) := by ring
      rw [h1, hsum, hprod, mul_div_cancel₀ _ hA0.ne', mul_div_cancel₀ _ hA0.ne']
    rw [← sub_eq_zero, hdet, h, mul_eq_zero, or_iff_right hA0.ne', mul_eq_zero, sub_eq_zero,
      sub_eq_zero]

/-- **First sound** (`α = 0`, `u² = 1/ρ_p`): a wave of the pressure at constant temperature in
which the two fluids move together. -/
theorem firstSound (hρ : ρs + ρn ≠ 0) (hu : u ≠ 0) (huρ : u ^ 2 * ρp = 1)
    (hn : ∑ i, n i ^ 2 = 1) (hf : Differentiable ℝ f) (P : ℝ) :
    IsTwoFluidPlaneWave ρs ρn σ ρp 0 cp T₀ u n f P 0 (P / (u * (ρs + ρn)))
      (P / (u * (ρs + ρn))) := by
  have h : u * (ρp * P) = P / u := by
    field_simp
    linear_combination P * huρ
  refine isTwoFluidPlaneWave_of_amplitudes hn hf ?_ ?_ ?_ ?_
  · rw [zero_mul, sub_zero, h, ← add_mul]
    field_simp
  · rw [zero_div, neg_zero, zero_mul, zero_mul, mul_zero, zero_add, mul_zero, zero_add, sub_zero,
      mul_left_comm, h]
    field_simp
  · rw [← add_mul]
    field_simp
  · rw [mul_zero, sub_zero]
    field_simp

/-- **Second sound** (`α = 0`, `u² = (ρ_s/ρ_n) σ² T/c_p`): a wave of the temperature at constant
pressure, without a flow of mass, `ρ_s v_s + ρ_n v_n = 0`. -/
theorem secondSound (hρn : ρn ≠ 0) (hu : u ≠ 0)
    (huκ : u ^ 2 * (cp / T₀) = ρs / ρn * σ ^ 2) (hn : ∑ i, n i ^ 2 = 1)
    (hf : Differentiable ℝ f) (Θ : ℝ) :
    IsTwoFluidPlaneWave ρs ρn σ ρp 0 cp T₀ u n f 0 Θ (-(σ * Θ) / u)
      (ρs * σ * Θ / (ρn * u)) := by
  have hj : ρs * (-(σ * Θ) / u) + ρn * (ρs * σ * Θ / (ρn * u)) = 0 := by
    field_simp
    ring
  refine isTwoFluidPlaneWave_of_amplitudes hn hf ?_ ?_ ?_ ?_
  · rw [hj]
    ring
  · simp only [zero_div, neg_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    have h : u ^ 2 * (cp / T₀) * ρn = ρs * σ ^ 2 := by
      rw [huκ]
      field_simp
    refine mul_left_cancel₀ (mul_ne_zero hu hρn) ?_
    have e : ρn * u * ((ρs + ρn) * σ * (ρs * σ * Θ / (ρn * u))) = (ρs + ρn) * σ * (ρs * σ * Θ) := by
      field_simp
    rw [mul_comm u ρn, e]
    linear_combination (ρs + ρn) * Θ * h
  · rw [hj, mul_zero]
  · rw [zero_div, zero_sub]
    field_simp

end PhysicsMath.CondensedMatter.Superfluidity
