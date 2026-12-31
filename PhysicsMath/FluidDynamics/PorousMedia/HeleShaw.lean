module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The cell of Hele-Shaw and the law of Darcy

Between two plates at the small distance `b` a pressure gradient drives the flow
`v = -(x₃ (b - x₃)/2μ) ∇p`. For a uniform gradient along the plates it solves the equations of
Navier and Stokes exactly, and its mean over the gap is `-(b²/12μ) ∇p`: the law of Darcy of a
porous medium, with the permeability `b²/12`. For a flow that obeys Darcy's law and is
incompressible the pressure is harmonic.

## Physical assumptions
The equations describe a system; they are not postulates.
- The stress of a Newtonian fluid, a constant density and no body force; the plates enter only
  through the condition that the fluid is at rest there.
- `IsDarcyFlow`: the law of Darcy `u = -M ∇p` with a constant mobility `M` for the mean velocity,
  and incompressibility. For a pressure gradient that varies slowly along the cell this is an
  approximation, which is not derived here; so it is for a porous medium.

## Main definitions
- `gapVelocity`, `gapPressure`, `IsDarcyFlow`

## Main results
- `solvesNavierStokes_gap`, `gapVelocity_wall`
- `mean_gapVelocity`: `-(b²/12μ) ∇p`
- `IsDarcyFlow.isHarmonicOn_pressure`

## References
- H. S. Hele-Shaw, *Flow of Water*, Nature **58**, 520 (1898)
-/

@[expose] public section

open MeasureTheory intervalIntegral PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.FluidDynamics.PorousMedia

/-- The flow between the plates `x₃ = 0` and `x₃ = b` that the uniform pressure gradient
`(g₁, g₂, 0)` drives: `v = -(x₃ (b - x₃)/2μ) ∇p`. -/
noncomputable def gapVelocity (μ b g₁ g₂ : ℝ) : VectorField := fun x =>
  ![-(g₁ / (2 * μ)) * (x 3 * (b - x 3)), -(g₂ / (2 * μ)) * (x 3 * (b - x 3)), 0]

/-- The pressure `p₀ + g₁ x₁ + g₂ x₂`. -/
def gapPressure (p₀ g₁ g₂ : ℝ) : ScalarField := fun x => p₀ + g₁ * x 1 + g₂ * x 2

private def profile (b c : ℝ) : ScalarField := fun x => c * (x 3 * (b - x 3))

private theorem contDiff_profile (b c : ℝ) : ContDiff ℝ 2 (profile b c) := by
  have h : ContDiff ℝ 2 fun x : Event => x 3 := contDiff_pi.1 contDiff_id (3 : Fin 4)
  exact contDiff_const.mul (h.mul (contDiff_const.sub h))

private theorem partialDeriv_profile (b c : ℝ) (κ : Fin 4) :
    partialDeriv κ (profile b c)
      = fun x => c * (b - 2 * x 3) * (Pi.single κ 1 : Event) 3 := by
  funext x
  have h := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x
  have h' := (h.fun_mul (h.const_sub b)).const_mul c
  rw [partialDeriv, show profile b c = fun y : Event => c * (y 3 * (b - y 3)) from rfl,
    h'.fderiv]
  simp
  ring

private theorem laplacian_profile (b c : ℝ) (x : Event) :
    spatialLaplacian (profile b c) x = -(2 * c) := by
  have h : ∀ κ : Fin 4, partialDeriv κ (partialDeriv κ (profile b c)) x
      = -(2 * c) * (Pi.single κ 1 : Event) 3 ^ 2 := by
    intro κ
    have hd := ((((hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).const_mul 2).const_sub b).const_mul
      c).mul_const ((Pi.single κ 1 : Event) 3)
    rw [partialDeriv_profile, partialDeriv, hd.fderiv]
    simp
    ring
  simp only [spatialLaplacian, h, Fin.sum_univ_three]
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  simp [e1, e2, e3]

private theorem gapVelocity_components (μ b g₁ g₂ : ℝ) :
    (fun y => gapVelocity μ b g₁ g₂ y 0) = profile b (-(g₁ / (2 * μ))) ∧
      (fun y => gapVelocity μ b g₁ g₂ y 1) = profile b (-(g₂ / (2 * μ))) ∧
      (fun y => gapVelocity μ b g₁ g₂ y 2) = profile b 0 := by
  refine ⟨rfl, rfl, funext fun y => ?_⟩
  simp [gapVelocity, profile]

/-- **The flow in the gap** solves the Navier–Stokes equation with a uniform pressure
gradient. -/
theorem solvesNavierStokes_gap {μ : ℝ} (hμ : μ ≠ 0) (lam ρ₀ p₀ b g₁ g₂ : ℝ) :
    SolvesNavierStokes lam μ (fun _ => ρ₀) (gapVelocity μ b g₁ g₂) (gapPressure p₀ g₁ g₂) 0 := by
  obtain ⟨c0, c1, c2⟩ := gapVelocity_components μ b g₁ g₂
  have hv : ContDiff ℝ 2 (gapVelocity μ b g₁ g₂) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact c0 ▸ contDiff_profile b _
    · exact c1 ▸ contDiff_profile b _
    · exact c2 ▸ contDiff_profile b _
  have h : ∀ κ : Fin 4, ContDiff ℝ 1 fun x : Event => x κ := contDiff_pi.1 contDiff_id
  have hp : ContDiff ℝ 1 (gapPressure p₀ g₁ g₂) :=
    (contDiff_const.add (contDiff_const.mul (h 1))).add (contDiff_const.mul (h 2))
  refine ⟨hv, hp, fun x i => ?_⟩
  have hgrad : ∀ j : Fin 3, partialDeriv j.succ (gapPressure p₀ g₁ g₂) x
      = g₁ * (Pi.single j.succ 1 : Event) 1 + g₂ * (Pi.single j.succ 1 : Event) 2 := by
    intro j
    have hd := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).const_mul g₁).const_add p₀).fun_add
      ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).const_mul g₂)
    rw [partialDeriv, show gapPressure p₀ g₁ g₂ = fun y : Event => p₀ + g₁ * y 1 + g₂ * y 2
      from rfl, hd.fderiv]
    simp
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  have w : gapVelocity μ b g₁ g₂ x 2 = 0 := by simp [gapVelocity]
  have adv : ∀ c, materialDeriv (gapVelocity μ b g₁ g₂) (profile b c) x = 0 := by
    intro c
    simp [materialDeriv, partialDeriv_profile, Fin.sum_univ_three, e1, e2, e3, w]
  have hdiv : spatialDiv (gapVelocity μ b g₁ g₂) = fun _ => 0 := by
    funext y
    simp [spatialDiv, Fin.sum_univ_three, e1, e2, e3, c0, c1, c2, partialDeriv_profile]
  rw [hgrad, hdiv, partialDeriv_const]
  fin_cases i
  · simp only [Fin.zero_eta, c0, adv, laplacian_profile, e1]
    simp
    field_simp
    ring
  · simp only [Fin.mk_one, c1, adv, laplacian_profile, e2]
    simp
    field_simp
    ring
  · simp only [Fin.reduceFinMk, c2, adv, laplacian_profile, e3]
    simp

/-- The fluid is at rest on both plates. -/
theorem gapVelocity_wall (μ b g₁ g₂ : ℝ) (x : Event) (hx : x 3 = 0 ∨ x 3 = b) :
    gapVelocity μ b g₁ g₂ x = 0 := by
  have h : x 3 * (b - x 3) = 0 := by rcases hx with h | h <;> simp [h]
  funext i
  fin_cases i <;> simp [gapVelocity, h]

/-- **The mean velocity over the gap** is `-(b²/12μ) ∇p`: the law of Darcy. -/
theorem mean_gapVelocity {b : ℝ} (hb : b ≠ 0) (μ g₁ g₂ t x y : ℝ) (i : Fin 3) :
    b⁻¹ * ∫ z in (0 : ℝ)..b, gapVelocity μ b g₁ g₂ (event t ![x, y, z]) i
      = -(b ^ 2 / (12 * μ)) * ![g₁, g₂, 0] i := by
  have poly : ∫ z in (0 : ℝ)..b, z * (b - z) = b ^ 3 / 6 := by
    have e : (fun z : ℝ => z * (b - z)) = fun z => b * z - z ^ 2 := by
      funext z
      ring
    rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    · push_cast
      ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_id.pow 2).intervalIntegrable _ _
  have h3 : ∀ z : ℝ, event t ![x, y, z] 3 = z := fun z => rfl
  have comp : ∀ z : ℝ, gapVelocity μ b g₁ g₂ (event t ![x, y, z]) i
      = -(![g₁, g₂, 0] i / (2 * μ)) * (z * (b - z)) := by
    intro z
    fin_cases i <;> simp [gapVelocity, h3]
  simp only [comp, intervalIntegral.integral_const_mul, poly]
  field_simp
  ring

/-- A flow in a porous medium, or in a narrow gap, in the region `S` of the plane: the velocity
is `-M ∇p` (Darcy's law) and has no divergence. -/
structure IsDarcyFlow (M : ℝ) (u : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : (Fin 2 → ℝ) → ℝ)
    (S : Set (Fin 2 → ℝ)) : Prop where
  isOpen : IsOpen S
  contDiffOn_pressure : ContDiffOn ℝ 2 p S
  darcy : ∀ x ∈ S, ∀ i, u x i = -M * partialDeriv i p x
  div_free : ∀ x ∈ S, ∑ i, partialDeriv i (fun y => u y i) x = 0

/-- **The pressure is harmonic.** -/
theorem IsDarcyFlow.isHarmonicOn_pressure {M : ℝ} {u : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {p : (Fin 2 → ℝ) → ℝ} {S : Set (Fin 2 → ℝ)} (h : IsDarcyFlow M u p S) (hM : M ≠ 0) :
    IsHarmonicOn p S := by
  refine ⟨h.contDiffOn_pressure, fun x hx => ?_⟩
  have hu : ∀ i, partialDeriv i (fun y => u y i) x
      = -M * partialDeriv i (partialDeriv i p) x := by
    intro i
    have e : (fun y => u y i) =ᶠ[nhds x] fun y => -M * partialDeriv i p y :=
      Filter.eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => h.darcy y hy i
    have d : DifferentiableAt ℝ (partialDeriv i p) x :=
      differentiableAt_partialDeriv_of_contDiffAt
        (h.contDiffOn_pressure.contDiffAt (h.isOpen.mem_nhds hx)) i
    rw [partialDeriv, e.fderiv_eq]
    exact partialDeriv_const_mul _ d
  have key := h.div_free x hx
  simp only [hu, ← Finset.mul_sum] at key
  exact (mul_eq_zero.1 key).resolve_left (neg_ne_zero.2 hM)

end PhysicsMath.FluidDynamics.PorousMedia
