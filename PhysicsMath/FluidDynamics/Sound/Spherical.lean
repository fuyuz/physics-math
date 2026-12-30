module

public import PhysicsMath.FluidDynamics.Sound.Acoustics
public import PhysicsMath.Mathematics.SphericalWave
public import PhysicsMath.Mathematics.WaveFields

/-!
# Spherical waves of sound

The potential `φ = F(ct - r)/r` gives an outgoing spherical wave with the pressure
`-ρ₀cF'(ct - r)/r`: it falls as `1/r`. The flux of energy through the sphere of radius `r` is
`r² p v_r = (r p)²/(ρ₀c) + ρ₀c F F'/r`, so far away the intensity is `p²/(ρ₀c)` and falls as
`1/r²`.

## Physical assumptions
The linear equations of sound (`Acoustics.lean`), an **approximation** for small disturbances. The
centre `r = 0`, where a source has to be, is left out.

## Main definitions
- `sphericalPotential c F`, `sphericalPressure ρ₀ c F`, `sphericalVelocity c F`
- `offCentre`: the events away from `r = 0`

## Main results
- `wave_sphericalPotential`, `solvesAcousticsOn_spherical`
- `sphericalPressure_eq`: the pressure is `-ρ₀cF'(ct - r)/r`
- `radialVelocity_spherical`: `v_r = -(F'/r + F/r²)`
- `spherical_intensity`, `tendsto_spherical_intensity`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §70
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics Filter
open scoped Topology ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- The velocity potential `F(ct - r)/r` of an outgoing spherical wave. -/
noncomputable def sphericalPotential (c : ℝ) (F : ℝ → ℝ) : ScalarField :=
  fun x => F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ)) / radius (Fin.tail x : Fin 3 → ℝ)

/-- The pressure `-ρ₀ ∂_t φ` of the spherical wave. -/
noncomputable def sphericalPressure (ρ₀ c : ℝ) (F : ℝ → ℝ) : ScalarField :=
  fun x => -ρ₀ * partialDeriv 0 (sphericalPotential c F) x

/-- The velocity `∇φ` of the spherical wave. -/
noncomputable def sphericalVelocity (c : ℝ) (F : ℝ → ℝ) : VectorField :=
  fun x i => partialDeriv i.succ (sphericalPotential c F) x

/-- The events away from the centre `r = 0`. -/
def offCentre : Set Event := {x | (Fin.tail x : Fin 3 → ℝ) ≠ 0}

theorem isOpen_offCentre : IsOpen offCentre :=
  isOpen_ne_fun continuous_tail continuous_const

variable {c : ℝ} {F : ℝ → ℝ} {x : Event}

private theorem tail_scale (c : ℝ) (x : Event) :
    (Fin.tail ((Fin.cons c 1 : Fin 4 → ℝ) * x) : Fin 3 → ℝ) = Fin.tail x := by
  funext i
  simp [Fin.tail]

private theorem sphericalPotential_eq (c : ℝ) (F : ℝ → ℝ) :
    sphericalPotential c F = fun x => sphericalWave F ((Fin.cons c 1 : Fin 4 → ℝ) * x) := by
  funext x
  simp [sphericalPotential, sphericalWave, tail_scale]

/-- A spherical wave is as smooth as its form, away from the centre. -/
theorem contDiffOn_sphericalPotential {n : ℕ∞ω} (hF : ContDiff ℝ n F) :
    ContDiffOn ℝ n (sphericalPotential c F) offCentre := by
  intro x hx
  rw [sphericalPotential_eq]
  have h : (Fin.tail ((Fin.cons c 1 : Fin 4 → ℝ) * x) : Fin 3 → ℝ) ≠ 0 := by rwa [tail_scale]
  exact ((contDiffAt_sphericalWave hF h).comp x
    (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt

/-- **A spherical wave solves the wave equation** `∂_t² φ = c² Δφ` away from its centre. -/
theorem wave_sphericalPotential (hF : ContDiff ℝ 2 F) (hx : x ∈ offCentre) :
    partialDeriv 0 (partialDeriv 0 (sphericalPotential c F)) x
      = c ^ 2 * spatialLaplacian (sphericalPotential c F) x := by
  set y : Event := (Fin.cons c 1 : Fin 4 → ℝ) * x with hy
  have h : (Fin.tail y : Fin 3 → ℝ) ≠ 0 := by rwa [hy, tail_scale]
  have hg := contDiffAt_sphericalWave hF h
  have h0 := wave_sphericalWave hF h
  rw [spatialLaplacian, sphericalPotential_eq,
    partialDeriv_partialDeriv_comp_mul _ _ (g := sphericalWave F) hg]
  simp only [fun i : Fin 3 => partialDeriv_partialDeriv_comp_mul (g := sphericalWave F)
    (Fin.cons c 1 : Fin 4 → ℝ) i.succ hg, ← hy, Fin.cons_zero, Fin.cons_succ, Pi.one_apply,
    one_pow, one_mul]
  rw [sub_eq_zero.1 h0]

/-- **Spherical waves of sound** of any form solve the linear equations away from the centre. -/
theorem solvesAcousticsOn_spherical (ρ₀ c : ℝ) (hF : ContDiff ℝ 2 F) :
    SolvesAcousticsOn ρ₀ c offCentre (sphericalPressure ρ₀ c F) (sphericalVelocity c F) :=
  solvesAcousticsOn_of_potential ρ₀ isOpen_offCentre (contDiffOn_sphericalPotential hF)
    fun _ hx => wave_sphericalPotential hF hx

/-- The pressure is `-ρ₀cF'(ct - r)/r`: at a fixed phase it falls as `1/r`. -/
theorem sphericalPressure_eq (ρ₀ c : ℝ) (hF : ContDiff ℝ 1 F) (hx : x ∈ offCentre) :
    sphericalPressure ρ₀ c F x
      = -ρ₀ * c * deriv F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ))
        / radius (Fin.tail x : Fin 3 → ℝ) := by
  have h : (Fin.tail ((Fin.cons c 1 : Fin 4 → ℝ) * x) : Fin 3 → ℝ) ≠ 0 := by rwa [tail_scale]
  rw [sphericalPressure, sphericalPotential_eq, partialDeriv_comp_mul _ _
    ((contDiffAt_sphericalWave hF h).differentiableAt one_ne_zero),
    partialDeriv_zero_sphericalWave hF h, sphericalWave, tail_scale]
  simp only [Fin.cons_zero, Pi.mul_apply]
  ring

/-- The velocity is radial: `v_i = -x_i (F'/r² + F/r³)`. -/
theorem sphericalVelocity_eq (c : ℝ) (hF : ContDiff ℝ 1 F) (hx : x ∈ offCentre) (i : Fin 3) :
    sphericalVelocity c F x i
      = -(x i.succ
        * (deriv F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 2
          + F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 3)) := by
  have h : (Fin.tail ((Fin.cons c 1 : Fin 4 → ℝ) * x) : Fin 3 → ℝ) ≠ 0 := by rwa [tail_scale]
  rw [sphericalVelocity, sphericalPotential_eq, partialDeriv_comp_mul _ _
    ((contDiffAt_sphericalWave hF h).differentiableAt one_ne_zero),
    partialDeriv_succ_sphericalWave hF h, tail_scale]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.mul_apply, Pi.one_apply, one_mul]

/-- The radial velocity `v_r = -(F'/r + F/r²)`. -/
theorem radialVelocity_spherical (c : ℝ) (hF : ContDiff ℝ 1 F) (hx : x ∈ offCentre) :
    ∑ i : Fin 3, x i.succ / radius (Fin.tail x : Fin 3 → ℝ) * sphericalVelocity c F x i
      = -(deriv F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ)
          + F (c * x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 2) := by
  have hr : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have hsq : ∑ i : Fin 3, x i.succ ^ 2 = radius (Fin.tail x : Fin 3 → ℝ) ^ 2 := by
    rw [radius_sq, radiusSq]
    rfl
  set r := radius (Fin.tail x : Fin 3 → ℝ)
  set s := c * x 0 - r
  have e : ∀ i : Fin 3, x i.succ / r * sphericalVelocity c F x i
      = x i.succ ^ 2 * (-(deriv F s / r ^ 3 + F s / r ^ 4)) := fun i => by
    rw [sphericalVelocity_eq c hF hx]
    ring
  simp only [e, ← Finset.sum_mul, hsq]
  field_simp

/-- **The flux of energy** through the sphere of radius `r`:
`r² p v_r = (r p)²/(ρ₀c) + ρ₀c F F'/r`. -/
theorem spherical_intensity {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) (hc : c ≠ 0) (hF : ContDiff ℝ 1 F)
    (hx : x ∈ offCentre) :
    let r := radius (Fin.tail x : Fin 3 → ℝ)
    let p := sphericalPressure ρ₀ c F x
    let vr := ∑ i : Fin 3, x i.succ / r * sphericalVelocity c F x i
    r ^ 2 * (p * vr) = (r * p) ^ 2 / (ρ₀ * c)
      + ρ₀ * c * F (c * x 0 - r) * deriv F (c * x 0 - r) / r := by
  intro r p vr
  have hr : r ≠ 0 := (radius_pos hx).ne'
  simp only [vr, p, r, radialVelocity_spherical c hF hx, sphericalPressure_eq ρ₀ c hF hx]
  change radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 at hr
  field_simp

/-- **Far away** the flux through the sphere, at a fixed phase `s = ct - r`, tends to
`ρ₀ c F'(s)²`, the value of a plane wave on the area `r²`: the intensity falls as `1/r²`. -/
theorem tendsto_spherical_intensity (ρ₀ c s : ℝ) (F : ℝ → ℝ) :
    Tendsto (fun r => r ^ 2 * ((-ρ₀ * c * deriv F s / r) * -(deriv F s / r + F s / r ^ 2)))
      atTop (𝓝 (ρ₀ * c * deriv F s ^ 2)) := by
  have h : Tendsto (fun r : ℝ => ρ₀ * c * deriv F s ^ 2 + ρ₀ * c * F s * deriv F s * r⁻¹)
      atTop (𝓝 (ρ₀ * c * deriv F s ^ 2 + ρ₀ * c * F s * deriv F s * 0)) :=
    (tendsto_inv_atTop_zero.const_mul _).const_add _
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with r hr
  field_simp

end PhysicsMath.FluidDynamics.Sound
