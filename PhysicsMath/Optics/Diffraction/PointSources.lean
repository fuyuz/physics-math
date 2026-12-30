module

public import PhysicsMath.Mathematics.FarField
public import PhysicsMath.Optics.Diffraction.Helmholtz

/-!
# Point sources and their pattern far away

A finite set of point sources at `y_j` with amplitudes `c_j` gives the field
`∑ c_j e^{ik|x - y_j|}/|x - y_j|`. It solves the Helmholtz equation away from the sources, and far
away in the direction `s` it is the spherical wave `e^{ikR}/R` times `∑ c_j e^{-ik s·y_j}`.

## Physical assumptions
Those of `Helmholtz.lean`. The sources radiate coherently, with given amplitudes.

## Main results
- `isHelmholtzOn_pointSources`
- `tendsto_farField_pointSources`: **the pattern far away**

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics Filter
open scoped Topology Matrix

namespace PhysicsMath.Optics.Diffraction

variable {ι : Type*} [Fintype ι]

/-- The field of point sources at `y j` with amplitudes `c j`. -/
noncomputable def pointSources (k : ℝ) (y : ι → Fin 3 → ℝ) (c : ι → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j, c j * pointWave k (x - y j)

/-- The far-field amplitude `∑ c_j e^{-ik s·y_j}` in the direction `s`. -/
noncomputable def sourcesAmplitude (k : ℝ) (y : ι → Fin 3 → ℝ) (c : ι → ℂ) (s : Fin 3 → ℝ) : ℂ :=
  ∑ j, c j * exp (-(I * k * (s ⬝ᵥ y j : ℝ)))

/-- The field of point sources solves the Helmholtz equation away from them. -/
theorem isHelmholtzOn_pointSources (k : ℝ) (y : ι → Fin 3 → ℝ) (c : ι → ℂ) :
    IsHelmholtzOn k (pointSources k y c) {x | ∀ j, x ≠ y j} :=
  IsHelmholtzOn.sum fun j _ => (((isHelmholtzOn_pointWave k).comp_sub (y j)).mono
    (t := {x | ∀ j, x ≠ y j}) fun _ hx => sub_ne_zero.2 (hx j)).const_mul (c j)

/-- Far away, `R e^{-ikR}` times the wave of a point source at `y` tends to `e^{-ik s·y}`. -/
theorem tendsto_farField_pointWave (k : ℝ) {s : Fin 3 → ℝ} (hs : radius s = 1) (y : Fin 3 → ℝ) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R)) * pointWave k (R • s - y)) atTop
      (𝓝 (exp (-(I * k * (s ⬝ᵥ y : ℝ))))) := by
  have h1 : Tendsto (fun R : ℝ => (((radius (R • s - y) / R)⁻¹ : ℝ) : ℂ)
      * exp (I * k * ((radius (R • s - y) - R : ℝ) : ℂ))) atTop
      (𝓝 (((1⁻¹ : ℝ) : ℂ) * exp (I * k * ((-(s ⬝ᵥ y) : ℝ) : ℂ)))) := by
    refine Tendsto.mul ?_ ?_
    · exact (continuous_ofReal.tendsto _).comp
        ((tendsto_radius_smul_sub_div hs y).inv₀ one_ne_zero)
    · exact ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).tendsto _).comp
        (tendsto_radius_smul_sub_sub hs y)
  have e : ((1⁻¹ : ℝ) : ℂ) * exp (I * k * ((-(s ⬝ᵥ y) : ℝ) : ℂ))
      = exp (-(I * k * (s ⬝ᵥ y : ℝ))) := by
    rw [inv_one, ofReal_one, one_mul, ofReal_neg, mul_neg]
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h : exp (I * k * ((radius (R • s - y) - R : ℝ) : ℂ))
      = exp (-(I * k * R)) * exp (I * k * radius (R • s - y)) := by
    rw [← exp_add]
    push_cast
    ring_nf
  rw [h, pointWave, inv_div, ofReal_div]
  ring

/-- **The pattern of point sources far away**: `R e^{-ikR} U(Rs) → ∑ c_j e^{-ik s·y_j}`. -/
theorem tendsto_farField_pointSources (k : ℝ) (y : ι → Fin 3 → ℝ) (c : ι → ℂ) {s : Fin 3 → ℝ}
    (hs : radius s = 1) :
    Tendsto (fun R : ℝ => R * exp (-(I * k * R)) * pointSources k y c (R • s)) atTop
      (𝓝 (sourcesAmplitude k y c s)) := by
  have h := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
    (tendsto_farField_pointWave k hs (y j)).const_mul (c j)
  refine h.congr fun R => ?_
  rw [pointSources, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end PhysicsMath.Optics.Diffraction
