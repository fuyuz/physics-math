module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Mathematics.CubicMean

/-!
# Spherical stars

A spherical star is described by its radius `R`, its density `ρ(r)` and its pressure `P(r)`. The
mass inside the radius `r` is `m(r) = ∫₀^r 4π s² ρ(s) ds`, and in equilibrium the pressure
carries the weight, `P' = -G m ρ/r²`. That this is the momentum balance of an ideal fluid at rest
in the gravitational field of its own mass is shown in `Hydrostatics.lean`.

The density and the pressure are continuous on `[0, R]`. Continuity of the density makes `m`
differentiable, so that the equations hold at every radius; it may be positive at the surface, as
for a star of constant density.

## Inputs
The density and the pressure. No equation of state is assumed here.

## Main definitions
- `Star`, `Star.mass`, `Star.totalMass`
- `Star.IsInEquilibrium G`: hydrostatic equilibrium

## Main results
- `Star.antitoneOn_pressure`, `Star.pressure_nonneg`: the pressure falls outwards
- `Star.mass_ge_of_antitoneOn`: if the density does not increase outwards, `m(r) ≥ M r³/R³`

## Not covered
- Jumps of the density inside the star.
- Rotation, magnetic fields and the existence of solutions. The transport of heat by radiation is
  treated in `EddingtonModel.lean`.

## References
- S. Chandrasekhar, *An Introduction to the Study of Stellar Structure*, ch. III
-/

@[expose] public section

open Set MeasureTheory PhysicsMath.Mathematics
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

/-- A spherical star. -/
structure Star where
  /-- The radius of the surface. -/
  R : ℝ
  R_pos : 0 < R
  /-- The mass density `ρ(r)` at the distance `r` from the centre. -/
  density : ℝ → ℝ
  /-- The pressure `P(r)`. -/
  pressure : ℝ → ℝ
  continuousOn_density : ContinuousOn density (Icc 0 R)
  density_nonneg : ∀ r ∈ Icc 0 R, 0 ≤ density r
  continuousOn_pressure : ContinuousOn pressure (Icc 0 R)
  /-- The pressure vanishes at the surface. -/
  pressure_surface : pressure R = 0

namespace Star

variable (s : Star) {G r : ℝ}

/-- The mass `m(r) = ∫₀^r 4π s² ρ(s) ds` inside the radius `r`. -/
noncomputable def mass (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, 4 * π * t ^ 2 * s.density t

/-- The mass `M = m(R)` of the star. -/
noncomputable def totalMass : ℝ := s.mass s.R

/-- **Hydrostatic equilibrium**: `P' = -G m ρ/r²` inside the star. -/
def IsInEquilibrium (G : ℝ) : Prop :=
  ∀ r ∈ Ioo 0 s.R, HasDerivAt s.pressure (-(G * s.mass r * s.density r / r ^ 2)) r

theorem mass_eq (r : ℝ) : s.mass r = 4 * π * ∫ t in (0 : ℝ)..r, t ^ 2 * s.density t := by
  rw [mass, ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

@[simp]
theorem mass_zero : s.mass 0 = 0 := intervalIntegral.integral_same

theorem hasDerivAt_mass (hr : r ∈ Ioo 0 s.R) :
    HasDerivAt s.mass (4 * π * r ^ 2 * s.density r) r := by
  rw [funext s.mass_eq, mul_assoc]
  exact (hasDerivAt_integral_sq_mul s.continuousOn_density hr).const_mul _

theorem continuousOn_mass : ContinuousOn s.mass (Icc 0 s.R) := by
  rw [funext s.mass_eq]
  exact continuousOn_const.mul (continuousOn_integral_sq_mul s.continuousOn_density s.R_pos.le)

theorem mass_nonneg (hr : r ∈ Icc 0 s.R) : 0 ≤ s.mass r := by
  refine intervalIntegral.integral_nonneg hr.1 fun t ht => ?_
  have := s.density_nonneg t ⟨ht.1, ht.2.trans hr.2⟩
  positivity

theorem totalMass_nonneg : 0 ≤ s.totalMass := s.mass_nonneg (right_mem_Icc.2 s.R_pos.le)

theorem monotoneOn_mass : MonotoneOn s.mass (Icc 0 s.R) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) s.continuousOn_mass
    (f' := fun r => 4 * π * r ^ 2 * s.density r) (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Icc] at hr ⊢
    exact (s.hasDerivAt_mass hr).hasDerivWithinAt
  · rw [interior_Icc] at hr
    have := s.density_nonneg r (Ioo_subset_Icc_self hr)
    positivity

/-- `m(r) ≤ B r³` for some `B`: the density is bounded. -/
theorem exists_mass_le : ∃ B : ℝ, ∀ r ∈ Icc 0 s.R, s.mass r ≤ B * r ^ 3 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn s.continuousOn_density
  refine ⟨4 * π * C / 3, fun r hr => ?_⟩
  have h : ∫ t in (0 : ℝ)..r, t ^ 2 * s.density t ≤ ∫ t in (0 : ℝ)..r, t ^ 2 * C :=
    intervalIntegral.integral_mono_on hr.1
      (intervalIntegrable_sq_mul s.continuousOn_density hr)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht =>
        mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hC t ⟨ht.1, ht.2.trans hr.2⟩)) (sq_nonneg t)
  rw [intervalIntegral.integral_mul_const, integral_pow] at h
  rw [s.mass_eq]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  push_cast
  ring

/-! ### A density that does not increase outwards -/

/-- The mass is at least that of a ball with the density at its surface. -/
theorem le_mass_of_antitoneOn (ha : AntitoneOn s.density (Icc 0 s.R)) (hr : r ∈ Icc 0 s.R) :
    4 * π / 3 * s.density r * r ^ 3 ≤ s.mass r := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_integral_sq_mul s.continuousOn_density ha hr) (by positivity : (0 : ℝ) ≤ 4 * π)
  rw [s.mass_eq]
  linear_combination h

/-- The mass is at most that of a ball with the central density. -/
theorem mass_le_of_antitoneOn (ha : AntitoneOn s.density (Icc 0 s.R)) (hr : r ∈ Icc 0 s.R) :
    s.mass r ≤ 4 * π / 3 * s.density 0 * r ^ 3 := by
  have h := mul_le_mul_of_nonneg_left
    (integral_sq_mul_le s.continuousOn_density ha hr) (by positivity : (0 : ℝ) ≤ 4 * π)
  rw [s.mass_eq]
  linear_combination h

/-- If the density does not increase outwards, neither does the mean density:
`m(r) ≥ M r³/R³`. -/
theorem mass_ge_of_antitoneOn (ha : AntitoneOn s.density (Icc 0 s.R)) (hr : r ∈ Icc 0 s.R) :
    s.totalMass * r ^ 3 / s.R ^ 3 ≤ s.mass r := by
  rcases hr.1.eq_or_lt with h0 | h0
  · simp [← h0]
  have h := antitoneOn_integral_sq_mul_div_cube s.continuousOn_density ha ⟨h0, hr.2⟩
    ⟨s.R_pos, le_rfl⟩ hr.2
  have hR := pow_pos s.R_pos 3
  rw [div_le_div_iff₀ hR (pow_pos h0 3)] at h
  rw [div_le_iff₀ hR, totalMass, s.mass_eq, s.mass_eq]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * π)
  linear_combination this

/-- A star with matter at the centre and a density that does not increase outwards has mass inside
every sphere. -/
theorem mass_pos_of_antitoneOn (ha : AntitoneOn s.density (Icc 0 s.R)) (h0 : 0 < s.density 0)
    (hr : r ∈ Ioc 0 s.R) : 0 < s.mass r := by
  have h00 : (0 : ℝ) ∈ Icc 0 s.R := left_mem_Icc.2 s.R_pos.le
  have hcont : ContinuousWithinAt s.density (Icc 0 s.R) 0 := s.continuousOn_density 0 h00
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (Ioi_mem_nhds h0))
  set t := min r (δ / 2) with ht
  have ht0 : 0 < t := lt_min hr.1 (half_pos hδ)
  have htR : t ∈ Icc 0 s.R := ⟨ht0.le, (min_le_left _ _).trans hr.2⟩
  have hρt : 0 < s.density t := hball ⟨by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht0]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ), htR⟩
  refine lt_of_lt_of_le ?_ ((s.le_mass_of_antitoneOn ha htR).trans
    (s.monotoneOn_mass htR (Ioc_subset_Icc_self hr) (min_le_left _ _)))
  positivity

/-! ### The pressure -/

/-- In equilibrium the pressure does not increase outwards. -/
theorem antitoneOn_pressure (h : s.IsInEquilibrium G) (hG : 0 ≤ G) :
    AntitoneOn s.pressure (Icc 0 s.R) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) s.continuousOn_pressure
    (f' := fun r => -(G * s.mass r * s.density r / r ^ 2)) (fun r hr => ?_) fun r hr => ?_
  · rw [interior_Icc] at hr ⊢
    exact (h r hr).hasDerivWithinAt
  · rw [interior_Icc] at hr
    have hm := s.mass_nonneg (Ioo_subset_Icc_self hr)
    have := s.density_nonneg r (Ioo_subset_Icc_self hr)
    exact neg_nonpos.2 (by positivity)

theorem pressure_nonneg (h : s.IsInEquilibrium G) (hG : 0 ≤ G) (hr : r ∈ Icc 0 s.R) :
    0 ≤ s.pressure r := by
  have := s.antitoneOn_pressure h hG hr (right_mem_Icc.2 s.R_pos.le) hr.2
  rwa [s.pressure_surface] at this

end Star

end PhysicsMath.Astrophysics.StellarStructure
