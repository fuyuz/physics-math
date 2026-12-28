module

public import PhysicsMath.Astrophysics.StellarStructure.Basic
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.RadialDerivative

/-!
# Hydrostatic equilibrium from the balance of momentum

A spherical star is an ideal fluid at rest in the gravitational field of its own mass. This field is
`g = -G m(r) x/r³`: it satisfies Poisson's equation `∇·g = -4πGρ`, and it is the only radial field
that does so and stays bounded at the centre. The momentum balance of the fluid in this field is
`P' = -G m ρ/r²`.

The fields are those of the star, taken at the distance `r = |x|` from the centre. The statements
concern the events with `0 < r < R`, so the surface plays no role in them.

## Physical assumptions
- The stress is that of an ideal fluid, `IsIdealStress` (`FluidDynamics/Ideal/Postulates.lean`).
- The balance of momentum, in the form of the equation of motion at rest.
- Newtonian gravity: `∇·g = -4πGρ`. This is Poisson's equation for the potential `φ` of
  `g = -∇φ`, which `General/NewtonianLimit.lean` obtains from Einstein's equation.

## Inputs
The star, and that its fields depend on `r` only.

## Main results
- `Star.spatialDiv_gravity`: the field of the star satisfies Poisson's equation
- `Star.gravity_unique`: the only radial field that does and is bounded at the centre
- `Star.isInEquilibrium_iff_balance`: **momentum balance ↔ `P' = -G m ρ/r²`**
- `Star.isInEquilibrium_of_solvesMomentum`: a `C¹` solution of the equation of motion

## Not covered
- That the field must be radial: this needs the boundary condition at infinity.
- Motion, such as the oscillations of a star.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §3
-/

@[expose] public section

open Set Filter Topology PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Ideal
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

/-- The distance `r = |x|` of an event from the centre of the star. -/
noncomputable def centreDistance (x : Event) : ℝ := radius (Fin.tail x)

namespace Star

variable (s : Star) {G : ℝ} {x : Event} {σ : TensorField}

/-- The density of the star as a field. -/
noncomputable def densityField : ScalarField := fun x => s.density (centreDistance x)

/-- The pressure of the star as a field. -/
noncomputable def pressureField : ScalarField := fun x => s.pressure (centreDistance x)

/-- The gravitational field `g = -G m(r) x/r³` of the star. -/
noncomputable def gravityField (G : ℝ) : VectorField := fun x i =>
  -(G * s.mass (centreDistance x) / centreDistance x ^ 3) * x i.succ

private theorem sum_sq (x : Event) : ∑ i : Fin 3, x i.succ ^ 2 = centreDistance x ^ 2 := by
  rw [centreDistance, radius_sq]
  rfl

/-- The divergence of a radial field `h(r) x` is `3 h + r h'`. -/
private theorem spatialDiv_radial {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' (centreDistance x))
    (hx : centreDistance x ≠ 0) :
    spatialDiv (fun y i => h (centreDistance y) * y i.succ) x
      = 3 * h (centreDistance x) + centreDistance x * h' := by
  have hterm : ∀ i : Fin 3, partialDeriv i.succ
      (fun y : Event => h (centreDistance y) * y i.succ) x
        = h (centreDistance x) + h' * (x i.succ ^ 2 / centreDistance x) := by
    intro i
    have hd : DifferentiableAt ℝ (fun y : Event => h (centreDistance y)) x :=
      hh.differentiableAt.comp x (differentiableAt_radius_tail hx)
    have hc : partialDeriv i.succ (fun y : Event => y i.succ) x = 1 := by
      unfold partialDeriv
      rw [(hasFDerivAt_apply (𝕜 := ℝ) i.succ x).fderiv]
      simp
    have hr : partialDeriv i.succ (fun y : Event => h (centreDistance y)) x
        = h' * (x i.succ / centreDistance x) := partialDeriv_comp_radius_tail hh hx i
    rw [partialDeriv_mul hd (by fun_prop), hr, hc]
    ring
  unfold spatialDiv
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, sum_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The field of the star satisfies Poisson's equation** `∇·g = -4πGρ` inside the star. -/
theorem spatialDiv_gravity (G : ℝ) (hx : centreDistance x ∈ Ioo 0 s.R) :
    spatialDiv (s.gravityField G) x = -(4 * π * G * s.densityField x) := by
  have hr : centreDistance x ≠ 0 := hx.1.ne'
  have h := ((s.hasDerivAt_mass hx).const_mul G).fun_div (hasDerivAt_pow 3 (centreDistance x))
    (pow_ne_zero 3 hr)
  have e : s.gravityField G = fun y i =>
      (fun r => -(G * s.mass r / r ^ 3)) (centreDistance y) * y i.succ := rfl
  rw [e, spatialDiv_radial (h := fun r => -(G * s.mass r / r ^ 3)) h.neg hr, densityField]
  push_cast
  field_simp
  ring

/-- **The field of a spherical star is unique**: a radial field `H(r) x` that satisfies Poisson's
equation inside the star and is bounded near the centre is `-G m(r) x/r³`. -/
theorem gravity_unique {H : ℝ → ℝ} (hH : ∀ r ∈ Ioo 0 s.R, DifferentiableAt ℝ H r)
    (hpoisson : ∀ x : Event, centreDistance x ∈ Ioo 0 s.R →
      spatialDiv (fun y i => H (centreDistance y) * y i.succ) x
        = -(4 * π * G * s.densityField x))
    (hbdd : ∃ C, ∀ r ∈ Ioo 0 s.R, |H r * r| ≤ C) {r : ℝ} (hr : r ∈ Ioo 0 s.R) :
    H r = -(G * s.mass r / r ^ 3) := by
  -- `r³ H + G m` is constant
  set F : ℝ → ℝ := fun r => r ^ 3 * H r + G * s.mass r with hF
  have hd : ∀ t ∈ Ioo 0 s.R, HasDerivAt F 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    set x : Event := event 0 (Pi.single 0 t) with hx
    have hxt : centreDistance x = t := by
      have e : Fin.tail x = Pi.single 0 t := rfl
      rw [centreDistance, e, radius_eq_norm, PiLp.toLp_single, PiLp.norm_single,
        Real.norm_of_nonneg ht.1.le]
    have hp := hpoisson x (hxt ▸ ht)
    have hHd : HasDerivAt H (deriv H t) (centreDistance x) := hxt ▸ (hH t ht).hasDerivAt
    rw [spatialDiv_radial hHd (hxt ▸ ht0), densityField, hxt] at hp
    refine (((hasDerivAt_pow 3 t).mul (hH t ht).hasDerivAt).add
      ((s.hasDerivAt_mass ht).const_mul G)).congr_deriv ?_
    push_cast
    linear_combination t ^ 2 * hp
  have hconst : ∀ t ∈ Ioo 0 s.R, F t = F r := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd u hu).deriv) ht hr
  -- and it vanishes at the centre
  have hlim : Tendsto F (𝓝[Ioo 0 s.R] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbdd
    have h1 : Tendsto (fun t => t ^ 3 * H t) (𝓝[Ioo 0 s.R] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[Ioo 0 s.R] 0) (𝓝 0) := by
        have h : Continuous fun t : ℝ => C * t ^ 2 := by fun_prop
        simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with t ht
      have e : t ^ 3 * H t = H t * t * t ^ 2 := by ring
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_right (hC t ht) (sq_nonneg t)
    have h3 : Tendsto s.mass (𝓝[Ioo 0 s.R] 0) (𝓝 0) := by
      have h := (s.continuousOn_mass 0 (left_mem_Icc.2 s.R_pos.le)).mono
        (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := s.R))
      simpa [ContinuousWithinAt] using h
    simpa [hF] using h1.add (h3.const_mul G)
  have : (𝓝[Ioo 0 s.R] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot s.R_pos
  have h0 : F r = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hconst t ht).symm
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.1.ne'
  simp only [hF] at h0
  have e : H r + G * s.mass r / r ^ 3 = (r ^ 3 * H r + G * s.mass r) / r ^ 3 := by
    rw [add_div, mul_div_cancel_left₀ _ hr3]
  rw [eq_neg_iff_add_eq_zero, e, h0, zero_div]

/-- The force per volume on the fluid is `-(P' + G m ρ/r²) x/r`. -/
private theorem force_eq (h : IsIdealStress s.pressureField σ) {P' : ℝ}
    (hP : HasDerivAt s.pressure P' (centreDistance x)) (hx : centreDistance x ≠ 0) (i : Fin 3) :
    tensorDivergence σ x i + s.densityField x * s.gravityField G x i
      = -(P' + G * s.mass (centreDistance x) * s.density (centreDistance x)
          / centreDistance x ^ 2) * (x i.succ / centreDistance x) := by
  have e : partialDeriv i.succ s.pressureField x = P' * (x i.succ / centreDistance x) :=
    partialDeriv_comp_radius_tail hP hx i
  rw [h.tensorDivergence_eq, e, densityField, gravityField]
  field_simp
  ring

/-- **Hydrostatic equilibrium is the momentum balance** of an ideal fluid at rest in its own
gravitational field. -/
theorem isInEquilibrium_iff_balance (h : IsIdealStress s.pressureField σ)
    (hP : DifferentiableOn ℝ s.pressure (Ioo 0 s.R)) :
    s.IsInEquilibrium G ↔ ∀ x : Event, centreDistance x ∈ Ioo 0 s.R →
      ∀ i, tensorDivergence σ x i + s.densityField x * s.gravityField G x i = 0 := by
  constructor
  · intro he x hx i
    rw [s.force_eq h (he _ hx) hx.1.ne', neg_add_cancel, neg_zero, zero_mul]
  · intro hb r hr
    have hd := ((hP r hr).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    set x : Event := event 0 (Pi.single 0 r) with hx
    have hxr : centreDistance x = r := by
      have e : Fin.tail x = Pi.single 0 r := rfl
      rw [centreDistance, e, radius_eq_norm, PiLp.toLp_single, PiLp.norm_single,
        Real.norm_of_nonneg hr.1.le]
    have h1 := hb x (hxr ▸ hr) 0
    have hx1 : x (Fin.succ 0) = r := by rw [hx, event_succ, Pi.single_eq_same]
    have hd' : HasDerivAt s.pressure (deriv s.pressure r) (centreDistance x) := hxr ▸ hd
    rw [s.force_eq h hd' (hxr ▸ hr.1.ne'), hxr, hx1, div_self hr.1.ne', mul_one,
      neg_eq_zero] at h1
    exact hd.congr_deriv (eq_neg_of_add_eq_zero_left h1)

/-- **A star that solves the equation of motion at rest is in hydrostatic equilibrium.** The
equation of motion of the library asks for a `C¹` stress in all of space. -/
theorem isInEquilibrium_of_solvesMomentum (h : IsIdealStress s.pressureField σ)
    (hm : SolvesMomentum s.densityField 0 σ (s.gravityField G)) : s.IsInEquilibrium G := by
  have hp := (h.solvesMomentum_iff.1 hm).contDiff_pressure
  have hdiff : DifferentiableOn ℝ s.pressure (Ioo 0 s.R) := by
    intro r hr
    have hline : Differentiable ℝ fun t : ℝ => s.pressureField (event 0 (Pi.single 0 t)) := by
      refine (hp.differentiable one_ne_zero).comp (differentiable_pi.2 fun κ => ?_)
      refine Fin.cases ?_ (fun i => ?_) κ
      · exact differentiable_const 0
      · exact differentiable_pi.1
          (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0).differentiable i
    refine ((hline r).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [Ioi_mem_nhds hr.1] with t ht
    have e : Fin.tail (event 0 (Pi.single 0 t) : Event) = Pi.single 0 t := rfl
    rw [pressureField, centreDistance, e, radius_eq_norm, PiLp.toLp_single, PiLp.norm_single,
      Real.norm_of_nonneg ht.le]
  refine (s.isInEquilibrium_iff_balance h hdiff).2 fun x _ i => ?_
  have h1 := hm.eq x i
  have h0 : materialDeriv (0 : VectorField) (fun y => (0 : VectorField) y i) x = 0 := by
    simp [materialDeriv]
  rw [h0, mul_zero] at h1
  exact h1.symm

end Star

end PhysicsMath.Astrophysics.StellarStructure
