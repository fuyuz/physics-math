module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.DifferentiableAngle

/-!
# The orbits of an electron in a magnetic field

An electron of a band `ε(k)` of the plane in the field `B` perpendicular to it obeys
`ħk̇ = -e v × B`, `ṙ = v = ∇ε/ħ`. The energy `ε(k)` is conserved, and the orbit in space is the
orbit in `k` turned by a right angle and scaled by `ħ/(eB)`.

For closed orbits that are star-shaped, `ε(r(θ, E) (cos θ, sin θ)) = E`, the period of revolution
is (**Shockley, Onsager**)

`T = (ħ²/eB) dA/dE`, `A(E) = ½ ∫₀^{2π} r(θ, E)² dθ`

the area enclosed by the orbit in `k`.

## Physical assumptions
The **semiclassical equations of motion** are an input that describes the model. There is one band,
no collisions, and a homogeneous field with `eB > 0`.

## Main definitions
- `IsMagneticOrbit ħ e B ε k`, `IsStarShapedBand ε r I`, `orbitArea r E`

## Main results
- `IsMagneticOrbit.energy_eq`, `IsMagneticOrbit.position_sub_eq`
- `isMagneticOrbit_polar_iff`: the angle obeys `θ̇ = (eB/ħ²)/(r ∂r/∂E)`
- `hasDerivAt_orbitArea`
- `orbit_period`: **every orbit is periodic with `T = (ħ²/eB) dA/dE`**
- `exists_polar_orbit`
- `exists_polar_of_isMagneticOrbit`: every motion that starts on a star-shaped orbit has this form
- `isLeast_period`: so its smallest period is `T`

## References
- W. Shockley, *Effect of Magnetic Fields on Conduction—"Tube Integrals"*, Phys. Rev. **79**, 191
  (1950)
- L. Onsager, *Interpretation of the de Haas-van Alphen effect*, Philos. Mag. **43**, 1006 (1952)
-/

@[expose] public section

open MeasureTheory Set Filter Real Metric PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

/-- The velocity `∇ε/ħ` of the state `k` of a band of the plane. -/
noncomputable def planeVelocity (ħ : ℝ) (ε : ℝ × ℝ → ℝ) (k : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ ε k (1, 0) / ħ, fderiv ℝ ε k (0, 1) / ħ)

/-- The rotation by a right angle `(a, b) ↦ (b, -a)`, the vector product with `ẑ`. -/
def turn (a : ℝ × ℝ) : ℝ × ℝ := (a.2, -a.1)

/-- The motion of the wave vector `ħk̇ = -e v × B` in the field `B` along `z`. -/
structure IsMagneticOrbit (ħ e B : ℝ) (ε : ℝ × ℝ → ℝ) (k : ℝ → ℝ × ℝ) : Prop where
  /-- The band is differentiable on the orbit. -/
  differentiableAt : ∀ t, DifferentiableAt ℝ ε (k t)
  /-- The Lorentz force changes the wave vector. -/
  hasDerivAt : ∀ t, HasDerivAt k (-(e * B / ħ) • turn (planeVelocity ħ ε (k t))) t

variable {ħ e B : ℝ} {ε : ℝ × ℝ → ℝ} {k x : ℝ → ℝ × ℝ}

private theorem clm_prod (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have h : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The energy is conserved**: the magnetic force does no work. -/
theorem IsMagneticOrbit.energy_eq (h : IsMagneticOrbit ħ e B ε k) (t : ℝ) : ε (k t) = ε (k 0) := by
  have d : ∀ s, HasDerivAt (fun u => ε (k u)) 0 s := by
    intro s
    refine ((h.differentiableAt s).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)).congr_deriv ?_
    rw [map_smul, turn, clm_prod, planeVelocity]
    dsimp only
    rw [smul_eq_mul]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

/-- **The orbit in space** is the orbit in `k` turned by a right angle and scaled by `ħ/(eB)`. -/
theorem IsMagneticOrbit.position_sub_eq (h : IsMagneticOrbit ħ e B ε k) (hħ : ħ ≠ 0)
    (heB : e * B ≠ 0) (hx : ∀ t, HasDerivAt x (planeVelocity ħ ε (k t)) t) (t : ℝ) :
    x t - x 0 = (ħ / (e * B)) • turn (k t - k 0) := by
  have d : ∀ s, HasDerivAt (fun u => x u - (ħ / (e * B)) • turn (k u)) 0 s := by
    intro s
    have c : HasDerivAt (fun u => turn (k u))
        (turn (-(e * B / ħ) • turn (planeVelocity ħ ε (k s)))) s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)).prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)).neg
    refine ((hx s).sub (c.const_smul (ħ / (e * B)))).congr_deriv ?_
    have one : ħ / (e * B) * -(e * B / ħ) = -1 := by
      field_simp
      rw [div_self heB]
    have back : turn (-(e * B / ħ) • turn (planeVelocity ħ ε (k s)))
        = -(e * B / ħ) • -planeVelocity ħ ε (k s) := by
      simp [turn, Prod.ext_iff]
    rw [back, smul_smul, one, neg_one_smul, neg_neg, sub_self]
  have c := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  have e1 : turn (k t - k 0) = turn (k t) - turn (k 0) := by
    simp [turn, Prod.ext_iff]
    ring
  rw [e1, smul_sub]
  rw [sub_eq_sub_iff_sub_eq_sub] at c
  exact c

/-! ### Star-shaped orbits -/

/-- The orbits of the band `ε` with the energies `E ∈ I` are star-shaped around `0`: in polar
coordinates `ε(r(θ, E) (cos θ, sin θ)) = E`, where `r > 0` is continuously differentiable, of
period `2π` in `θ` and grows with the energy. -/
structure IsStarShapedBand (ε : ℝ × ℝ → ℝ) (r : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- The energies form an open set. -/
  isOpen : IsOpen I
  /-- The radius is continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 (Function.uncurry r) (univ ×ˢ I)
  /-- The radius is positive. -/
  pos : ∀ θ, ∀ E ∈ I, 0 < r θ E
  /-- The radius has the period `2π`. -/
  periodic : ∀ E ∈ I, Function.Periodic (fun θ => r θ E) (2 * π)
  /-- The band is differentiable on the orbits. -/
  differentiableAt : ∀ θ, ∀ E ∈ I, DifferentiableAt ℝ ε (r θ E * cos θ, r θ E * sin θ)
  /-- The points have the energy `E`. -/
  energy : ∀ θ, ∀ E ∈ I, ε (r θ E * cos θ, r θ E * sin θ) = E
  /-- The area grows with the energy. -/
  deriv_pos : ∀ θ, ∀ E ∈ I, 0 < deriv (r θ) E

/-- The **area** `A(E) = ½ ∫ r² dθ` enclosed by the orbit of energy `E` in `k`. -/
noncomputable def orbitArea (r : ℝ → ℝ → ℝ) (E : ℝ) : ℝ := (∫ θ in (0 : ℝ)..2 * π, r θ E ^ 2) / 2

/-- The point of the orbit of energy `E` at the angle `θ`. -/
noncomputable def polarPoint (r : ℝ → ℝ → ℝ) (E θ : ℝ) : ℝ × ℝ := (r θ E * cos θ, r θ E * sin θ)

variable {r : ℝ → ℝ → ℝ} {I : Set ℝ} {E : ℝ}

private theorem IsStarShapedBand.differentiableAt_uncurry (h : IsStarShapedBand ε r I)
    (hE : E ∈ I) (θ : ℝ) : DifferentiableAt ℝ (Function.uncurry r) (θ, E) :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_univ.prod h.isOpen).mem_nhds ⟨mem_univ _, hE⟩)

private theorem IsStarShapedBand.hasDerivAt_energy (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (θ : ℝ) : HasDerivAt (r θ) (deriv (r θ) E) E := by
  have d : DifferentiableAt ℝ (fun F => r θ F) E :=
    (h.differentiableAt_uncurry hE θ).comp E
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  exact d.hasDerivAt

private theorem IsStarShapedBand.hasDerivAt_angle (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (θ : ℝ) : HasDerivAt (fun θ => r θ E) (deriv (fun θ => r θ E) θ) θ := by
  have d : DifferentiableAt ℝ (fun θ => r θ E) θ :=
    DifferentiableAt.comp (g := Function.uncurry r) (f := fun θ => (θ, E)) θ
      (h.differentiableAt_uncurry hE θ)
      (differentiableAt_id.prodMk (differentiableAt_const E))
  exact d.hasDerivAt

private theorem IsStarShapedBand.continuousOn_deriv (h : IsStarShapedBand ε r I) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (r p.1) p.2) (univ ×ˢ I) := by
  have c := (h.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_univ.prod h.isOpen)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  refine c.congr fun p hp => ?_
  have d := (h.differentiableAt_uncurry hp.2 p.1).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact d.deriv

private theorem IsStarShapedBand.continuous_radius (h : IsStarShapedBand ε r I) (hE : E ∈ I) :
    Continuous fun θ => r θ E :=
  continuous_iff_continuousAt.2 fun θ => (h.hasDerivAt_angle hE θ).continuousAt

private theorem IsStarShapedBand.continuous_deriv_energy (h : IsStarShapedBand ε r I)
    (hE : E ∈ I) : Continuous fun θ => deriv (r θ) E :=
  h.continuousOn_deriv.comp_continuous (f := fun θ => (θ, E)) (by fun_prop)
    fun _ => ⟨mem_univ _, hE⟩

private theorem IsStarShapedBand.periodic_deriv (h : IsStarShapedBand ε r I) (hE : E ∈ I) :
    Function.Periodic (fun θ => deriv (r θ) E) (2 * π) := fun θ =>
  Filter.EventuallyEq.deriv_eq
    (eventually_of_mem (h.isOpen.mem_nhds hE) fun F hF => h.periodic F hF θ)

/-- The derivative of the area is `∫ r ∂r/∂E dθ`. -/
theorem hasDerivAt_orbitArea (h : IsStarShapedBand ε r I) (hE : E ∈ I) :
    HasDerivAt (orbitArea r) (∫ θ in (0 : ℝ)..2 * π, r θ E * deriv (r θ) E) E := by
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hE)
  have compact : IsCompact (uIcc 0 (2 * π) ×ˢ closedBall E δ) :=
    isCompact_uIcc.prod (isCompact_closedBall E δ)
  have inside : uIcc 0 (2 * π) ×ˢ closedBall E δ ⊆ univ ×ˢ I :=
    prod_mono (subset_univ _) sub
  have cont : ContinuousOn (fun p : ℝ × ℝ => 2 * r p.1 p.2 * deriv (r p.1) p.2)
      (univ ×ˢ I) :=
    (continuousOn_const.mul h.contDiffOn.continuousOn).mul h.continuousOn_deriv
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn (cont.mono inside)
  have d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 2 * π) (F := fun F θ => r θ F ^ 2)
    (F' := fun F θ => 2 * r θ F * deriv (r θ) F) (x₀ := E) (bound := fun _ => C)
    (closedBall_mem_nhds E hδ)
    (eventually_of_mem (h.isOpen.mem_nhds hE) fun F hF =>
      ((h.continuous_radius hF).pow 2).aestronglyMeasurable)
    (((h.continuous_radius hE).pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (h.continuous_radius hE)).mul
      (h.continuous_deriv_energy hE)).aestronglyMeasurable
    (ae_of_all _ fun θ hθ F hF => hC (θ, F) ⟨uIoc_subset_uIcc hθ, hF⟩)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ F hF =>
      ((h.hasDerivAt_energy (sub hF) θ).pow 2).congr_deriv (by ring))).2
  refine (d.div_const 2).congr_deriv ?_
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ two_ne_zero]

/-- The derivatives of the band at a point of an orbit, from `ε(r e) = E`. -/
private theorem IsStarShapedBand.gradient (h : IsStarShapedBand ε r I) (hE : E ∈ I) (θ : ℝ) :
    let L := fderiv ℝ ε (polarPoint r E θ)
    deriv (r θ) E * L (cos θ, sin θ) = 1 ∧
      deriv (fun θ => r θ E) θ * L (cos θ, sin θ) + r θ E * L (-sin θ, cos θ) = 0 := by
  intro L
  have hL : HasFDerivAt ε L (polarPoint r E θ) := (h.differentiableAt θ E hE).hasFDerivAt
  constructor
  · have c : HasDerivAt (fun F => polarPoint r F θ)
        (deriv (r θ) E * cos θ, deriv (r θ) E * sin θ) E :=
      ((h.hasDerivAt_energy hE θ).mul_const _).prodMk
        ((h.hasDerivAt_energy hE θ).mul_const _)
    have d : HasDerivAt (fun F => ε (polarPoint r F θ))
        (L (deriv (r θ) E * cos θ, deriv (r θ) E * sin θ)) E := hL.comp_hasDerivAt E c
    have one : HasDerivAt (fun F => ε (polarPoint r F θ)) 1 E :=
      (hasDerivAt_id E).congr_of_eventuallyEq
        (eventually_of_mem (h.isOpen.mem_nhds hE) fun F hF => h.energy θ F hF)
    have eq := one.unique d
    rw [clm_prod L (deriv (r θ) E * cos θ)] at eq
    rw [clm_prod L (cos θ)]
    linear_combination -eq
  · have c : HasDerivAt (fun θ => polarPoint r E θ)
        (deriv (fun θ => r θ E) θ * cos θ + r θ E * -sin θ,
          deriv (fun θ => r θ E) θ * sin θ + r θ E * cos θ) θ :=
      ((h.hasDerivAt_angle hE θ).mul (hasDerivAt_cos θ)).prodMk
        ((h.hasDerivAt_angle hE θ).mul (hasDerivAt_sin θ))
    have d : HasDerivAt (fun θ => ε (polarPoint r E θ))
        (L (deriv (fun θ => r θ E) θ * cos θ + r θ E * -sin θ,
          deriv (fun θ => r θ E) θ * sin θ + r θ E * cos θ)) θ := hL.comp_hasDerivAt θ c
    have zero : HasDerivAt (fun θ => ε (polarPoint r E θ)) 0 θ :=
      (hasDerivAt_const θ E).congr_of_eventuallyEq
        (Eventually.of_forall fun θ => h.energy θ E hE)
    have eq := zero.unique d
    rw [clm_prod L (deriv (fun θ => r θ E) θ * cos θ + r θ E * -sin θ)] at eq
    rw [clm_prod L (cos θ), clm_prod L (-sin θ)]
    linear_combination -eq

/-- A motion on the orbit of energy `E`, written as `k = r(θ, E) (cos θ, sin θ)`, satisfies the
equation of motion exactly if `θ̇ = (eB/ħ²)/(r ∂r/∂E)`. -/
theorem isMagneticOrbit_polar_iff (h : IsStarShapedBand ε r I) (hE : E ∈ I) (hħ : ħ ≠ 0)
    {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) :
    IsMagneticOrbit ħ e B ε (fun t => polarPoint r E (θ t)) ↔
      ∀ t, θ' t = e * B / ħ ^ 2 / (r (θ t) E * deriv (r (θ t)) E) := by
  -- the velocity of the point, and the force, in the radial and the tangential direction
  have vel : ∀ t, HasDerivAt (fun t => polarPoint r E (θ t))
      (θ' t * (deriv (fun θ => r θ E) (θ t) * cos (θ t) - r (θ t) E * sin (θ t)),
        θ' t * (deriv (fun θ => r θ E) (θ t) * sin (θ t) + r (θ t) E * cos (θ t))) t := by
    intro t
    have c := (((h.hasDerivAt_angle hE (θ t)).mul (hasDerivAt_cos (θ t))).prodMk
      ((h.hasDerivAt_angle hE (θ t)).mul (hasDerivAt_sin (θ t)))).scomp t (hθ t)
    refine c.congr_deriv ?_
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have key : ∀ t, (θ' t * (deriv (fun θ => r θ E) (θ t) * cos (θ t) - r (θ t) E * sin (θ t)),
        θ' t * (deriv (fun θ => r θ E) (θ t) * sin (θ t) + r (θ t) E * cos (θ t)))
        = -(e * B / ħ) • turn (planeVelocity ħ ε (polarPoint r E (θ t))) ↔
      θ' t = e * B / ħ ^ 2 / (r (θ t) E * deriv (r (θ t)) E) := by
    intro t
    obtain ⟨g1, g2⟩ := h.gradient hE (θ t)
    set L := fderiv ℝ ε (polarPoint r E (θ t)) with hL
    set ρ := r (θ t) E with hρ
    set ρθ := deriv (fun θ => r θ E) (θ t)
    set ρE := deriv (r (θ t)) E
    have ρ0 : ρ ≠ 0 := (h.pos _ E hE).ne'
    have ρE0 : ρE ≠ 0 := (h.deriv_pos _ E hE).ne'
    have c1 := Real.sin_sq_add_cos_sq (θ t)
    set c := cos (θ t)
    set s := sin (θ t)
    set a := L (c, s) with ha
    set b := L (-s, c) with hb
    have a' : a = 1 / ρE := by
      rw [eq_div_iff ρE0, mul_comm]
      exact g1
    have b' : b = -(ρθ / ρE / ρ) := by
      have : b = -(ρθ * a) / ρ := by
        rw [eq_div_iff ρ0]
        linear_combination g2
      rw [this, a']
      ring
    have Lx : L (1, 0) = c * a - s * b := by
      rw [ha, hb, clm_prod L c, clm_prod L (-s)]
      linear_combination -(L (1, 0)) * c1
    have Ly : L (0, 1) = s * a + c * b := by
      rw [ha, hb, clm_prod L c, clm_prod L (-s)]
      linear_combination -(L (0, 1)) * c1
    have force : -(e * B / ħ) • turn (planeVelocity ħ ε (polarPoint r E (θ t)))
        = (e * B / ħ ^ 2 / (ρ * ρE) * (ρθ * c - ρ * s),
          e * B / ħ ^ 2 / (ρ * ρE) * (ρθ * s + ρ * c)) := by
      rw [planeVelocity, ← hL, turn, Lx, Ly, a', b']
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, smul_eq_mul]
      · field_simp
        ring
      · field_simp
        ring
    rw [force]
    constructor
    · intro eq
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      dsimp only at e1 e2
      -- the component across the radius
      have h3 : (θ' t - e * B / ħ ^ 2 / (ρ * ρE)) * ρ = 0 := by
        linear_combination c * e2 - s * e1
          - (θ' t - e * B / ħ ^ 2 / (ρ * ρE)) * ρ * c1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right ρ0)
    · intro eq
      rw [eq]
  constructor
  · intro o t
    exact (key t).1 ((vel t).unique (o.hasDerivAt t))
  · intro eq
    exact ⟨fun t => h.differentiableAt _ E hE, fun t => (vel t).congr_deriv ((key t).2 (eq t))⟩

/-- The time needed to reach the angle `θ`, `(ħ²/eB) ∫₀^θ r ∂r/∂E`. -/
private noncomputable def timeOfAngle (ħ e B : ℝ) (r : ℝ → ℝ → ℝ) (E θ : ℝ) : ℝ :=
  ħ ^ 2 / (e * B) * ∫ φ in (0 : ℝ)..θ, r φ E * deriv (r φ) E

private theorem hasDerivAt_timeOfAngle (h : IsStarShapedBand ε r I) (hE : E ∈ I) (θ : ℝ) :
    HasDerivAt (timeOfAngle ħ e B r E) (ħ ^ 2 / (e * B) * (r θ E * deriv (r θ) E)) θ :=
  (((h.continuous_radius hE).mul (h.continuous_deriv_energy hE)).integral_hasStrictDerivAt
    0 θ).hasDerivAt.const_mul _

private theorem timeOfAngle_add (h : IsStarShapedBand ε r I) (hE : E ∈ I) (θ : ℝ) :
    timeOfAngle ħ e B r E (θ + 2 * π)
      = timeOfAngle ħ e B r E θ + timeOfAngle ħ e B r E (2 * π) := by
  have per : Function.Periodic (fun φ => r φ E * deriv (r φ) E) (2 * π) := fun φ => by
    have h1 := h.periodic E hE φ
    have h2 := h.periodic_deriv hE φ
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
  have int : ∀ a b : ℝ, IntervalIntegrable (fun φ => r φ E * deriv (r φ) E) volume a b :=
    fun a b => ((h.continuous_radius hE).mul
      (h.continuous_deriv_energy hE)).intervalIntegrable a b
  have shift := per.intervalIntegral_add_eq θ 0
  rw [zero_add] at shift
  simp only [timeOfAngle]
  rw [← mul_add, ← intervalIntegral.integral_add_adjacent_intervals (int 0 θ) (int θ _), shift]

private theorem strictMono_timeOfAngle (h : IsStarShapedBand ε r I) (hE : E ∈ I) (hħ : ħ ≠ 0)
    (heB : 0 < e * B) : StrictMono (timeOfAngle ħ e B r E) :=
  strictMono_of_hasDerivAt_pos (fun θ => hasDerivAt_timeOfAngle h hE θ) fun θ =>
    mul_pos (div_pos (by positivity) heB) (mul_pos (h.pos θ E hE) (h.deriv_pos θ E hE))

/-- **The period of revolution** is `T = (ħ²/eB) dA/dE`: every motion on the orbit goes once
around, `θ → θ + 2π`, in the time `T`, and in no other time. -/
theorem orbit_period (h : IsStarShapedBand ε r I) (hE : E ∈ I) (hħ : ħ ≠ 0) (heB : 0 < e * B)
    {θ θ' : ℝ → ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t)
    (o : IsMagneticOrbit ħ e B ε fun t => polarPoint r E (θ t)) (t s : ℝ) :
    θ (t + s) = θ t + 2 * π ↔ s = ħ ^ 2 / (e * B) * deriv (orbitArea r) E := by
  have rate := (isMagneticOrbit_polar_iff h hE hħ hθ).1 o
  have d : ∀ u, HasDerivAt (fun u => timeOfAngle ħ e B r E (θ u) - u) 0 u := by
    intro u
    refine (((hasDerivAt_timeOfAngle h hE (θ u)).comp u (hθ u)).sub
      (hasDerivAt_id u)).congr_deriv ?_
    have := (h.pos (θ u) E hE).ne'
    have := (h.deriv_pos (θ u) E hE).ne'
    have := heB.ne'
    have e0 : e ≠ 0 := left_ne_zero_of_mul heB.ne'
    have B0 : B ≠ 0 := right_ne_zero_of_mul heB.ne'
    rw [rate u]
    field_simp
    ring
  have clock : ∀ u v, timeOfAngle ħ e B r E (θ v) - timeOfAngle ħ e B r E (θ u) = v - u := by
    intro u v
    have c := is_const_of_deriv_eq_zero (fun w => (d w).differentiableAt) (fun w => (d w).deriv)
      v u
    linarith
  have period : timeOfAngle ħ e B r E (2 * π) = ħ ^ 2 / (e * B) * deriv (orbitArea r) E := by
    rw [(hasDerivAt_orbitArea h hE).deriv, timeOfAngle]
  rw [← (strictMono_timeOfAngle h hE hħ heB).injective.eq_iff, timeOfAngle_add h hE, period]
  have c := clock t (t + s)
  constructor <;> intro eq <;> linarith

/-- **The orbit exists**: through every point of the orbit of energy `E` there is a motion. -/
theorem exists_polar_orbit (h : IsStarShapedBand ε r I) (hE : E ∈ I) (hħ : ħ ≠ 0)
    (heB : 0 < e * B) (θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧ (∀ t, DifferentiableAt ℝ θ t) ∧
      IsMagneticOrbit ħ e B ε fun t => polarPoint r E (θ t) := by
  set F := timeOfAngle ħ e B r E with hF
  have mono := strictMono_timeOfAngle h hE hħ heB
  have cont : Continuous F :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_timeOfAngle h hE θ).continuousAt
  have T0 : 0 < F (2 * π) := by
    have z : F 0 = 0 := by simp [hF, timeOfAngle]
    exact z ▸ mono two_pi_pos
  have steps : ∀ n : ℤ, F (n * (2 * π)) = n * F (2 * π) := by
    have z : F 0 = 0 := by simp [hF, timeOfAngle]
    have add : ∀ θ, F (θ + 2 * π) = F θ + F (2 * π) := timeOfAngle_add h hE
    intro n
    induction n using Int.induction_on with
    | zero => simp [z]
    | succ n ih =>
      push_cast at ih ⊢
      rw [add_one_mul, add, ih, add_one_mul]
    | pred n ih =>
      have s := add ((-(n : ℝ) - 1) * (2 * π))
      have e : (-(n : ℝ) - 1) * (2 * π) + 2 * π = -(n : ℝ) * (2 * π) := by ring
      push_cast at ih ⊢
      rw [e, ih] at s
      linear_combination -s
  have surj : Function.Surjective F := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / F (2 * π))
    rw [div_lt_iff₀ T0] at hn
    have lo : F ((-n : ℤ) * (2 * π)) ≤ t := by
      rw [steps]
      push_cast
      linarith [neg_abs_le t]
    have hi : t ≤ F ((n : ℤ) * (2 * π)) := by
      rw [steps]
      push_cast
      linarith [le_abs_self t]
    exact mem_range_of_exists_le_of_exists_ge cont ⟨_, lo⟩ ⟨_, hi⟩
  set iso : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective F mono surj with hiso
  set θ := fun t => iso.symm (t + F θ₀) with hθ
  have inv : ∀ t, F (iso.symm t) = t := fun t => iso.apply_symm_apply t
  have dθ : ∀ t, HasDerivAt θ (e * B / ħ ^ 2 / (r (θ t) E * deriv (r (θ t)) E)) t := by
    intro t
    have pos : 0 < ħ ^ 2 / (e * B) * (r (θ t) E * deriv (r (θ t)) E) :=
      mul_pos (div_pos (by positivity) heB) (mul_pos (h.pos _ E hE) (h.deriv_pos _ E hE))
    have c : ContinuousAt iso.symm (t + F θ₀) := iso.symm.continuous.continuousAt
    have d := HasDerivAt.of_local_left_inverse (f := F) (g := iso.symm) c
      (hasDerivAt_timeOfAngle h hE (iso.symm (t + F θ₀))) pos.ne' (Eventually.of_forall inv)
    refine (d.comp_add_const t (F θ₀)).congr_deriv ?_
    rw [mul_inv, inv_div, div_eq_mul_inv (e * B / ħ ^ 2), hθ]
  refine ⟨θ, ?_, fun t => (dθ t).differentiableAt,
    (isMagneticOrbit_polar_iff h hE hħ dθ).2 fun _ => rfl⟩
  rw [hθ]
  dsimp only
  rw [zero_add]
  exact mono.injective (inv _)

/-! ### Every motion on the orbit -/

/-- Near a point of the orbit of energy `E` the points of energy `E` lie on the orbit: the orbits
of the neighbouring energies fill a neighbourhood. -/
theorem IsStarShapedBand.eventually_mem_range (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (θ₀ : ℝ) : ∀ᶠ p in 𝓝 (polarPoint r E θ₀), ε p = E → p ∈ range (polarPoint r E) := by
  obtain ⟨δ, hδ, sub⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hE)
  rw [Real.closedBall_eq_Icc] at sub
  have hmono : ∀ θ, StrictMonoOn (r θ) (Icc (E - δ) (E + δ)) := fun θ =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun F hF => (h.hasDerivAt_energy (sub hF) θ).continuousAt.continuousWithinAt)
      fun F hF => h.deriv_pos θ F (sub (interior_subset hF))
  have hlo : E - δ ∈ Icc (E - δ) (E + δ) := left_mem_Icc.2 (by linarith)
  have hhi : E + δ ∈ Icc (E - δ) (E + δ) := right_mem_Icc.2 (by linarith)
  have hmid : E ∈ Icc (E - δ) (E + δ) := ⟨by linarith, by linarith⟩
  -- polar coordinates near the point
  set z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + p.2 * Complex.I with hz
  set u : ℂ := Complex.exp (θ₀ * Complex.I) with hu
  set φ : ℝ × ℝ → ℝ := fun p => θ₀ + Complex.arg (z p / u) with hφ
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hr0 := h.pos θ₀ E hE
  have hzc : Continuous z := by
    simp only [hz]
    fun_prop
  have hz0 : z (polarPoint r E θ₀) / u = (r θ₀ E : ℂ) := by
    rw [div_eq_iff hu0, hu, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [hz, polarPoint]
    push_cast
    ring
  have hφ0 : φ (polarPoint r E θ₀) = θ₀ := by
    simp only [hφ, hz0, Complex.arg_ofReal_of_nonneg hr0.le, add_zero]
  have hφc : ContinuousAt φ (polarPoint r E θ₀) := by
    have h1 : ContinuousAt Complex.arg (z (polarPoint r E θ₀) / u) := by
      rw [hz0]
      exact Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hr0)
    exact continuousAt_const.add
      (h1.comp (f := fun p => z p / u) (hzc.continuousAt.div_const u))
  have hρ : ContinuousAt (fun p => ‖z p‖) (polarPoint r E θ₀) := hzc.norm.continuousAt
  have hρ0 : ‖z (polarPoint r E θ₀)‖ = r θ₀ E := by
    have hn : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₀
    rw [(div_eq_iff hu0).1 hz0, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hrF : ∀ F ∈ I, ContinuousAt (fun p => r (φ p) F) (polarPoint r E θ₀) := fun F hF =>
    (h.continuous_radius hF).continuousAt.comp hφc
  have h1 : ∀ᶠ p in 𝓝 (polarPoint r E θ₀), r (φ p) (E - δ) < ‖z p‖ := by
    refine (hrF _ (sub hlo)).eventually_lt hρ ?_
    rw [hφ0, hρ0]
    exact hmono θ₀ hlo hmid (by linarith)
  have h2 : ∀ᶠ p in 𝓝 (polarPoint r E θ₀), ‖z p‖ < r (φ p) (E + δ) := by
    refine hρ.eventually_lt (hrF _ (sub hhi)) ?_
    rw [hφ0, hρ0]
    exact hmono θ₀ hmid hhi (by linarith)
  filter_upwards [h1, h2] with p hp1 hp2 hε
  obtain ⟨F, hF, hFr⟩ := intermediate_value_Icc (f := r (φ p)) (by linarith : E - δ ≤ E + δ)
    (fun F hF => (h.hasDerivAt_energy (sub hF) (φ p)).continuousAt.continuousWithinAt)
    ⟨hp1.le, hp2.le⟩
  have hpol : z p = (‖z p‖ : ℂ) * Complex.exp (φ p * Complex.I) := by
    have hn : ‖z p / u‖ = ‖z p‖ := by
      have hn : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₀
      rw [norm_div, hn, div_one]
    have h3 := Complex.norm_mul_exp_arg_mul_I (z p / u)
    rw [hn, eq_div_iff hu0] at h3
    refine h3.symm.trans ?_
    simp only [hφ]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hu]
    ring
  have hp : polarPoint r F (φ p) = p := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← hFr] at hpol
    have e1 := congrArg Complex.re hpol
    have e2 := congrArg Complex.im hpol
    simp only [hz, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_mul, sub_zero, add_zero, zero_add, sub_self] at e1 e2
    exact Prod.ext e1.symm e2.symm
  have hFE : F = E := by
    rw [← h.energy (φ p) F (sub hF), ← hε]
    exact congrArg ε hp
  exact ⟨φ p, hFE ▸ hp⟩

/-- **Every motion that starts on the orbit of energy `E` stays on it**, and is
`k = r(θ, E) (cos θ, sin θ)` with a differentiable angle. -/
theorem exists_polar_of_isMagneticOrbit (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (o : IsMagneticOrbit ħ e B ε k) {θ₀ : ℝ} (h0 : k 0 = polarPoint r E θ₀) :
    ∃ θ : ℝ → ℝ, θ 0 = θ₀ ∧ (∀ t, DifferentiableAt ℝ θ t) ∧
      k = fun t => polarPoint r E (θ t) := by
  have hk : ∀ t, DifferentiableAt ℝ k t := fun t => (o.hasDerivAt t).differentiableAt
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
  have hen : ∀ t, ε (k t) = E := fun t => by
    rw [o.energy_eq, h0]
    exact h.energy θ₀ E hE
  -- the orbit is closed, and open among the points of its energy
  have hper : Function.Periodic (polarPoint r E) (2 * π) := fun θ => by
    have h1 := h.periodic E hE θ
    dsimp only at h1
    simp only [polarPoint, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hrc : Continuous (polarPoint r E) :=
    ((h.continuous_radius hE).mul continuous_cos).prodMk
      ((h.continuous_radius hE).mul continuous_sin)
  have hclosed : IsClosed (range (polarPoint r E)) :=
    (hper.compact_of_continuous two_pi_pos.ne' hrc).isClosed
  have hopen : IsOpen (k ⁻¹' range (polarPoint r E)) := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    obtain ⟨θ, hθ⟩ := ht
    have h1 := h.eventually_mem_range hE θ
    rw [hθ] at h1
    filter_upwards [hkc.continuousAt.eventually h1] with u hu using hu (hen u)
  have hmem : ∀ t, k t ∈ range (polarPoint r E) :=
    eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed.preimage hkc, hopen⟩ ⟨0, θ₀, h0.symm⟩)
  -- the angle
  set z : ℝ → ℂ := fun t => ((k t).1 : ℂ) + (k t).2 * Complex.I with hz
  have hpolar : ∀ t φ, k t = polarPoint r E φ →
      z t = (r φ E : ℂ) * Complex.exp (φ * Complex.I) := fun t φ ht => by
    simp only [hz, ht, polarPoint]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hnorm : ∀ t φ, k t = polarPoint r E φ → ‖z t‖ = r φ E := fun t φ ht => by
    rw [hpolar t φ ht, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (h.pos φ E hE).le]
  have hz0 : ∀ t, z t ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := hmem t
    rw [← norm_pos_iff, hnorm t φ hφ.symm]
    exact h.pos φ E hE
  have hzd : Differentiable ℝ z := fun t =>
    (hk t).fst.hasDerivAt.ofReal_comp.differentiableAt.add
      ((hk t).snd.hasDerivAt.ofReal_comp.differentiableAt.mul_const _)
  obtain ⟨θ, hθ0, hθd, hθ⟩ := exists_differentiable_arg hzd hz0 (θ₀ := θ₀)
    (by rw [hnorm 0 θ₀ h0, hpolar 0 θ₀ h0])
  refine ⟨θ, hθ0, hθd, funext fun t => ?_⟩
  obtain ⟨φ, hφ⟩ := hmem t
  have hφθ : Complex.exp (φ * Complex.I) = Complex.exp (θ t * Complex.I) := by
    have h1 := hθ t
    rw [hnorm t φ hφ.symm, hpolar t φ hφ.symm] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h.pos φ E hE).ne') h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hφθ
  have e : φ = θ t + n * (2 * π) := by
    have h1 := congrArg Complex.im hn
    simpa using h1
  rw [← hφ, e]
  exact hper.int_mul n (θ t)

/-- **The smallest period of every motion on the orbit of energy `E`** is
`T = (ħ²/eB) dA/dE`. -/
theorem isLeast_period (h : IsStarShapedBand ε r I) (hE : E ∈ I) (hħ : ħ ≠ 0) (heB : 0 < e * B)
    (o : IsMagneticOrbit ħ e B ε k) {θ₀ : ℝ} (h0 : k 0 = polarPoint r E θ₀) :
    IsLeast {s | 0 < s ∧ Function.Periodic k s}
      (ħ ^ 2 / (e * B) * deriv (orbitArea r) E) := by
  obtain ⟨θ, -, hθd, rfl⟩ := exists_polar_of_isMagneticOrbit h hE o h0
  have hθ : ∀ t, HasDerivAt θ (deriv θ t) t := fun t => (hθd t).hasDerivAt
  have mono : StrictMono θ := strictMono_of_hasDerivAt_pos hθ fun t => by
    rw [(isMagneticOrbit_polar_iff h hE hħ hθ).1 o t]
    exact div_pos (div_pos heB (by positivity))
      (mul_pos (h.pos _ E hE) (h.deriv_pos _ E hE))
  set T := ħ ^ 2 / (e * B) * deriv (orbitArea r) E with hT
  have turn : ∀ t, θ (t + T) = θ t + 2 * π := fun t =>
    (orbit_period h hE hħ heB hθ o t T).2 rfl
  have hT0 : 0 < T := by
    have h1 := turn 0
    rw [zero_add] at h1
    exact mono.lt_iff_lt.1 (by linarith [pi_pos])
  refine ⟨⟨hT0, fun t => ?_⟩, fun s ⟨hs, hper⟩ => ?_⟩
  · have h1 := h.periodic E hE (θ t)
    dsimp only at h1 ⊢
    simp only [polarPoint, turn, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  by_contra hlt
  have h1 : θ 0 < θ s := mono hs
  have h2 : θ s < θ 0 + 2 * π := by
    have := mono (not_le.1 hlt)
    have h3 := turn 0
    rw [zero_add] at h3
    exact h3 ▸ this
  have h3 := hper 0
  dsimp only at h3
  rw [zero_add] at h3
  -- the same point has the same direction
  have hr : ∀ φ, (polarPoint r E φ).1 ^ 2 + (polarPoint r E φ).2 ^ 2 = r φ E ^ 2 := fun φ => by
    simp only [polarPoint]
    linear_combination r φ E ^ 2 * Real.cos_sq_add_sin_sq φ
  have hrr : r (θ s) E = r (θ 0) E := by
    have h4 := hr (θ s)
    rw [h3, hr] at h4
    exact ((sq_eq_sq₀ (h.pos _ E hE).le (h.pos _ E hE).le).1 h4.symm)
  have hang : (θ s : Real.Angle) = θ 0 := by
    have hr0 := (h.pos (θ 0) E hE).ne'
    have c := congrArg Prod.fst h3
    have d := congrArg Prod.snd h3
    simp only [polarPoint, hrr] at c d
    exact Real.Angle.cos_sin_inj (mul_left_cancel₀ hr0 c) (mul_left_cancel₀ hr0 d)
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hn0 : (0 : ℝ) < n := by
    have : 0 < 2 * π * (n : ℝ) := by linarith
    exact pos_of_mul_pos_right this two_pi_pos.le
  have hn1 : (n : ℝ) < 1 := by
    have : 2 * π * (n : ℝ) < 2 * π * 1 := by linarith
    exact lt_of_mul_lt_mul_left this two_pi_pos.le
  have a : 0 < n := by exact_mod_cast hn0
  have b : n < 1 := by exact_mod_cast hn1
  omega

end PhysicsMath.CondensedMatter.OrbitalMagnetism
