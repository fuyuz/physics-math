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
# Magnetic orbits and the area of a star-shaped orbit

The semiclassical equations of motion of an electron of a band of the plane in a magnetic field:
conservation of the energy, the orbit in space, star-shaped orbits `ε(r(θ, E) (cos θ, sin θ)) = E`
and the derivative `dA/dE` of the area that they enclose.

## Physical assumptions
The **semiclassical equations of motion** are an input that describes the model.

## Main definitions
- `IsMagneticOrbit ħ e B ε k`, `IsStarShapedBand ε r I`, `orbitArea r E`

## Main results
- `IsMagneticOrbit.energy_eq`, `IsMagneticOrbit.position_sub_eq`
- `hasDerivAt_orbitArea`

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

/-- A linear functional on the plane in terms of its values on the basis. -/
theorem clm_prod (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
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

/-- The radius is differentiable in the angle and the energy together. -/
theorem IsStarShapedBand.differentiableAt_uncurry (h : IsStarShapedBand ε r I)
    (hE : E ∈ I) (θ : ℝ) : DifferentiableAt ℝ (Function.uncurry r) (θ, E) :=
  (h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_univ.prod h.isOpen).mem_nhds ⟨mem_univ _, hE⟩)

/-- The radius is differentiable in the energy. -/
theorem IsStarShapedBand.hasDerivAt_energy (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (θ : ℝ) : HasDerivAt (r θ) (deriv (r θ) E) E := by
  have d : DifferentiableAt ℝ (fun F => r θ F) E :=
    (h.differentiableAt_uncurry hE θ).comp E
      ((differentiableAt_const θ).prodMk differentiableAt_id)
  exact d.hasDerivAt

/-- The radius is differentiable in the angle. -/
theorem IsStarShapedBand.hasDerivAt_angle (h : IsStarShapedBand ε r I) (hE : E ∈ I)
    (θ : ℝ) : HasDerivAt (fun θ => r θ E) (deriv (fun θ => r θ E) θ) θ := by
  have d : DifferentiableAt ℝ (fun θ => r θ E) θ :=
    DifferentiableAt.comp (g := Function.uncurry r) (f := fun θ => (θ, E)) θ
      (h.differentiableAt_uncurry hE θ)
      (differentiableAt_id.prodMk (differentiableAt_const E))
  exact d.hasDerivAt

/-- The derivative of the radius is continuous. -/
theorem IsStarShapedBand.continuousOn_deriv (h : IsStarShapedBand ε r I) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (r p.1) p.2) (univ ×ˢ I) := by
  have c := (h.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_univ.prod h.isOpen)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  refine c.congr fun p hp => ?_
  have d := (h.differentiableAt_uncurry hp.2 p.1).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact d.deriv

/-- The radius is a continuous function of the angle. -/
theorem IsStarShapedBand.continuous_radius (h : IsStarShapedBand ε r I) (hE : E ∈ I) :
    Continuous fun θ => r θ E :=
  continuous_iff_continuousAt.2 fun θ => (h.hasDerivAt_angle hE θ).continuousAt

/-- `∂r/∂E` is a continuous function of the angle. -/
theorem IsStarShapedBand.continuous_deriv_energy (h : IsStarShapedBand ε r I)
    (hE : E ∈ I) : Continuous fun θ => deriv (r θ) E :=
  h.continuousOn_deriv.comp_continuous (f := fun θ => (θ, E)) (by fun_prop)
    fun _ => ⟨mem_univ _, hE⟩

/-- The derivative of the radius is periodic in the angle. -/
theorem IsStarShapedBand.periodic_deriv (h : IsStarShapedBand ε r I) (hE : E ∈ I) :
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

end PhysicsMath.CondensedMatter.OrbitalMagnetism
