module

public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Balance
public import PhysicsMath.StatisticalMechanics.KineticTheory.Transport
public import PhysicsMath.StatisticalMechanics.KineticTheory.WeakForm

/-!
# The balance laws of continuum mechanics from kinetic theory

If collisions conserve particles, momentum and energy, the moments of a solution of a kinetic
equation satisfy the balance of mass, momentum, angular momentum and energy, which
`ContinuumMechanics` postulates. The stress and the heat flux are moments of the distribution. The
gas is monatomic: the pressure is `p = (2/3) ρ e` always, also far from equilibrium.

## Physical assumptions
- `SatisfiesTransport` (`Postulates.lean`) with a right side that conserves the collision
  invariants; this holds for the Boltzmann equation (`SolvesBoltzmann`).
- The particles have no internal degrees of freedom and interact only at collisions, at one point.
  So there is no contribution of the interaction to the stress, the energy and the heat flux (no
  virial terms): this is the dilute gas.

The regularity and decay are `HasGaussianDecay`; `n > 0` is needed to define the mean velocity.

## Main results
- `conservesCollisionInvariants_collisionOperator`
- `isMassConserved`, `isMomentumBalanced`, `isAngularMomentumBalanced`, `isEnergyBalanced`
- `kineticPressure_eq`: `p = (2/3) ρ e`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
- E. M. Lifshitz, L. P. Pitaevskii, *Physical Kinetics*, §5
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ContinuumMechanics.Thermodynamics
open scoped Matrix

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {m : ℝ} {g : VectorField} {f C : PhaseDensity} {B : Velocity → Velocity → ℝ}

/-- The right side of a kinetic equation does not change the number of particles, their momentum
or their kinetic energy. -/
def ConservesCollisionInvariants (C : PhaseDensity) : Prop :=
  ∀ (y : Event) (a : ℝ) (b : Velocity) (c : ℝ),
    ∫ v, C y v * (a + b ⬝ᵥ v + c * radiusSq v) = 0

theorem conservesCollisionInvariants_collisionOperator (hB : IsCollisionKernel B)
    (hBg : HasModerateGrowth B) (hd : HasGaussianDecay f) :
    ConservesCollisionInvariants fun y v => collisionOperator B (f y) v := fun y a b c =>
  integral_collisionOperator_mul_quadratic hB hBg (hd.isGaussianBounded y)
    (hd.continuous_right y).measurable a b c

theorem ConservesCollisionInvariants.mass (h : ConservesCollisionInvariants C) (y : Event) :
    ∫ v, C y v = 0 := by
  simpa using h y 1 0 0

theorem ConservesCollisionInvariants.momentum (h : ConservesCollisionInvariants C) (y : Event)
    (i : Fin 3) : ∫ v, C y v * v i = 0 := by
  have := h y 0 (Pi.single i 1) 0
  simpa [single_dotProduct] using this

theorem ConservesCollisionInvariants.energy (h : ConservesCollisionInvariants C) (y : Event) :
    ∫ v, C y v * radiusSq v = 0 := by
  simpa using h y 0 0 1

/-! ### Test functions -/

theorem isPolyTest_radiusSq : IsPolyTest (radiusSq (d := 3)) := by
  have h : radiusSq (d := 3) = fun v => v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    funext v; simp [radiusSq, Fin.sum_univ_three, sq]
  rw [h]
  have := fun i => (isPolyTest_apply (d := 3) i).mul (isPolyTest_apply i)
  exact ((this 0).add (this 1)).add (this 2)

theorem partialDeriv_radiusSq (i : Fin 3) (v : Velocity) :
    partialDeriv i radiusSq v = 2 * v i := by
  have h := partialDeriv_radiusSq_add_rpow (x := v) (c := 1) (p := 1) i
    (by have := radiusSq_nonneg v; positivity)
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h
  have e : partialDeriv i (fun y : Velocity => radiusSq y + 1) v = partialDeriv i radiusSq v := by
    simp only [partialDeriv, fderiv_add_const]
  rw [← e, h]

/-! ### Moments about the mean velocity -/

section Central

variable (hd : HasGaussianDecay f) {y : Event}
include hd

/-- A polynomially bounded continuous function has a finite mean. -/
theorem integrable_mul_density {φ : Velocity → ℝ} (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * f y v :=
  ((hd.isGaussianBounded y).integrable_mul (hd.continuous_right y) hφ hφc).congr
    (Eventually.of_forall fun _ => mul_comm _ _)

private theorem integrable_central (i j : Fin 3) (u : Velocity) :
    Integrable (fun v => f y v) ∧ Integrable (fun v => (v i - u i) * f y v) ∧
      Integrable (fun v => (v i - u i) * (v j - u j) * f y v) ∧
      Integrable (fun v => radiusSq (v - u) * f y v) ∧
      Integrable (fun v => (v i - u i) * radiusSq (v - u) * f y v) := by
  have hr : Continuous fun v : Velocity => radiusSq (v - u) := by
    unfold radiusSq; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using integrable_mul_density hd (y := y) (isPolyBounded_const 1) continuous_const
  · exact integrable_mul_density hd (isPolyBounded_sub_apply u i) (by fun_prop)
  · exact integrable_mul_density hd
      ((isPolyBounded_sub_apply u i).mul (isPolyBounded_sub_apply u j)) (by fun_prop)
  · exact integrable_mul_density hd (isPolyBounded_radiusSq_sub u) hr
  · exact integrable_mul_density hd
      ((isPolyBounded_sub_apply u i).mul (isPolyBounded_radiusSq_sub u))
      ((show Continuous fun v : Velocity => v i - u i by fun_prop).mul hr)

/-- The first moment about the mean velocity vanishes. -/
theorem integral_sub_meanVelocity_mul (hn : numberDensity f y ≠ 0) (i : Fin 3) :
    ∫ v, (v i - meanVelocity f y i) * f y v = 0 := by
  have h0 := (integrable_central hd (y := y) i i 0).1
  have h1 : Integrable fun v => v i * f y v :=
    integrable_mul_density hd (isPolyBounded_apply i) (continuous_apply i)
  simp only [sub_mul]
  rw [integral_sub h1 (h0.const_mul _), integral_const_mul]
  have : meanVelocity f y i * ∫ v, f y v = ∫ v, v i * f y v := div_mul_cancel₀ _ hn
  rw [this, sub_self]

omit hd in
theorem moment_one_eq : moment f (fun _ => 1) y = numberDensity f y := by
  simp only [moment, numberDensity, mul_one]

omit hd in
theorem moment_apply_eq (hn : numberDensity f y ≠ 0) (i : Fin 3) :
    moment f (fun v => v i) y = numberDensity f y * meanVelocity f y i := by
  rw [meanVelocity, mul_div_cancel₀ _ hn]
  exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)

theorem moment_apply_mul_apply_eq (hn : numberDensity f y ≠ 0) (i j : Fin 3) :
    moment f (fun v => v i * v j) y
      = numberDensity f y * meanVelocity f y i * meanVelocity f y j
        + ∫ v, (v i - meanVelocity f y i) * (v j - meanVelocity f y j) * f y v := by
  set u := meanVelocity f y with hu
  have h1 : (fun v => f y v * (v i * v j))
      = fun v => (v i - u i) * (v j - u j) * f y v + u i * ((v j - u j) * f y v)
        + u j * ((v i - u i) * f y v) + u i * u j * f y v := by
    funext v; ring
  have i0 := (integrable_central hd (y := y) i j u).1
  have i1 := (integrable_central hd (y := y) i j u).2.1
  have j1 := (integrable_central hd (y := y) j i u).2.1
  have i2 := (integrable_central hd (y := y) i j u).2.2.1
  have s1 : Integrable fun v => (v i - u i) * (v j - u j) * f y v + u i * ((v j - u j) * f y v) :=
    i2.add (j1.const_mul _)
  have s2 : Integrable fun v => (v i - u i) * (v j - u j) * f y v + u i * ((v j - u j) * f y v)
      + u j * ((v i - u i) * f y v) := s1.add (i1.const_mul _)
  have hi0 := integral_sub_meanVelocity_mul hd hn i
  have hj0 := integral_sub_meanVelocity_mul hd hn j
  rw [← hu] at hi0 hj0
  rw [moment, h1, integral_add s2 (i0.const_mul _), integral_add s1 (i1.const_mul _),
    integral_add i2 (j1.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul,
    hi0, hj0, numberDensity]
  ring

theorem moment_radiusSq_eq (hn : numberDensity f y ≠ 0) :
    moment f radiusSq y
      = numberDensity f y * radiusSq (meanVelocity f y)
        + ∫ v, radiusSq (v - meanVelocity f y) * f y v := by
  have h : ∀ i : Fin 3, Integrable fun v => f y v * (v i * v i) := fun i =>
    (integrable_mul_density hd (y := y) ((isPolyBounded_apply i).mul (isPolyBounded_apply i))
      (by fun_prop)).congr (Eventually.of_forall fun _ => mul_comm _ _)
  have hc : ∀ i : Fin 3, Integrable fun v =>
      (v i - meanVelocity f y i) * (v i - meanVelocity f y i) * f y v := fun i =>
    (integrable_central hd (y := y) i i _).2.2.1
  have e1 : moment f radiusSq y = ∑ i, moment f (fun v => v i * v i) y := by
    simp only [moment]
    rw [← integral_finsetSum _ fun i _ => h i]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [radiusSq, Finset.mul_sum, sq]
  have e2 : ∫ v, radiusSq (v - meanVelocity f y) * f y v
      = ∑ i, ∫ v, (v i - meanVelocity f y i) * (v i - meanVelocity f y i) * f y v := by
    rw [← integral_finsetSum _ fun i _ => hc i]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [radiusSq, Finset.sum_mul, sq, Pi.sub_apply]
  rw [e1, e2]
  simp only [moment_apply_mul_apply_eq hd hn, Finset.sum_add_distrib, radiusSq, Finset.mul_sum,
    sq, mul_assoc]

theorem moment_apply_mul_radiusSq_eq (hn : numberDensity f y ≠ 0) (j : Fin 3) :
    moment f (fun v => v j * radiusSq v) y
      = numberDensity f y * radiusSq (meanVelocity f y) * meanVelocity f y j
        + meanVelocity f y j * (∫ v, radiusSq (v - meanVelocity f y) * f y v)
        + 2 * (∑ i, meanVelocity f y i
          * ∫ v, (v i - meanVelocity f y i) * (v j - meanVelocity f y j) * f y v)
        + ∫ v, (v j - meanVelocity f y j) * radiusSq (v - meanVelocity f y) * f y v := by
  set u := meanVelocity f y with hu
  have h1 : (fun v => f y v * (v j * radiusSq v))
      = fun v => radiusSq u * u j * f y v + radiusSq u * ((v j - u j) * f y v)
        + u j * (radiusSq (v - u) * f y v)
        + (∑ i, (2 * u j * u i) * ((v i - u i) * f y v))
        + (∑ i, (2 * u i) * ((v i - u i) * (v j - u j) * f y v))
        + (v j - u j) * radiusSq (v - u) * f y v := by
    funext v
    simp only [radiusSq, Fin.sum_univ_three, Pi.sub_apply]
    ring
  have I := fun i => integrable_central hd (y := y) i j u
  have J := integrable_central hd (y := y) j j u
  have t1 : Integrable fun v => radiusSq u * u j * f y v := (I 0).1.const_mul _
  have t2 : Integrable fun v => radiusSq u * ((v j - u j) * f y v) := J.2.1.const_mul _
  have t3 : Integrable fun v => u j * (radiusSq (v - u) * f y v) := J.2.2.2.1.const_mul _
  have t4 : Integrable fun v => ∑ i, (2 * u j * u i) * ((v i - u i) * f y v) :=
    integrable_finsetSum _ fun i _ => (I i).2.1.const_mul _
  have t5 : Integrable fun v => ∑ i, (2 * u i) * ((v i - u i) * (v j - u j) * f y v) :=
    integrable_finsetSum _ fun i _ => (I i).2.2.1.const_mul _
  have t6 : Integrable fun v => (v j - u j) * radiusSq (v - u) * f y v := J.2.2.2.2
  have s1 : Integrable fun v => radiusSq u * u j * f y v
      + radiusSq u * ((v j - u j) * f y v) := t1.add t2
  have s2 : Integrable fun v => radiusSq u * u j * f y v + radiusSq u * ((v j - u j) * f y v)
      + u j * (radiusSq (v - u) * f y v) := s1.add t3
  have s3 : Integrable fun v => radiusSq u * u j * f y v + radiusSq u * ((v j - u j) * f y v)
      + u j * (radiusSq (v - u) * f y v)
      + (∑ i, (2 * u j * u i) * ((v i - u i) * f y v)) := s2.add t4
  have s4 : Integrable fun v => radiusSq u * u j * f y v + radiusSq u * ((v j - u j) * f y v)
      + u j * (radiusSq (v - u) * f y v)
      + (∑ i, (2 * u j * u i) * ((v i - u i) * f y v))
      + (∑ i, (2 * u i) * ((v i - u i) * (v j - u j) * f y v)) := s3.add t5
  have h0 : ∀ i, ∫ v, (v i - u i) * f y v = 0 := fun i => by
    rw [hu]; exact integral_sub_meanVelocity_mul hd hn i
  rw [moment, h1, integral_add s4 t6, integral_add s3 t5, integral_add s2 t4, integral_add s1 t3,
    integral_add t1 t2, integral_finsetSum _ fun i _ => (I i).2.1.const_mul _,
    integral_finsetSum _ fun i _ => (I i).2.2.1.const_mul _]
  simp only [integral_const_mul, h0, mul_zero, Finset.sum_const_zero, add_zero, numberDensity,
    Finset.mul_sum, mul_assoc]
  ring

end Central

/-! ### Regularity of the fields -/

variable (hd : HasGaussianDecay f) (hn : ∀ y, 0 < numberDensity f y)
include hd

theorem contDiff_numberDensity : ContDiff ℝ 1 (numberDensity f) := by
  have h := contDiff_moment hd (isPolyTest_const (d := 3) 1)
  have e : (moment f fun _ => 1) = numberDensity f := funext fun y => moment_one_eq
  rwa [e] at h

theorem contDiff_massDensity : ContDiff ℝ 1 (massDensity m f) :=
  contDiff_const.mul (contDiff_numberDensity hd)

include hn

theorem contDiff_meanVelocity : ContDiff ℝ 1 (meanVelocity f) := by
  refine contDiff_pi.2 fun i => ?_
  have e : (fun y => meanVelocity f y i)
      = fun y => moment f (fun v => v i) y / numberDensity f y := by
    funext y
    rw [moment_apply_eq (hn y).ne', mul_div_cancel_left₀ _ (hn y).ne']
  rw [e]
  exact (contDiff_moment hd (isPolyTest_apply i)).div (contDiff_numberDensity hd)
    fun y => (hn y).ne'

theorem contDiff_kineticStress (i j : Fin 3) :
    ContDiff ℝ 1 fun y => kineticStress m f y i j := by
  have e : (fun y => kineticStress m f y i j)
      = fun y => -(m * (moment f (fun v => v i * v j) y
          - numberDensity f y * meanVelocity f y i * meanVelocity f y j)) := by
    funext y
    rw [moment_apply_mul_apply_eq hd (hn y).ne', kineticStress, Matrix.of_apply]
    ring
  rw [e]
  have hu := fun k => contDiff_pi.1 (contDiff_meanVelocity hd hn) k
  exact (contDiff_const.mul ((contDiff_moment hd ((isPolyTest_apply i).mul
    (isPolyTest_apply j))).sub (((contDiff_numberDensity hd).mul (hu i)).mul (hu j)))).neg

theorem contDiff_specificEnergy : ContDiff ℝ 1 (specificEnergy f) := by
  have e : specificEnergy f = fun y =>
      (moment f radiusSq y - numberDensity f y * radiusSq (meanVelocity f y))
        / (2 * numberDensity f y) := by
    funext y
    rw [moment_radiusSq_eq hd (hn y).ne', specificEnergy, add_sub_cancel_left]
  rw [e]
  refine ((contDiff_moment hd isPolyTest_radiusSq).sub ((contDiff_numberDensity hd).mul
    (contDiff_radiusSq.comp (contDiff_meanVelocity hd hn)))).div
    (contDiff_const.mul (contDiff_numberDensity hd)) fun y => ?_
  exact mul_ne_zero two_ne_zero (hn y).ne'

theorem contDiff_heatFlux : ContDiff ℝ 1 (heatFlux m f) := by
  refine contDiff_pi.2 fun j => ?_
  have e : (fun y => heatFlux m f y j) = fun y => m / 2
      * (moment f (fun v => v j * radiusSq v) y
        - numberDensity f y * radiusSq (meanVelocity f y) * meanVelocity f y j
        - meanVelocity f y j
          * (moment f radiusSq y - numberDensity f y * radiusSq (meanVelocity f y))
        - 2 * ∑ i, meanVelocity f y i * (moment f (fun v => v i * v j) y
          - numberDensity f y * meanVelocity f y i * meanVelocity f y j)) := by
    funext y
    simp only [moment_apply_mul_radiusSq_eq hd (hn y).ne', moment_radiusSq_eq hd (hn y).ne',
      moment_apply_mul_apply_eq hd (hn y).ne', add_sub_cancel_left, heatFlux]
    ring
  rw [e]
  have hu := fun k => contDiff_pi.1 (contDiff_meanVelocity hd hn) k
  have hnc := contDiff_numberDensity hd
  have hr : ContDiff ℝ 1 fun y => radiusSq (meanVelocity f y) :=
    contDiff_radiusSq.comp (contDiff_meanVelocity hd hn)
  refine contDiff_const.mul (((((contDiff_moment hd
    ((isPolyTest_apply j).mul isPolyTest_radiusSq)).sub ((hnc.mul hr).mul (hu j))).sub
    ((hu j).mul ((contDiff_moment hd isPolyTest_radiusSq).sub (hnc.mul hr))))).sub
    (contDiff_const.mul (ContDiff.sum fun i _ => (hu i).mul
      ((contDiff_moment hd ((isPolyTest_apply i).mul (isPolyTest_apply j))).sub
        ((hnc.mul (hu i)).mul (hu j))))))

/-! ### The balance laws -/

variable (hT : SatisfiesTransport g f C) (hC : ConservesCollisionInvariants C)
include hT hC

/-- **Balance of mass.** -/
theorem isMassConserved (m : ℝ) : IsMassConserved (massDensity m f) (meanVelocity f) := by
  have hρ := contDiff_massDensity (m := m) hd
  have hu := contDiff_meanVelocity hd hn
  rw [isMassConserved_iff hρ hu]
  refine ⟨hρ, hu, fun y => ?_⟩
  have h := (moment_equation hd hT (isPolyTest_const (d := 3) 1) y).2
  have h0 : ∀ i : Fin 3, partialDeriv i (fun _ : Velocity => (1 : ℝ)) = fun _ => 0 :=
    fun i => funext fun x => partialDeriv_const i 1 x
  have h3 : ∀ i : Fin 3, moment f (partialDeriv i fun _ => (1 : ℝ)) y = 0 := fun i => by
    simp [moment]
  have e0 : (moment f fun _ => 1) = numberDensity f := funext fun z => moment_one_eq
  have ej : ∀ j : Fin 3, (moment f fun v => v j)
      = fun z => numberDensity f z * meanVelocity f z j := fun j =>
    funext fun z => moment_apply_eq (hn z).ne' j
  simp only [h3, e0, mul_zero, Finset.sum_const_zero, zero_add, mul_one, hC.mass] at h
  simp only [ej] at h
  have d0 : partialDeriv 0 (massDensity m f) y = m * partialDeriv 0 (numberDensity f) y :=
    partialDeriv_const_mul m ((contDiff_numberDensity hd).differentiable one_ne_zero y)
  have dj : ∀ j : Fin 3, partialDeriv j.succ (fun z => massDensity m f z * meanVelocity f z j) y
      = m * partialDeriv j.succ (fun z => numberDensity f z * meanVelocity f z j) y := by
    intro j
    simp only [massDensity, mul_assoc]
    exact partialDeriv_const_mul m (((contDiff_numberDensity hd).mul
      (contDiff_pi.1 hu j)).differentiable one_ne_zero y)
  simp only [spatialDiv, d0, dj]
  rw [← Finset.mul_sum, ← mul_add, h, mul_zero]

/-- **Balance of momentum** with the stress `kineticStress` and the body force `g`. -/
theorem isMomentumBalanced (hg : Continuous g) :
    IsMomentumBalanced (massDensity m f) (meanVelocity f) (kineticStress m f) g := by
  intro i
  have hρ := contDiff_massDensity (m := m) hd
  have hu := contDiff_meanVelocity hd hn
  have e1 : (fun x => massDensity m f x * meanVelocity f x i)
      = fun x => m * moment f (fun v => v i) x := by
    funext x
    rw [moment_apply_eq (hn x).ne', massDensity, mul_assoc]
  have e2 : (fun x j => massDensity m f x * meanVelocity f x i * meanVelocity f x j
        - kineticStress m f x i j)
      = fun x j => m * moment f (fun v => v j * v i) x := by
    funext x j
    have h : (moment f fun v => v j * v i) = moment f fun v => v i * v j := by
      simp only [mul_comm]
    rw [h, moment_apply_mul_apply_eq hd (hn x).ne', massDensity, kineticStress, Matrix.of_apply]
    ring
  have hM : ContDiff ℝ 1 fun x => m * moment f (fun v => v i) x :=
    contDiff_const.mul (contDiff_moment hd (isPolyTest_apply i))
  have hF : ContDiff ℝ 1 fun x (j : Fin 3) => m * moment f (fun v => v j * v i) x :=
    contDiff_pi.2 fun j => contDiff_const.mul
      (contDiff_moment hd ((isPolyTest_apply j).mul (isPolyTest_apply i)))
  have hs : Continuous fun x => massDensity m f x * g x i :=
    hρ.continuous.mul ((continuous_apply i).comp hg)
  rw [e1, e2, isBalanced_iff hM hF hs]
  intro y
  have h := (moment_equation hd hT (isPolyTest_apply (d := 3) i) y).2
  have h3 : ∀ k : Fin 3, moment f (partialDeriv k fun v => v i) y
      = (Pi.single k 1 : Velocity) i * numberDensity f y := by
    intro k
    simp only [moment, partialDeriv_apply, numberDensity]
    rw [integral_mul_const, mul_comm]
  have hsum : ∑ k, g y k * ((Pi.single k 1 : Velocity) i * numberDensity f y)
      = g y i * numberDensity f y := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne (Ne.symm hk)])
      (by simp), Pi.single_eq_same, one_mul]
  simp only [h3, hsum, hC.momentum, add_zero] at h
  have d0 : partialDeriv 0 (fun x => m * moment f (fun v => v i) x) y
      = m * partialDeriv 0 (moment f fun v => v i) y :=
    partialDeriv_const_mul m
      ((contDiff_moment hd (isPolyTest_apply i)).differentiable one_ne_zero y)
  have dj : ∀ j : Fin 3, partialDeriv j.succ (fun x => m * moment f (fun v => v j * v i) x) y
      = m * partialDeriv j.succ (moment f fun v => v j * v i) y := fun j =>
    partialDeriv_const_mul m ((contDiff_moment hd
      ((isPolyTest_apply j).mul (isPolyTest_apply i))).differentiable one_ne_zero y)
  simp only [spatialDiv, d0, dj]
  rw [← Finset.mul_sum, ← mul_add, h, massDensity]
  ring

omit hT hC hn hd in
/-- The kinetic stress is symmetric. -/
theorem isSymm_kineticStress (y : Event) : (kineticStress m f y).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [kineticStress, Matrix.of_apply, mul_comm (_ - meanVelocity f y j)]

/-- **Balance of angular momentum.** -/
theorem isAngularMomentumBalanced (hg : Continuous g) :
    IsAngularMomentumBalanced (massDensity m f) (meanVelocity f) (kineticStress m f) g :=
  (isAngularMomentumBalanced_iff_isSymm (contDiff_massDensity hd) (contDiff_meanVelocity hd hn)
    (contDiff_kineticStress hd hn) hg (isMomentumBalanced hd hn hT hC hg)).2
    fun y => isSymm_kineticStress y

/-- **Balance of energy**, with the internal energy `specificEnergy`, the heat flux `heatFlux` and
no heat supply. -/
theorem isEnergyBalanced (hg : Continuous g) :
    IsEnergyBalanced (massDensity m f) (specificEnergy f) (meanVelocity f) (kineticStress m f)
      (heatFlux m f) g 0 := by
  have hρ := contDiff_massDensity (m := m) hd
  have hu := contDiff_meanVelocity hd hn
  unfold IsEnergyBalanced
  have e1 : (fun x => massDensity m f x
        * (specificEnergy f x + 1 / 2 * ∑ i, meanVelocity f x i ^ 2))
      = fun x => m / 2 * moment f radiusSq x := by
    funext x
    have h0 := (hn x).ne'
    have hr : ∑ i, meanVelocity f x i ^ 2 = radiusSq (meanVelocity f x) := rfl
    rw [moment_radiusSq_eq hd h0, massDensity, specificEnergy, hr]
    field_simp
    ring
  have e2 : (fun x j => massDensity m f x
          * (specificEnergy f x + 1 / 2 * ∑ i, meanVelocity f x i ^ 2) * meanVelocity f x j
        - ∑ i, meanVelocity f x i * kineticStress m f x i j + heatFlux m f x j)
      = fun x j => m / 2 * moment f (fun v => v j * radiusSq v) x := by
    funext x j
    have h0 := (hn x).ne'
    have he := congrFun e1 x
    rw [he]
    have hσ : ∑ i, meanVelocity f x i * kineticStress m f x i j
        = -(m * ∑ i, meanVelocity f x i
          * ∫ v, (v i - meanVelocity f x i) * (v j - meanVelocity f x j) * f x v) := by
      simp only [kineticStress, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hσ, moment_radiusSq_eq hd h0, moment_apply_mul_radiusSq_eq hd h0, heatFlux]
    ring
  have e3 : (fun x => massDensity m f x * ∑ i, g x i * meanVelocity f x i
        + massDensity m f x * (0 : ScalarField) x)
      = fun x => massDensity m f x * ∑ i, g x i * meanVelocity f x i := by
    funext x
    simp
  rw [e1, e2, e3]
  have hM : ContDiff ℝ 1 fun x => m / 2 * moment f radiusSq x :=
    contDiff_const.mul (contDiff_moment hd isPolyTest_radiusSq)
  have hF : ContDiff ℝ 1 fun x (j : Fin 3) => m / 2 * moment f (fun v => v j * radiusSq v) x :=
    contDiff_pi.2 fun j => contDiff_const.mul
      (contDiff_moment hd ((isPolyTest_apply j).mul isPolyTest_radiusSq))
  have hs : Continuous fun x => massDensity m f x * ∑ i, g x i * meanVelocity f x i :=
    hρ.continuous.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hg).mul (contDiff_pi.1 hu i).continuous)
  rw [isBalanced_iff hM hF hs]
  intro y
  have h := (moment_equation hd hT isPolyTest_radiusSq y).2
  have h3 : ∀ k : Fin 3, moment f (partialDeriv k radiusSq) y
      = 2 * (numberDensity f y * meanVelocity f y k) := by
    intro k
    have e : partialDeriv k (radiusSq (d := 3)) = fun v => 2 * v k :=
      funext fun v => partialDeriv_radiusSq k v
    rw [e, ← moment_apply_eq (hn y).ne']
    simp only [moment, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  simp only [h3, hC.energy, add_zero] at h
  have d0 : partialDeriv 0 (fun x => m / 2 * moment f radiusSq x) y
      = m / 2 * partialDeriv 0 (moment f radiusSq) y :=
    partialDeriv_const_mul _
      ((contDiff_moment hd isPolyTest_radiusSq).differentiable one_ne_zero y)
  have dj : ∀ j : Fin 3,
      partialDeriv j.succ (fun x => m / 2 * moment f (fun v => v j * radiusSq v) x) y
      = m / 2 * partialDeriv j.succ (moment f fun v => v j * radiusSq v) y := fun j =>
    partialDeriv_const_mul _ ((contDiff_moment hd
      ((isPolyTest_apply j).mul isPolyTest_radiusSq)).differentiable one_ne_zero y)
  simp only [spatialDiv, d0, dj]
  rw [← Finset.mul_sum, ← mul_add, h, massDensity, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit hT hC in
/-- **The equation of state of a monatomic gas**: `p = (2/3) ρ e`, for every distribution. -/
theorem kineticPressure_eq (y : Event) :
    kineticPressure m f y = 2 / 3 * (massDensity m f y * specificEnergy f y) := by
  have h : ∫ v, radiusSq (v - meanVelocity f y) * f y v
      = ∑ i, ∫ v, (v i - meanVelocity f y i) * (v i - meanVelocity f y i) * f y v := by
    rw [← integral_finsetSum _ fun i _ => (integrable_central hd (y := y) i i _).2.2.1]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [radiusSq, Finset.sum_mul, sq, Pi.sub_apply]
  have h0 := (hn y).ne'
  have htr : (kineticStress m f y).trace = -(m * ∫ v, radiusSq (v - meanVelocity f y) * f y v) := by
    rw [h, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rfl
  rw [kineticPressure, htr, massDensity, specificEnergy]
  field_simp

end PhysicsMath.StatisticalMechanics.KineticTheory
