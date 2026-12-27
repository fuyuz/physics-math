module

public import PhysicsMath.StatisticalMechanics.KineticTheory.BalanceLaws
public import PhysicsMath.StatisticalMechanics.KineticTheory.Euler
public import PhysicsMath.StatisticalMechanics.KineticTheory.HTheorem

/-!
# The relaxation-time model of Bhatnagar, Gross and Krook

With the collision operator replaced by `(M_f - f)/τ`, where `M_f` is the Maxwell distribution with
the density, velocity and temperature of `f`, the same conservation laws and an H-theorem hold.

## Physical assumptions
`SolvesRelaxationTime` (`Postulates.lean`): a model of the collisions, **not** a consequence of the
Boltzmann equation.

The regularity and decay are `HasGaussianDecay` and, for `log f`, `HasGaussianLowerBound`; `n > 0`
is needed to define the fields.

## Main results
- `thermalVariance_pos`
- `conservesCollisionInvariants_relaxation`, `SolvesRelaxationTime.balance_laws`
- `integral_relaxation_mul_log_nonpos`, `integral_relaxation_mul_log_eq_zero_iff`
- `SolvesRelaxationTime.entropy_balance_nonpos`, `SolvesRelaxationTime.antitone_H_of_homogeneous`

## References
- P. L. Bhatnagar, E. P. Gross, M. Krook, *A model for collision processes in gases*,
  Phys. Rev. **94** (1954) 511
-/

@[expose] public section

open MeasureTheory Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ContinuumMechanics.Thermodynamics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {f : PhaseDensity} {g : VectorField} {τ : ScalarField} {m : ℝ}

/-- A gas with a positive density has a positive temperature. -/
theorem thermalVariance_pos (hd : HasGaussianDecay f) (hf0 : ∀ y v, 0 ≤ f y v)
    (hn : ∀ y, 0 < numberDensity f y) (y : Event) : 0 < thermalVariance f y := by
  refine div_pos ?_ (mul_pos three_pos (hn y))
  set u := meanVelocity f y with hu
  have h0 : ∀ v, 0 ≤ radiusSq (v - u) * f y v := fun v =>
    mul_nonneg (radiusSq_nonneg _) (hf0 y v)
  have hi : Integrable fun v => radiusSq (v - u) * f y v :=
    integrable_mul_density hd (isPolyBounded_radiusSq_sub u)
      (by unfold radiusSq; fun_prop)
  refine (integral_nonneg h0).lt_of_ne fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg h0 hi).1 h.symm
  have hf : f y =ᵐ[volume] 0 := by
    filter_upwards [hz, volume.ae_ne u] with v hv hne
    have hr : radiusSq (v - u) ≠ 0 := (radiusSq_pos (sub_ne_zero.2 hne)).ne'
    exact (mul_eq_zero.1 hv).resolve_left hr
  exact (hn y).ne' (by rw [numberDensity, integral_congr_ae hf]; simp)

/-- The local Maxwell distribution of `f` is a local Maxwell distribution. -/
theorem isLocalMaxwellian_localMaxwellian (hd : HasGaussianDecay f) (hf0 : ∀ y v, 0 ≤ f y v)
    (hn : ∀ y, 0 < numberDensity f y) :
    IsLocalMaxwellian (localMaxwellian f) (numberDensity f) (meanVelocity f)
      (thermalVariance f) :=
  ⟨hn, thermalVariance_pos hd hf0 hn, fun _ => rfl⟩

theorem contDiff_thermalVariance (hd : HasGaussianDecay f)
    (hn : ∀ y, 0 < numberDensity f y) : ContDiff ℝ 1 (thermalVariance f) := by
  have e : thermalVariance f = fun y => 2 / 3 * specificEnergy f y := by
    funext y
    rw [thermalVariance, specificEnergy]
    ring
  rw [e]
  exact contDiff_const.mul (contDiff_specificEnergy hd hn)

theorem hasGaussianDecay_localMaxwellian (hd : HasGaussianDecay f) (hf0 : ∀ y v, 0 ≤ f y v)
    (hn : ∀ y, 0 < numberDensity f y) : HasGaussianDecay (localMaxwellian f) :=
  hasGaussianDecay_maxwellian (contDiff_numberDensity hd) (contDiff_meanVelocity hd hn)
    (contDiff_thermalVariance hd hn) (thermalVariance_pos hd hf0 hn)

/-- The mean of a collision invariant is given by the density, the velocity and the internal
energy. -/
theorem integral_mul_quadratic (hd : HasGaussianDecay f) {y : Event}
    (hn : numberDensity f y ≠ 0) (a : ℝ) (b : Velocity) (c : ℝ) :
    ∫ v, f y v * (a + b ⬝ᵥ v + c * radiusSq v)
      = a * numberDensity f y + numberDensity f y * (b ⬝ᵥ meanVelocity f y)
        + c * (numberDensity f y * radiusSq (meanVelocity f y)
          + ∫ v, radiusSq (v - meanVelocity f y) * f y v) := by
  have h1 : Integrable fun v => f y v * 1 := integrable_moment hd (isPolyTest_const 1) y
  have h2 : ∀ i : Fin 3, Integrable fun v => f y v * v i := fun i =>
    integrable_moment hd (isPolyTest_apply i) y
  have h3 : Integrable fun v => f y v * radiusSq v := integrable_moment hd isPolyTest_radiusSq y
  have e : (fun v => f y v * (a + b ⬝ᵥ v + c * radiusSq v)) = fun v =>
      a * (f y v * 1) + (∑ i, b i * (f y v * v i)) + c * (f y v * radiusSq v) := by
    funext v
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hs : Integrable fun v => ∑ i, b i * (f y v * v i) :=
    integrable_finsetSum _ fun i _ => (h2 i).const_mul _
  have has : Integrable fun v => a * (f y v * 1) + ∑ i, b i * (f y v * v i) :=
    (h1.const_mul a).add hs
  have m1 : ∫ v, f y v * 1 = numberDensity f y := moment_one_eq
  have m2 : ∀ i, ∫ v, f y v * v i = numberDensity f y * meanVelocity f y i := fun i =>
    moment_apply_eq hn i
  have m3 : ∫ v, f y v * radiusSq v = numberDensity f y * radiusSq (meanVelocity f y)
      + ∫ v, radiusSq (v - meanVelocity f y) * f y v := moment_radiusSq_eq hd hn
  rw [e, integral_add has (h3.const_mul c), integral_add (h1.const_mul a) hs,
    integral_finsetSum _ fun i _ => (h2 i).const_mul _]
  simp only [integral_const_mul, m1, m2, m3, dotProduct, Fin.sum_univ_three]
  ring

/-- The distribution `f` and its local Maxwell distribution have the same means of the collision
invariants. -/
theorem integral_localMaxwellian_mul_quadratic (hd : HasGaussianDecay f)
    (hf0 : ∀ y v, 0 ≤ f y v) (hn : ∀ y, 0 < numberDensity f y) (y : Event) (a : ℝ)
    (b : Velocity) (c : ℝ) :
    ∫ v, localMaxwellian f y v * (a + b ⬝ᵥ v + c * radiusSq v)
      = ∫ v, f y v * (a + b ⬝ᵥ v + c * radiusSq v) := by
  have hM := isLocalMaxwellian_localMaxwellian hd hf0 hn
  have hMd := hasGaussianDecay_localMaxwellian hd hf0 hn
  have h1 : numberDensity (localMaxwellian f) y = numberDensity f y :=
    congrFun hM.numberDensity_eq y
  have h2 : meanVelocity (localMaxwellian f) y = meanVelocity f y :=
    congrFun hM.meanVelocity_eq y
  have h3 : ∫ v, radiusSq (v - meanVelocity f y) * localMaxwellian f y v
      = ∫ v, radiusSq (v - meanVelocity f y) * f y v := by
    have h := congrFun hM.specificEnergy_eq y
    rw [specificEnergy, h1, h2, thermalVariance] at h
    have h0 := (hn y).ne'
    field_simp at h
    linarith
  rw [integral_mul_quadratic hMd (h1 ▸ (hn y).ne'), integral_mul_quadratic hd (hn y).ne', h1,
    h2, h3]

private theorem integrable_mul_quadratic (hd : HasGaussianDecay f) (y : Event) (a : ℝ)
    (b : Velocity) (c : ℝ) :
    Integrable fun v => f y v * (a + b ⬝ᵥ v + c * radiusSq v) := by
  have hb : IsPolyTest fun v : Velocity => b ⬝ᵥ v := by
    have e : (fun v : Velocity => b ⬝ᵥ v) = fun v => b 0 * v 0 + b 1 * v 1 + b 2 * v 2 := by
      funext v; simp [dotProduct, Fin.sum_univ_three]
    rw [e]
    have := fun i => (isPolyTest_const (d := 3) (b i)).mul (isPolyTest_apply i)
    exact ((this 0).add (this 1)).add (this 2)
  exact integrable_moment hd (((isPolyTest_const a).add hb).add
    ((isPolyTest_const c).mul isPolyTest_radiusSq)) y

/-- **The relaxation term conserves particles, momentum and energy.** -/
theorem conservesCollisionInvariants_relaxation (hd : HasGaussianDecay f)
    (hf0 : ∀ y v, 0 ≤ f y v) (hn : ∀ y, 0 < numberDensity f y) (τ : ScalarField) :
    ConservesCollisionInvariants fun y v => (localMaxwellian f y v - f y v) / τ y := by
  intro y a b c
  have e : (fun v => (localMaxwellian f y v - f y v) / τ y * (a + b ⬝ᵥ v + c * radiusSq v))
      = fun v => (τ y)⁻¹ * (localMaxwellian f y v * (a + b ⬝ᵥ v + c * radiusSq v)
        - f y v * (a + b ⬝ᵥ v + c * radiusSq v)) := by
    funext v
    ring
  have hMd := hasGaussianDecay_localMaxwellian hd hf0 hn
  rw [e, integral_const_mul, integral_sub (integrable_mul_quadratic hMd y a b c)
    (integrable_mul_quadratic hd y a b c), integral_localMaxwellian_mul_quadratic hd hf0 hn,
    sub_self, mul_zero]

/-- **The balance laws** of continuum mechanics hold in the relaxation-time model. -/
theorem SolvesRelaxationTime.balance_laws (hf : SolvesRelaxationTime τ g f)
    (hd : HasGaussianDecay f) (hn : ∀ y, 0 < numberDensity f y) (hg : Continuous g) (m : ℝ) :
    IsMassConserved (massDensity m f) (meanVelocity f) ∧
      IsMomentumBalanced (massDensity m f) (meanVelocity f) (kineticStress m f) g ∧
      IsAngularMomentumBalanced (massDensity m f) (meanVelocity f) (kineticStress m f) g ∧
      IsEnergyBalanced (massDensity m f) (specificEnergy f) (meanVelocity f) (kineticStress m f)
        (heatFlux m f) g 0 := by
  have hC := conservesCollisionInvariants_relaxation hd hf.nonneg hn τ
  exact ⟨isMassConserved hd hn hf.eq hC m, isMomentumBalanced hd hn hf.eq hC hg,
    isAngularMomentumBalanced hd hn hf.eq hC hg, isEnergyBalanced hd hn hf.eq hC hg⟩

/-! ### The H-theorem -/

section H

variable (hd : HasGaussianDecay f) (hl : HasGaussianLowerBound f)
  (hn : ∀ y, 0 < numberDensity f y)
include hd hl hn

/-- `∫ (M_f - f) log f` is the integral of `(M_f - f)(log f - log M_f) ≤ 0`. -/
private theorem integral_sub_mul_log (y : Event) :
    Integrable (fun v => (localMaxwellian f y v - f y v)
        * (log (f y v) - log (localMaxwellian f y v))) ∧
      ∫ v, (localMaxwellian f y v - f y v) * log (f y v)
        = ∫ v, (localMaxwellian f y v - f y v)
            * (log (f y v) - log (localMaxwellian f y v)) := by
  have hf0 : ∀ y v, 0 ≤ f y v := fun y v => (hl.pos y v).le
  have hθ := thermalVariance_pos hd hf0 hn y
  have hMd := hasGaussianDecay_localMaxwellian hd hf0 hn
  -- `log M_f` is a collision invariant
  obtain ⟨a, b, c, hlog⟩ : ∃ (a : ℝ) (b : Velocity) (c : ℝ),
      ∀ v, log (localMaxwellian f y v) = a + b ⬝ᵥ v + c * radiusSq v := by
    set u := meanVelocity f y with hu
    set θ := thermalVariance f y with hθd
    refine ⟨log (numberDensity f y / √(2 * π * θ) ^ 3) - radiusSq u / (2 * θ), θ⁻¹ • u,
      -(2 * θ)⁻¹, fun v => ?_⟩
    have hs : 0 < √(2 * π * θ) ^ 3 := pow_pos (sqrt_pos.2 (by positivity)) 3
    have hexp : radiusSq (v - u) = radiusSq v - 2 * (u ⬝ᵥ v) + radiusSq u := by
      simp only [radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
      ring
    rw [localMaxwellian, maxwellian, ← hu, ← hθd,
      log_mul (div_pos (hn y) hs).ne' (exp_pos _).ne', log_exp, hexp, smul_dotProduct,
      smul_eq_mul]
    field_simp
    ring
  have hzero : ∫ v, (localMaxwellian f y v - f y v) * log (localMaxwellian f y v) = 0 := by
    simp only [hlog, sub_mul]
    rw [integral_sub (integrable_mul_quadratic hMd y a b c)
      (integrable_mul_quadratic hd y a b c), integral_localMaxwellian_mul_quadratic hd hf0 hn,
      sub_self]
  have hpoly := hl.isPolyBounded_log hd y
  have hcont : Continuous fun v => log (f y v) :=
    (hd.continuous_right y).log fun v => (hl.pos y v).ne'
  have i1 : Integrable fun v => (localMaxwellian f y v - f y v) * log (f y v) := by
    simp only [sub_mul]
    exact ((hMd.isGaussianBounded y).integrable_mul (hMd.continuous_right y) hpoly hcont).sub
      ((hd.isGaussianBounded y).integrable_mul (hd.continuous_right y) hpoly hcont)
  have i2 : Integrable fun v => (localMaxwellian f y v - f y v)
      * log (localMaxwellian f y v) := by
    simp only [hlog, sub_mul]
    exact (integrable_mul_quadratic hMd y a b c).sub (integrable_mul_quadratic hd y a b c)
  refine ⟨by simp only [mul_sub]; exact i1.sub i2, ?_⟩
  simp only [mul_sub]
  rw [integral_sub i1 i2, hzero, sub_zero]

omit hd in
private theorem sub_mul_log_nonpos (y : Event) (v : Velocity) :
    (localMaxwellian f y v - f y v) * (log (f y v) - log (localMaxwellian f y v)) ≤ 0 ∨
      thermalVariance f y ≤ 0 := by
  rcases le_or_gt (thermalVariance f y) 0 with h | h
  · exact Or.inr h
  refine Or.inl ?_
  have hx := hl.pos y v
  have hM : 0 < localMaxwellian f y v := maxwellian_pos (hn y) h _ _
  rcases le_total (f y v) (localMaxwellian f y v) with h' | h'
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h') (sub_nonpos.2 (log_le_log hx h'))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h') (sub_nonneg.2 (log_le_log hM h'))

/-- **The H-theorem** of the relaxation-time model: `∫ (M_f - f) log f dv ≤ 0`. -/
theorem integral_relaxation_mul_log_nonpos (y : Event) :
    ∫ v, (localMaxwellian f y v - f y v) * log (f y v) ≤ 0 := by
  rw [(integral_sub_mul_log hd hl hn y).2]
  refine integral_nonpos fun v => ?_
  exact (sub_mul_log_nonpos hl hn y v).resolve_right
    (not_le.2 (thermalVariance_pos hd (fun y v => (hl.pos y v).le) hn y))

/-- Equality holds exactly in local equilibrium. -/
theorem integral_relaxation_mul_log_eq_zero_iff (y : Event) :
    ∫ v, (localMaxwellian f y v - f y v) * log (f y v) = 0 ↔ f y = localMaxwellian f y := by
  constructor
  swap
  · intro h
    simp [← h]
  intro h0
  have hf0 : ∀ y v, 0 ≤ f y v := fun y v => (hl.pos y v).le
  have hθ := thermalVariance_pos hd hf0 hn y
  have hMc : Continuous (localMaxwellian f y) := continuous_maxwellian _ _ _
  have hMpos : ∀ v, 0 < localMaxwellian f y v := fun v => maxwellian_pos (hn y) hθ _ _
  obtain ⟨hi, he⟩ := integral_sub_mul_log hd hl hn y
  have hz := (integral_eq_zero_iff_of_nonneg (fun v => neg_nonneg.2
    ((sub_mul_log_nonpos hl hn y v).resolve_right (not_le.2 hθ))) hi.neg).1
    (by
      change ∫ v, -((localMaxwellian f y v - f y v)
        * (log (f y v) - log (localMaxwellian f y v))) = 0
      rw [integral_neg, ← he, h0, neg_zero])
  have hae : f y =ᵐ[volume] localMaxwellian f y := by
    filter_upwards [hz] with v hv
    simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero, sub_eq_zero] at hv
    rcases hv with h | h
    · exact h.symm
    · exact log_injOn_pos (hl.pos y v) (hMpos v) h
  exact Measure.eq_of_ae_eq hae (hd.continuous_right y) hMc

/-- **The local H-theorem** of the relaxation-time model. -/
theorem SolvesRelaxationTime.entropy_balance_nonpos (hf : SolvesRelaxationTime τ g f)
    (y : Event) : partialDeriv 0 (entropyDensityH f) y + divergence (entropyFluxH f) y ≤ 0 := by
  have hf0 := hf.nonneg
  have hMd := hasGaussianDecay_localMaxwellian hd hf0 hn
  obtain ⟨_, h⟩ := entropy_balance_eq hf.eq hd hl y
  have hpoly := hl.isPolyBounded_log hd y
  have hcont : Continuous fun v => log (f y v) :=
    (hd.continuous_right y).log fun v => (hl.pos y v).ne'
  have i1 : Integrable fun v => (localMaxwellian f y v - f y v) * log (f y v) := by
    simp only [sub_mul]
    exact ((hMd.isGaussianBounded y).integrable_mul (hMd.continuous_right y) hpoly hcont).sub
      ((hd.isGaussianBounded y).integrable_mul (hd.continuous_right y) hpoly hcont)
  have i2 : Integrable fun v => localMaxwellian f y v - f y v := by
    have h1 := (integrable_moment hMd (isPolyTest_const 1) y).sub
      (integrable_moment hd (isPolyTest_const 1) y)
    exact h1.congr (Eventually.of_forall fun v => by simp)
  have hmass : ∫ v, (localMaxwellian f y v - f y v) = 0 := by
    have h1 := integrable_moment hMd (isPolyTest_const 1) y
    have h2 := integrable_moment hd (isPolyTest_const 1) y
    have h3 := integral_localMaxwellian_mul_quadratic hd hf0 hn y 1 0 0
    simp only [zero_dotProduct, zero_mul, add_zero, mul_one] at h3 h1 h2
    rw [integral_sub h1 h2, h3, sub_self]
  have hsplit : ∫ v, (log (f y v) + 1) * ((localMaxwellian f y v - f y v) / τ y)
      = (τ y)⁻¹ * ((∫ v, (localMaxwellian f y v - f y v) * log (f y v))
        + ∫ v, (localMaxwellian f y v - f y v)) := by
    rw [← integral_add i1 i2, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [h, hsplit, hmass, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hf.time_pos y).le)
    (integral_relaxation_mul_log_nonpos hd hl hn y)

/-- For a solution that does not depend on the position, `H(t) = ∫ f log f dv` does not
increase. -/
theorem SolvesRelaxationTime.antitone_H_of_homogeneous (hf : SolvesRelaxationTime τ g f)
    (hhom : ∀ y z : Event, y 0 = z 0 → f y = f z) :
    Antitone fun t => ∫ v, f (event t 0) v * log (f (event t 0) v) :=
  antitone_of_entropy_balance_nonpos hd hl hhom fun y =>
    hf.entropy_balance_nonpos hd hl hn y

end H

end PhysicsMath.StatisticalMechanics.KineticTheory
