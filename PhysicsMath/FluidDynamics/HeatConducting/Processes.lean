module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Balance
public import PhysicsMath.ContinuumMechanics.Thermodynamics.FourierLaw
public import PhysicsMath.FluidDynamics.HeatConducting.Postulates
public import PhysicsMath.FluidDynamics.Viscous.Energy

/-!
# The processes of a heat-conducting fluid

For smooth constitutive functions, every smooth density that solves the continuity equation, every
smooth velocity and every smooth positive temperature form a process: the body force and the heat
supply are determined by the balance of momentum and of energy.

## Physical assumptions
- Those of `Postulates.lean`.

## Main results
- `Fluid.isFourierHeatFlux`: the heat flux of the fluid obeys Fourier's law as postulated
- `Fluid.isProcess`: the fields with `F.bodyForce` and `F.heatSupply` are a process
- `Fluid.IsProcess.entropyProduction_eq`: in every process,
  `T (production) = ρ (T ∂s/∂T - ∂e/∂T) DT/Dt + (ρ² (∂e/∂ρ - T ∂s/∂ρ) - p) div v + D + k |∇T|² / T`
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous
open scoped Matrix

namespace PhysicsMath.FluidDynamics.HeatConducting

namespace Fluid

variable (F : Fluid) {ρ T r : ScalarField} {v b : VectorField}

/-- The heat flux `-k ∇T` is a linear function of `∇T` without a preferred direction. -/
theorem isFourierHeatFlux (ρ T : ScalarField) :
    IsFourierHeatFlux (fun x => -(F.conductivity (T x) (ρ x)) • LinearMap.id) T
      (F.heatFlux ρ T) where
  isotropic x := (isIsotropicConduction_iff _).2
    ⟨F.conductivity (T x) (ρ x), fun g => by simp⟩
  flux_eq x := by simp [heatFlux]

theorem isOpen_states : IsOpen states := isOpen_Ioi.prod isOpen_Ioi

/-! ### Constitutive functions of smooth fields -/

theorem contDiff_comp {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) states)
    (hT : ContDiff ℝ 1 T) (hρ : ContDiff ℝ 1 ρ) (hT0 : ∀ x, 0 < T x) (hρ0 : ∀ x, 0 < ρ x) :
    ContDiff ℝ 1 fun x => f (T x) (ρ x) :=
  hf.comp_contDiff (hT.prodMk hρ) fun x => Set.mk_mem_prod (hT0 x) (hρ0 x)

/-- The chain rule `∂_κ f(T, ρ) = (∂f/∂T) ∂_κ T + (∂f/∂ρ) ∂_κ ρ`. -/
theorem partialDeriv_comp {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) states)
    {x : Event} (hT : DifferentiableAt ℝ T x) (hρ : DifferentiableAt ℝ ρ x) (hT0 : 0 < T x)
    (hρ0 : 0 < ρ x) (κ : Fin 4) :
    partialDeriv κ (fun y => f (T y) (ρ y)) x
      = deriv (fun τ => f τ (ρ x)) (T x) * partialDeriv κ T x
        + deriv (f (T x)) (ρ x) * partialDeriv κ ρ x := by
  have hL : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (T x, ρ x))
      (T x, ρ x) :=
    ((hf.contDiffAt (isOpen_states.mem_nhds (Set.mk_mem_prod hT0 hρ0))).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (Function.uncurry f) (T x, ρ x)
  have hid : ∀ c : ℝ, HasDerivAt (fun τ : ℝ => τ) 1 c := fun c => hasDerivAt_id c
  have d1 : HasDerivAt (fun τ => (τ, ρ x)) (1, 0) (T x) :=
    (hid (T x)).prodMk (hasDerivAt_const (T x) (ρ x))
  have d2 : HasDerivAt (fun τ => (T x, τ)) (0, 1) (ρ x) :=
    (hasDerivAt_const (ρ x) (T x)).prodMk (hid (ρ x))
  have h1 : deriv (fun τ => f τ (ρ x)) (T x) = L (1, 0) := by
    have c := hL.comp_hasDerivAt_of_eq (T x) d1 rfl
    exact c.deriv
  have h2 : deriv (f (T x)) (ρ x) = L (0, 1) := by
    have c := hL.comp_hasDerivAt_of_eq (ρ x) d2 rfl
    exact c.deriv
  have h3 : HasFDerivAt (fun y => f (T y) (ρ y))
      (L.comp ((fderiv ℝ T x).prod (fderiv ℝ ρ x))) x :=
    hL.comp (f := fun y => (T y, ρ y)) x (hT.hasFDerivAt.prodMk hρ.hasFDerivAt)
  have hsplit : ∀ c d : ℝ, L (c, d) = c * L (1, 0) + d * L (0, 1) := by
    intro c d
    have : ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [partialDeriv, h3.fderiv, h1, h2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, hsplit]
  unfold partialDeriv
  ring

/-- The material derivative of a constitutive function of the fields. -/
theorem materialDeriv_comp {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (Function.uncurry f) states)
    {x : Event} (hT : DifferentiableAt ℝ T x) (hρ : DifferentiableAt ℝ ρ x) (hT0 : 0 < T x)
    (hρ0 : 0 < ρ x) :
    materialDeriv v (fun y => f (T y) (ρ y)) x
      = deriv (fun τ => f τ (ρ x)) (T x) * materialDeriv v T x
        + deriv (f (T x)) (ρ x) * materialDeriv v ρ x := by
  simp only [materialDeriv, partialDeriv_comp hf hT hρ hT0 hρ0, Fin.sum_univ_three]
  ring

theorem contDiff_spatialGradient (hT : ContDiff ℝ 2 T) (j : Fin 3) :
    ContDiff ℝ 1 fun x => spatialGradient T x j :=
  contDiff_partialDeriv (n := 1) hT

section Smooth

variable {F} (hF : F.IsSmooth) (hρ : ContDiff ℝ 1 ρ) (hv : ContDiff ℝ 2 v) (hT : ContDiff ℝ 2 T)
  (hρ0 : ∀ x, 0 < ρ x) (hT0 : ∀ x, 0 < T x)

include hF hρ hT hρ0 hT0

theorem contDiff_energyField : ContDiff ℝ 1 (F.energyField ρ T) :=
  contDiff_comp hF.energy (hT.of_le one_le_two) hρ hT0 hρ0

theorem contDiff_entropyField : ContDiff ℝ 1 (F.entropyField ρ T) :=
  contDiff_comp hF.entropy (hT.of_le one_le_two) hρ hT0 hρ0

theorem contDiff_heatFlux : ContDiff ℝ 1 (F.heatFlux ρ T) :=
  ((contDiff_comp hF.conductivity (hT.of_le one_le_two) hρ hT0 hρ0).smul
    (contDiff_pi.2 (contDiff_spatialGradient hT))).neg

include hv

theorem contDiff_stress (i j : Fin 3) : ContDiff ℝ 1 fun x => F.stress ρ v T x i j := by
  have hT1 : ContDiff ℝ 1 T := hT.of_le one_le_two
  have h : (fun x => F.stress ρ v T x i j) = fun x =>
      (if i = j then -F.pressureField ρ T x + F.lam (T x) (ρ x) * divergence v x else 0)
        + F.mu (T x) (ρ x) * (partialDeriv j.succ (fun y => v y i) x
          + partialDeriv i.succ (fun y => v y j) x) :=
    funext fun x => congrFun (newtonianStress_apply (lam := F.lam (T x) (ρ x))
      (mu := F.mu (T x) (ρ x)) (p := F.pressureField ρ T) (v := v) i j) x
  rw [h]
  refine ContDiff.add ?_ ((contDiff_comp hF.mu hT1 hρ hT0 hρ0).mul
    ((contDiff_partialDeriv_velocity hv _ _).add (contDiff_partialDeriv_velocity hv _ _)))
  split
  · exact (contDiff_comp hF.pressure hT1 hρ hT0 hρ0).neg.add
      ((contDiff_comp hF.lam hT1 hρ hT0 hρ0).mul (contDiff_divergence hv))
  · exact contDiff_const

end Smooth

/-! ### The force and the heat that a motion needs -/

/-- The body force per mass that the balance of momentum requires for the fields `ρ`, `v`, `T`. -/
noncomputable def bodyForce (ρ : ScalarField) (v : VectorField) (T : ScalarField) :
    VectorField := fun x i =>
  (ρ x * materialDeriv v (fun y => v y i) x - tensorDivergence (F.stress ρ v T) x i) / ρ x

/-- The heat supply per mass that the balance of energy requires for the fields `ρ`, `v`, `T`. -/
noncomputable def heatSupply (ρ : ScalarField) (v : VectorField) (T : ScalarField) :
    ScalarField := fun x =>
  (ρ x * materialDeriv v (F.energyField ρ T) x - stressPower (F.stress ρ v T) v x
    + divergence (F.heatFlux ρ T) x) / ρ x

theorem continuous_materialDeriv {f : ScalarField} (hv : Continuous v) (hf : ContDiff ℝ 1 f) :
    Continuous (materialDeriv v f) :=
  (continuous_partialDeriv hf).add (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hv).mul (continuous_partialDeriv hf))

/-- **Every smooth motion is a process**: a density and a velocity that solve the continuity
equation and any smooth positive temperature, with the body force and the heat supply that they
need. -/
theorem isProcess (hF : F.IsSmooth) (hc : SolvesContinuity ρ v) (hv : ContDiff ℝ 2 v)
    (hT : ContDiff ℝ 2 T) (hρ0 : ∀ x, 0 < ρ x) (hT0 : ∀ x, 0 < T x) :
    F.IsProcess ρ v T (F.bodyForce ρ v T) (F.heatSupply ρ v T) := by
  have hρ := hc.contDiff_density
  have hv1 := hc.contDiff_velocity
  have hσ := contDiff_stress hF hρ hv hT hρ0 hT0
  have he := contDiff_energyField hF hρ hT hρ0 hT0
  have hq := contDiff_heatFlux hF hρ hT hρ0 hT0
  have hmass : IsMassConserved ρ v := (isMassConserved_iff hρ hv1).2 hc
  have hdσ : ∀ i j (κ : Fin 4), Continuous (partialDeriv κ fun x => F.stress ρ v T x i j) :=
    fun i j κ => continuous_partialDeriv (hσ i j)
  have hb : Continuous (F.bodyForce ρ v T) := continuous_pi fun i =>
    ((hρ.continuous.mul (continuous_materialDeriv hv1.continuous (contDiff_pi.1 hv1 i))).sub
      (continuous_finsetSum _ fun j _ => hdσ i j j.succ)).div hρ.continuous fun x => (hρ0 x).ne'
  have hpow : Continuous (stressPower (F.stress ρ v T) v) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hσ i j).continuous.mul (continuous_partialDeriv (contDiff_pi.1 hv1 i))
  have hr : Continuous (F.heatSupply ρ v T) :=
    (((hρ.continuous.mul (continuous_materialDeriv hv1.continuous he)).sub hpow).add
      (continuous_finsetSum _ fun j _ => continuous_partialDeriv (contDiff_pi.1 hq j))).div
      hρ.continuous fun x => (hρ0 x).ne'
  have hmom : IsMomentumBalanced ρ v (F.stress ρ v T) (F.bodyForce ρ v T) := by
    refine (isMomentumBalanced_iff hρ hv1 hσ hb hmass).2 ⟨hv1, hσ, fun x i => ?_⟩
    have := (hρ0 x).ne'
    simp only [bodyForce]
    field_simp
    ring
  refine ⟨hρ, hv, hT, hρ0, hT0, hb, hr, hmass, hmom, ?_⟩
  refine (isEnergyBalanced_iff hρ he hv1 hσ hq hb hr hmass hmom).2 fun x => ?_
  have := (hρ0 x).ne'
  simp only [heatSupply]
  field_simp
  ring

/-! ### The entropy production of a process -/

/-- The power of the stress of the fluid is `-p div v + D`. -/
theorem stressPower_stress (ρ : ScalarField) (v : VectorField) (T : ScalarField) (x : Event) :
    stressPower (F.stress ρ v T) v x
      = -(F.pressure (T x) (ρ x) * divergence v x)
        + dissipation (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (gradient v x) := by
  rw [← trace_gradient]
  simp only [stressPower, stress, pressureField, newtonianStress, dissipation, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace_fin_three, Fin.sum_univ_three,
    Fin.reduceEq, ite_true, ite_false]
  ring

variable {F}

/-- The entropy production of a process, with the body force and the heat supply eliminated. -/
theorem IsProcess.entropyProduction_eq (hF : F.IsSmooth) (h : F.IsProcess ρ v T b r)
    (x : Event) :
    T x * entropyProduction ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r x
      = ρ x * (T x * deriv (fun τ => F.entropy τ (ρ x)) (T x)
            - deriv (fun τ => F.energy τ (ρ x)) (T x)) * materialDeriv v T x
        + (ρ x ^ 2 * (deriv (F.energy (T x)) (ρ x) - T x * deriv (F.entropy (T x)) (ρ x))
            - F.pressure (T x) (ρ x)) * divergence v x
        + dissipation (F.lam (T x) (ρ x)) (F.mu (T x) (ρ x)) (gradient v x)
        + F.conductivity (T x) (ρ x) * (∑ j, spatialGradient T x j ^ 2) / T x := by
  obtain ⟨hρ, hv, hT, hρ0, hT0, hb, hr, hmass, hmom, hen⟩ := h
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  have he := contDiff_energyField hF hρ hT hρ0 hT0
  have hq := contDiff_heatFlux hF hρ hT hρ0 hT0
  have hσ := contDiff_stress hF hρ hv hT hρ0 hT0
  have heq := (isEnergyBalanced_iff hρ he hv1 hσ hq hb hr hmass hmom).1 hen x
  rw [temperature_mul_entropyProduction hq (hT.of_le one_le_two) x (hT0 x).ne' heq,
    stressPower_stress]
  have dT : DifferentiableAt ℝ T x := hT.differentiable two_ne_zero x
  have dρ : DifferentiableAt ℝ ρ x := hρ.differentiable one_ne_zero x
  have hs : materialDeriv v (F.entropyField ρ T) x = _ :=
    materialDeriv_comp hF.entropy dT dρ (hT0 x) (hρ0 x)
  have hu : materialDeriv v (F.energyField ρ T) x = _ :=
    materialDeriv_comp hF.energy dT dρ (hT0 x) (hρ0 x)
  have hflux : ∑ j, F.heatFlux ρ T x j * spatialGradient T x j
      = -(F.conductivity (T x) (ρ x) * ∑ j, spatialGradient T x j ^ 2) := by
    simp only [heatFlux, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hs, hu, hflux, materialDeriv_density ((isMassConserved_iff hρ hv1).1 hmass)]
  ring

/-- The second law holds in a process if and only if its entropy production is nowhere negative. -/
theorem IsProcess.isSecondLaw_iff (hF : F.IsSmooth) (h : F.IsProcess ρ v T b r) :
    IsSecondLaw ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r
      ↔ ∀ x, 0 ≤ entropyProduction ρ (F.entropyField ρ T) v (F.heatFlux ρ T) T r x :=
  isSecondLaw_iff_entropyProduction_nonneg h.contDiff_density
    (contDiff_entropyField hF h.contDiff_density h.contDiff_temperature h.density_pos
      h.temperature_pos)
    (h.contDiff_velocity.of_le one_le_two)
    (contDiff_heatFlux hF h.contDiff_density h.contDiff_temperature h.density_pos
      h.temperature_pos)
    (h.contDiff_temperature.of_le one_le_two) (fun x => (h.temperature_pos x).ne')
    h.continuous_supply h.mass

end Fluid

end PhysicsMath.FluidDynamics.HeatConducting
