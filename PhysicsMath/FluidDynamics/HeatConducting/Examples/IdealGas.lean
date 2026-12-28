module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.FluidDynamics.HeatConducting.EntropyProduction

/-!
# Example: the ideal gas

The ideal gas `p = R ρ T`, `e = c T`, `s = c log T - R log ρ` satisfies the Gibbs relation, so it
obeys the second law in every process if its viscosities and conductivity are not negative. A gas
that rotates rigidly with the angular velocity `ω` at a uniform temperature, with the density
`ρ₀ exp (ω² (x₁² + x₂²) / (2 R T₀))`, is a process without body force and heat supply. It produces
no entropy.

## Physical assumptions
- Those of `HeatConducting/Postulates.lean`, with the constitutive functions of an ideal gas and
  constant coefficients.

## Main results
- `isAdmissible`, `satisfiesSecondLaw`
- `rotation_isProcess`, `rotation_secondLaw`, `rotation_entropyProduction`

## Not covered
- The walls of a rotating vessel: the gas fills all of space, with a density that grows without
  bound away from the axis.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §43
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Viscous
open scoped Matrix

namespace PhysicsMath.FluidDynamics.HeatConducting.IdealGas

/-- The ideal gas with the gas constant `R` per mass and the specific heat `c`. -/
noncomputable def idealGas (R c lam mu k : ℝ) : Fluid where
  energy T _ := c * T
  entropy T ρ := c * Real.log T - R * Real.log ρ
  pressure T ρ := R * ρ * T
  lam _ _ := lam
  mu _ _ := mu
  conductivity _ _ := k

variable (R c lam mu k : ℝ)

theorem isSmooth : (idealGas R c lam mu k).IsSmooth where
  energy := (contDiff_const.mul contDiff_fst).contDiffOn
  entropy := by
    have h1 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => Real.log x.1) Fluid.states :=
      contDiff_fst.contDiffOn.log fun x (h : x ∈ Fluid.states) => (Set.mem_Ioi.1 h.1).ne'
    have h2 : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => Real.log x.2) Fluid.states :=
      contDiff_snd.contDiffOn.log fun x (h : x ∈ Fluid.states) => (Set.mem_Ioi.1 h.2).ne'
    exact (contDiffOn_const.mul h1).sub (contDiffOn_const.mul h2)
  pressure := ((contDiff_const.mul contDiff_snd).mul contDiff_fst).contDiffOn
  lam := contDiffOn_const
  mu := contDiffOn_const
  conductivity := contDiffOn_const

/-- The ideal gas satisfies the Gibbs relation, so it is admissible if the coefficients are not
negative. -/
theorem isAdmissible (hmu : 0 ≤ mu) (hbulk : 0 ≤ 3 * lam + 2 * mu) (hk : 0 ≤ k) :
    (idealGas R c lam mu k).IsAdmissible := by
  have key : ∀ T ρ : ℝ, 0 < T → 0 < ρ →
      (idealGas R c lam mu k).entropy T ρ
          = -deriv (fun τ => (idealGas R c lam mu k).freeEnergy τ ρ) T
        ∧ (idealGas R c lam mu k).pressure T ρ
          = ρ ^ 2 * deriv ((idealGas R c lam mu k).freeEnergy T) ρ := by
    intro T ρ hT hρ
    have hρ0 := hρ.ne'
    refine (Fluid.gibbs_iff (isSmooth R c lam mu k) hT hρ).2 ⟨?_, ?_⟩
    · dsimp only [idealGas]
      rw [(((Real.hasDerivAt_log hT.ne').const_mul c).sub_const _).deriv,
        ((hasDerivAt_id' T).const_mul c).deriv]
      field_simp
    · dsimp only [idealGas]
      rw [(((Real.hasDerivAt_log hρ0).const_mul R).const_sub _).deriv, deriv_const]
      field_simp
      ring
  exact
    { entropy_eq := fun T ρ hT hρ => (key T ρ hT hρ).1
      pressure_eq := fun T ρ hT hρ => (key T ρ hT hρ).2
      mu_nonneg := fun _ _ _ _ => hmu
      bulk_nonneg := fun _ _ _ _ => hbulk
      conductivity_nonneg := fun _ _ _ _ => hk }

/-- The ideal gas obeys the second law in every process. -/
theorem satisfiesSecondLaw (hmu : 0 ≤ mu) (hbulk : 0 ≤ 3 * lam + 2 * mu) (hk : 0 ≤ k) :
    (idealGas R c lam mu k).SatisfiesSecondLaw :=
  (Fluid.satisfiesSecondLaw_iff (isSmooth R c lam mu k)).2 (isAdmissible R c lam mu k hmu hbulk hk)

/-! ### Rigid rotation -/

/-- The velocity `ω (-x₂, x₁, 0)` of a rigid rotation about the third axis. -/
def velocity (ω : ℝ) : VectorField := linearField !![0, -ω, 0; ω, 0, 0; 0, 0, 0]

/-- The density `ρ₀ exp (ω² (x₁² + x₂²) / (2 R T₀))`. -/
noncomputable def density (R T₀ ρ₀ ω : ℝ) : ScalarField := fun x =>
  ρ₀ * Real.exp (ω ^ 2 / (2 * R * T₀) * (x 1 ^ 2 + x 2 ^ 2))

variable (T₀ ρ₀ ω : ℝ)

/-- The flow is not zero. -/
theorem velocity_ne_zero (hω : ω ≠ 0) : velocity ω ≠ 0 := by
  intro h
  have := congrFun (congrFun h (event 0 ![1, 0, 0])) 1
  simp [velocity, linearField, Fin.sum_univ_three, event] at this
  exact hω this

theorem contDiff_density {n : WithTop ℕ∞} : ContDiff ℝ n (density R T₀ ρ₀ ω) := by
  have h : ∀ i : Fin 4, ContDiff ℝ n fun x : Event => x i := fun i =>
    contDiff_pi.1 contDiff_id i
  exact contDiff_const.mul (contDiff_const.mul (((h 1).pow 2).add ((h 2).pow 2))).exp

theorem partialDeriv_density (x : Event) (i : Fin 4) :
    partialDeriv i (density R T₀ ρ₀ ω) x
      = density R T₀ ρ₀ ω x * (ω ^ 2 / (R * T₀))
        * (x 1 * (Pi.single i 1 : Event) 1 + x 2 * (Pi.single i 1 : Event) 2) := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x).pow 2)).const_mul
      (ω ^ 2 / (2 * R * T₀))).exp.const_mul ρ₀
  unfold partialDeriv density
  erw [h.fderiv]
  simp
  ring

theorem velocity_apply (x : Event) :
    velocity ω x 0 = -ω * x 2 ∧ velocity ω x 1 = ω * x 1 ∧ velocity ω x 2 = 0 := by
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [velocity, linearField, Fin.sum_univ_three, e1, e2]

theorem gradient_velocity (x : Event) :
    gradient (velocity ω) x = !![0, -ω, 0; ω, 0, 0; 0, 0, 0] :=
  gradient_linearField _ x

theorem solvesContinuity : SolvesContinuity (density R T₀ ρ₀ ω) (velocity ω) := by
  have hv : ContDiff ℝ 1 (velocity ω) := contDiff_linearField _
  refine ⟨contDiff_density R T₀ ρ₀ ω, hv, fun x => ?_⟩
  have dρ : DifferentiableAt ℝ (density R T₀ ρ₀ ω) x :=
    (contDiff_density R T₀ ρ₀ ω (n := 1)).differentiable one_ne_zero x
  have dv : ∀ j, DifferentiableAt ℝ (fun y => velocity ω y j) x := fun j =>
    (contDiff_pi.1 hv j).differentiable one_ne_zero x
  have hdiv : ∀ j : Fin 3, partialDeriv j.succ (fun y => velocity ω y j) x = 0 := fun j => by
    have h : partialDeriv j.succ (fun y => velocity ω y j) x = gradient (velocity ω) x j j := rfl
    rw [h, gradient_velocity]
    fin_cases j <;> simp
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  obtain ⟨v0, v1, v2⟩ := velocity_apply ω x
  simp only [spatialDiv, partialDeriv_mul dρ (dv _), hdiv, mul_zero, add_zero, Fin.sum_univ_three,
    v0, v1, v2, e1, e2, e3]
  simp [partialDeriv_density]
  ring

/-- The stress of the rotating gas is the pressure alone: the fluid is not deformed. -/
theorem stress_rotation (ρ : ScalarField) (x : Event) :
    (idealGas R c lam mu k).stress ρ (velocity ω) (fun _ => T₀) x
      = -(R * ρ x * T₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have ht : !![0, -ω, 0; ω, 0, 0; 0, 0, 0]ᵀ = -!![0, -ω, 0; ω, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h : isotropicStress lam mu !![0, -ω, 0; ω, 0, 0; 0, 0, 0] = 0 := by
    rw [isotropicStress, ht, add_neg_cancel]
    simp [Matrix.trace_fin_three]
  simp [Fluid.stress, newtonianStress, Fluid.pressureField, idealGas, gradient_velocity, h]

/-- **A rotating gas** is a process of the ideal gas without body force and heat supply. -/
theorem rotation_isProcess (hR : R ≠ 0) (hT₀ : 0 < T₀) (hρ₀ : 0 < ρ₀) :
    (idealGas R c lam mu k).IsProcess (density R T₀ ρ₀ ω) (velocity ω) (fun _ => T₀) 0 0 := by
  have hρpos : ∀ x, 0 < density R T₀ ρ₀ ω x := fun x => mul_pos hρ₀ (Real.exp_pos _)
  have hp := (idealGas R c lam mu k).isProcess (isSmooth R c lam mu k)
    (solvesContinuity R T₀ ρ₀ ω) (contDiff_linearField _) (contDiff_const (c := T₀))
    hρpos fun _ => hT₀
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hb : (idealGas R c lam mu k).bodyForce (density R T₀ ρ₀ ω) (velocity ω) (fun _ => T₀)
      = 0 := by
    funext x i
    have dv : ∀ (κ : Fin 4) (i : Fin 3), partialDeriv κ (fun y => velocity ω y i) x
        = ![![0, -ω * (Pi.single κ 1 : Event) 2, 0, 0] 1,
            ω * (Pi.single κ 1 : Event) 1, 0] i := by
      intro κ i
      have h : ∀ j : Fin 4, partialDeriv κ (fun y : Event => y j) x
          = (Pi.single κ 1 : Event) j := fun j => partialDeriv_coord κ j x
      have d : ∀ j : Fin 4, DifferentiableAt ℝ (fun y : Event => y j) x := fun j =>
        differentiableAt_apply j x
      have h0 : (fun y => velocity ω y 0) = fun y => -ω * y 2 :=
        funext fun y => (velocity_apply ω y).1
      have h1 : (fun y => velocity ω y 1) = fun y => ω * y 1 :=
        funext fun y => (velocity_apply ω y).2.1
      have h2 : (fun y => velocity ω y 2) = fun _ => 0 :=
        funext fun y => (velocity_apply ω y).2.2
      fin_cases i
      · change partialDeriv κ (fun y => velocity ω y 0) x = -ω * (Pi.single κ 1 : Event) 2
        rw [h0, partialDeriv_const_mul _ (d 2), h]
      · change partialDeriv κ (fun y => velocity ω y 1) x = ω * (Pi.single κ 1 : Event) 1
        rw [h1, partialDeriv_const_mul _ (d 1), h]
      · change partialDeriv κ (fun y => velocity ω y 2) x = 0
        rw [h2, partialDeriv_const]
    have dσ : tensorDivergence
          ((idealGas R c lam mu k).stress (density R T₀ ρ₀ ω) (velocity ω) fun _ => T₀) x i
        = -(R * T₀) * partialDeriv i.succ (density R T₀ ρ₀ ω) x := by
      have dρ : DifferentiableAt ℝ (density R T₀ ρ₀ ω) x :=
        (contDiff_density R T₀ ρ₀ ω (n := 1)).differentiable one_ne_zero x
      have h : ∀ j : Fin 3, partialDeriv j.succ (fun y => (idealGas R c lam mu k).stress
            (density R T₀ ρ₀ ω) (velocity ω) (fun _ => T₀) y i j) x
          = if i = j then -(R * T₀) * partialDeriv j.succ (density R T₀ ρ₀ ω) x else 0 := by
        intro j
        have he : (fun y => (idealGas R c lam mu k).stress (density R T₀ ρ₀ ω) (velocity ω)
              (fun _ => T₀) y i j)
            = fun y => (if i = j then -(R * T₀) else 0) * density R T₀ ρ₀ ω y := by
          funext y
          rw [stress_rotation]
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split <;> ring
        rw [he, partialDeriv_const_mul _ dρ]
        split <;> simp
      simp only [tensorDivergence, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    obtain ⟨v0, v1, v2⟩ := velocity_apply ω x
    simp only [Fluid.bodyForce, Pi.zero_apply, div_eq_zero_iff]
    left
    rw [dσ, partialDeriv_density]
    simp only [materialDeriv, dv, Fin.sum_univ_three, v0, v1, v2, e1, e2, e3]
    fin_cases i <;> simp [e1, e2, e3] <;> field_simp <;> ring
  have hr : (idealGas R c lam mu k).heatSupply (density R T₀ ρ₀ ω) (velocity ω) (fun _ => T₀)
      = 0 := by
    funext x
    have he : (idealGas R c lam mu k).energyField (density R T₀ ρ₀ ω) (fun _ => T₀)
        = fun _ => c * T₀ := rfl
    have hq : (idealGas R c lam mu k).heatFlux (density R T₀ ρ₀ ω) (fun _ => T₀) = 0 := by
      funext y j
      simp [Fluid.heatFlux, spatialGradient]
    have hw : stressPower
        ((idealGas R c lam mu k).stress (density R T₀ ρ₀ ω) (velocity ω) fun _ => T₀)
        (velocity ω) x = 0 := by
      simp [stressPower, stress_rotation, gradient_velocity, Fin.sum_univ_three]
    have hd : spatialDiv (0 : VectorField) x = 0 := by
      simp [spatialDiv]
    simp [Fluid.heatSupply, he, hq, hw, hd, materialDeriv]
  rwa [hb, hr] at hp

/-- The rotating gas obeys the second law. -/
theorem rotation_secondLaw (hR : R ≠ 0) (hT₀ : 0 < T₀) (hρ₀ : 0 < ρ₀) (hmu : 0 ≤ mu)
    (hbulk : 0 ≤ 3 * lam + 2 * mu) (hk : 0 ≤ k) :
    let ρ := density R T₀ ρ₀ ω
    let T : ScalarField := fun _ => T₀
    IsSecondLaw ρ ((idealGas R c lam mu k).entropyField ρ T) (velocity ω)
      ((idealGas R c lam mu k).heatFlux ρ T) T 0 :=
  satisfiesSecondLaw R c lam mu k hmu hbulk hk _ _ _ _ _
    (rotation_isProcess R c lam mu k T₀ ρ₀ ω hR hT₀ hρ₀)

/-- The rotating gas produces no entropy, whatever the coefficients: it is in equilibrium. -/
theorem rotation_entropyProduction (hR : R ≠ 0) (hT₀ : 0 < T₀) (hρ₀ : 0 < ρ₀) (x : Event) :
    let ρ := density R T₀ ρ₀ ω
    let T : ScalarField := fun _ => T₀
    entropyProduction ρ ((idealGas R c lam mu k).entropyField ρ T) (velocity ω)
      ((idealGas R c lam mu k).heatFlux ρ T) T 0 x = 0 := by
  intro ρ T
  have h := (rotation_isProcess R c lam mu k T₀ ρ₀ ω hR hT₀ hρ₀).entropyProduction_eq
    (isSmooth R c lam mu k) x
  have hd : dissipation lam mu !![0, -ω, 0; ω, 0, 0; 0, 0, 0] = 0 := by
    simp [dissipation_eq, Matrix.trace_fin_three, Fin.sum_univ_three]
  have hg : ∀ j, spatialGradient (fun _ => T₀) x j = 0 := fun j => partialDeriv_const j.succ T₀ x
  have hdiv : spatialDiv (velocity ω) x = 0 := by
    rw [← trace_gradient, gradient_velocity]
    simp [Matrix.trace_fin_three]
  have ht : materialDeriv (velocity ω) (fun _ => T₀) x = 0 := by simp [materialDeriv]
  simp only [gradient_velocity, idealGas, hd, hg, hdiv, ht] at h
  refine (mul_eq_zero.1 ?_).resolve_left hT₀.ne'
  simpa [ρ, T, idealGas] using h

end PhysicsMath.FluidDynamics.HeatConducting.IdealGas
