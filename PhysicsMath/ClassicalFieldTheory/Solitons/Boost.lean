module

public import PhysicsMath.ClassicalFieldTheory.Solitons.ScalarField

/-!
# Moving solitons: the Lorentz boost of a static solution

The field equation `φ_tt - φ_xx + U'(φ) = 0` is invariant under Lorentz transformations. So a
static solution `φ₀` gives the solutions `φ₀(γ(x - ut))` with `γ = 1/√(1 - u²)`, `|u| < 1`
(`c = 1`). If `φ₀'² = 2 U(φ₀)`, as for the solutions of the first-order equation of Bogomolny, and
`M` is the energy of `φ₀`, the moving solution has the energy `γ M` and the momentum `γ M u`: it
behaves like a relativistic particle of mass `M`.

## Physical assumptions
The field equation and the energy are inputs that describe the system.

## Main definitions
- `boost φ₀ u`: `(t, x) ↦ φ₀(γ(x - ut))`
- `fieldMomentum φ t = -∫ φ_t φ_x dx`

## Main results
- `IsStaticSolution.solves_boost`
- `fieldEnergy_boost`, `fieldMomentum_boost`, `fieldEnergy_sq_sub_fieldMomentum_sq_boost`:
  `E² - P² = M²`
-/

@[expose] public section

open Real MeasureTheory

namespace PhysicsMath.ClassicalFieldTheory.Solitons

/-- The field `φ₀` moved with the speed `u`: `φ(t, x) = φ₀(γ(x - ut))` with `γ = 1/√(1 - u²)`. -/
noncomputable def boost (φ₀ : ℝ → ℝ) (u : ℝ) (t x : ℝ) : ℝ :=
  φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t))

/-- The momentum `-∫ φ_t φ_x dx` of the field at the time `t`. It is meaningful if the density is
integrable. -/
noncomputable def fieldMomentum (φ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := -∫ x, momentumFlux φ t x

variable {U φ₀ : ℝ → ℝ} {u : ℝ}

theorem lorentzFactor_pos (hu : u ^ 2 < 1) : 0 < (√(1 - u ^ 2))⁻¹ :=
  inv_pos.2 (sqrt_pos.2 (sub_pos.2 hu))

theorem lorentzFactor_sq (hu : u ^ 2 < 1) : (√(1 - u ^ 2))⁻¹ ^ 2 * (1 - u ^ 2) = 1 := by
  rw [inv_pow, sq_sqrt (sub_pos.2 hu).le, inv_mul_cancel₀ (sub_pos.2 hu).ne']

private theorem hasDerivAt_boost_time (hφ : Differentiable ℝ φ₀) (t x : ℝ) :
    HasDerivAt (fun s => boost φ₀ u s x)
      (-((√(1 - u ^ 2))⁻¹ * u) * deriv φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t))) t := by
  have h : HasDerivAt (fun s => (√(1 - u ^ 2))⁻¹ * (x - u * s)) (-((√(1 - u ^ 2))⁻¹ * u)) t := by
    simpa using (((hasDerivAt_id t).const_mul u).const_sub x).const_mul (√(1 - u ^ 2))⁻¹
  refine ((hφ _).hasDerivAt.comp t h).congr_deriv ?_
  ring

private theorem hasDerivAt_boost_space (hφ : Differentiable ℝ φ₀) (t x : ℝ) :
    HasDerivAt (boost φ₀ u t)
      ((√(1 - u ^ 2))⁻¹ * deriv φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t))) x := by
  have h : HasDerivAt (fun y => (√(1 - u ^ 2))⁻¹ * (y - u * t)) (√(1 - u ^ 2))⁻¹ x := by
    simpa using ((hasDerivAt_id x).sub_const (u * t)).const_mul (√(1 - u ^ 2))⁻¹
  refine ((hφ _).hasDerivAt.comp x h).congr_deriv ?_
  ring

/-- **The boost of a static solution solves the field equation**, for every speed `|u| < 1`. -/
theorem IsStaticSolution.solves_boost (h : IsStaticSolution U φ₀) (hu : u ^ 2 < 1) :
    SolvesScalarEquation U (boost φ₀ u) := by
  have hφ : Differentiable ℝ φ₀ := h.contDiff.differentiable two_ne_zero
  have hφ' : Differentiable ℝ (deriv φ₀) :=
    (h.contDiff.deriv' (n := 1)).differentiable one_ne_zero
  refine ⟨h.differentiable_potential, h.contDiff.comp (contDiff_const.mul
    (contDiff_snd.sub (contDiff_const.mul contDiff_fst))), fun t x => ?_⟩
  have h1 : deriv (fun s => boost φ₀ u s x)
      = fun s => -((√(1 - u ^ 2))⁻¹ * u) * boost (deriv φ₀) u s x :=
    funext fun s => (hasDerivAt_boost_time hφ s x).deriv
  have h2 : deriv (boost φ₀ u t) = fun y => (√(1 - u ^ 2))⁻¹ * boost (deriv φ₀) u t y :=
    funext fun y => (hasDerivAt_boost_space hφ t y).deriv
  rw [h1, h2, ((hasDerivAt_boost_time hφ' t x).const_mul _).deriv,
    ((hasDerivAt_boost_space hφ' t x).const_mul _).deriv, h.eq]
  unfold boost
  linear_combination -(deriv U (φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t)))) * lorentzFactor_sq hu

/-- The integral of a translate and dilate of an integrable function. -/
private theorem integral_comp_boost {f : ℝ → ℝ} (hu : u ^ 2 < 1) (t : ℝ) :
    ∫ x, f ((√(1 - u ^ 2))⁻¹ * (x - u * t))
      = ((√(1 - u ^ 2))⁻¹)⁻¹ * ∫ y, f y := by
  rw [integral_sub_right_eq_self (fun x => f ((√(1 - u ^ 2))⁻¹ * x)) (u * t),
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 (lorentzFactor_pos hu)), smul_eq_mul]

private theorem integrable_comp_boost {f : ℝ → ℝ} (hf : Integrable f) (hu : u ^ 2 < 1) (t : ℝ) :
    Integrable fun x => f ((√(1 - u ^ 2))⁻¹ * (x - u * t)) :=
  (hf.comp_mul_left' (lorentzFactor_pos hu).ne').comp_sub_right (u * t)

/-- The energy density of the moving solution is `γ² φ₀'²`. -/
private theorem energyDensity_boost (hφ : Differentiable ℝ φ₀)
    (hU : ∀ y, deriv φ₀ y ^ 2 = 2 * U (φ₀ y)) (hu : u ^ 2 < 1) (t x : ℝ) :
    energyDensity U (boost φ₀ u t) (fun y => deriv (fun s => boost φ₀ u s y) t) x
      = (√(1 - u ^ 2))⁻¹ ^ 2 * deriv φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t)) ^ 2 := by
  have h1 := (hasDerivAt_boost_time (u := u) hφ t x).deriv
  have h2 := (hasDerivAt_boost_space (u := u) hφ t x).deriv
  have h3 := hU ((√(1 - u ^ 2))⁻¹ * (x - u * t))
  unfold energyDensity
  beta_reduce
  rw [h1, h2]
  unfold boost
  linear_combination -(deriv φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t)) ^ 2 / 2) * lorentzFactor_sq hu
    - h3 / 2

private theorem fieldEnergy_static (hU : ∀ y, deriv φ₀ y ^ 2 = 2 * U (φ₀ y)) :
    fieldEnergy U φ₀ 0 = ∫ y, deriv φ₀ y ^ 2 := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [energyDensity, Pi.zero_apply]
  linear_combination -(hU y) / 2

/-- **The energy of the moving solution** is `γ M`, where `M` is the energy of the solution at
rest. -/
theorem fieldEnergy_boost (hφ : Differentiable ℝ φ₀) (hU : ∀ y, deriv φ₀ y ^ 2 = 2 * U (φ₀ y))
    (hint : Integrable fun y => deriv φ₀ y ^ 2) (hu : u ^ 2 < 1) (t : ℝ) :
    Integrable (energyDensity U (boost φ₀ u t) fun x => deriv (fun s => boost φ₀ u s x) t) ∧
      fieldEnergy U (boost φ₀ u t) (fun x => deriv (fun s => boost φ₀ u s x) t)
        = (√(1 - u ^ 2))⁻¹ * fieldEnergy U φ₀ 0 := by
  have h := energyDensity_boost hφ hU hu t
  refine ⟨?_, ?_⟩
  · exact ((integrable_comp_boost hint hu t).const_mul _).congr
      (Filter.Eventually.of_forall fun x => (h x).symm)
  have hγ := (lorentzFactor_pos hu).ne'
  rw [fieldEnergy_static hU, fieldEnergy]
  simp only [h]
  rw [integral_const_mul, integral_comp_boost (f := fun y => deriv φ₀ y ^ 2) hu]
  field_simp

/-- **The momentum of the moving solution** is `γ M u`. -/
theorem fieldMomentum_boost (hφ : Differentiable ℝ φ₀)
    (hU : ∀ y, deriv φ₀ y ^ 2 = 2 * U (φ₀ y)) (hu : u ^ 2 < 1) (t : ℝ) :
    fieldMomentum (boost φ₀ u) t = (√(1 - u ^ 2))⁻¹ * fieldEnergy U φ₀ 0 * u := by
  have h : ∀ x, momentumFlux (boost φ₀ u) t x
      = -((√(1 - u ^ 2))⁻¹ ^ 2 * u) * deriv φ₀ ((√(1 - u ^ 2))⁻¹ * (x - u * t)) ^ 2 := by
    intro x
    rw [momentumFlux, (hasDerivAt_boost_time hφ t x).deriv,
      (hasDerivAt_boost_space hφ t x).deriv]
    ring
  have hγ := (lorentzFactor_pos hu).ne'
  rw [fieldEnergy_static hU, fieldMomentum]
  simp only [h]
  rw [integral_const_mul, integral_comp_boost (f := fun y => deriv φ₀ y ^ 2) hu]
  field_simp

/-- **The relation of energy and momentum** `E² - P² = M²` of a relativistic particle. -/
theorem fieldEnergy_sq_sub_fieldMomentum_sq_boost (hφ : Differentiable ℝ φ₀)
    (hU : ∀ y, deriv φ₀ y ^ 2 = 2 * U (φ₀ y)) (hint : Integrable fun y => deriv φ₀ y ^ 2)
    (hu : u ^ 2 < 1) (t : ℝ) :
    fieldEnergy U (boost φ₀ u t) (fun x => deriv (fun s => boost φ₀ u s x) t) ^ 2
        - fieldMomentum (boost φ₀ u) t ^ 2
      = fieldEnergy U φ₀ 0 ^ 2 := by
  rw [(fieldEnergy_boost hφ hU hint hu t).2, fieldMomentum_boost hφ hU hu]
  linear_combination fieldEnergy U φ₀ 0 ^ 2 * lorentzFactor_sq hu

end PhysicsMath.ClassicalFieldTheory.Solitons
