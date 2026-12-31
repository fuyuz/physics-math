module

public import PhysicsMath.ClassicalFieldTheory.RelativisticStrings.ConformalGauge
public import PhysicsMath.SpaceTime.Minkowski.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The rotating rod: a straight line of Regge

The open string `X = A (τ, cos σ cos τ, cos σ sin τ, 0)`, `0 ≤ σ ≤ π`, is a straight rod of half
length `A` that rotates with the angular velocity `1/A`; its ends move at the speed of light. Its
energy is `E = π T A`, its angular momentum `J = π T A²/2`, so that `J = α' E²` with the slope
`α' = 1/(2π T)`. Units: `c = 1`.

## Physical assumptions
Those of `ConformalGauge`, in Minkowski space.

## Main definitions
- `rotatingRod A`
- `reggeSlope T = 1/(2π T)`

## Main results
- `isConformalString_rotatingRod`, `hasFreeEnds_rotatingRod`
- `momentum_rotatingRod`: the energy `π T A`, no momentum
- `angularMomentum_rotatingRod`: `J = π T A²/2`
- `regge_rotatingRod`: **`J = α' E²`**
- `dist_ends`: the ends are at the distance `2A`

## Not covered
The quantum correction of the intercept, states with more than one rotating plane.

## References
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.ClassicalFieldTheory.RelativisticStrings

open MeasureTheory Real PhysicsMath.SpaceTime.Minkowski

variable (A : ℝ)

/-- The **rotating rod** `A (τ, cos σ cos τ, cos σ sin τ, 0)` at `p = (τ, σ)`. -/
def rotatingRod (p : ℝ × ℝ) : FourVector :=
  ![A * p.1, A * cos p.2 * cos p.1, A * cos p.2 * sin p.1, 0]

/-- The slope `α' = 1/(2π T)` of the line of Regge. -/
def reggeSlope (T : ℝ) : ℝ := 1 / (2 * π * T)

theorem contDiff_rotatingRod : ContDiff ℝ 2 (rotatingRod A) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [rotatingRod] <;> fun_prop

private theorem hasDerivAt_time (τ σ : ℝ) :
    HasDerivAt (fun s => rotatingRod A (s, σ))
      ![A, -(A * cos σ * sin τ), A * cos σ * cos τ, 0] τ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [rotatingRod] using (hasDerivAt_id τ).const_mul A
  · simpa [rotatingRod] using (hasDerivAt_cos τ).const_mul (A * cos σ)
  · simpa [rotatingRod] using (hasDerivAt_sin τ).const_mul (A * cos σ)
  · simpa [rotatingRod] using hasDerivAt_const τ (0 : ℝ)

private theorem hasDerivAt_space (τ σ : ℝ) :
    HasDerivAt (fun s => rotatingRod A (τ, s))
      ![0, -(A * sin σ * cos τ), -(A * sin σ * sin τ), 0] σ := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa [rotatingRod] using hasDerivAt_const σ (A * τ)
  · simpa [rotatingRod] using ((hasDerivAt_cos σ).const_mul A).mul_const (cos τ)
  · simpa [rotatingRod] using ((hasDerivAt_cos σ).const_mul A).mul_const (sin τ)
  · simpa [rotatingRod] using hasDerivAt_const σ (0 : ℝ)

private theorem tauDeriv_eq {Y : ℝ × ℝ → FourVector} (hY : Differentiable ℝ Y) {p : ℝ × ℝ}
    {d : FourVector} (h : HasDerivAt (fun s => Y (s, p.2)) d p.1) : tauDeriv Y p = d :=
  (((hY p).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))).unique h

private theorem sigmaDeriv_eq {Y : ℝ × ℝ → FourVector} (hY : Differentiable ℝ Y) {p : ℝ × ℝ}
    {d : FourVector} (h : HasDerivAt (fun s => Y (p.1, s)) d p.2) : sigmaDeriv Y p = d :=
  (((hY p).hasFDerivAt.comp_hasDerivAt (f := fun s => (p.1, s)) p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))).unique h

theorem tauDeriv_rotatingRod :
    tauDeriv (rotatingRod A)
      = fun p => ![A, -(A * cos p.2 * sin p.1), A * cos p.2 * cos p.1, 0] :=
  funext fun p => tauDeriv_eq ((contDiff_rotatingRod A).differentiable two_ne_zero)
    (hasDerivAt_time A p.1 p.2)

theorem sigmaDeriv_rotatingRod :
    sigmaDeriv (rotatingRod A)
      = fun p => ![0, -(A * sin p.2 * cos p.1), -(A * sin p.2 * sin p.1), 0] :=
  funext fun p => sigmaDeriv_eq ((contDiff_rotatingRod A).differentiable two_ne_zero)
    (hasDerivAt_space A p.1 p.2)

/-- The acceleration and the curvature of the rod are both `-A cos σ (0, cos τ, sin τ, 0)`. -/
private theorem wave_rotatingRod (p : ℝ × ℝ) :
    tauDeriv (tauDeriv (rotatingRod A)) p = sigmaDeriv (sigmaDeriv (rotatingRod A)) p := by
  have d1 : Differentiable ℝ (tauDeriv (rotatingRod A)) := by
    rw [tauDeriv_rotatingRod]
    refine differentiable_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have d2 : Differentiable ℝ (sigmaDeriv (rotatingRod A)) := by
    rw [sigmaDeriv_rotatingRod]
    refine differentiable_pi.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have a : tauDeriv (tauDeriv (rotatingRod A)) p
      = ![0, -(A * cos p.2 * cos p.1), -(A * cos p.2 * sin p.1), 0] := by
    refine tauDeriv_eq d1 (hasDerivAt_pi.2 fun i => ?_)
    rw [tauDeriv_rotatingRod]
    fin_cases i
    · simpa using hasDerivAt_const p.1 A
    · simpa using ((hasDerivAt_sin p.1).const_mul (A * cos p.2)).fun_neg
    · simpa using (hasDerivAt_cos p.1).const_mul (A * cos p.2)
    · simpa using hasDerivAt_const p.1 (0 : ℝ)
  have b : sigmaDeriv (sigmaDeriv (rotatingRod A)) p
      = ![0, -(A * cos p.2 * cos p.1), -(A * cos p.2 * sin p.1), 0] := by
    refine sigmaDeriv_eq d2 (hasDerivAt_pi.2 fun i => ?_)
    rw [sigmaDeriv_rotatingRod]
    fin_cases i
    · simpa using hasDerivAt_const p.2 (0 : ℝ)
    · simpa using (((hasDerivAt_sin p.2).const_mul A).mul_const (cos p.1)).fun_neg
    · simpa using (((hasDerivAt_sin p.2).const_mul A).mul_const (sin p.1)).fun_neg
    · simpa using hasDerivAt_const p.2 (0 : ℝ)
  rw [a, b]

theorem minkowski_isSymm : LinearMap.BilinForm.IsSymm minkowski :=
  ⟨fun u v => minkowski_comm u v⟩

/-- The rotating rod is a string in the conformal gauge. -/
theorem isConformalString_rotatingRod : IsConformalString minkowski (rotatingRod A) := by
  refine ⟨contDiff_rotatingRod A, wave_rotatingRod A, fun p => ?_, fun p => ?_⟩ <;>
  · rw [tauDeriv_rotatingRod, sigmaDeriv_rotatingRod, minkowski_apply]
    simp
    linear_combination (-(A ^ 2 * cos p.2 ^ 2)) * sin_sq_add_cos_sq p.1
      - A ^ 2 * sin p.2 ^ 2 * sin_sq_add_cos_sq p.1 - A ^ 2 * sin_sq_add_cos_sq p.2

/-- Its ends at `σ = 0, π` are free. -/
theorem hasFreeEnds_rotatingRod : HasFreeEnds π (rotatingRod A) := by
  refine ⟨fun τ => ?_, fun τ => ?_⟩ <;>
  · rw [sigmaDeriv_rotatingRod]
    ext i
    fin_cases i <;> simp

/-- **Energy and momentum of the rod**: `E = π T A`, and the momentum vanishes. -/
theorem momentum_rotatingRod (T τ : ℝ) :
    momentum T π (rotatingRod A) τ = ![π * T * A, 0, 0, 0] := by
  have h : IntervalIntegrable (fun σ => tauDeriv (rotatingRod A) (τ, σ)) volume 0 π := by
    rw [tauDeriv_rotatingRod]
    exact (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop).intervalIntegrable _ _
  funext i
  have c : (∫ σ in (0 : ℝ)..π, tauDeriv (rotatingRod A) (τ, σ)) i
      = ∫ σ in (0 : ℝ)..π, tauDeriv (rotatingRod A) (τ, σ) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).intervalIntegral_comp_comm
      h).symm
  rw [momentum, Pi.smul_apply, c, tauDeriv_rotatingRod]
  fin_cases i <;> simp
  ring

/-- **The angular momentum of the rod** in its plane: `J = π T A²/2`. -/
theorem angularMomentum_rotatingRod (T τ : ℝ) :
    angularMomentum T π (rotatingRod A) (ContinuousLinearMap.proj 1)
      (ContinuousLinearMap.proj 2) τ = π * T * A ^ 2 / 2 := by
  have e : ∀ σ : ℝ,
      rotatingRod A (τ, σ) 1 * tauDeriv (rotatingRod A) (τ, σ) 2
        - rotatingRod A (τ, σ) 2 * tauDeriv (rotatingRod A) (τ, σ) 1 = A ^ 2 * cos σ ^ 2 := by
    intro σ
    rw [tauDeriv_rotatingRod]
    simp [rotatingRod]
    linear_combination (A ^ 2 * cos σ ^ 2) * sin_sq_add_cos_sq τ
  simp only [angularMomentum, ContinuousLinearMap.proj_apply, e,
    intervalIntegral.integral_const_mul, integral_cos_sq, sin_pi, sin_zero, mul_zero, sub_zero,
    zero_add]
  ring

/-- **A straight line of Regge**: `J = α' E²` with `α' = 1/(2π T)`. -/
theorem regge_rotatingRod {T : ℝ} (hT : T ≠ 0) (τ : ℝ) :
    angularMomentum T π (rotatingRod A) (ContinuousLinearMap.proj 1)
        (ContinuousLinearMap.proj 2) τ
      = reggeSlope T * momentum T π (rotatingRod A) τ 0 ^ 2 := by
  rw [angularMomentum_rotatingRod, momentum_rotatingRod, reggeSlope, Matrix.cons_val_zero]
  have := pi_ne_zero
  field_simp

/-- The two ends are at the distance `2 |A|`, at all times. -/
theorem dist_ends (τ : ℝ) :
    √((rotatingRod A (τ, 0) 1 - rotatingRod A (τ, π) 1) ^ 2
      + (rotatingRod A (τ, 0) 2 - rotatingRod A (τ, π) 2) ^ 2) = 2 * |A| := by
  have h : (rotatingRod A (τ, 0) 1 - rotatingRod A (τ, π) 1) ^ 2
      + (rotatingRod A (τ, 0) 2 - rotatingRod A (τ, π) 2) ^ 2 = (2 * A) ^ 2 := by
    simp [rotatingRod]
    linear_combination (4 * A ^ 2) * sin_sq_add_cos_sq τ
  rw [h, sqrt_sq_eq_abs, abs_mul, abs_two]

end PhysicsMath.ClassicalFieldTheory.RelativisticStrings
