module

public import PhysicsMath.Mathematics.MatrixOperatorDerivative
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.DrivenSystems.AveragedHamiltonian

/-!
# A harmonic drive: what fast shaking creates

For `H t = A + B cos ωt + C sin ωt` the average over one period is `A`, and the first correction
of the Magnus expansion is

`H₁ = (i/(ħω)) (½ [B, C] + [C, A])`.

A circularly polarized drive, `[B, C] ≠ 0`, therefore creates a term that the static system does
not have. For a spin without static field in a rotating field `b (cos ωt σ_x + sin ωt σ_y)` it is
the magnetic field `-(b²/(ħω)) σ_z` perpendicular to the plane of rotation.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1`.

## Inputs
Bounded operators `A`, `B`, `C` for the system and the drive.

## Main definitions
- `harmonicDrive A B C ω`

## Main results
- `averagedHamiltonian_harmonicDrive`, `magnusCorrection_harmonicDrive`
- `norm_propagator_harmonicDrive_sub_exp_le`: the effective Hamiltonian `A + H₁` over one period
- `magnusCorrection_circular_field`: the field created by a circular drive

## Not covered
Higher orders, drives with more than one frequency.

## References
- J. H. Shirley, *Solution of the Schrödinger Equation with a Hamiltonian Periodic in Time*,
  Phys. Rev. **138**, B979 (1965)
- W. Magnus, *On the exponential solution of differential equations for a linear operator*,
  Commun. Pure Appl. Math. **7**, 649 (1954)
-/

@[expose] public section

open NormedSpace intervalIntegral Set Real

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B C : Observable H} {ω : ℝ}

/-- The Hamiltonian `A + cos ωt B + sin ωt C`. -/
noncomputable def harmonicDrive (A B C : Observable H) (ω : ℝ) : ℝ → Observable H :=
  fun t => A + cos (ω * t) • B + sin (ω * t) • C

/-- The harmonic drive is continuous in time. -/
theorem continuous_harmonicDrive (A B C : Observable H) (ω : ℝ) :
    Continuous fun t => (harmonicDrive A B C ω t : H →L[ℂ] H) := by
  change Continuous fun t => (A : H →L[ℂ] H) + cos (ω * t) • (B : H →L[ℂ] H)
    + sin (ω * t) • (C : H →L[ℂ] H)
  fun_prop

/-- It has the period `2π/ω`. -/
theorem periodic_harmonicDrive (A B C : Observable H) (hω : ω ≠ 0) :
    Function.Periodic (harmonicDrive A B C ω) (2 * π / ω) := by
  intro t
  have h : ω * (t + 2 * π / ω) = ω * t + 2 * π := by field_simp
  simp only [harmonicDrive, h, cos_add_two_pi, sin_add_two_pi]

private theorem integral_harmonicDrive (hω : ω ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (harmonicDrive A B C ω s : H →L[ℂ] H)
      = t • (A : H →L[ℂ] H) + (sin (ω * t) / ω) • (B : H →L[ℂ] H)
        + ((1 - cos (ω * t)) / ω) • (C : H →L[ℂ] H) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => s • (A : H →L[ℂ] H)
      + (sin (ω * s) / ω) • (B : H →L[ℂ] H) + ((1 - cos (ω * s)) / ω) • (C : H →L[ℂ] H))
      (harmonicDrive A B C ω s : H →L[ℂ] H) s := fun s => by
    have h1 : HasDerivAt (fun s => sin (ω * s) / ω) (cos (ω * s)) s := by
      refine ((((hasDerivAt_id s).const_mul ω).sin).div_const ω).congr_deriv ?_
      simp only [id_eq]
      field_simp
    have h2 : HasDerivAt (fun s => (1 - cos (ω * s)) / ω) (sin (ω * s)) s := by
      refine (((((hasDerivAt_id s).const_mul ω).cos).const_sub 1).div_const ω).congr_deriv ?_
      simp only [id_eq]
      field_simp
    exact ((((hasDerivAt_id s).smul_const (A : H →L[ℂ] H)).add (h1.smul_const _)).add
      (h2.smul_const _)).congr_deriv (by rw [one_smul]; rfl)
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((continuous_harmonicDrive A B C ω).intervalIntegrable _ _)]
  simp

private theorem mul_period (hω : ω ≠ 0) : ω * (2 * π / ω) = 2 * π := by field_simp

/-- **The average of a harmonic drive** over one period is the static part. -/
theorem averagedHamiltonian_harmonicDrive (hω : ω ≠ 0) :
    averagedHamiltonian (harmonicDrive A B C ω) (2 * π / ω) = A := by
  have hT : 2 * π / ω ≠ 0 := div_ne_zero two_pi_pos.ne' hω
  refine Subtype.ext ?_
  change (2 * π / ω)⁻¹ • (∫ s in (0 : ℝ)..2 * π / ω, (harmonicDrive A B C ω s : H →L[ℂ] H))
    = (A : H →L[ℂ] H)
  rw [integral_harmonicDrive hω, mul_period hω, sin_two_pi, cos_two_pi, sub_self, zero_div,
    zero_smul, zero_smul, add_zero, add_zero, inv_smul_smul₀ hT]

/-- The four moments of one period that enter the second order. -/
private theorem integral_moments (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..2 * π / ω, (sin (ω * t) / ω - t * cos (ω * t))) = 0
    ∧ (∫ t in (0 : ℝ)..2 * π / ω, ((1 - cos (ω * t)) / ω - t * sin (ω * t)))
        = 2 * (2 * π / ω) / ω
    ∧ (∫ t in (0 : ℝ)..2 * π / ω, (cos (ω * t) - 1) / ω) = -(2 * π / ω) / ω := by
  have hs : ∀ t : ℝ, HasDerivAt (fun t => sin (ω * t)) (cos (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have hco : ∀ t : ℝ, HasDerivAt (fun t => cos (ω * t)) (-sin (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ t : ℝ, HasDerivAt
        (fun t => -(2 * cos (ω * t)) / ω ^ 2 - t * sin (ω * t) / ω)
        (sin (ω * t) / ω - t * cos (ω * t)) t := fun t => by
      refine ((((hco t).const_mul 2).neg.div_const (ω ^ 2)).sub
        (((hasDerivAt_id t).mul (hs t)).div_const ω)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => sin (ω * t) / ω - t * cos (ω * t)).intervalIntegrable
        _ _), mul_period hω]
    simp
  · have hd : ∀ t : ℝ, HasDerivAt
        (fun t => t / ω - 2 * sin (ω * t) / ω ^ 2 + t * cos (ω * t) / ω)
        ((1 - cos (ω * t)) / ω - t * sin (ω * t)) t := fun t => by
      refine ((((hasDerivAt_id t).div_const ω).sub (((hs t).const_mul 2).div_const (ω ^ 2))).add
        (((hasDerivAt_id t).mul (hco t)).div_const ω)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => (1 - cos (ω * t)) / ω - t * sin (ω * t)
        ).intervalIntegrable _ _), mul_period hω]
    simp only [sin_two_pi, cos_two_pi, mul_zero, sin_zero, cos_zero, zero_div]
    ring
  · have hd : ∀ t : ℝ, HasDerivAt (fun t => sin (ω * t) / ω ^ 2 - t / ω)
        ((cos (ω * t) - 1) / ω) t := fun t => by
      refine (((hs t).div_const (ω ^ 2)).sub ((hasDerivAt_id t).div_const ω)).congr_deriv ?_
      field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => (cos (ω * t) - 1) / ω).intervalIntegrable _ _),
      mul_period hω]
    simp only [sin_two_pi, mul_zero, sin_zero, zero_div]
    ring

/-- **The second order of a harmonic drive**: `H₁ = (i/(ħω)) (½ [B, C] + [C, A])`. -/
theorem magnusCorrection_harmonicDrive (ħ : ℝ) (hω : ω ≠ 0) :
    (magnusCorrection ħ (harmonicDrive A B C ω) (2 * π / ω) : H →L[ℂ] H)
      = (Complex.I / (ħ * ω))
        • ((1 / 2 : ℂ) • ⁅(B : H →L[ℂ] H), (C : H →L[ℂ] H)⁆
          + ⁅(C : H →L[ℂ] H), (A : H →L[ℂ] H)⁆) := by
  set a : H →L[ℂ] H := (A : H →L[ℂ] H) with ha
  set b : H →L[ℂ] H := (B : H →L[ℂ] H) with hb
  set c : H →L[ℂ] H := (C : H →L[ℂ] H) with hc
  have hcomm : ∀ x : H →L[ℂ] H, ∀ t : ℝ,
      (∫ s in (0 : ℝ)..t, ⁅x, (harmonicDrive A B C ω s : H →L[ℂ] H)⁆)
        = ⁅x, ∫ s in (0 : ℝ)..t, (harmonicDrive A B C ω s : H →L[ℂ] H)⁆ := fun x t => by
    have h := (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) x
      - (ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).flip x).intervalIntegral_comp_comm
      ((continuous_harmonicDrive A B C ω).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    simpa [Ring.lie_def] using h
  have hpoint : ∀ t : ℝ, ⁅(harmonicDrive A B C ω t : H →L[ℂ] H),
        t • a + (sin (ω * t) / ω) • b + ((1 - cos (ω * t)) / ω) • c⁆
      = (sin (ω * t) / ω - t * cos (ω * t)) • ⁅a, b⁆
        + ((1 - cos (ω * t)) / ω - t * sin (ω * t)) • ⁅a, c⁆
        + ((cos (ω * t) - 1) / ω) • ⁅b, c⁆ := fun t => by
    have e : (harmonicDrive A B C ω t : H →L[ℂ] H)
        = a + cos (ω * t) • b + sin (ω * t) • c := rfl
    have hsq : (cos (ω * t) - 1) / ω
        = cos (ω * t) * ((1 - cos (ω * t)) / ω) - sin (ω * t) * (sin (ω * t) / ω) := by
      field_simp
      rw [sin_sq]
      ring
    rw [e, hsq]
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have hint : (∫ t in (0 : ℝ)..2 * π / ω, ∫ s in (0 : ℝ)..t,
        ⁅(harmonicDrive A B C ω t : H →L[ℂ] H), (harmonicDrive A B C ω s : H →L[ℂ] H)⁆)
      = (2 * (2 * π / ω) / ω) • ⁅a, c⁆ + (-(2 * π / ω) / ω) • ⁅b, c⁆ := by
    obtain ⟨h1, h2, h3⟩ := integral_moments hω
    simp only [hcomm, integral_harmonicDrive hω, ← ha, ← hb, ← hc, hpoint]
    rw [integral_add, integral_add, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const, h1, h2, h3,
      zero_smul, zero_add]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  change (1 / (2 * Complex.I * ħ * (2 * π / ω : ℝ))) • _ = _
  have hsw : ⁅c, a⁆ = -⁅a, c⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [hint, hsw, ← Complex.coe_smul, ← Complex.coe_smul, smul_add, smul_add, smul_smul, smul_smul,
    smul_neg, smul_smul, add_comm]
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  rw [← neg_smul]
  congr 2 <;>
  · push_cast
    field_simp
    simp only [Complex.I_sq, neg_neg]

/-- **The effective Hamiltonian of a fast harmonic drive**: over one period the system evolves
with `A + (i/(ħω)) (½ [B, C] + [C, A])`, up to `2 (JT/ħ)³`. -/
theorem norm_propagator_harmonicDrive_sub_exp_le {ħ J : ℝ} (hħ : 0 ≤ ħ) (hω : 0 < ω)
    (hJ : ∀ t ∈ Icc 0 (2 * π / ω), ‖(harmonicDrive A B C ω t : H →L[ℂ] H)‖ ≤ J) :
    ‖propagator ħ (harmonicDrive A B C ω) (2 * π / ω)
        - exp ((-(Complex.I * (2 * π / ω : ℝ) / ħ)) • ((A : H →L[ℂ] H)
          + (Complex.I / (ħ * ω)) • ((1 / 2 : ℂ) • ⁅(B : H →L[ℂ] H), (C : H →L[ℂ] H)⁆
            + ⁅(C : H →L[ℂ] H), (A : H →L[ℂ] H)⁆)))‖
      ≤ 2 * (J * (2 * π / ω) / ħ) ^ 3 := by
  have h := norm_propagator_sub_exp_magnus_le (continuous_harmonicDrive A B C ω) hħ
    (div_nonneg two_pi_pos.le hω.le) hJ
  rwa [AddMemClass.coe_add, averagedHamiltonian_harmonicDrive hω.ne',
    magnusCorrection_harmonicDrive ħ hω.ne'] at h

/-! ### A circular drive creates a field -/

/-- The operator `b σ_i` of a spin in the field of strength `b` in the direction `i`. -/
noncomputable def spinField (i : Fin 3) (b : ℝ) : Observable (EuclideanSpace ℂ (Fin 2)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) ((b : ℂ) • pauliSigma i), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose, conjTranspose_smul,
      conjTranspose_pauliSigma, Complex.star_def, Complex.conj_ofReal]⟩

/-- **A rotating field creates a field along the axis of rotation**: for a spin without static
field driven by `b (cos ωt σ_x + sin ωt σ_y)` the effective Hamiltonian is
`H₁ = -(b²/(ħω)) σ_z`, although the average of the drive vanishes. -/
theorem magnusCorrection_circular_field (ħ b : ℝ) (hω : ω ≠ 0) :
    magnusCorrection ħ (harmonicDrive 0 (spinField 0 b) (spinField 1 b) ω) (2 * π / ω)
      = spinField 2 (-(b ^ 2 / (ħ * ω))) := by
  refine Subtype.ext ?_
  rw [magnusCorrection_harmonicDrive ħ hω, ZeroMemClass.coe_zero]
  have h0 : ⁅(spinField 1 b : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))⁆ = 0 := by
    rw [Ring.lie_def, mul_zero, zero_mul, sub_zero]
  have h : ⁅toEuclideanCLM (𝕜 := ℂ) ((b : ℂ) • pauliSigma 0),
        toEuclideanCLM (𝕜 := ℂ) ((b : ℂ) • pauliSigma 1)⁆
      = toEuclideanCLM (𝕜 := ℂ) ((2 * Complex.I * (b : ℂ) ^ 2) • pauliSigma 2) := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    rw [smul_mul_smul_comm, smul_mul_smul_comm, pauliSigma_zero_mul_one, pauliSigma_one_mul_zero]
    module
  rw [h0, add_zero]
  change (Complex.I / (ħ * ω)) • ((1 / 2 : ℂ) •
      ⁅toEuclideanCLM (𝕜 := ℂ) ((b : ℂ) • pauliSigma 0),
        toEuclideanCLM (𝕜 := ℂ) ((b : ℂ) • pauliSigma 1)⁆)
    = toEuclideanCLM (𝕜 := ℂ) (((-(b ^ 2 / (ħ * ω)) : ℝ) : ℂ) • pauliSigma 2)
  rw [h, ← map_smul, ← map_smul, smul_smul, smul_smul]
  congr 2
  push_cast
  linear_combination ((b : ℂ) ^ 2 / (ħ * ω)) * Complex.I_sq

end PhysicsMath.QuantumMechanics.DrivenSystems
