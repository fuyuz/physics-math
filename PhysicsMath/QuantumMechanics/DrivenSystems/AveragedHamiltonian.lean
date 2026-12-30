module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Algebra.Lie.OfAssociative
public import PhysicsMath.Mathematics.EvolutionRemainder
public import PhysicsMath.QuantumMechanics.DrivenSystems.Floquet

/-!
# Fast driving: the averaged Hamiltonian and its correction

Let `‖H t‖ ≤ J`. After one period `T` the evolution is that of the **time average**
`H̄ = (1/T) ∫₀ᵀ H`, up to an error `(JT/ħ)²`:

`‖U T - exp (-i H̄ T / ħ)‖ ≤ (JT/ħ)²`,  `‖U (nT) - exp (-i H̄ nT / ħ)‖ ≤ n (JT/ħ)²`.

At a fixed time `t = nT` the error is of the order `J² t T / ħ²` and vanishes for fast driving.
The next order of the Magnus expansion adds

`H₁ = 1/(2iħT) ∫₀ᵀ dt₁ ∫₀^{t₁} dt₂ [H t₁, H t₂]`

and leaves an error of at most `2 (JT/ħ)³` per period. The bounds hold for all `T ≥ 0`, without
a condition that the drive is fast; they are only useful if it is.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1`.

## Inputs
A bounded Hamiltonian, continuous in time.

## Main definitions
- `averagedHamiltonian Ham T`, `magnusCorrection ħ Ham T`

## Main results
- `norm_propagator_sub_exp_average_le`, `norm_propagator_nat_mul_sub_exp_average_le`
- `tendsto_propagator_fast_drive`: for a drive that is faster and faster the propagator converges
  to that of the average
- `norm_propagator_sub_exp_magnus_le`, `norm_propagator_nat_mul_sub_exp_magnus_le`

## Not covered
Unbounded Hamiltonians, the convergence of the whole Magnus series, long times of the order of
`ħ²/(J² T)`.

## References
- W. Magnus, *On the exponential solution of differential equations for a linear operator*,
  Commun. Pure Appl. Math. **7**, 649 (1954)
-/

@[expose] public section

open NormedSpace intervalIntegral Set Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ T J : ℝ} {Ham : ℝ → Observable H}

/-- The **averaged Hamiltonian** `(1/T) ∫₀ᵀ H t dt`. -/
noncomputable def averagedHamiltonian (Ham : ℝ → Observable H) (T : ℝ) : Observable H :=
  ⟨T⁻¹ • ∫ t in (0 : ℝ)..T, (Ham t : H →L[ℂ] H), by
    refine (IsSelfAdjoint.all _).smul ?_
    rw [IsSelfAdjoint, intervalIntegral_eq_integral_uIoc, star_smul, star_trivial]
    refine congrArg _ (((starL' ℝ : (H →L[ℂ] H) ≃L[ℝ] (H →L[ℂ] H)).integral_comp_comm
      _).symm.trans ?_)
    simp [selfAdjoint.star_val_eq]⟩

/-- **The first correction** of the Magnus expansion,
`1/(2iħT) ∫₀ᵀ dt₁ ∫₀^{t₁} dt₂ [H t₁, H t₂]`. -/
noncomputable def magnusCorrection (ħ : ℝ) (Ham : ℝ → Observable H) (T : ℝ) : Observable H :=
  ⟨(1 / (2 * Complex.I * ħ * T)) • ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      ⁅(Ham t : H →L[ℂ] H), (Ham s : H →L[ℂ] H)⁆, by
    have hstar : ∀ (f : ℝ → H →L[ℂ] H) (b : ℝ),
        star (∫ t in (0 : ℝ)..b, f t) = ∫ t in (0 : ℝ)..b, star (f t) := fun f b => by
      rw [intervalIntegral_eq_integral_uIoc, intervalIntegral_eq_integral_uIoc, star_smul,
        star_trivial]
      exact congrArg _ ((starL' ℝ : (H →L[ℂ] H) ≃L[ℝ] (H →L[ℂ] H)).integral_comp_comm _).symm
    have hc : star (1 / (2 * Complex.I * ħ * T)) = -(1 / (2 * Complex.I * ħ * T)) := by
      simp [Complex.conj_ofReal, neg_mul, mul_neg]
    have hcomm : ∀ t s : ℝ, star ⁅(Ham t : H →L[ℂ] H), (Ham s : H →L[ℂ] H)⁆
        = -⁅(Ham t : H →L[ℂ] H), (Ham s : H →L[ℂ] H)⁆ := fun t s => by
      simp only [Ring.lie_def, star_sub, star_mul, selfAdjoint.star_val_eq, neg_sub]
    refine isSelfAdjoint_iff.2 ?_
    rw [star_smul, hc, hstar]
    simp only [hstar, hcomm, intervalIntegral.integral_neg, neg_smul_neg]⟩

variable (hc : Continuous fun t => (Ham t : H →L[ℂ] H))
include hc

omit hc in
private theorem norm_generator_le {t : ℝ} (hJ : ‖(Ham t : H →L[ℂ] H)‖ ≤ J) :
    ‖generator ħ Ham t‖ ≤ J / |ħ| := by
  rw [generator, norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hJ (abs_nonneg ħ)

omit hc in
/-- `∫₀ᵀ` of the coefficient `-(i/ħ) H t` is `-(iT/ħ) H̄`. -/
private theorem integral_generator (ħ T : ℝ) :
    (-(Complex.I * T / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H)
      = ∫ t in (0 : ℝ)..T, generator ħ Ham t := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have e : ∫ t in (0 : ℝ)..T, generator ħ Ham t
      = (-(Complex.I / ħ)) • ∫ t in (0 : ℝ)..T, (Ham t : H →L[ℂ] H) :=
    intervalIntegral.integral_smul _ _
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  change _ • (T⁻¹ • ∫ t in (0 : ℝ)..T, (Ham t : H →L[ℂ] H)) = _
  rw [e, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

private theorem norm_sub_exp_average (hT : 0 ≤ T)
    (hJ : ∀ t ∈ Icc 0 T, ‖(Ham t : H →L[ℂ] H)‖ ≤ J) :
    ‖propagator ħ Ham T
        - exp ((-(Complex.I * T / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H))‖
      ≤ (J * T / ħ) ^ 2 := by
  set K : H →L[ℂ] H := (-(Complex.I / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H) with hK
  have hTK : T • K = (-(Complex.I * T / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H) := by
    rw [hK, ← Complex.coe_smul, smul_smul]
    congr 1
    ring
  have h := norm_sub_exp_average_le (continuous_generator (ħ := ħ) hc) (hasDerivAt_propagator hc)
    propagator_zero (propagator_mem_unitary hc) star_generator
    (fun s hs => norm_generator_le (hJ s hs)) hT (hTK.trans (integral_generator ħ T))
  rwa [hTK, div_mul_eq_mul_div, div_pow, sq_abs, ← div_pow] at h

/-- **One period of a fast drive**: `‖U T - exp (-i H̄ T / ħ)‖ ≤ (JT/ħ)²`. -/
theorem norm_propagator_sub_exp_average_le (hT : 0 ≤ T)
    (hJ : ∀ t ∈ Icc 0 T, ‖(Ham t : H →L[ℂ] H)‖ ≤ J) :
    ‖propagator ħ Ham T
        - exp ((-(Complex.I * T / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H))‖
      ≤ (J * T / ħ) ^ 2 :=
  norm_sub_exp_average hc hT hJ

omit hc in
/-- The exponential of `-i` times a self-adjoint operator is a contraction. -/
private theorem norm_exp_le_one (A : Observable H) (ħ t : ℝ) :
    ‖exp ((-(Complex.I * t / ħ)) • (A : H →L[ℂ] H))‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  refine CStarRing.norm_le_one_of_mem_unitary (exp_mem_unitary_of_mem_skewAdjoint ?_)
  rw [skewAdjoint.mem_iff, star_smul, selfAdjoint.star_val_eq, ← neg_smul]
  congr 1
  rw [Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, neg_mul, neg_div]

/-- The error after `n` periods is at most `n` times the error after one period. -/
private theorem norm_nat_mul_le (hp : Function.Periodic Ham T) (A : Observable H) (n : ℕ)
    {ε : ℝ} (h : ‖propagator ħ Ham T - exp ((-(Complex.I * T / ħ)) • (A : H →L[ℂ] H))‖ ≤ ε) :
    ‖propagator ħ Ham (n * T)
        - exp ((-(Complex.I * (n * T : ℝ) / ħ)) • (A : H →L[ℂ] H))‖ ≤ n * ε := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have e : (-(Complex.I * (n * T : ℝ) / ħ)) • (A : H →L[ℂ] H)
      = n • ((-(Complex.I * T / ħ)) • (A : H →L[ℂ] H)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  rw [propagator_nat_mul_period hc hp, e, exp_nsmul]
  exact (norm_pow_sub_pow_le_of_norm_le_one
    (CStarRing.norm_le_one_of_mem_unitary (propagator_mem_unitary hc T))
    (norm_exp_le_one A ħ T) n).trans (mul_le_mul_of_nonneg_left h n.cast_nonneg)

/-- **`n` periods of a fast drive**: `‖U (nT) - exp (-i H̄ nT / ħ)‖ ≤ n (JT/ħ)²`. -/
theorem norm_propagator_nat_mul_sub_exp_average_le (hT : 0 ≤ T)
    (hJ : ∀ t ∈ Icc 0 T, ‖(Ham t : H →L[ℂ] H)‖ ≤ J) (hp : Function.Periodic Ham T) (n : ℕ) :
    ‖propagator ħ Ham (n * T)
        - exp ((-(Complex.I * (n * T : ℝ) / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H))‖
      ≤ n * (J * T / ħ) ^ 2 :=
  norm_nat_mul_le hc hp _ n (norm_sub_exp_average hc hT hJ)

/-- **The fast-driving limit**: if the drive `H (N t)` is faster and faster, the propagator at a
fixed time `T` converges to that of the time-independent Hamiltonian `H̄`. -/
theorem tendsto_propagator_fast_drive (hT : 0 < T)
    (hp : Function.Periodic Ham T) :
    Tendsto (fun N : ℕ => propagator ħ (fun t => Ham (N * t)) T) atTop
      (𝓝 (exp ((-(Complex.I * T / ħ)) • (averagedHamiltonian Ham T : H →L[ℂ] H)))) := by
  obtain ⟨J, hJ⟩ : ∃ J, ∀ t, ‖(Ham t : H →L[ℂ] H)‖ ≤ J := by
    have hp' : Function.Periodic (fun t => (Ham t : H →L[ℂ] H)) T := fun t =>
      congrArg Subtype.val (hp t)
    obtain ⟨J, hJ⟩ := isBounded_iff_forall_norm_le.1 (hp'.isBounded_of_continuous hT.ne' hc)
    exact ⟨J, fun t => hJ _ ⟨t, rfl⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((J * T / ħ) ^ 2))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hcN : Continuous fun t => (Ham (N * t) : H →L[ℂ] H) :=
    hc.comp (continuous_const_mul _)
  have hpN : Function.Periodic (fun t => Ham (N * t)) (T / N) := fun t => by
    have e : (N : ℝ) * (t + T / N) = N * t + T := by field_simp
    simp only [e]
    exact hp _
  have havg : averagedHamiltonian (fun t => Ham (N * t)) (T / N) = averagedHamiltonian Ham T := by
    refine Subtype.ext ?_
    change (T / N)⁻¹ • (∫ t in (0 : ℝ)..T / N, (Ham (N * t) : H →L[ℂ] H))
      = T⁻¹ • ∫ t in (0 : ℝ)..T, (Ham t : H →L[ℂ] H)
    rw [intervalIntegral.integral_comp_mul_left (fun t => (Ham t : H →L[ℂ] H)) hN', mul_zero,
      mul_div_cancel₀ _ hN', smul_smul]
    congr 1
    field_simp
  have h := norm_propagator_nat_mul_sub_exp_average_le (ħ := ħ) (J := J) hcN
    (div_nonneg hT.le N.cast_nonneg) (fun t _ => hJ _) hpN N
  rw [mul_div_cancel₀ T hN', havg] at h
  exact h.trans_eq (by field_simp)

/-- **One period, next order**: `‖U T - exp (-i (H̄ + H₁) T / ħ)‖ ≤ 2 (JT/ħ)³`. -/
theorem norm_propagator_sub_exp_magnus_le (hħ : 0 ≤ ħ) (hT : 0 ≤ T)
    (hJ : ∀ t ∈ Icc 0 T, ‖(Ham t : H →L[ℂ] H)‖ ≤ J) :
    ‖propagator ħ Ham T - exp ((-(Complex.I * T / ħ)) •
        (averagedHamiltonian Ham T + magnusCorrection ħ Ham T : Observable H).1)‖
      ≤ 2 * (J * T / ħ) ^ 3 := by
  have h := norm_sub_exp_magnus_le (continuous_generator (ħ := ħ) hc) (hasDerivAt_propagator hc)
    propagator_zero (propagator_mem_unitary hc) star_generator
    (fun s hs => (norm_generator_le (hJ s hs)).trans_eq (by rw [abs_of_nonneg hħ])) hT
  have hcomm : ∀ t : ℝ,
      (generator ħ Ham t * ∫ s in (0 : ℝ)..t, generator ħ Ham s)
        - (∫ s in (0 : ℝ)..t, generator ħ Ham s) * generator ħ Ham t
      = (-(Complex.I / ħ)) ^ 2 • ∫ s in (0 : ℝ)..t,
          ⁅(Ham t : H →L[ℂ] H), (Ham s : H →L[ℂ] H)⁆ := fun t => by
    have hg := continuous_generator (ħ := ħ) hc
    have hl : (generator ħ Ham t * ∫ s in (0 : ℝ)..t, generator ħ Ham s)
        = ∫ s in (0 : ℝ)..t, generator ħ Ham t * generator ħ Ham s :=
      ((ContinuousLinearMap.mul ℝ (H →L[ℂ] H) (generator ħ Ham t)).intervalIntegral_comp_comm
        (hg.intervalIntegrable _ _)).symm
    have hr : (∫ s in (0 : ℝ)..t, generator ħ Ham s) * generator ħ Ham t
        = ∫ s in (0 : ℝ)..t, generator ħ Ham s * generator ħ Ham t :=
      (((ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).flip
        (generator ħ Ham t)).intervalIntegral_comp_comm (hg.intervalIntegrable _ _)).symm
    rw [hl, hr, ← intervalIntegral.integral_sub ((hg.const_mul _).intervalIntegrable _ _)
        ((hg.mul_const _).intervalIntegrable _ _), ← intervalIntegral.integral_smul]
    congr 1
    funext s
    simp only [generator, Ring.lie_def, smul_mul_smul_comm, ← sq, smul_sub]
  have hΩ : (1 / 2 : ℝ) • (∫ t in (0 : ℝ)..T,
        ((generator ħ Ham t * ∫ s in (0 : ℝ)..t, generator ħ Ham s)
          - (∫ s in (0 : ℝ)..t, generator ħ Ham s) * generator ħ Ham t))
      = (-(Complex.I * T / ħ)) • (magnusCorrection ħ Ham T : H →L[ℂ] H) := by
    simp only [hcomm]
    change _ = _ • ((1 / (2 * Complex.I * ħ * T)) • ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      ⁅(Ham t : H →L[ℂ] H), (Ham s : H →L[ℂ] H)⁆)
    rw [intervalIntegral.integral_smul, ← Complex.coe_smul, smul_smul, smul_smul]
    rcases eq_or_ne T 0 with rfl | hT0
    · simp
    congr 1
    have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0
    rcases eq_or_ne ħ 0 with rfl | hħ0
    · simp
    have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ0
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [hΩ, ← integral_generator, ← smul_add, div_mul_eq_mul_div] at h
  exact h

/-- **`n` periods, next order**: the error is at most `2 n (JT/ħ)³`. -/
theorem norm_propagator_nat_mul_sub_exp_magnus_le (hħ : 0 ≤ ħ) (hT : 0 ≤ T)
    (hJ : ∀ t ∈ Icc 0 T, ‖(Ham t : H →L[ℂ] H)‖ ≤ J) (hp : Function.Periodic Ham T) (n : ℕ) :
    ‖propagator ħ Ham (n * T) - exp ((-(Complex.I * (n * T : ℝ) / ħ)) •
        (averagedHamiltonian Ham T + magnusCorrection ħ Ham T : Observable H).1)‖
      ≤ n * (2 * (J * T / ħ) ^ 3) :=
  norm_nat_mul_le hc hp _ n (norm_propagator_sub_exp_magnus_le hc hħ hT hJ)

end PhysicsMath.QuantumMechanics.DrivenSystems
