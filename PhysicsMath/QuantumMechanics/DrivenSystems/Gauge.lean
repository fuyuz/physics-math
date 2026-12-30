module

public import PhysicsMath.Mathematics.MatrixOperatorDerivative
public import PhysicsMath.QuantumMechanics.DrivenSystems.Floquet

/-!
# The two gauges of a driven chain

On a finite chain with the sites `0, …, L - 1` an oscillating electric field can be described by a
potential, `H₁ t = -τ (S + S†) + V cos ωt · n`, or by a phase of the hopping,
`H₂ t = -τ (e^{iK sin ωt} S + e^{-iK sin ωt} S†)` with `K = V/(ħω)`. The two propagators differ by
the unitary `G t = e^{iK sin ωt · n}`: `U₂ t = G t U₁ t`. In particular they agree at all times
`t` with `sin ωt = 0`, and both give the same probabilities of the positions at every time.

`DynamicalLocalization.lean` uses the second form on the infinite chain `ℤ`, where the potential of
the first form is unbounded.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian; its propagator solves
`iħ U' = H t U`, `U 0 = 1`.

## Inputs
The tight-binding chain in an oscillating field.

## Main definitions
- `hoppingMatrix L`, `positionMatrix L`, `gaugeMatrix L θ`
- `fieldHamiltonian τ V ω`, `phaseHamiltonian τ K ω`

## Main results
- `propagator_phaseHamiltonian`: `U₂ t = G t U₁ t`

## Not covered
The infinite chain, where `n` is unbounded.

## References
- D. H. Dunlap, V. M. Kenkre, *Dynamic localization of a charged particle moving under the
  influence of an electric field*, Phys. Rev. B **34**, 3625 (1986)
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {L : ℕ}

/-- The shift `S` of the finite chain: from the site `j` to the site `j + 1`. -/
def hoppingMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- The position `n`. -/
def positionMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℂ := diagonal fun i => (i.val : ℂ)

/-- The gauge transformation `e^{iθn}`. -/
noncomputable def gaugeMatrix (L : ℕ) (θ : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  diagonal fun i => cexp (I * θ * i.val)

/-- **The potential gauge**: `-τ (S + S†) + V cos ωt · n`. -/
noncomputable def fieldMatrix (L : ℕ) (τ V ω t : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (-(τ : ℂ)) • (hoppingMatrix L + (hoppingMatrix L)ᴴ)
    + ((V * Real.cos (ω * t) : ℝ) : ℂ) • positionMatrix L

/-- **The phase gauge**: `-τ (e^{iK sin ωt} S + e^{-iK sin ωt} S†)`. -/
noncomputable def phaseMatrix (L : ℕ) (τ K ω t : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (-(τ : ℂ)) • (cexp (I * (K * Real.sin (ω * t) : ℝ)) • hoppingMatrix L
    + cexp (-(I * (K * Real.sin (ω * t) : ℝ))) • (hoppingMatrix L)ᴴ)

private theorem isHermitian_fieldMatrix (τ V ω t : ℝ) : (fieldMatrix L τ V ω t).IsHermitian := by
  have h : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  refine IsSelfAdjoint.add ((h τ).neg.smul (isHermitian_add_transpose_self _))
    ((h _).smul ?_)
  refine isHermitian_diagonal_of_self_adjoint _ (funext fun i => ?_)
  simp

private theorem isHermitian_phaseMatrix (τ K ω t : ℝ) : (phaseMatrix L τ K ω t).IsHermitian := by
  have h : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  refine IsSelfAdjoint.smul (h τ).neg ?_
  rw [IsSelfAdjoint, star_add, star_smul, star_smul]
  simp only [star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [add_comm]
  congr 2 <;>
    simp only [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]

/-- The Hamiltonian of the chain in the potential of the field. -/
noncomputable def fieldHamiltonian (L : ℕ) (τ V ω : ℝ) :
    ℝ → Observable (EuclideanSpace ℂ (Fin L)) := fun t =>
  ⟨toEuclideanCLM (𝕜 := ℂ) (fieldMatrix L τ V ω t), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose,
      (isHermitian_fieldMatrix τ V ω t).eq]⟩

/-- The Hamiltonian of the chain with the field in the phase of the hopping. -/
noncomputable def phaseHamiltonian (L : ℕ) (τ K ω : ℝ) :
    ℝ → Observable (EuclideanSpace ℂ (Fin L)) := fun t =>
  ⟨toEuclideanCLM (𝕜 := ℂ) (phaseMatrix L τ K ω t), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose,
      (isHermitian_phaseMatrix τ K ω t).eq]⟩

private theorem continuous_fieldHamiltonian (τ V ω : ℝ) :
    Continuous fun t => (fieldHamiltonian L τ V ω t :
      EuclideanSpace ℂ (Fin L) →L[ℂ] EuclideanSpace ℂ (Fin L)) := by
  refine continuous_toEuclideanCLM ?_
  unfold fieldMatrix
  fun_prop

private theorem continuous_phaseHamiltonian (τ K ω : ℝ) :
    Continuous fun t => (phaseHamiltonian L τ K ω t :
      EuclideanSpace ℂ (Fin L) →L[ℂ] EuclideanSpace ℂ (Fin L)) := by
  refine continuous_toEuclideanCLM ?_
  unfold phaseMatrix
  fun_prop

/-- The gauge transformation multiplies the hopping by a phase. -/
private theorem gaugeMatrix_mul_fieldMatrix (τ V K ω t : ℝ) :
    gaugeMatrix L (K * Real.sin (ω * t)) * fieldMatrix L τ V ω t
      = (phaseMatrix L τ K ω t + ((V * Real.cos (ω * t) : ℝ) : ℂ) • positionMatrix L)
        * gaugeMatrix L (K * Real.sin (ω * t)) := by
  set θ := K * Real.sin (ω * t) with hθ
  ext i j
  rw [gaugeMatrix, diagonal_mul, mul_diagonal]
  simp only [fieldMatrix, phaseMatrix, ← hθ, Matrix.add_apply, Matrix.smul_apply,
    conjTranspose_apply, hoppingMatrix, positionMatrix, of_apply, diagonal_apply, smul_eq_mul]
  have hstep : ∀ a b : Fin L, a.val = b.val + 1 →
      cexp (I * θ * a.val) = cexp (I * θ) * cexp (I * θ * b.val) := fun a b h => by
    rw [← Complex.exp_add, h]
    push_cast
    ring_nf
  by_cases h1 : i.val = j.val + 1
  · have h2 : j.val ≠ i.val + 1 := by omega
    have h3 : i ≠ j := fun h => by rw [h] at h1; omega
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, hstep i j h1, star_zero]
    ring
  by_cases h2 : j.val = i.val + 1
  · have h3 : i ≠ j := fun h => by rw [h] at h2; omega
    have h4 : cexp (-(I * θ)) * cexp (I * θ * j.val) = cexp (I * θ * i.val) := by
      rw [hstep j i h2, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_mul]
    simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ← h4, star_one]
    ring
  rcases eq_or_ne i j with rfl | h3
  · simp only [ite_eq_right h1, ite_eq_left, star_zero]
    ring
  · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, star_zero]
    ring

/-- **The two gauges are related by `G t = e^{iK sin ωt n}`** with `K = V/(ħω)`:
`U_phase t = G t U_field t`. -/
theorem propagator_phaseHamiltonian {ħ ω : ℝ} (hħ : ħ ≠ 0) (hω : ω ≠ 0) (τ V t : ℝ) :
    propagator ħ (phaseHamiltonian L τ (V / (ħ * ω)) ω) t
      = toEuclideanCLM (𝕜 := ℂ) (gaugeMatrix L (V / (ħ * ω) * Real.sin (ω * t)))
        * propagator ħ (fieldHamiltonian L τ V ω) t := by
  set K := V / (ħ * ω) with hK
  refine (congrFun (eq_propagator (continuous_phaseHamiltonian τ K ω)
    (Y := fun t => toEuclideanCLM (𝕜 := ℂ) (gaugeMatrix L (K * Real.sin (ω * t)))
      * propagator ħ (fieldHamiltonian L τ V ω) t) ?_ fun s => ?_) t).symm
  · have h : gaugeMatrix L (K * Real.sin (ω * 0)) = 1 := by
      simp [gaugeMatrix]
    rw [h, map_one, one_mul, propagator_zero]
  set G := gaugeMatrix L (K * Real.sin (ω * s)) with hG
  set c : ℂ := -(I / ħ) with hc
  set N := positionMatrix L with hN
  set a : ℂ := ((V * Real.cos (ω * s) : ℝ) : ℂ) with ha
  have hdG : HasDerivAt (fun t => toEuclideanCLM (𝕜 := ℂ) (gaugeMatrix L (K * Real.sin (ω * t))))
      (toEuclideanCLM (𝕜 := ℂ) ((-(c * a)) • (N * G))) s := by
    refine hasDerivAt_toEuclideanCLM fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · have h1 : HasDerivAt (fun t => ((K * Real.sin (ω * t) : ℝ) : ℂ))
          ((K * (Real.cos (ω * s) * ω) : ℝ) : ℂ) s := by
        have h := ((((hasDerivAt_id s).const_mul ω).sin).const_mul K).ofReal_comp
        simpa using h
      have h2 := ((h1.const_mul I).mul_const (i.val : ℂ)).cexp
      simp only [gaugeMatrix, diagonal_apply_eq]
      refine h2.congr_deriv ?_
      have e : -(c * a) = I * ((K * (Real.cos (ω * s) * ω) : ℝ) : ℂ) := by
        have h1 : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
        have h2 : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
        rw [hc, ha, hK]
        push_cast
        field_simp
      rw [Matrix.smul_apply, hN, positionMatrix, diagonal_mul, hG, gaugeMatrix,
        diagonal_apply_eq, e, smul_eq_mul]
      ring
    · have e : ∀ θ : ℝ, gaugeMatrix L θ i j = 0 := fun θ => diagonal_apply_ne _ hij
      have h0 : ((-(c * a)) • (N * G)) i j = 0 := by
        rw [Matrix.smul_apply, hN, positionMatrix, diagonal_mul, hG, e, mul_zero, smul_zero]
      simp only [e, h0]
      exact hasDerivAt_const _ _
  refine (hdG.mul (hasDerivAt_propagator (continuous_fieldHamiltonian τ V ω) s)).congr_deriv ?_
  have hgen : generator ħ (fieldHamiltonian L τ V ω) s
      = toEuclideanCLM (𝕜 := ℂ) (c • fieldMatrix L τ V ω s) := by
    rw [map_smul]
    rfl
  have hgen' : generator ħ (phaseHamiltonian L τ K ω) s
      = toEuclideanCLM (𝕜 := ℂ) (c • phaseMatrix L τ K ω s) := by
    rw [map_smul]
    rfl
  have key : (-(c * a)) • (N * G) + G * (c • fieldMatrix L τ V ω s)
      = (c • phaseMatrix L τ K ω s) * G := by
    rw [Matrix.mul_smul, hG, gaugeMatrix_mul_fieldMatrix τ V K, ← hG, ← hN, ← ha, add_mul,
      smul_mul_assoc a, smul_add, smul_smul, Matrix.smul_mul]
    module
  rw [hgen, hgen', ← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_add, ← map_mul, key]

end PhysicsMath.QuantumMechanics.DrivenSystems
