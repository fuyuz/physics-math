module

public import PhysicsMath.QuantumMechanics.Information.HolevoBound

/-!
# Orthogonal states attain the bound

The sender chooses one of the `d` states of an orthonormal basis with equal probability, and the
receiver measures in the same basis. The outcome then tells the letter with certainty:
`I(X:Y) = χ = H(p) = log d`. So a `d`-dimensional system can carry `log d` of classical
information, and `n` qubits can carry `n log 2`, that is `n` bits. The bounds of `HolevoBound` are
attained.

Information is measured with the natural logarithm (nats); one bit is `log 2`.

## Main definitions
- `basisMeasurement b`: the projective measurement in the orthonormal basis `b`
- `basisEnsemble b`: the states `|bᵢ⟩⟨bᵢ|`

## Main results
- `classicalMutualInformation_basis`: `I(X:Y) = log d`
- `holevoQuantity_basis`: `χ = log d`
- `classicalMutualInformation_qubits`: `n` bits with `n` qubits

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §12.1
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Information

open Foundations MixedStates MixedStates.DensityOperator Channels Entropy
  StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The projective measurement in the orthonormal basis `b`. -/
noncomputable def basisMeasurement (b : OrthonormalBasis ι ℂ H) : ProjectiveMeasurement H ι where
  proj i := rankOne ℂ (b i) (b i)
  isStarProjection i := isStarProjection_rankOne_self (b.norm_eq_one i)
  sum_proj := by
    have h := sum_rankOne_apply b (1 : H →L[ℂ] H)
    simpa only [one_apply_eq_self] using h

/-- The pure states of the orthonormal basis `b`. -/
noncomputable def basisEnsemble (b : OrthonormalBasis ι ℂ H) (i : ι) : DensityOperator H :=
  ofState ⟨b i, b.norm_eq_one i⟩

/-- The uniform distribution on the letters. -/
noncomputable def uniformLetters (ι : Type*) [Fintype ι] (_ : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹

variable [Nonempty ι]

/-- The uniform distribution is a probability distribution. -/
theorem isDistribution_uniformLetters : IsDistribution (uniformLetters ι) :=
  ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), by
    simp [uniformLetters]⟩

/-- The entropy of the uniform distribution on `d` letters is `log d`. -/
theorem entropy_uniformLetters : entropy (uniformLetters ι) = log (Fintype.card ι) := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [entropy, uniformLetters, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, negMulLog,
    log_inv]
  field_simp

omit [CompleteSpace H] [Nonempty ι] in
/-- The state `bₓ` gives the outcome `x` with certainty. -/
theorem prob_basisEnsemble [CompleteSpace H] [DecidableEq ι] (b : OrthonormalBasis ι ℂ H)
    (x y : ι) :
    (basisMeasurement b).toEffects.prob (basisEnsemble b x) y = if x = y then 1 else 0 := by
  change (tr ((ofState _).op * rankOne ℂ (b y) (b y))).re = _
  rw [tr_ofState_mul, rankOne_apply, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Orthogonal states measured in their own basis carry `log d`**:
`I(X:Y) = log d` for equally probable letters. -/
theorem classicalMutualInformation_basis (b : OrthonormalBasis ι ℂ H) :
    classicalMutualInformation
        (jointDistribution (uniformLetters ι) (basisMeasurement b).toEffects (basisEnsemble b))
      = log (Fintype.card ι) := by
  classical
  set P := jointDistribution (uniformLetters ι) (basisMeasurement b).toEffects (basisEnsemble b)
    with hPdef
  have hP : IsDistribution P :=
    isDistribution_jointDistribution _ isDistribution_uniformLetters _ _
  have hval : ∀ x y, P (x, y) = if x = y then uniformLetters ι x else 0 := fun x y => by
    simp [hPdef, jointDistribution, prob_basisEnsemble]
  have hfst : marginalFst P = uniformLetters ι := funext fun x => by
    simp [marginalFst, hval]
  have hsnd : marginalSnd P = uniformLetters ι := funext fun y => by
    simp [marginalSnd, hval, uniformLetters]
  have hjoint : entropy P = entropy (uniformLetters ι) := by
    rw [entropy, entropy, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hval, apply_ite negMulLog, negMulLog_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [classicalMutualInformation_eq_entropy hP.nonneg, hfst, hsnd, hjoint, entropy_uniformLetters]
  ring

/-- Holevo's quantity of this ensemble is `log d`, so the bound `I ≤ χ` is attained. -/
theorem holevoQuantity_basis (b : OrthonormalBasis ι ℂ H) :
    holevoQuantity (uniformLetters ι) isDistribution_uniformLetters (basisEnsemble b)
      = log (Fintype.card ι) := by
  refine le_antisymm ?_ ?_
  · rw [← entropy_uniformLetters (ι := ι)]
    exact holevoQuantity_le_entropy _ _ _
  · rw [← classicalMutualInformation_basis b]
    exact holevo_bound _ _ _ _

/-- **`n` qubits can carry `n` bits**: the `2 ^ n` states of the computational basis, equally
probable and measured in the same basis, give `I(X:Y) = n log 2`. -/
theorem classicalMutualInformation_qubits (n : ℕ) :
    classicalMutualInformation
        (jointDistribution (uniformLetters (Fin n → Fin 2))
          (basisMeasurement (EuclideanSpace.basisFun (Fin n → Fin 2) ℂ)).toEffects
          (basisEnsemble (EuclideanSpace.basisFun (Fin n → Fin 2) ℂ)))
      = n * log 2 := by
  rw [classicalMutualInformation_basis, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, log_pow]

end PhysicsMath.QuantumMechanics.Information
