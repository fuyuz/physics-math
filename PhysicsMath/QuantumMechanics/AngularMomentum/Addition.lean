module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Basic
public import PhysicsMath.QuantumMechanics.Composite.Basic

/-!
# Addition of angular momenta

For a system made of two parts (see `Composite`), `J = J⁽¹⁾ ⊗ 1 + 1 ⊗ J⁽²⁾` is again an angular
momentum, and `J² = J⁽¹⁾² + J⁽²⁾² + 2 J⁽¹⁾·J⁽²⁾`. It is in general not irreducible.

## Main definitions
- `Triple.add`: the total angular momentum of two parts
- `Triple.coupling`: the operator `J⁽¹⁾·J⁽²⁾ = ∑_k J⁽¹⁾_k ⊗ J⁽²⁾_k`

## Main results
- `Triple.sq_add`: `J² = J⁽¹⁾² ⊗ 1 + 1 ⊗ J⁽²⁾² + 2 J⁽¹⁾·J⁽²⁾`

## Not covered
The decomposition of the product of two representations into the values `j = |j₁ - j₂|, …,
j₁ + j₂` (Clebsch–Gordan). Two spins `1/2` are treated in `Examples/TwoSpins`.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.8
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.AngularMomentum.Triple

open Foundations Composite

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ħ : ℝ}

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The commutator of two sums of operators on different parts is the sum of the commutators. -/
private theorem lie_tensor (a c : H₁ →L[ℂ] H₁) (b d : H₂ →L[ℂ] H₂) :
    ⁅a.rTensor H₂ + b.lTensor H₁, c.rTensor H₂ + d.lTensor H₁⁆
      = (⁅a, c⁆).rTensor H₂ + (⁅b, d⁆).lTensor H₁ := by
  have h1 := (commute_rTensor_lTensor a d).eq
  have h2 := (commute_rTensor_lTensor c b).eq
  simp only [Ring.lie_def, ContinuousLinearMap.rTensor_sub, ContinuousLinearMap.lTensor_sub,
    ContinuousLinearMap.rTensor_mul, ContinuousLinearMap.lTensor_mul, add_mul, mul_add]
  rw [h1, h2]
  abel

/-- **Addition of angular momenta**: `J = J⁽¹⁾ ⊗ 1 + 1 ⊗ J⁽²⁾` is an angular momentum of the
composite system. -/
noncomputable def add (A : Triple ħ H₁) (B : Triple ħ H₂) : Triple ħ (H₁ ⊗[ℂ] H₂) where
  obs k := onFst (A.obs k) + onSnd (B.obs k)
  hbar_pos := A.hbar_pos
  comm₁₂ := by
    refine (lie_tensor _ _ _ _).trans ?_
    rw [A.comm₁₂, B.comm₁₂, ContinuousLinearMap.rTensor_smul, ContinuousLinearMap.lTensor_smul]
    change _ = (Complex.I * ħ) • ((A.J 2).rTensor H₂ + (B.J 2).lTensor H₁)
    module
  comm₂₃ := by
    refine (lie_tensor _ _ _ _).trans ?_
    rw [A.comm₂₃, B.comm₂₃, ContinuousLinearMap.rTensor_smul, ContinuousLinearMap.lTensor_smul]
    change _ = (Complex.I * ħ) • ((A.J 0).rTensor H₂ + (B.J 0).lTensor H₁)
    module
  comm₃₁ := by
    refine (lie_tensor _ _ _ _).trans ?_
    rw [A.comm₃₁, B.comm₃₁, ContinuousLinearMap.rTensor_smul, ContinuousLinearMap.lTensor_smul]
    change _ = (Complex.I * ħ) • ((A.J 1).rTensor H₂ + (B.J 1).lTensor H₁)
    module

/-- The components of the total angular momentum. -/
theorem J_add (A : Triple ħ H₁) (B : Triple ħ H₂) (k : Fin 3) :
    (A.add B).J k = (A.J k).rTensor H₂ + (B.J k).lTensor H₁ := rfl

/-- The coupling `J⁽¹⁾·J⁽²⁾ = ∑_k J⁽¹⁾_k ⊗ J⁽²⁾_k` of the two angular momenta. -/
noncomputable def coupling (A : Triple ħ H₁) (B : Triple ħ H₂) :
    H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ :=
  ∑ k, (A.J k).rTensor H₂ * (B.J k).lTensor H₁

/-- `J² = J⁽¹⁾² + J⁽²⁾² + 2 J⁽¹⁾·J⁽²⁾`. -/
theorem sq_add (A : Triple ħ H₁) (B : Triple ħ H₂) :
    (A.add B).sq = A.sq.rTensor H₂ + B.sq.lTensor H₁ + (2 : ℂ) • A.coupling B := by
  have key : ∀ k, (A.add B).J k * (A.add B).J k
      = (A.J k * A.J k).rTensor H₂ + (B.J k * B.J k).lTensor H₁
        + (2 : ℂ) • ((A.J k).rTensor H₂ * (B.J k).lTensor H₁) := fun k => by
    rw [J_add, add_mul, mul_add, mul_add, ← (commute_rTensor_lTensor (A.J k) (B.J k)).eq,
      ContinuousLinearMap.rTensor_mul, ContinuousLinearMap.lTensor_mul]
    module
  simp only [sq, coupling, key, Fin.sum_univ_three, ContinuousLinearMap.rTensor_add,
    ContinuousLinearMap.lTensor_add]
  module

end PhysicsMath.QuantumMechanics.AngularMomentum.Triple
