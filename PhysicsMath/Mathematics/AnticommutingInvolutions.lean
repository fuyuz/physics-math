module

public import Mathlib.Analysis.Complex.Basic

/-!
# Two anticommuting self-adjoint involutions

If `a² = b² = 1`, `ab = -ba` and both are self-adjoint, then `h = (a + b)/√2` is a self-adjoint
unitary and `h b h = a`: it turns one into the other. (The Hadamard matrix is the case
`a = σˣ`, `b = σᶻ`.)

## Main results
- `hadamardSum_mul_self`, `isSelfAdjoint_hadamardSum`, `hadamardSum_conj`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `(a + b)/√2`. -/
noncomputable def hadamardSum (a b : R) : R := ((Real.sqrt 2 : ℂ))⁻¹ • (a + b)

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

variable {a b : R}

theorem hadamardSum_mul_self (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = -(b * a)) :
    hadamardSum a b * hadamardSum a b = 1 := by
  have h : (a + b) * (a + b) = (2 : ℂ) • 1 := by
    rw [add_mul, mul_add, mul_add, ha, hb, hab, two_smul]
    abel
  rw [hadamardSum, smul_mul_smul_comm, h, inv_sqrt_two_mul_self, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem hadamardSum_conj (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = -(b * a)) :
    hadamardSum a b * b * hadamardSum a b = a := by
  have h : (a + b) * b * (a + b) = (2 : ℂ) • a := by
    have h1 : a * b * a = -b := by rw [hab, neg_mul, mul_assoc, ha, mul_one]
    rw [add_mul, hb, add_mul, mul_add, mul_add, h1, mul_assoc a b b, hb, mul_one, one_mul,
      one_mul, two_smul]
    abel
  rw [hadamardSum, smul_mul_assoc, smul_mul_smul_comm, h, inv_sqrt_two_mul_self, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem isSelfAdjoint_hadamardSum [StarRing R] [StarModule ℂ R] (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) : IsSelfAdjoint (hadamardSum a b) := by
  refine IsSelfAdjoint.smul ?_ (ha.add hb)
  exact isSelfAdjoint_iff.2 (by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal])

end PhysicsMath.Mathematics
