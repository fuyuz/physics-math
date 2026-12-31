module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# The theorem of Eastin and Knill

A code, the range of the projection `P` in a system of finitely many parts, **detects every error on
one part** if `P O P = c P` for all operators `O` on one part. Then no continuous family of
operations that act on the parts one by one acts on the stored state: if the unitaries
`U_t = ⊗_j e^{itA_j}` map the code into itself for all `t`, then `U_t` multiplies every code state
by a phase `e^{itθ}`.

## Physical assumptions
None beyond the postulates of quantum mechanics and of composite systems. The code and the family
`U_t` are given (inputs).

## Main definitions
- `productFamily A t = ∏_j e^{itA_j}`

## Main results
- `eastinKnill`: **no continuous family of transversal operations acts on the stored state**

## Not covered
Finite groups of transversal gates (which exist), approximate codes, and families that are not of
the form `e^{itA}`.

## References
- B. Eastin, E. Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*, Phys. Rev. Lett.
  **102**, 110502 (2009), doi 10.1103/PhysRevLett.102.110502
-/

@[expose] public section

open Matrix Finset
open scoped Function

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open ManyBody NormedSpace

variable {Λ : Type*} {Q : Λ → Type*} [Fintype Λ] [DecidableEq Λ] [∀ x, Fintype (Q x)]
  [∀ x, DecidableEq (Q x)]

/-- Multiples of operators on different parts commute. -/
theorem pairwise_commute_exp {A : Λ → Op Q} (hA : ∀ j, IsSupportedOn {j} (A j)) (z : ℂ) :
    ((univ : Finset Λ) : Set Λ).Pairwise (Commute on fun j => z • A j) := fun i _ j _ hij =>
  (((hA i).commute (hA j) (disjoint_singleton.2 hij)).smul_left z).smul_right z

/-- The operation `∏_j e^{itA_j}` that acts on each part separately. -/
noncomputable def productFamily (A : Λ → Op Q) (hA : ∀ j, IsSupportedOn {j} (A j)) (t : ℝ) :
    Op Q :=
  univ.noncommProd (fun j => exp (((t : ℂ) * Complex.I) • A j)) fun _ hi _ hj hij =>
    ((pairwise_commute_exp hA _) hi hj hij).exp

/-- The product of the exponentials is the exponential of the sum. -/
theorem productFamily_eq_exp (A : Λ → Op Q) (hA : ∀ j, IsSupportedOn {j} (A j)) (t : ℝ) :
    productFamily A hA t = exp (t • (Complex.I • ∑ j, A j)) := by
  have h : t • (Complex.I • ∑ j, A j) = ∑ j, ((t : ℂ) * Complex.I) • A j := by
    rw [← smul_sum, mul_smul, Complex.coe_smul]
  rw [h, Matrix.exp_sum_of_commute _ _ (pairwise_commute_exp hA _)]
  rfl

open scoped Matrix.Norms.Operator in
/-- **The theorem of Eastin and Knill**: if a code detects every error on one part, and the
operations `∏_j e^{itA_j}` on the parts map the code into itself for all `t`, then they act on the
code as a phase `e^{itθ}`. -/
theorem eastinKnill {P : Op Q} (hP : IsStarProjection P) {A : Λ → Op Q}
    (hA : ∀ j, IsSupportedOn {j} (A j)) (hherm : ∀ j, (A j).IsHermitian)
    (hdet : ∀ j, ∀ O : Op Q, IsSupportedOn {j} O → ∃ c : ℂ, P * O * P = c • P)
    (hcode : ∀ t : ℝ, P * productFamily A hA t * P = productFamily A hA t * P) :
    ∃ θ : ℝ, ∀ t : ℝ, productFamily A hA t * P = Complex.exp ((t : ℂ) * θ * Complex.I) • P := by
  by_cases hP0 : P = 0
  · exact ⟨0, fun t => by rw [hP0, mul_zero, smul_zero]⟩
  have hPP : P * P = P := hP.isIdempotentElem.eq
  set H : Op Q := ∑ j, A j with hH
  -- the generator maps the code into itself
  have hder : P * (Complex.I • H) * P = (Complex.I • H) * P := by
    have h0 : HasDerivAt (fun u : ℝ => exp (u • (Complex.I • H))) (Complex.I • H) 0 := by
      have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) 0
      rwa [zero_smul, exp_zero, mul_one] at h
    have h1 := (h0.const_mul P).mul_const P
    have h2 := h0.mul_const P
    refine h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u => ?_))
    have h3 := hcode u
    rwa [productFamily_eq_exp, ← hH] at h3
  have hHP : H * P = P * H * P := by
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc] at hder
    exact (smul_right_injective (Op Q) Complex.I_ne_zero hder).symm
  -- and is a number on it
  choose c hc using fun j => hdet j (A j) (hA j)
  have hz : H * P = (∑ j, c j) • P := by
    rw [hHP, hH, mul_sum, sum_mul, sum_smul]
    exact sum_congr rfl fun j _ => hc j
  have hreal : star (∑ j, c j) = ∑ j, c j := by
    have hHs : star H = H := by
      rw [hH, star_sum]
      exact sum_congr rfl fun j _ => hherm j
    have h1 : P * H * P = (∑ j, c j) • P := by rw [← hHP, hz]
    have h2 := congrArg star h1
    rw [star_mul, star_mul, star_smul, hP.isSelfAdjoint.star_eq, hHs, ← mul_assoc, h1] at h2
    have h3 : (star (∑ j, c j) - ∑ j, c j) • P = 0 := by
      rw [sub_smul, ← h2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hP0)
  have hθ : ((∑ j, c j).re : ℂ) = ∑ j, c j := Complex.conj_eq_iff_re.1 hreal
  refine ⟨(∑ j, c j).re, fun t => ?_⟩
  rw [hθ, productFamily_eq_exp, ← hH]
  set z : ℂ := (t : ℂ) * (∑ j, c j) * Complex.I with hzdef
  have hsemi : SemiconjBy P (algebraMap ℂ (Op Q) z) (t • (Complex.I • H)) := by
    change P * algebraMap ℂ (Op Q) z = t • (Complex.I • H) * P
    rw [← Algebra.commutes, ← Algebra.smul_def, ← Complex.coe_smul, smul_smul, smul_mul_assoc,
      hz, smul_smul, hzdef, mul_right_comm]
  have h := hsemi.exp_right
  rw [← algebraMap_exp_comm] at h
  change P * algebraMap ℂ (Op Q) (exp z) = exp (t • (Complex.I • H)) * P at h
  rw [← h, ← Algebra.commutes, ← Algebra.smul_def, Complex.exp_eq_exp_ℂ]

end PhysicsMath.QuantumMechanics.QuantumCodes
