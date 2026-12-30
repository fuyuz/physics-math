module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Finite sums of plane waves

Derivatives of `∑_s a_s exp(i ∑_l κ_{sl} x_l)`. If all wave vectors have the same length, the sum
is an eigenfunction of the Laplacian. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_exponentialSum`
- `neg_sum_partialDeriv_sq_exponentialSum`
-/

@[expose] public section

open Finset Complex

namespace PhysicsMath.Mathematics

variable {N : ℕ} {ι : Type*} [Fintype ι] {a : ι → ℂ} {κ : ι → Fin N → ℝ}

/-- The sum of plane waves `∑_s a_s exp(i ∑_l κ_{sl} x_l)`. -/
noncomputable def exponentialSum (a : ι → ℂ) (κ : ι → Fin N → ℝ) (x : Fin N → ℝ) : ℂ :=
  ∑ s, a s * exp (I * ∑ l, (κ s l : ℂ) * x l)

private theorem hasFDerivAt_exponentialSum (x : Fin N → ℝ) :
    HasFDerivAt (exponentialSum a κ)
      (∑ s, a s • exp (I * ∑ l, (κ s l : ℂ) * x l) •
        I • ∑ l, (κ s l : ℂ) • (ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l))) x := by
  refine HasFDerivAt.fun_sum fun s _ => ?_
  refine HasFDerivAt.const_mul (HasFDerivAt.cexp (HasFDerivAt.const_mul
    (HasFDerivAt.fun_sum fun l _ => ?_) I)) (a s)
  exact ((ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) l)).hasFDerivAt).const_mul _

theorem differentiable_exponentialSum : Differentiable ℝ (exponentialSum a κ) := fun x =>
  (hasFDerivAt_exponentialSum x).differentiableAt

theorem partialDeriv_exponentialSum (i : Fin N) :
    partialDeriv i (exponentialSum a κ)
      = exponentialSum (fun s => a s * (I * κ s i)) κ := by
  funext x
  rw [partialDeriv, (hasFDerivAt_exponentialSum x).fderiv, _root_.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  have h : ∑ l, (κ s l : ℂ) * (((Pi.single i 1 : Fin N → ℝ) l : ℝ) : ℂ) = κ s i := by
    simp [Pi.single_apply, apply_ite ofReal]
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ofRealCLM_apply, smul_eq_mul, h]
  ring

/-- `-Δψ = E ψ` if every wave vector of the sum has the squared length `E`. -/
theorem neg_sum_partialDeriv_sq_exponentialSum {E : ℝ} (hE : ∀ s, ∑ l, κ s l ^ 2 = E)
    (x : Fin N → ℝ) :
    -∑ i, partialDeriv i (partialDeriv i (exponentialSum a κ)) x
      = E * exponentialSum a κ x := by
  simp only [partialDeriv_exponentialSum, exponentialSum]
  rw [sum_comm, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h : (E : ℂ) = ∑ i, (κ s i : ℂ) ^ 2 := by exact_mod_cast (hE s).symm
  rw [h, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination -(a s * (κ s i : ℂ) ^ 2 * exp (I * ∑ l, (κ s l : ℂ) * x l)) * I_mul_I

end PhysicsMath.Mathematics
