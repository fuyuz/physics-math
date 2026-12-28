module

public import Mathlib.Data.Fintype.BigOperators
public import PhysicsMath.Mathematics.PauliMatrices

/-!
# The product `σ·σ` of two spins

`∑_k (σ_k)_ab (σ_k)_cd = 2 δ_ad δ_cb - δ_ab δ_cd`: on two spins, `σ·σ = 2 P - 1`, where `P`
exchanges them. For a function of a word of spins, `S_i·S_j = P_ij/2 - 1/4` with `S = σ/2`.

## Main definitions
- `spinSpin i j`: the operator `S_i·S_j` on functions of words of spins

## Main results
- `sum_pauliSigma_mul_pauliSigma`, `spinSpin_eq_swap`
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.Mathematics

/-- `∑_k (σ_k)_ab (σ_k)_cd = 2 δ_ad δ_cb - δ_ab δ_cd`. -/
theorem sum_pauliSigma_mul_pauliSigma (a b c d : Fin 2) :
    ∑ k, pauliSigma k a b * pauliSigma k c d
      = 2 * ((if a = d then 1 else 0) * if c = b then 1 else 0)
        - (if a = b then 1 else 0) * if c = d then 1 else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pauliSigma]

variable {ι : Type*} [DecidableEq ι]

/-- The operator `S_i·S_j = ∑_k σ_k(i) σ_k(j)/4` on functions of words of spins. -/
noncomputable def spinSpin (i j : ι) (Φ : (ι → Fin 2) → ℂ) (s : ι → Fin 2) : ℂ :=
  (1 / 4) * ∑ k, ∑ x, ∑ y, pauliSigma k (s i) x * pauliSigma k (s j) y
    * Φ (Function.update (Function.update s i x) j y)

/-- `S_i·S_j = P_ij/2 - 1/4` for two different spins, where `P_ij` exchanges them. -/
theorem spinSpin_eq_swap {i j : ι} (hij : i ≠ j) (Φ : (ι → Fin 2) → ℂ) (s : ι → Fin 2) :
    spinSpin i j Φ s = Φ (s ∘ Equiv.swap i j) / 2 - Φ s / 4 := by
  have hsum : ∑ k, ∑ x, ∑ y, pauliSigma k (s i) x * pauliSigma k (s j) y
        * Φ (Function.update (Function.update s i x) j y)
      = ∑ x, ∑ y, (∑ k, pauliSigma k (s i) x * pauliSigma k (s j) y)
        * Φ (Function.update (Function.update s i x) j y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  have hswap : Function.update (Function.update s i (s j)) j (s i) = s ∘ Equiv.swap i j := by
    rw [Equiv.comp_swap_eq_update, Function.update_comm hij]
  have hid : Function.update (Function.update s i (s i)) j (s j) = s := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have h₁ : ∑ x, ∑ y, ((if s i = y then (1 : ℂ) else 0) * if s j = x then 1 else 0)
      * Φ (Function.update (Function.update s i x) j y) = Φ (s ∘ Equiv.swap i j) := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hswap]
  have h₂ : ∑ x, ∑ y, ((if s i = x then (1 : ℂ) else 0) * if s j = y then 1 else 0)
      * Φ (Function.update (Function.update s i x) j y) = Φ s := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hid]
  rw [spinSpin, hsum]
  simp only [sum_pauliSigma_mul_pauliSigma, sub_mul, mul_assoc (2 : ℂ), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [h₁, h₂]
  ring

end PhysicsMath.Mathematics
