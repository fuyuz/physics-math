module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Module

/-!
# Duality of two-forms in four dimensions

For an array `F_μν` with indices in `Fin 4` the **dual** is `(*F)_μν = ½ ∑_ρσ ε_μνρσ F_ρσ` with
the Levi-Civita symbol `ε_0123 = 1`, for the Euclidean metric. On antisymmetric arrays `* * = 1`,
and `*` preserves the pairing of two-forms. Pure mathematics; no physical assumption is used.

## Main definitions
- `leviCivitaFour`, `dualTwoForm`

## Main results
- `dualTwoForm_eq`: the dual of an antisymmetric array, component by component
- `dualTwoForm_dualTwoForm`: `**F = F`
- `sum_bilin_dualTwoForm`, `sum_bilin_dualTwoForm_dualTwoForm`
- `sum_sign_mul_eq_sum_leviCivitaFour`: sums over permutations as sums with `ε`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The **Levi-Civita symbol** `ε_μνρσ` with `ε_0123 = 1`, as the normalized product of the
differences of the indices. -/
def leviCivitaFour (μ ν ρ σ : Fin 4) : ℤ :=
  (((ν : ℕ) - (μ : ℕ) : ℤ) * ((ρ : ℕ) - (μ : ℕ)) * ((σ : ℕ) - (μ : ℕ)) * ((ρ : ℕ) - (ν : ℕ))
    * ((σ : ℕ) - (ν : ℕ)) * ((σ : ℕ) - (ρ : ℕ))) / 12

theorem leviCivitaFour_perm (p : Equiv.Perm (Fin 4)) :
    leviCivitaFour (p 0) (p 1) (p 2) (p 3) = (Equiv.Perm.sign p : ℤ) := by
  revert p
  decide

theorem injective_of_leviCivitaFour_ne_zero :
    ∀ a b c d : Fin 4, leviCivitaFour a b c d ≠ 0 → Function.Injective ![a, b, c, d] := by
  decide

/-- A sum over the permutations, weighted by their signs, is the sum over all index quadruples,
weighted by the Levi-Civita symbol. -/
theorem sum_sign_mul_eq_sum_leviCivitaFour (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ p : Equiv.Perm (Fin 4), ((Equiv.Perm.sign p : ℤ) : ℝ) * T (p 0) (p 1) (p 2) (p 3)
      = ∑ a, ∑ b, ∑ c, ∑ d, (leviCivitaFour a b c d : ℝ) * T a b c d := by
  have h : ∑ a, ∑ b, ∑ c, ∑ d, (leviCivitaFour a b c d : ℝ) * T a b c d
      = ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
        (leviCivitaFour q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) * T q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h]
  refine Fintype.sum_of_injective (fun p : Equiv.Perm (Fin 4) => (p 0, p 1, p 2, p 3)) ?_ _ _ ?_
    fun p => by rw [leviCivitaFour_perm]
  · intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    refine Equiv.ext fun i => ?_
    fin_cases i
    exacts [hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2]
  · rintro ⟨a, b, c, d⟩ hq
    by_contra h0
    have hε : leviCivitaFour a b c d ≠ 0 := fun hε => h0 (by simp [hε])
    have hinj := injective_of_leviCivitaFour_ne_zero a b c d hε
    exact hq ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl⟩

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The **dual** `(*F)_μν = ½ ∑_ρσ ε_μνρσ F_ρσ`. -/
noncomputable def dualTwoForm (F : Fin 4 → Fin 4 → M) (μ ν : Fin 4) : M :=
  (1 / 2 : ℝ) • ∑ ρ, ∑ σ, (leviCivitaFour μ ν ρ σ : ℝ) • F ρ σ

/-- The dual of an antisymmetric array, component by component: `(*F)_01 = F_23`,
`(*F)_02 = F_31`, `(*F)_03 = F_12`, `(*F)_23 = F_01` and so on. -/
theorem dualTwoForm_eq {F : Fin 4 → Fin 4 → M} (hF : ∀ μ ν, F μ ν = -F ν μ) :
    dualTwoForm F = ![![0, F 2 3, -F 1 3, F 1 2], ![-F 2 3, 0, F 0 3, -F 0 2],
      ![F 1 3, -F 0 3, 0, F 0 1], ![-F 1 2, F 0 2, -F 0 1, 0]] := by
  funext μ ν
  have h10 := hF 1 0
  have h20 := hF 2 0
  have h30 := hF 3 0
  have h21 := hF 2 1
  have h31 := hF 3 1
  have h32 := hF 3 2
  fin_cases μ <;> fin_cases ν <;>
    simp [dualTwoForm, Fin.sum_univ_four, leviCivitaFour, h10, h20, h30, h21, h31, h32] <;>
    module

theorem dualTwoForm_antisymm {F : Fin 4 → Fin 4 → M} (hF : ∀ μ ν, F μ ν = -F ν μ)
    (μ ν : Fin 4) : dualTwoForm F μ ν = -dualTwoForm F ν μ := by
  rw [dualTwoForm_eq hF]
  fin_cases μ <;> fin_cases ν <;> simp

private theorem apply_self_eq_zero {F : Fin 4 → Fin 4 → M} (hF : ∀ μ ν, F μ ν = -F ν μ)
    (μ : Fin 4) : F μ μ = 0 := by
  have h : (2 : ℝ) • F μ μ = 0 := by
    rw [two_smul]
    nth_rw 2 [hF μ μ]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- **The dual of the dual** of an antisymmetric array is the array itself. -/
theorem dualTwoForm_dualTwoForm {F : Fin 4 → Fin 4 → M} (hF : ∀ μ ν, F μ ν = -F ν μ) :
    dualTwoForm (dualTwoForm F) = F := by
  rw [dualTwoForm_eq (dualTwoForm_antisymm hF), dualTwoForm_eq hF]
  funext μ ν
  have h0 := apply_self_eq_zero hF
  fin_cases μ <;> fin_cases ν <;> simp [h0, ← hF]

theorem dualTwoForm_smul (c : ℝ) (F : Fin 4 → Fin 4 → M) :
    dualTwoForm (fun μ ν => c • F μ ν) = fun μ ν => c • dualTwoForm F μ ν := by
  funext μ ν
  simp only [dualTwoForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
  module

/-- Linear maps commute with duality. -/
theorem map_dualTwoForm {N : Type*} [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N)
    (F : Fin 4 → Fin 4 → M) (μ ν : Fin 4) :
    L (dualTwoForm F μ ν) = dualTwoForm (fun ρ σ => L (F ρ σ)) μ ν := by
  simp only [dualTwoForm, map_smul, map_sum]

/-- `∑ B(F_μν, *F_μν) = ½ ∑ ε_μνρσ B(F_μν, F_ρσ)`. -/
theorem sum_bilin_dualTwoForm (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (F : Fin 4 → Fin 4 → M) :
    ∑ μ, ∑ ν, B (F μ ν) (dualTwoForm F μ ν)
      = 1 / 2 * ∑ p : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign p : ℤ) : ℝ) * B (F (p 0) (p 1)) (F (p 2) (p 3)) := by
  rw [sum_sign_mul_eq_sum_leviCivitaFour fun a b c d => B (F a b) (F c d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [dualTwoForm, map_smul, map_sum, smul_eq_mul]

/-- **Duality preserves the pairing** of antisymmetric arrays. -/
theorem sum_bilin_dualTwoForm_dualTwoForm (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) {F : Fin 4 → Fin 4 → M}
    (hF : ∀ μ ν, F μ ν = -F ν μ) :
    ∑ μ, ∑ ν, B (dualTwoForm F μ ν) (dualTwoForm F μ ν) = ∑ μ, ∑ ν, B (F μ ν) (F μ ν) := by
  have h0 := apply_self_eq_zero hF
  have h10 := hF 1 0
  have h20 := hF 2 0
  have h30 := hF 3 0
  have h21 := hF 2 1
  have h31 := hF 3 1
  have h32 := hF 3 2
  rw [dualTwoForm_eq hF]
  simp [Fin.sum_univ_four, h0, h10, h20, h30, h21, h31, h32]
  ring

end PhysicsMath.Mathematics
