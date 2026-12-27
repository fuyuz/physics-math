module

public import PhysicsMath.QuantumMechanics.ManyBody.Interaction

/-!
# Spins one half on a line

The sites are the numbers `0, …, N - 1` with the distance `|i - j|`, and each site carries a spin
one half. This file collects what the two examples share: the Pauli operators `σˣ` and `σᶻ` of a
site.

## Main definitions
- `Site N`: the sites of a chain of length `N`
- `sigmaX i`, `sigmaZ i`: the Pauli operators of the site `i`

## References
- S. Sachdev, *Quantum Phase Transitions*, Ch. 5
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

/-- The sites `0, …, N - 1` of a chain. The distance is that of natural numbers. -/
abbrev Site (N : ℕ) := {n : ℕ // n ∈ Finset.range N}

/-- The basis of a chain of `N` spins one half. -/
abbrev Spins (N : ℕ) : Site N → Type := fun _ => Fin 2

variable {N : ℕ}

/-- The Pauli operator `σˣ` of the site `i`. -/
noncomputable def sigmaX (i : Site N) : Op (Spins N) := onSite i !![0, 1; 1, 0]

/-- The Pauli operator `σᶻ` of the site `i`. -/
noncomputable def sigmaZ (i : Site N) : Op (Spins N) := onSite i !![1, 0; 0, -1]

/-- A self-adjoint operator of a site with square one is mapped to a unitary of the chain. -/
theorem norm_onSite_le_one (i : Site N) {a : Matrix (Fin 2) (Fin 2) ℂ} (ha : star a = a)
    (ha2 : a * a = 1) : ‖onSite (Q := Spins N) i a‖ ≤ 1 := by
  have h : onSite (Q := Spins N) i a ∈ unitary (Op (Spins N)) := by
    rw [Unitary.mem_iff, ← map_star, ha, ← map_mul, ha2, map_one]
    exact ⟨rfl, rfl⟩
  exact (CStarRing.norm_of_mem_unitary h).le

/-- `σˣ` is self-adjoint. -/
theorem isSelfAdjoint_sigmaX (i : Site N) : IsSelfAdjoint (sigmaX i) := by
  rw [isSelfAdjoint_iff, sigmaX, ← map_star, star_eq_conjTranspose]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- `σᶻ` is self-adjoint. -/
theorem isSelfAdjoint_sigmaZ (i : Site N) : IsSelfAdjoint (sigmaZ i) := by
  rw [isSelfAdjoint_iff, sigmaZ, ← map_star, star_eq_conjTranspose]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- `‖σˣ‖ ≤ 1`. -/
theorem norm_sigmaX_le (i : Site N) : ‖sigmaX i‖ ≤ 1 := by
  refine norm_onSite_le_one i ?_ ?_
  · rw [star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- `‖σᶻ‖ ≤ 1`. -/
theorem norm_sigmaZ_le (i : Site N) : ‖sigmaZ i‖ ≤ 1 := by
  refine norm_onSite_le_one i ?_ ?_
  · rw [star_eq_conjTranspose]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · ext a b
    fin_cases a <;> fin_cases b <;> simp

/-- `σᶻ` of the site `i` is an operator of that site. -/
theorem isSupportedOn_sigmaZ (i : Site N) : IsSupportedOn {i} (sigmaZ i) :=
  isSupportedOn_onSite _ _

/-- `σˣ` of the site `i` is an operator of that site. -/
theorem isSupportedOn_sigmaX (i : Site N) : IsSupportedOn {i} (sigmaX i) :=
  isSupportedOn_onSite _ _

/-- The coupling `σᶻ_i σᶻ_j` of two different sites is supported on `{i, j}`. -/
theorem isSupportedOn_sigmaZ_mul {i j : Site N} :
    IsSupportedOn {i, j} (sigmaZ i * sigmaZ j) :=
  ((isSupportedOn_sigmaZ i).mono (by simp)).mul ((isSupportedOn_sigmaZ j).mono (by simp))

/-- The coupling `σᶻ_i σᶻ_j` of two different sites is self-adjoint. -/
theorem isSelfAdjoint_sigmaZ_mul {i j : Site N} (h : i ≠ j) :
    IsSelfAdjoint (sigmaZ i * sigmaZ j) :=
  ((isSelfAdjoint_sigmaZ i).commute_iff (isSelfAdjoint_sigmaZ j)).1
    ((isSupportedOn_sigmaZ i).commute (isSupportedOn_sigmaZ j) (by simpa using h))

/-- `‖σᶻ_i σᶻ_j‖ ≤ 1`. -/
theorem norm_sigmaZ_mul_le (i j : Site N) : ‖sigmaZ i * sigmaZ j‖ ≤ 1 :=
  (norm_mul_le _ _).trans <| (mul_le_mul (norm_sigmaZ_le i) (norm_sigmaZ_le j) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

end PhysicsMath.QuantumMechanics.ManyBody.Examples
