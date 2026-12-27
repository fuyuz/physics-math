module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.QuantumMechanics.Foundations.Basic

/-!
# The variational principle

The ground state energy of a Hamiltonian is the smallest of its eigenvalues. It is the minimum of
the energy expectation value over all states, and the minimum is attained exactly on the ground
states. So the expectation value in any trial state is an upper bound.

## Main definitions
- `groundEnergy H`: the smallest eigenvalue of `H`

## Main results
- `groundEnergy_mul_le_expectation`: `E₀ ‖v‖² ≤ ⟨v, H v⟩`
- `groundEnergy_le_expectation`: the bound from a trial state
- `expectation_eq_groundEnergy_iff`: equality holds exactly for eigenvectors with energy `E₀`
- `isLeast_expectation`: `E₀` is the minimum of the expectation value over the states
- `isLeast_eigenvalue`: `E₀` is the smallest eigenvalue

## Not covered
Infinite-dimensional state spaces, where the infimum need not be an eigenvalue, and the bounds for
excited states (min-max principle).

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.4
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.PerturbationTheory

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (A : Observable H)

omit [FiniteDimensional ℂ H] in
/-- The expectation value in an orthonormal eigenbasis: `⟨v, A v⟩ = ∑ e_i |⟨b_i, v⟩|²`. -/
theorem expectation_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (e : ι → ℝ)
    (hb : ∀ i, (A : H →L[ℂ] H) (b i) = (e i : ℂ) • b i) (v : H) :
    expectation (A : H →L[ℂ] H) v = ∑ i, e i * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  have h : ∀ i, ⟪v, b i⟫_ℂ * ⟪b i, (A : H →L[ℂ] H) v⟫_ℂ = ((e i * ‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have hs : ⟪b i, (A : H →L[ℂ] H) v⟫_ℂ = ⟪(A : H →L[ℂ] H) (b i), v⟫_ℂ :=
      (A.2.isSymmetric (b i) v).symm
    rw [hs, hb, inner_smul_left, Complex.conj_ofReal, mul_left_comm, ← inner_conj_symm v (b i),
      Complex.conj_mul']
    push_cast
    ring
  rw [expectation, ← b.sum_inner_mul_inner v ((A : H →L[ℂ] H) v),
    Finset.sum_congr rfl fun i _ => h i, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The smallest eigenvalue of the observable `A`; for a Hamiltonian, the **ground state
energy**. -/
noncomputable def groundEnergy : ℝ := ⨅ i, A.2.isSymmetric.eigenvalues rfl i

/-- The eigenvalues are at least the ground state energy. -/
theorem groundEnergy_le_eigenvalues (i : Fin (Module.finrank ℂ H)) :
    groundEnergy A ≤ A.2.isSymmetric.eigenvalues rfl i :=
  ciInf_le (Finite.bddBelow_range _) i

/-- The action of `A` on the vectors of its eigenbasis. -/
private theorem coe_apply_eigenvectorBasis (i : Fin (Module.finrank ℂ H)) :
    (A : H →L[ℂ] H) (A.2.isSymmetric.eigenvectorBasis rfl i)
      = (A.2.isSymmetric.eigenvalues rfl i : ℂ) • A.2.isSymmetric.eigenvectorBasis rfl i :=
  A.2.isSymmetric.apply_eigenvectorBasis rfl i

/-- The excess of the expectation value over `E₀ ‖v‖²` is a sum of nonnegative terms. -/
private theorem expectation_sub (v : H) :
    expectation (A : H →L[ℂ] H) v - groundEnergy A * ‖v‖ ^ 2
      = ∑ i, (A.2.isSymmetric.eigenvalues rfl i - groundEnergy A)
          * ‖⟪A.2.isSymmetric.eigenvectorBasis rfl i, v⟫_ℂ‖ ^ 2 := by
  rw [expectation_eq_sum A _ _ (coe_apply_eigenvectorBasis A),
    ← (A.2.isSymmetric.eigenvectorBasis rfl).sum_sq_norm_inner_right v, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [sub_mul]

/-- **Variational principle**: `E₀ ‖v‖² ≤ ⟨v, A v⟩` for every vector. -/
theorem groundEnergy_mul_le_expectation (v : H) :
    groundEnergy A * ‖v‖ ^ 2 ≤ expectation (A : H →L[ℂ] H) v := by
  rw [← sub_nonneg, expectation_sub]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (groundEnergy_le_eigenvalues A i)) (sq_nonneg _)

/-- **Upper bound from a trial state**: `E₀ ≤ ⟨ψ, A ψ⟩`. -/
theorem groundEnergy_le_expectation (ψ : State H) :
    groundEnergy A ≤ expectation (A : H →L[ℂ] H) ψ.vec := by
  simpa [ψ.norm_vec] using groundEnergy_mul_le_expectation A ψ.vec

/-- **Equality holds exactly on the ground states**: `⟨v, A v⟩ = E₀ ‖v‖²` if and only if
`A v = E₀ v`. -/
theorem expectation_eq_mul_iff (v : H) :
    expectation (A : H →L[ℂ] H) v = groundEnergy A * ‖v‖ ^ 2
      ↔ (A : H →L[ℂ] H) v = (groundEnergy A : ℂ) • v := by
  set b := A.2.isSymmetric.eigenvectorBasis rfl with hb
  constructor
  · intro h
    rw [← sub_eq_zero, expectation_sub, Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (groundEnergy_le_eigenvalues A i)) (sq_nonneg _)] at h
    have hzero : ∀ i, ((A.2.isSymmetric.eigenvalues rfl i : ℂ) - groundEnergy A) * ⟪b i, v⟫_ℂ
        = 0 := fun i => by
      rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with h1 | h1
      · rw [sub_eq_zero] at h1
        rw [h1, sub_self, zero_mul]
      · rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
        rw [hb, h1, mul_zero]
    have hsymm : ∀ i, ⟪b i, (A : H →L[ℂ] H) v⟫_ℂ
        = ⟪b i, (groundEnergy A : ℂ) • v⟫_ℂ := fun i => by
      have hs : ⟪b i, (A : H →L[ℂ] H) v⟫_ℂ = ⟪(A : H →L[ℂ] H) (b i), v⟫_ℂ :=
        (A.2.isSymmetric (b i) v).symm
      rw [hs, hb, coe_apply_eigenvectorBasis, ← hb, inner_smul_left, Complex.conj_ofReal,
        inner_smul_right]
      linear_combination hzero i
    rw [← b.sum_repr' ((A : H →L[ℂ] H) v), ← b.sum_repr' ((groundEnergy A : ℂ) • v)]
    exact Finset.sum_congr rfl fun i _ => by rw [hsymm]
  · intro h
    rw [expectation, h, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq]

/-- A state has the energy `E₀` exactly if it is a ground state. -/
theorem expectation_eq_groundEnergy_iff (ψ : State H) :
    expectation (A : H →L[ℂ] H) ψ.vec = groundEnergy A
      ↔ (A : H →L[ℂ] H) ψ.vec = (groundEnergy A : ℂ) • ψ.vec := by
  simpa [ψ.norm_vec] using expectation_eq_mul_iff A ψ.vec

/-- **There is a ground state.** -/
theorem exists_ground_state [Nontrivial H] :
    ∃ ψ : State H, (A : H →L[ℂ] H) ψ.vec = (groundEnergy A : ℂ) • ψ.vec := by
  have : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := A.2.isSymmetric.eigenvalues rfl)
  refine ⟨⟨A.2.isSymmetric.eigenvectorBasis rfl i,
    (A.2.isSymmetric.eigenvectorBasis rfl).orthonormal.1 i⟩, ?_⟩
  rw [groundEnergy, ← hi]
  exact coe_apply_eigenvectorBasis A i

/-- **The ground state energy is the minimum of the energy over the states.** -/
theorem isLeast_expectation [Nontrivial H] :
    IsLeast (Set.range fun ψ : State H => expectation (A : H →L[ℂ] H) ψ.vec) (groundEnergy A) := by
  obtain ⟨ψ, hψ⟩ := exists_ground_state A
  refine ⟨⟨ψ, (expectation_eq_groundEnergy_iff A ψ).mpr hψ⟩, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact groundEnergy_le_expectation A φ

/-- The ground state energy is at most every eigenvalue. -/
theorem groundEnergy_le_of_apply_eq {μ : ℝ} {v : H} (hv : v ≠ 0)
    (h : (A : H →L[ℂ] H) v = (μ : ℂ) • v) : groundEnergy A ≤ μ := by
  have h1 := groundEnergy_mul_le_expectation A v
  rw [expectation, h, inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos (norm_pos_iff.mpr hv) 2)

/-- **The ground state energy is the smallest eigenvalue.** -/
theorem isLeast_eigenvalue [Nontrivial H] :
    IsLeast {μ : ℝ | ∃ v : H, v ≠ 0 ∧ (A : H →L[ℂ] H) v = (μ : ℂ) • v} (groundEnergy A) := by
  obtain ⟨ψ, hψ⟩ := exists_ground_state A
  refine ⟨⟨ψ.vec, fun h => ?_, hψ⟩, fun μ ⟨v, hv, h⟩ => groundEnergy_le_of_apply_eq A hv h⟩
  have := ψ.norm_vec
  rw [h, norm_zero] at this
  exact zero_ne_one this

end PhysicsMath.QuantumMechanics.PerturbationTheory
