module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.EquilibriumState

/-!
# A Hamiltonian given by its eigenvectors

For an orthonormal basis `b` and energies `e n` the Hamiltonian `∑ n, e n |b n⟩⟨b n|`, and the
solution of the Schrödinger equation with given coefficients. It is used by the examples of this
directory.

## Physical assumptions
The Schrödinger equation.

## Main definitions
- `diagonalHam b e`, `wave ħ b e c t`

## Main results
- `isSchrodingerEvolution_wave`
- `evolve_rankOne_wave`: the density operator of the solution
-/

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (e : ι → ℝ)

/-- The Hamiltonian with the eigenvectors `b n` and the energies `e n`. -/
noncomputable def diagonalHam : Observable H :=
  ⟨∑ n, (e n : ℂ) • rankOne ℂ (b n) (b n),
    isSelfAdjoint_sum _ fun n _ => IsSelfAdjoint.smul
      (Complex.conj_ofReal (e n) :)
      (isPositive_rankOne_self (b n)).isSelfAdjoint⟩

omit [FiniteDimensional ℂ H] in
theorem diagonalHam_apply_basis (m : ι) :
    (diagonalHam b e : H →L[ℂ] H) (b m) = (e m : ℂ) • b m := by
  classical
  simp only [diagonalHam, _root_.sum_apply, smul_apply, rankOne_apply,
    b.inner_eq_ite, ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The state vector `∑ n, c n e^{-i e_n t/ħ} b n`. -/
noncomputable def wave (ħ : ℝ) (c : ι → ℂ) (t : ℝ) : H :=
  ∑ n, (c n * oscillation (-(e n / ħ)) t) • b n

omit [FiniteDimensional ℂ H] in
/-- It solves the Schrödinger equation. -/
theorem isSchrodingerEvolution_wave {ħ : ℝ} (hħ : 0 < ħ) (c : ι → ℂ) :
    IsSchrodingerEvolution ħ (diagonalHam b e) (wave b e ħ c) := by
  have hd : ∀ t, HasDerivAt (wave b e ħ c)
      (∑ n, (c n * ((-(e n / ħ) : ℝ) * Complex.I * oscillation (-(e n / ħ)) t)) • b n) t :=
    fun t => HasDerivAt.fun_sum fun n _ =>
      ((hasDerivAt_oscillation _ t).const_mul (c n)).smul_const (b n)
  refine ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hne : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ.ne'
  rw [(hd t).deriv, Finset.smul_sum, wave, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, diagonalHam_apply_basis, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

omit [FiniteDimensional ℂ H] [CompleteSpace H] in
theorem wave_zero (ħ : ℝ) (c : ι → ℂ) : wave b e ħ c 0 = ∑ n, c n • b n := by
  simp only [wave, oscillation_zero_right, mul_one]

omit [FiniteDimensional ℂ H] in
/-- The solution of the von Neumann equation that starts in `|ψ 0⟩⟨ψ 0|` is `|ψ t⟩⟨ψ t|`. -/
theorem evolve_rankOne_wave {ħ : ℝ} (hħ : 0 < ħ) (c : ι → ℂ) (t : ℝ) :
    evolve ħ (fun _ => diagonalHam b e) (rankOne ℂ (wave b e ħ c 0) (wave b e ħ c 0)) t
      = rankOne ℂ (wave b e ħ c t) (wave b e ħ c t) :=
  (congrFun (isVonNeumannEvolution_rankOne
    (isSchrodingerEvolution_wave b e hħ c)).eq_evolve t).symm

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Examples
