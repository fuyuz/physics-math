module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import PhysicsMath.QuantumMechanics.Entropy.Relative

/-!
# The Gibbs state

The Gibbs state of a Hamiltonian `H` is `ρ = exp (-β H) / Z`. It has the largest entropy among all
states of the same mean energy, and it is the only one. The distance of the free energy of any
state from that of the Gibbs state is `D(ρ‖Gibbs) / β`.

No postulate of statistical mechanics is used here: the maximum entropy property is a
mathematical fact about the state `exp (-β H) / Z`. That equilibrium is described by the state of
largest entropy is the postulate of `StatisticalMechanics/Canonical`. Nothing here says that a
system approaches this state, or how fast.

## Units
`k_B = 1`, `β` is the inverse temperature. The results hold for every real `β`, except where `β > 0`
is stated.

## Restriction: finite dimensions
The Hilbert space is finite-dimensional. In infinite dimensions `exp (-β H)` need not have a finite
trace, which is **not covered**.

## Main definitions
- `gibbsState Ham β`: the state `exp (-β H) / Z`
- `freeEnergy Ham β ρ`: `⟨H⟩ - S / β`

## Main results
- `gibbsState_op_eq_exp`: `ρ = exp (-β H) / Z`
- `relativeEntropy_gibbsState`: `D(ρ‖Gibbs) = β ⟨H⟩ - S(ρ) + log Z`
- `vonNeumannEntropy_le_gibbsState`, `vonNeumannEntropy_eq_gibbsState_iff`: the Gibbs state has the
  largest entropy at its mean energy, uniquely
- `freeEnergy_sub_freeEnergy_gibbsState`: `F(ρ) - F(Gibbs) = D(ρ‖Gibbs) / β`
- `vonNeumannEntropy_diagonal_energy`, `expectation_diagonal_energy`: for states diagonal in the
  energy basis, entropy and mean energy are the classical ones

## References
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. V
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §11.3
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations MixedStates MixedStates.DensityOperator StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (Ham : Observable H) (β : ℝ)

/-- The energy levels of `H`, with multiplicity. -/
noncomputable def energies : Fin (Module.finrank ℂ H) → ℝ :=
  Ham.2.isSymmetric.eigenvalues rfl

/-- An orthonormal basis of energy eigenstates. -/
noncomputable def energyBasis : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  Ham.2.isSymmetric.eigenvectorBasis rfl

/-- `H bᵢ = Eᵢ bᵢ`. -/
theorem apply_energyBasis (i : Fin (Module.finrank ℂ H)) :
    (Ham : H →L[ℂ] H) (energyBasis Ham i) = (energies Ham i : ℂ) • energyBasis Ham i :=
  Ham.2.isSymmetric.apply_eigenvectorBasis rfl i

/-! ### States diagonal in the energy basis -/

/-- A state that is diagonal in the energy basis has the mean energy of its probabilities. -/
theorem expectation_diagonal_energy (p : Fin (Module.finrank ℂ H) → ℝ) (hp : IsDistribution p) :
    (diagonal (energyBasis Ham) p hp).expectation (Ham : H →L[ℂ] H)
      = meanEnergy (energies Ham) p := by
  rw [DensityOperator.expectation, tr_mul_comm, tr_eq_sum_inner (energyBasis Ham), Complex.re_sum,
    meanEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, diagonal_apply, map_smul, apply_energyBasis, smul_smul,
    inner_smul_right, inner_self_eq_norm_sq_to_K, (energyBasis Ham).norm_eq_one]
  simp

/-- Its entropy is the entropy of the probabilities. -/
theorem vonNeumannEntropy_diagonal_energy (p : Fin (Module.finrank ℂ H) → ℝ)
    (hp : IsDistribution p) :
    vonNeumannEntropy (diagonal (energyBasis Ham) p hp) = entropy p :=
  vonNeumannEntropy_diagonal _ _ _

/-! ### The Gibbs state -/

variable [Nontrivial H]

/-- The index set of the energy levels is not empty. -/
instance nonempty_fin_finrank : Nonempty (Fin (Module.finrank ℂ H)) :=
  Fin.pos_iff_nonempty.mp Module.finrank_pos

/-- The **Gibbs state** `exp (-β H) / Z`: diagonal in the energy basis with the probabilities of
the canonical distribution. See `gibbsState_op_eq_exp`. -/
noncomputable def gibbsState : DensityOperator H :=
  diagonal (energyBasis Ham) (canonical (energies Ham) β)
    (isDistribution_canonical (energies Ham) β)

/-- `bᵢ` is an eigenvector of the Gibbs state with the canonical probability. -/
theorem gibbsState_apply (i : Fin (Module.finrank ℂ H)) :
    (gibbsState Ham β).op (energyBasis Ham i)
      = (canonical (energies Ham) β i : ℂ) • energyBasis Ham i :=
  diagonal_apply _ _ _ _

/-- **The Gibbs state is `exp (-β H) / Z`.** -/
theorem gibbsState_op_eq_exp :
    (gibbsState Ham β).op = ((partitionFunction (energies Ham) β : ℂ))⁻¹
      • NormedSpace.exp ((-β : ℂ) • (Ham : H →L[ℂ] H)) := by
  have hsa : IsSelfAdjoint ((-β : ℝ) • (Ham : H →L[ℂ] H)) := (IsSelfAdjoint.all _).smul Ham.2
  refine op_eq_of_apply (energyBasis Ham) fun i => ?_
  have h : ((-β : ℝ) • (Ham : H →L[ℂ] H)) (energyBasis Ham i)
      = ((-β * energies Ham i : ℝ) : ℂ) • energyBasis Ham i := by
    rw [smul_apply, apply_energyBasis, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul]
  have hexp : NormedSpace.exp ((-β : ℂ) • (Ham : H →L[ℂ] H)) (energyBasis Ham i)
      = (Real.exp (-β * energies Ham i) : ℂ) • energyBasis Ham i := by
    rw [← Complex.ofReal_neg, Complex.coe_smul, ← CFC.real_exp_eq_normedSpace_exp,
      cfc_apply_eigenvector hsa h]
  rw [gibbsState_apply, smul_apply, hexp, smul_smul, canonical, Complex.ofReal_div,
    div_eq_inv_mul]

/-- `log ρ = -β H - log Z` for the Gibbs state. -/
theorem log_gibbsState :
    CFC.log (gibbsState Ham β).op
      = (-β : ℂ) • (Ham : H →L[ℂ] H)
        - (log (partitionFunction (energies Ham) β) : ℂ) • 1 := by
  refine op_eq_of_apply (energyBasis Ham) fun i => ?_
  rw [CFC.log, cfc_apply_eigenvector (gibbsState Ham β).isPositive.isSelfAdjoint
    (gibbsState_apply Ham β i), log_canonical, sub_apply, smul_apply, smul_apply,
    apply_energyBasis, one_apply_eq_self, smul_smul, ← sub_smul]
  push_cast
  ring_nf

/-- The eigenvalues of the Gibbs state are positive: it has full rank. -/
theorem eigenvalues_gibbsState_pos (j : Fin (Module.finrank ℂ H)) :
    0 < (gibbsState Ham β).eigenvalues j := by
  set g := gibbsState Ham β with hg
  refine lt_of_le_of_ne (g.eigenvalues_nonneg j) fun h0 => g.eigenvectorBasis.toBasis.ne_zero j ?_
  have h1 : g.op (g.eigenvectorBasis j) = 0 := by
    rw [g.op_apply_eigenvectorBasis, ← h0, Complex.ofReal_zero, zero_smul]
  rw [OrthonormalBasis.coe_toBasis]
  refine (energyBasis Ham).repr.injective (PiLp.ext fun i => ?_)
  have h2 := g.isPositive.isSymmetric (energyBasis Ham i) (g.eigenvectorBasis j)
  simp only [ContinuousLinearMap.coe_coe] at h2
  rw [h1, inner_zero_right, hg, gibbsState_apply, inner_smul_left, Complex.conj_ofReal,
    mul_eq_zero] at h2
  rw [OrthonormalBasis.repr_apply_apply, map_zero]
  exact h2.resolve_left (Complex.ofReal_ne_zero.mpr (canonical_pos _ _ i).ne')

/-- The Gibbs state is positive definite: every state is supported on it. -/
theorem supportedOn_gibbsState (ρ : DensityOperator H) : SupportedOn ρ (gibbsState Ham β) := by
  intro v hv
  have h : v = 0 := by
    refine (energyBasis Ham).repr.injective (PiLp.ext fun i => ?_)
    have h1 : ⟪energyBasis Ham i, (gibbsState Ham β).op v⟫_ℂ
        = (canonical (energies Ham) β i : ℂ) * ⟪energyBasis Ham i, v⟫_ℂ := by
      have := (gibbsState Ham β).isPositive.isSymmetric (energyBasis Ham i) v
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, gibbsState_apply, inner_smul_left, Complex.conj_ofReal]
    rw [hv, inner_zero_right, eq_comm, mul_eq_zero] at h1
    rw [(energyBasis Ham).repr_apply_apply, map_zero]
    exact h1.resolve_left (Complex.ofReal_ne_zero.mpr (canonical_pos _ _ i).ne')
  rw [h, map_zero]

/-- **`D(ρ‖Gibbs) = β ⟨H⟩ - S(ρ) + log Z`.** -/
theorem relativeEntropy_gibbsState (ρ : DensityOperator H) :
    relativeEntropy ρ (gibbsState Ham β)
      = β * ρ.expectation (Ham : H →L[ℂ] H) - vonNeumannEntropy ρ
        + log (partitionFunction (energies Ham) β) := by
  have h : tr (ρ.op * CFC.log (gibbsState Ham β).op)
      = (-β : ℂ) * tr (ρ.op * (Ham : H →L[ℂ] H))
        - (log (partitionFunction (energies Ham) β) : ℂ) := by
    have hlin : ∀ (a b : ℂ) (A : H →L[ℂ] H),
        tr (ρ.op * (a • A - b • 1)) = a * tr (ρ.op * A) - b * tr ρ.op := fun a b A => by
      simp [tr, mul_sub]
    rw [log_gibbsState, hlin, ρ.tr_op, mul_one]
  rw [relativeEntropy, h, ← Complex.ofReal_neg, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, DensityOperator.expectation]
  ring

/-- The entropy of the Gibbs state is `β ⟨H⟩ + log Z`. -/
theorem vonNeumannEntropy_gibbsState :
    vonNeumannEntropy (gibbsState Ham β)
      = β * (gibbsState Ham β).expectation (Ham : H →L[ℂ] H)
        + log (partitionFunction (energies Ham) β) := by
  have h := relativeEntropy_gibbsState Ham β (gibbsState Ham β)
  rw [relativeEntropy_self] at h
  linarith

/-- At the mean energy of the Gibbs state, the missing entropy is the relative entropy. -/
theorem vonNeumannEntropy_gibbsState_sub (ρ : DensityOperator H)
    (hU : ρ.expectation (Ham : H →L[ℂ] H)
      = (gibbsState Ham β).expectation (Ham : H →L[ℂ] H)) :
    vonNeumannEntropy (gibbsState Ham β) - vonNeumannEntropy ρ
      = relativeEntropy ρ (gibbsState Ham β) := by
  rw [vonNeumannEntropy_gibbsState, relativeEntropy_gibbsState, hU]
  ring

/-- **The Gibbs state has the largest entropy** among the states of the same mean energy. -/
theorem vonNeumannEntropy_le_gibbsState (ρ : DensityOperator H)
    (hU : ρ.expectation (Ham : H →L[ℂ] H)
      = (gibbsState Ham β).expectation (Ham : H →L[ℂ] H)) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (gibbsState Ham β) := by
  have h := vonNeumannEntropy_gibbsState_sub Ham β ρ hU
  have := relativeEntropy_nonneg (supportedOn_gibbsState Ham β ρ)
  linarith

/-- **It is the only state** of this mean energy with that entropy. -/
theorem vonNeumannEntropy_eq_gibbsState_iff (ρ : DensityOperator H)
    (hU : ρ.expectation (Ham : H →L[ℂ] H)
      = (gibbsState Ham β).expectation (Ham : H →L[ℂ] H)) :
    vonNeumannEntropy ρ = vonNeumannEntropy (gibbsState Ham β) ↔ ρ = gibbsState Ham β := by
  rw [← relativeEntropy_eq_zero_iff (supportedOn_gibbsState Ham β ρ),
    ← vonNeumannEntropy_gibbsState_sub Ham β ρ hU, sub_eq_zero, eq_comm]

/-! ### Free energy -/

/-- The free energy `F = ⟨H⟩ - S / β` of a state. -/
noncomputable def freeEnergy (ρ : DensityOperator H) : ℝ :=
  ρ.expectation (Ham : H →L[ℂ] H) - vonNeumannEntropy ρ / β

/-- The free energy of the Gibbs state is `-log Z / β`. -/
theorem freeEnergy_gibbsState (hβ : β ≠ 0) :
    freeEnergy Ham β (gibbsState Ham β) = -log (partitionFunction (energies Ham) β) / β := by
  rw [freeEnergy, vonNeumannEntropy_gibbsState]
  field_simp
  ring

/-- **`F(ρ) - F(Gibbs) = D(ρ‖Gibbs) / β`.** -/
theorem freeEnergy_sub_freeEnergy_gibbsState (hβ : β ≠ 0) (ρ : DensityOperator H) :
    freeEnergy Ham β ρ - freeEnergy Ham β (gibbsState Ham β)
      = relativeEntropy ρ (gibbsState Ham β) / β := by
  rw [freeEnergy_gibbsState Ham β hβ, freeEnergy, relativeEntropy_gibbsState]
  field_simp
  ring

/-- At positive temperature the Gibbs state has the smallest free energy. -/
theorem freeEnergy_gibbsState_le (hβ : 0 < β) (ρ : DensityOperator H) :
    freeEnergy Ham β (gibbsState Ham β) ≤ freeEnergy Ham β ρ := by
  have h := freeEnergy_sub_freeEnergy_gibbsState Ham β hβ.ne' ρ
  have := div_nonneg (relativeEntropy_nonneg (supportedOn_gibbsState Ham β ρ)) hβ.le
  linarith

end PhysicsMath.QuantumMechanics.Entropy
