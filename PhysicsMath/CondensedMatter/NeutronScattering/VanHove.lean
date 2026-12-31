module

public import PhysicsMath.StatisticalMechanics.LinearResponse.FluctuationDissipation

/-!
# The scattering law as a correlation function (van Hove)

A slow neutron that is scattered by a system gives it the momentum `ħQ` and the energy `ħω`. For a
system with the Hamiltonian `H₀` in thermal equilibrium the rate of this process is proportional to
the **scattering law**

`S_A(ω) = ∑_{m, n : E_n - E_m = ħω} p_m |A_{nm}|²`,

with `A = ∑_j b_j e^{-iQ·x_j}`. The operator `A` is not self-adjoint. Van Hove's formula says that
`S_A` is the Fourier transform of the correlation function of `A†` and `A`:

`⟨A† A(t)⟩ = ∑_ω e^{iωt} S_A(ω)`, where `A(t) = e^{iH₀t/ħ} A e^{-iH₀t/ħ}`.

Equivalently `∑_ω e^{-iωt} S_A(ω) = ⟨A†(t) A⟩ = ⟨A† A(-t)⟩`. In this convention `ħω > 0` is energy
that the neutron loses.

## Physical assumptions (inputs and approximations)
- The cross section is `(k'/k) S_A(ω)` (times constants), with the wave numbers `k`, `k'` of the
  neutron before and after. This is the golden rule with Born's approximation and Fermi's
  pseudopotential. It is an input and does not enter the theorems.
- Equilibrium is the Gibbs state of `H₀`.
No new postulate.

## Main definitions
- `scatteringLaw ħ H₀ β A ω`

## Main results
- `correlation_eq_sum_scatteringLaw`: **van Hove's formula**
- `scatteringLaw_nonneg`, `sum_scatteringLaw`: the total weight is `⟨A†A⟩`
- `scatteringLaw_star_neg`: **detailed balance** `S_{A†}(-ω) = e^{-βħω} S_A(ω)`
- `sum_mul_scatteringLaw`: the first moment `∑ ħω S_A(ω) = ⟨A†[H₀, A]⟩`
- `sum_mul_scatteringLaw_add_star`: for `S_A + S_{A†}` it is `⟨[A†, [H₀, A]]⟩`

## Not covered
Continuous spectra and the thermodynamic limit. Placzek's sum rule for particles with the kinetic
energy `p²/2m` needs an unbounded Hamiltonian; its form for the ground state of `N` particles is
`Superfluidity/Excitations/Feynman.lean`.

## References
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
- G. Placzek, *The Scattering of Neutrons by Systems of Heavy Nuclei*, Phys. Rev. **86**, 377
  (1952), doi 10.1103/PhysRev.86.377
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.NeutronScattering

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.Entropy PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.StatisticalMechanics.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (H₀ : Observable H) (β : ℝ)

/-- The **scattering law** `S_A(ω)`: the total probability `p_m |A_{nm}|²` of the transitions
`m → n` with the transition frequency `ω = (E_n - E_m)/ħ`. -/
noncomputable def scatteringLaw (A : H →L[ℂ] H) (ω : ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) =>
    transitionFrequency ħ H₀ p.1 p.2 = ω), gibbsWeight H₀ β p.1 * ‖elem H₀ A p.2 p.1‖ ^ 2

theorem elem_star (A : H →L[ℂ] H) (m n : Fin (Module.finrank ℂ H)) :
    elem H₀ (star A) m n = conj (elem H₀ A n m) := by
  rw [elem, elem, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    inner_conj_symm]

theorem gibbsWeight_nonneg [Nontrivial H] (m : Fin (Module.finrank ℂ H)) :
    0 ≤ gibbsWeight H₀ β m :=
  (canonical_pos (energies H₀) β m).le

/-- The scattering law is not negative. -/
theorem scatteringLaw_nonneg [Nontrivial H] (A : H →L[ℂ] H) (ω : ℝ) :
    0 ≤ scatteringLaw ħ H₀ β A ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (gibbsWeight_nonneg H₀ β _) (sq_nonneg _)

/-- A sum over the frequencies of the scattering law is a sum over the pairs of levels. -/
theorem sum_mul_scatteringLaw_eq (A : H →L[ℂ] H) (g : ℝ → ℂ) :
    ∑ ω ∈ frequencies ħ H₀, g ω * scatteringLaw ħ H₀ β A ω
      = ∑ m, ∑ n, ((gibbsWeight H₀ β m * ‖elem H₀ A n m‖ ^ 2 : ℝ) : ℂ)
        * g (transitionFrequency ħ H₀ m n) := by
  rw [sum_exp_eq_sum_weightAt ħ H₀ _ g]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [weightAt, scatteringLaw, Complex.ofReal_sum]

/-- **Van Hove's formula**: the correlation function `⟨A† A(t)⟩` is the Fourier sum of the
scattering law. -/
theorem correlation_eq_sum_scatteringLaw [Nontrivial H] (A : H →L[ℂ] H) (t : ℝ) :
    tr ((gibbsState H₀ β).op * (star A * freeEvolution ħ H₀ t A))
      = ∑ ω ∈ frequencies ħ H₀,
        Complex.exp (Complex.I * ω * t) * scatteringLaw ħ H₀ β A ω := by
  rw [sum_mul_scatteringLaw_eq ħ H₀ β A (fun ω => Complex.exp (Complex.I * ω * t)),
    tr_gibbsState_mul_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have h : transitionFrequency ħ H₀ n m = -transitionFrequency ħ H₀ m n := by
    rw [transitionFrequency, transitionFrequency, ← neg_div, neg_sub]
  rw [elem_star, elem_freeEvolution_ofReal, h, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.conj_mul', Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  ring

/-- **The total weight** of the scattering law is `⟨A†A⟩`. -/
theorem sum_scatteringLaw [Nontrivial H] (A : H →L[ℂ] H) :
    ∑ ω ∈ frequencies ħ H₀, (scatteringLaw ħ H₀ β A ω : ℂ)
      = tr ((gibbsState H₀ β).op * (star A * A)) := by
  have h := correlation_eq_sum_scatteringLaw ħ H₀ β A 0
  simpa [freeEvolution_zero] using h.symm

/-- **Detailed balance**: `S_{A†}(-ω) = e^{-βħω} S_A(ω)`. The system gives the energy `ħω` to the
neutron less often than it takes it, by Boltzmann's factor. -/
theorem scatteringLaw_star_neg (hħ : ħ ≠ 0) (A : H →L[ℂ] H) (ω : ℝ) :
    scatteringLaw ħ H₀ β (star A) (-ω)
      = Real.exp (-(β * ħ * ω)) * scatteringLaw ħ H₀ β A ω := by
  have h : ∀ m n, transitionFrequency ħ H₀ m n = -transitionFrequency ħ H₀ n m := fun m n => by
    rw [transitionFrequency, transitionFrequency, ← neg_div, neg_sub]
  rw [scatteringLaw, scatteringLaw, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p hp => ?_
  · simp only [Finset.mem_filter_univ, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h p.1 p.2, neg_inj]
  · rw [Finset.mem_filter_univ, h p.1 p.2, neg_inj] at hp
    have he : energies H₀ p.1 = energies H₀ p.2 + ħ * ω := by
      rw [← hp, transitionFrequency, mul_div_cancel₀ _ hħ]
      ring
    have hw : gibbsWeight H₀ β p.1 = Real.exp (-(β * ħ * ω)) * gibbsWeight H₀ β p.2 := by
      rw [gibbsWeight, gibbsWeight, canonical, canonical, ← mul_div_assoc,
        ← Real.exp_add, he]
      congr 2
      ring
    rw [elem_star, RCLike.norm_conj, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hw,
      mul_assoc]

/-- **The first moment** of the scattering law: `∑ ħω S_A(ω) = ⟨A†[H₀, A]⟩`. -/
theorem sum_mul_scatteringLaw [Nontrivial H] (hħ : ħ ≠ 0) (A : H →L[ℂ] H) :
    ∑ ω ∈ frequencies ħ H₀, ((ħ * ω : ℝ) : ℂ) * scatteringLaw ħ H₀ β A ω
      = tr ((gibbsState H₀ β).op * (star A * ⁅(H₀ : H →L[ℂ] H), A⁆)) := by
  have hH : ∀ m n, elem H₀ (⁅(H₀ : H →L[ℂ] H), A⁆) m n
      = ((energies H₀ m : ℂ) - energies H₀ n) * elem H₀ A m n := by
    intro m n
    have h1 : ⟪energyBasis H₀ m, (H₀ : H →L[ℂ] H) (A (energyBasis H₀ n))⟫_ℂ
        = energies H₀ m * elem H₀ A m n := by
      have h := A.adjoint_inner_left
      have hs : ⟪(H₀ : H →L[ℂ] H) (energyBasis H₀ m), A (energyBasis H₀ n)⟫_ℂ
          = ⟪energyBasis H₀ m, (H₀ : H →L[ℂ] H) (A (energyBasis H₀ n))⟫_ℂ :=
        H₀.2.isSymmetric _ _
      rw [← hs, apply_energyBasis, inner_smul_left, Complex.conj_ofReal, elem]
    have h2 : ⟪energyBasis H₀ m, A ((H₀ : H →L[ℂ] H) (energyBasis H₀ n))⟫_ℂ
        = energies H₀ n * elem H₀ A m n := by
      rw [apply_energyBasis, map_smul, inner_smul_right, elem]
    rw [elem, Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right, h1,
      h2, sub_mul]
  rw [sum_mul_scatteringLaw_eq ħ H₀ β A (fun ω => ((ħ * ω : ℝ) : ℂ)), tr_gibbsState_mul_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have h : ħ * transitionFrequency ħ H₀ m n = energies H₀ n - energies H₀ m := by
    rw [transitionFrequency, mul_div_cancel₀ _ hħ]
  rw [h, elem_star, hH, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
    Complex.ofReal_sub]
  ring

/-- **The first moment** of `S_A + S_{A†}` is the expectation value of the double commutator
`[A†, [H₀, A]]`, which does not involve the states of the system beyond the commutators. -/
theorem sum_mul_scatteringLaw_add_star [Nontrivial H] (hħ : ħ ≠ 0) (A : H →L[ℂ] H) :
    ∑ ω ∈ frequencies ħ H₀, ((ħ * ω : ℝ) : ℂ)
        * ((scatteringLaw ħ H₀ β A ω + scatteringLaw ħ H₀ β (star A) ω : ℝ) : ℂ)
      = tr ((gibbsState H₀ β).op * ⁅star A, ⁅(H₀ : H →L[ℂ] H), A⁆⁆) := by
  simp only [Complex.ofReal_add, mul_add]
  rw [Finset.sum_add_distrib, sum_mul_scatteringLaw ħ H₀ β hħ,
    sum_mul_scatteringLaw ħ H₀ β hħ, star_star]
  set ρ := (gibbsState H₀ β).op with hρ
  set K : H →L[ℂ] H := (H₀ : H →L[ℂ] H) with hK
  have hc : Commute ρ K := by
    rw [hρ, gibbsState_op_eq_exp]
    exact ((Commute.refl K).smul_left _).exp_left.smul_left _
  have htr : ∀ X : H →L[ℂ] H, tr (ρ * (K * X)) = tr (ρ * (X * K)) := by
    intro X
    rw [← mul_assoc, hc.eq, mul_assoc, tr_mul_comm, mul_assoc]
  have hsub : ∀ X Y : H →L[ℂ] H, tr (ρ * (X - Y)) = tr (ρ * X) - tr (ρ * Y) := by
    intro X Y
    rw [mul_sub]
    simp [tr]
  have h : tr (ρ * (A * ⁅K, star A⁆)) = -tr (ρ * (⁅K, A⁆ * star A)) := by
    rw [Ring.lie_def, Ring.lie_def, mul_sub, sub_mul, hsub, hsub, neg_sub, ← mul_assoc A K,
      mul_assoc K A, htr (A * star A)]
    simp only [mul_assoc]
  rw [h, ← sub_eq_add_neg, ← hsub, ← Ring.lie_def]

end PhysicsMath.CondensedMatter.NeutronScattering
