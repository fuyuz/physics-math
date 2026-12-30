module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.CondensedMatter.ElectronPhonon.NumberStates

/-!
# Fröhlich's polaron at a given total momentum

One electron of mass `m` coupled to the vibrations. The modes have the wave vectors `k_j`, the
frequencies `ω_j` and real couplings `v_j`. The total momentum `P` of electron and lattice is
conserved, and on the states of total momentum `P` the Hamiltonian is, after the first
transformation of Lee, Low and Pines (`Transformation.lean`),

`H(P) = (P - K)²/(2m) + ∑ ω_j a†_j a_j + ∑ v_j (a_j + a†_j)`, `K = ∑ k_j a†_j a_j`,

where `K` is the momentum of the vibrations.

## Physical input
Fröhlich's Hamiltonian with finitely many modes, a continuum approximation of an ionic crystal.
This is an input that describes the system. No new postulate. `ħ = 1`.

## Main definitions
- `BosonModes.phononMomentum k i`: the component `i` of `K`
- `BosonModes.electronMomentum k P i`: the component `i` of `P - K`
- `BosonModes.polaronHamiltonian m ω v k P`: `H(P)`
- `BosonModes.polaronEnergy`: `∑ ‖(P - K)ψ‖²/(2m) + ∑ ω ‖aψ‖² + 2 Re ∑ v ⟨ψ, aψ⟩`
- `polaronGroundEnergy m ω v k P`: the lowest energy `E(P)`, on the number states

## Main results
- `BosonModes.inner_polaronHamiltonian`: the energy of a vector
- `BosonModes.neg_sum_le_polaronEnergy`: `H(P) ≥ -∑ v²/ω`
- `bddBelow_polaronEnergies`, `polaronGroundEnergy_le`

## Not covered
The self-adjoint operator `H(P)`, infinitely many modes, an ultraviolet cutoff that is removed.

## References
- H. Fröhlich, *Electrons in lattice fields*, Adv. Phys. 3, 325 (1954)
- T. D. Lee, F. E. Low, D. Pines, *The Motion of Slow Electrons in a Polar Crystal*,
  Phys. Rev. 90, 297 (1953)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

namespace BosonModes

variable {κ ι D : Type*} [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D]
variable (M : BosonModes κ D) (k : κ → EuclideanSpace ℝ ι)

/-- The component `i` of the **momentum of the vibrations** `K = ∑ k_j a†_j a_j`. -/
noncomputable def phononMomentum (i : ι) : D →ₗ[ℂ] D :=
  ∑ j, (k j i : ℂ) • (M.adag j ∘ₗ M.a j)

/-- The component `i` of the momentum `P - K` of the electron, at the total momentum `P`. -/
noncomputable def electronMomentum (P : EuclideanSpace ℝ ι) (i : ι) : D →ₗ[ℂ] D :=
  (P i : ℂ) • LinearMap.id - M.phononMomentum k i

theorem phononMomentum_apply (i : ι) (ψ : D) :
    M.phononMomentum k i ψ = ∑ j, (k j i : ℂ) • M.adag j (M.a j ψ) := by
  simp [phononMomentum]

theorem electronMomentum_apply (P : EuclideanSpace ℝ ι) (i : ι) (ψ : D) :
    M.electronMomentum k P i ψ = (P i : ℂ) • ψ - M.phononMomentum k i ψ := rfl

theorem inner_phononMomentum (i : ι) (φ ψ : D) :
    ⟪M.phononMomentum k i φ, ψ⟫_ℂ = ⟪φ, M.phononMomentum k i ψ⟫_ℂ := by
  simp only [phononMomentum_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, M.inner_adag, M.inner_a]

theorem inner_electronMomentum (P : EuclideanSpace ℝ ι) (i : ι) (φ ψ : D) :
    ⟪M.electronMomentum k P i φ, ψ⟫_ℂ = ⟪φ, M.electronMomentum k P i ψ⟫_ℂ := by
  rw [electronMomentum_apply, electronMomentum_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_phononMomentum]

/-- `[K_i, a_l] = -k_{li} a_l`. -/
theorem phononMomentum_a (i : ι) (l : κ) (ψ : D) :
    M.phononMomentum k i (M.a l ψ)
      = M.a l (M.phononMomentum k i ψ) - (k l i : ℂ) • M.a l ψ := by
  have h : ∀ j, (k j i : ℂ) • M.adag j (M.a j (M.a l ψ))
      = M.a l ((k j i : ℂ) • M.adag j (M.a j ψ))
        - (if l = j then (k l i : ℂ) • M.a l ψ else 0) := by
    intro j
    rw [map_smul, M.a_adag l j (M.a j ψ), M.comm j l]
    split_ifs with hj
    · subst hj
      module
    · module
  simp only [phononMomentum_apply, h, Finset.sum_sub_distrib, map_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `[K_i, a†_l] = k_{li} a†_l`. -/
theorem phononMomentum_adag (i : ι) (l : κ) (ψ : D) :
    M.phononMomentum k i (M.adag l ψ)
      = M.adag l (M.phononMomentum k i ψ) + (k l i : ℂ) • M.adag l ψ := by
  have h : ∀ j, (k j i : ℂ) • M.adag j (M.a j (M.adag l ψ))
      = M.adag l ((k j i : ℂ) • M.adag j (M.a j ψ))
        + (if j = l then (k l i : ℂ) • M.adag l ψ else 0) := by
    intro j
    rw [M.a_adag, map_add, map_smul (M.adag j), M.adag_comm j l, map_smul (M.adag l)]
    split_ifs with hj
    · subst hj
      module
    · module
  simp only [phononMomentum_apply, h, Finset.sum_add_distrib, map_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

variable [Fintype ι] (m : ℝ) (ω v : κ → ℝ) (P : EuclideanSpace ℝ ι)

/-- **The Hamiltonian of the polaron** at the total momentum `P`. -/
noncomputable def polaronHamiltonian : D →ₗ[ℂ] D :=
  ((2 * m : ℝ) : ℂ)⁻¹ • (∑ i, M.electronMomentum k P i ∘ₗ M.electronMomentum k P i)
    + M.linearHamiltonian ω fun j => (v j : ℂ)

/-- The energy of a vector, `∑_i ‖(P - K)_i ψ‖²/(2m) + ∑ ω ‖aψ‖² + 2 Re ∑ v ⟨ψ, aψ⟩`. -/
noncomputable def polaronEnergy (ψ : D) : ℝ :=
  (∑ i, ‖M.electronMomentum k P i ψ‖ ^ 2) / (2 * m)
    + ∑ j, ω j * ‖M.a j ψ‖ ^ 2 + 2 * ∑ j, v j * (⟪ψ, M.a j ψ⟫_ℂ).re

/-- `⟨ψ, H(P) ψ⟩` is the energy. -/
theorem inner_polaronHamiltonian (ψ : D) :
    ⟪ψ, M.polaronHamiltonian k m ω v P ψ⟫_ℂ = (M.polaronEnergy k m ω v P ψ : ℂ) := by
  have h : ∀ i, ⟪ψ, M.electronMomentum k P i (M.electronMomentum k P i ψ)⟫_ℂ
      = ((‖M.electronMomentum k P i ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← M.inner_electronMomentum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_pow]
  rw [polaronHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, LinearMap.sum_apply, inner_sum, inner_linearHamiltonian]
  simp only [LinearMap.comp_apply, h, Complex.conj_ofReal, Complex.re_ofReal_mul, polaronEnergy]
  push_cast
  ring

/-- **The energy is at least `-∑ v²/ω`.** -/
theorem neg_sum_le_polaronEnergy (hm : 0 < m) (hω : ∀ j, 0 < ω j) (ψ : D) :
    -(∑ j, v j ^ 2 / ω j) * ‖ψ‖ ^ 2 ≤ M.polaronEnergy k m ω v P ψ := by
  have h := M.neg_relaxationEnergy_le (g := fun j => (v j : ℂ)) hω ψ
  rw [inner_linearHamiltonian, Complex.ofReal_re] at h
  have h0 : relaxationEnergy ω (fun j => (v j : ℂ)) = ∑ j, v j ^ 2 / ω j := by
    simp only [relaxationEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h0] at h
  simp only [Complex.conj_ofReal, Complex.re_ofReal_mul] at h
  have h1 : 0 ≤ (∑ i, ‖M.electronMomentum k P i ψ‖ ^ 2) / (2 * m) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [polaronEnergy]
  linarith

end BosonModes

variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [Fintype ι]

/-- The energies of the unit vectors of the number states. -/
noncomputable def polaronEnergies (m : ℝ) (ω v : κ → ℝ) (k : κ → EuclideanSpace ℝ ι)
    (P : EuclideanSpace ℝ ι) : Set ℝ :=
  (fun ψ : rapidStates κ => (numberModes κ).polaronEnergy k m ω v P ψ) '' {ψ | ‖ψ‖ = 1}

/-- The **lowest energy** `E(P)` of the polaron of the total momentum `P`. -/
noncomputable def polaronGroundEnergy (m : ℝ) (ω v : κ → ℝ) (k : κ → EuclideanSpace ℝ ι)
    (P : EuclideanSpace ℝ ι) : ℝ :=
  sInf (polaronEnergies m ω v k P)

variable {m : ℝ} {ω v : κ → ℝ} {k : κ → EuclideanSpace ℝ ι} {P : EuclideanSpace ℝ ι}

theorem polaronEnergies_nonempty : (polaronEnergies m ω v k P).Nonempty :=
  ⟨_, coherentVector 0, norm_coherentVector _, rfl⟩

theorem bddBelow_polaronEnergies (hm : 0 < m) (hω : ∀ j, 0 < ω j) :
    BddBelow (polaronEnergies m ω v k P) := by
  refine ⟨-(∑ j, v j ^ 2 / ω j), ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have h := (numberModes κ).neg_sum_le_polaronEnergy k m ω v P hm hω ψ
  rwa [show ‖ψ‖ = 1 from hψ, one_pow, mul_one] at h

/-- The lowest energy is at most the energy of every unit vector. -/
theorem polaronGroundEnergy_le (hm : 0 < m) (hω : ∀ j, 0 < ω j) {ψ : rapidStates κ}
    (hψ : ‖ψ‖ = 1) :
    polaronGroundEnergy m ω v k P ≤ (numberModes κ).polaronEnergy k m ω v P ψ :=
  csInf_le (bddBelow_polaronEnergies hm hω) ⟨ψ, hψ, rfl⟩

/-- A lower bound for all unit vectors is a lower bound for the lowest energy. -/
theorem le_polaronGroundEnergy {E : ℝ}
    (h : ∀ ψ : rapidStates κ, ‖ψ‖ = 1 → E ≤ (numberModes κ).polaronEnergy k m ω v P ψ) :
    E ≤ polaronGroundEnergy m ω v k P := by
  refine le_csInf polaronEnergies_nonempty ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact h ψ hψ

end PhysicsMath.CondensedMatter.ElectronPhonon
