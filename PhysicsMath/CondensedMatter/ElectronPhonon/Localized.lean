module

public import PhysicsMath.CondensedMatter.ElectronPhonon.NumberStates

/-!
# Electrons that do not move: polaron shift and attraction through the lattice

Electrons that stay where they are act on the lattice as fixed forces. The Hamiltonian of the
lattice is then that of displaced oscillators, and the ground state energy is known exactly: the
lattice gives way to the electrons and gains the energy `∑ |G_j|²/ω_j`, where `G_j` is the total
force on the mode `j`. Since `G` is a sum over the electrons, the gain contains a term for every
pair of them.

* A level with `n` electrons, the energy `ε n + U n(n-1)/2` and the coupling `n g_j`: the lowest
  energy is `ε n + U n(n-1)/2 - n² Δ`. The effective repulsion `E(2) + E(0) - 2 E(1) = U - 2Δ` is
  smaller than `U` by `2Δ`: **the vibrations attract the electrons**, and for `2Δ > U` two of them
  stay together (a bipolaron).
* Sites with given occupations `n_x`: the lowest energy contains
  `-∑_{x,y} n_x n_y Re ∑_j ḡ_{xj} g_{yj}/ω_j`.

This is exact for the Hamiltonian below.

## Physical input
Harmonic vibrations with finitely many modes, a coupling linear in the displacements and
proportional to the number of electrons, and electrons without hopping. They are inputs that
describe the system and approximations. No new postulate.

## Main definitions
- `localizedHamiltonian E ω G`: `E + ∑ ω a†a + ∑ (Ḡ a + G a†)`
- `levelEnergy ε U Δ n`, `siteCoupling g n`

## Main results
- `isLeast_localizedHamiltonian`: the lowest energy is `E - Δ(G)`
- `isLeast_level`: the lowest energy of a level with `n` electrons
- `effective_repulsion`, `bipolaron_iff`: **the attraction through the lattice**
- `relaxationEnergy_siteCoupling`, `isLeast_sites`: the interaction of electrons on several sites

## Not covered
Electrons that move (`SmallPolaron.lean`, `Polaron.lean`), Fröhlich's attraction between the
electrons of a metal, which is retarded and acts between states of different momenta.

## References
- K. Huang, A. Rhys, *Theory of light absorption and non-radiative transitions in F-centres*, Proc.
  R. Soc. Lond. A 204, 406 (1950)
- T. Holstein, *Studies of polaron motion: Part I. The molecular-crystal model*, Ann. Phys. 8, 325
  (1959)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ω : κ → ℝ}

/-- The Hamiltonian of the lattice in the presence of electrons at rest, which have the energy `E`
and exert the forces `G_j`. -/
noncomputable def localizedHamiltonian (E : ℝ) (ω : κ → ℝ) (G : κ → ℂ) :
    rapidStates κ →ₗ[ℂ] rapidStates κ :=
  (E : ℂ) • LinearMap.id + (numberModes κ).linearHamiltonian ω G

private theorem re_inner_localizedHamiltonian (E : ℝ) (G : κ → ℂ) (ψ : rapidStates κ) :
    (⟪ψ, localizedHamiltonian E ω G ψ⟫_ℂ).re
      = E * ‖ψ‖ ^ 2 + (⟪ψ, (numberModes κ).linearHamiltonian ω G ψ⟫_ℂ).re := by
  have h : ((‖ψ‖ : ℂ) ^ 2) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [localizedHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re,
    RCLike.ofReal_eq_complex_ofReal, h, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- **The lowest energy** of the lattice with electrons at rest is `E - ∑ |G_j|²/ω_j`. -/
theorem isLeast_localizedHamiltonian (hω : ∀ j, 0 < ω j) (E : ℝ) (G : κ → ℂ) :
    IsLeast ((fun ψ : rapidStates κ => (⟪ψ, localizedHamiltonian E ω G ψ⟫_ℂ).re) ''
      {ψ | ‖ψ‖ = 1}) (E - relaxationEnergy ω G) := by
  have key : ∀ ψ : rapidStates κ, ‖ψ‖ = 1 → (⟪ψ, localizedHamiltonian E ω G ψ⟫_ℂ).re
      = E + (⟪ψ, (numberModes κ).linearHamiltonian ω G ψ⟫_ℂ).re := by
    intro ψ hψ
    rw [re_inner_localizedHamiltonian, hψ, one_pow, mul_one]
  obtain ⟨⟨ψ, hψ, h⟩, hle⟩ := isLeast_linearHamiltonian hω G
  constructor
  · refine ⟨ψ, hψ, ?_⟩
    simp only [] at h ⊢
    rw [key ψ hψ, h, sub_eq_add_neg]
  · rintro _ ⟨φ, hφ, rfl⟩
    have h := hle ⟨φ, hφ, rfl⟩
    simp only [] at h ⊢
    rw [key φ hφ]
    linarith

/-! ### One level -/

/-- The lowest energy `ε n + U n(n-1)/2 - n² Δ` of a level with `n` electrons. -/
noncomputable def levelEnergy (ε U Δ : ℝ) (n : ℕ) : ℝ :=
  ε * n + U * (n * (n - 1)) / 2 - (n : ℝ) ^ 2 * Δ

omit [DecidableEq κ] in
/-- The relaxation energy of `n` electrons is `n²` times that of one. -/
theorem relaxationEnergy_nsmul (ω : κ → ℝ) (g : κ → ℂ) (n : ℕ) :
    relaxationEnergy ω (fun j => (n : ℂ) * g j) = (n : ℝ) ^ 2 * relaxationEnergy ω g := by
  rw [relaxationEnergy, relaxationEnergy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_natCast, mul_pow, mul_div_assoc]

/-- **A level with `n` electrons**, the energy `ε n + U n(n-1)/2` and the coupling `n g`: the lowest
energy is `ε n + U n(n-1)/2 - n² Δ`. -/
theorem isLeast_level (hω : ∀ j, 0 < ω j) (ε U : ℝ) (g : κ → ℂ) (n : ℕ) :
    IsLeast ((fun ψ : rapidStates κ => (⟪ψ,
        localizedHamiltonian (ε * n + U * (n * (n - 1)) / 2) ω (fun j => (n : ℂ) * g j) ψ⟫_ℂ).re)
      '' {ψ | ‖ψ‖ = 1}) (levelEnergy ε U (relaxationEnergy ω g) n) := by
  have h := isLeast_localizedHamiltonian hω (ε * n + U * (n * (n - 1)) / 2)
    fun j => (n : ℂ) * g j
  rwa [relaxationEnergy_nsmul] at h

/-- **The effective repulsion** of two electrons on a level is `U - 2Δ`: the vibrations attract
them with the strength `2Δ`. -/
theorem effective_repulsion (ε U Δ : ℝ) :
    levelEnergy ε U Δ 2 + levelEnergy ε U Δ 0 - 2 * levelEnergy ε U Δ 1 = U - 2 * Δ := by
  simp only [levelEnergy]
  push_cast
  ring

/-- **A bipolaron**: two electrons on one level have less energy than one electron on each of two
levels of the same kind exactly if `2Δ > U`. -/
theorem bipolaron_iff (ε U Δ : ℝ) :
    levelEnergy ε U Δ 2 + levelEnergy ε U Δ 0 < levelEnergy ε U Δ 1 + levelEnergy ε U Δ 1
      ↔ U < 2 * Δ := by
  have h := effective_repulsion ε U Δ
  constructor <;> intro _ <;> linarith

/-! ### Several sites -/

variable {Λ : Type*} [Fintype Λ]

/-- The force `G_j = ∑_x n_x g_{xj}` of the electrons on the mode `j`. -/
noncomputable def siteCoupling (g : Λ → κ → ℂ) (n : Λ → ℝ) (j : κ) : ℂ := ∑ x, (n x : ℂ) * g x j

omit [DecidableEq κ] in
/-- **The interaction through the lattice**: the relaxation energy of several sites is a sum over
pairs, `∑_{x,y} n_x n_y Re ∑_j ḡ_{xj} g_{yj}/ω_j`. -/
theorem relaxationEnergy_siteCoupling (ω : κ → ℝ) (g : Λ → κ → ℂ) (n : Λ → ℝ) :
    relaxationEnergy ω (siteCoupling g n)
      = ∑ x, ∑ y, n x * n y * (∑ j, conj (g x j) * g y j / ω j).re := by
  have h : ∀ j, ‖siteCoupling g n j‖ ^ 2 / ω j
      = ∑ x, ∑ y, n x * n y * (conj (g x j) * g y j / ω j).re := by
    intro j
    have h1 : ‖siteCoupling g n j‖ ^ 2
        = ∑ x, ∑ y, n x * n y * (conj (g x j) * g y j).re := by
      have h2 : (‖siteCoupling g n j‖ ^ 2 : ℂ)
          = ∑ x, ∑ y, ((n x * n y : ℝ) : ℂ) * (conj (g x j) * g y j) := by
        rw [← Complex.conj_mul', siteCoupling, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      have h3 := congrArg Complex.re h2
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at h3
      simp only [h3, Complex.re_sum, Complex.re_ofReal_mul]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.div_ofReal_re, mul_div_assoc]
  simp only [relaxationEnergy, h, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **The lowest energy of electrons at rest on several sites**, with the occupations `n_x`, the
energy `E` without the lattice and the couplings `g_{xj}`. -/
theorem isLeast_sites (hω : ∀ j, 0 < ω j) (E : ℝ) (g : Λ → κ → ℂ) (n : Λ → ℝ) :
    IsLeast ((fun ψ : rapidStates κ =>
        (⟪ψ, localizedHamiltonian E ω (siteCoupling g n) ψ⟫_ℂ).re) '' {ψ | ‖ψ‖ = 1})
      (E - ∑ x, ∑ y, n x * n y * (∑ j, conj (g x j) * g y j / ω j).re) := by
  have h := isLeast_localizedHamiltonian hω E (siteCoupling g n)
  rwa [relaxationEnergy_siteCoupling] at h

end PhysicsMath.CondensedMatter.ElectronPhonon
