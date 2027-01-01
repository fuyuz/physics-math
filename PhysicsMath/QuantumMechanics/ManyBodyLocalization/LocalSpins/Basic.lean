module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

public import PhysicsMath.Mathematics.TimeAverage
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution
public import PhysicsMath.QuantumMechanics.ManyBody.Examples.SpinSystem
public import PhysicsMath.QuantumMechanics.ManyBody.Interaction

/-!
# Conserved local spins: the model of a localized phase

`N` spins one half on a line with the Hamiltonian `H = ∑_Z J_Z σᶻ_Z`, where `Z` runs over all sets
of sites and `σᶻ_Z = ∏_{i ∈ Z} σᶻ_i`: fields and interactions of any number of spins. This is
the model that describes a fully many-body localized phase (Huse, Nandkishore, Oganesyan; Serbyn,
Papić, Abanin). Every `σᶻ_i` is conserved, so nothing is transported, and the memory of the initial
state is kept for ever, unlike in a system that reaches thermal equilibrium.

## Physical assumptions
No new postulate: the postulates of quantum mechanics (`IsSchrodingerEvolution`) with `ħ = 1`. The
real numbers `J_Z` describe the system (inputs).

## Not covered
That a given interacting Hamiltonian with disorder has local conserved spins of this kind. For a
chain with strong disorder this was argued by Basko, Aleiner and Altshuler and proved by Imbrie
under an assumption on the levels ("limited level attraction": very small spacings are not too
probable). Numerical work (Šuntajs and others) cast doubt on it. Two preprints of December 2026
prove localization in one dimension under the same assumption for more models (De Roeck, Hannani,
Huveneers; Borgnia and others, who report a verification in Lean of Imbrie's argument); Borgnia and
others also state a proof without an assumption on the levels for the mixed-field Ising chain with
a special distribution of the disorder. De Roeck, Giacomin, Huveneers and Prosniak prove without
it that the conductance of a strongly disordered interacting chain of length `L` vanishes faster
than `1/L`. For the usual distributions of the disorder a proof without an assumption on the levels
is not known to us. In more than one dimension localization is expected to be unstable (De Roeck,
Huveneers). None of this is proved here, and neither are rare regions, the transition to a thermal
phase or two dimensions.

## Main definitions
- `zString Z`: the product `σᶻ_Z`
- `sigmaPlus i`: `σ⁺` of the site `i`
- `leftSites N L`: the sites `i < L`
- `localSpins J`: the interaction with the terms `J_Z σᶻ_Z`; `energy J σ`: the energy of a
  configuration

## Main results
- `heisenberg_zString`: every `σᶻ_Z` is constant in time
- `norm_apply_evolution`: the probability of each configuration never changes
- `expectation_zString_evolution`: the expectation value of every `σᶻ_Z` never changes
- `toEuclideanCLM_hamiltonian_single`: every configuration is an eigenstate
- `expectation_sigmaZ_single`: eigenstates of configurations that differ at a site are told apart
  by `σᶻ` of this site

## References
- D. A. Huse, R. Nandkishore, V. Oganesyan, *Phenomenology of fully many-body-localized systems*,
  Phys. Rev. B **90**, 174202 (2014)
- M. Serbyn, Z. Papić, D. A. Abanin, *Local conservation laws and the structure of the many-body
  localized states*, Phys. Rev. Lett. **111**, 127201 (2013)
- D. M. Basko, I. L. Aleiner, B. L. Altshuler, *Metal–insulator transition in a weakly
  interacting many-electron system with localized single-particle states*, Ann. Phys. **321**,
  1126 (2006)
- J. Z. Imbrie, *On many-body localization for quantum spin chains*, J. Stat. Phys. **163**, 998
  (2016)
- J. Šuntajs, J. Bonča, T. Prosen, L. Vidmar, *Quantum chaos challenges many-body localization*,
  Phys. Rev. E **102**, 062144 (2020)
- W. De Roeck, A. Hannani, F. Huveneers, *A proof of many-body localization from the limited level
  attraction assumption*, arXiv:2612.37679 (2026)
- D. S. Borgnia et al., *Many-body localization in one-dimensional spin chains*, arXiv:2612.43760
  (2026)
- W. De Roeck, L. Giacomin, F. Huveneers, O. Prosniak, *Absence of normal heat conduction in
  strongly disordered interacting quantum chains*, arXiv:2408.04338 (2024)
- W. De Roeck, F. Huveneers, *Stability and instability towards delocalization in many-body
  localization systems*, Phys. Rev. B **95**, 155129 (2017)
- D. A. Abanin, E. Altman, I. Bloch, M. Serbyn, *Colloquium: Many-body localization,
  thermalization, and entanglement*, Rev. Mod. Phys. **91**, 021001 (2019)
- M. Schreiber et al., *Observation of many-body localization of interacting fermions in a
  quasirandom optical lattice*, Science **349**, 842 (2015)
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations ManyBody ManyBody.Examples Mathematics

variable {N : ℕ}

/-- The value of `σᶻ` in the basis state `q`: `1` for `q = 0` and `-1` for `q = 1`. -/
def spinSign (q : Fin 2) : ℝ := if q = 0 then 1 else -1

@[simp] theorem spinSign_zero : spinSign 0 = 1 := rfl

@[simp] theorem spinSign_one : spinSign 1 = -1 := rfl

theorem spinSign_mul_self (q : Fin 2) : spinSign q * spinSign q = 1 := by
  unfold spinSign
  split_ifs <;> norm_num

theorem abs_spinSign (q : Fin 2) : |spinSign q| = 1 := by
  unfold spinSign
  split_ifs <;> norm_num

/-- The value `∏_{i ∈ Z} σ_i` of `σᶻ_Z` in the configuration `σ`. -/
def zValue (Z : Finset (Site N)) (σ : Config (Spins N)) : ℝ := ∏ i ∈ Z, spinSign (σ i)

theorem abs_zValue (Z : Finset (Site N)) (σ : Config (Spins N)) : |zValue Z σ| = 1 := by
  rw [zValue, abs_prod]
  exact prod_eq_one fun i _ => abs_spinSign _

/-- `σ_Z` depends on the values of the configuration on `Z` only. -/
theorem zValue_congr {Z : Finset (Site N)} {σ τ : Config (Spins N)} (h : ∀ i ∈ Z, σ i = τ i) :
    zValue Z σ = zValue Z τ :=
  prod_congr rfl fun i hi => by rw [h i hi]

/-- The sites `i < L`, left of a cut. -/
def leftSites (N L : ℕ) : Finset (Site N) := univ.filter fun i => i.1 < L

/-- The operator `σᶻ_Z = ∏_{i ∈ Z} σᶻ_i`. -/
noncomputable def zString (Z : Finset (Site N)) : Op (Spins N) :=
  diagonal fun σ => (zValue Z σ : ℂ)

/-- `σ⁺` of the site `i`: it raises a spin that points down. -/
noncomputable def sigmaPlus (i : Site N) : Op (Spins N) := onSite i !![0, 1; 0, 0]

/-- `σᶻ_i` is diagonal in the basis of configurations. -/
theorem sigmaZ_eq_diagonal_spinSign (i : Site N) :
    sigmaZ i = diagonal fun σ : Config (Spins N) => (spinSign (σ i) : ℂ) := by
  ext σ τ
  rw [sigmaZ, onSite_apply]
  by_cases h : σ = τ
  · subst h
    rw [ite_eq_left fun _ _ => rfl, diagonal_apply_eq]
    generalize σ i = q
    fin_cases q <;> simp
  · rw [diagonal_apply_ne _ h]
    split_ifs with hoff
    · have hi : σ i ≠ τ i := fun hi => h <| funext fun y => by
        by_cases hy : y = i
        · rw [hy, hi]
        · exact hoff y hy
      revert hi
      generalize σ i = q
      generalize τ i = q'
      fin_cases q <;> fin_cases q' <;> simp
    · rfl

theorem zString_singleton (i : Site N) : zString {i} = sigmaZ i := by
  simp only [zString, zValue, prod_singleton, sigmaZ_eq_diagonal_spinSign]

theorem zString_insert {i : Site N} {Z : Finset (Site N)} (hi : i ∉ Z) :
    zString (insert i Z) = sigmaZ i * zString Z := by
  simp only [zString, sigmaZ_eq_diagonal_spinSign, diagonal_mul_diagonal, zValue, prod_insert hi,
    Complex.ofReal_mul]

/-- `σᶻ_Z` acts on the sites in `Z` only. -/
theorem isSupportedOn_zString (Z : Finset (Site N)) : IsSupportedOn Z (zString Z) := by
  induction Z using Finset.induction_on with
  | empty =>
    have h : zString (∅ : Finset (Site N)) = 1 := by
      simp only [zString, zValue, prod_empty, Complex.ofReal_one, diagonal_one]
    rw [h]
    exact .one
  | insert i Z hi ih =>
    rw [zString_insert hi]
    exact ((isSupportedOn_sigmaZ i).mono (by simp)).mul (ih.mono (subset_insert _ _))

theorem isSelfAdjoint_zString (Z : Finset (Site N)) : IsSelfAdjoint (zString Z) := by
  rw [isSelfAdjoint_iff, zString, star_eq_conjTranspose, diagonal_conjTranspose]
  exact congrArg diagonal (funext fun σ => Complex.conj_ofReal _)

theorem zString_mul_self (Z : Finset (Site N)) : zString Z * zString Z = 1 := by
  rw [zString, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun σ => ?_)
  rw [← Complex.ofReal_mul, ← abs_mul_abs_self, abs_zValue, mul_one, Complex.ofReal_one]

theorem norm_zString_le (Z : Finset (Site N)) : ‖zString Z‖ ≤ 1 := by
  refine CStarRing.norm_le_one_of_mem_unitary (Unitary.mem_iff.2 ?_)
  rw [(isSelfAdjoint_zString Z).star_eq, zString_mul_self]
  exact ⟨rfl, rfl⟩

/-- The interaction of the model of conserved local spins: the term of `Z` is `J_Z σᶻ_Z`. Its
Hamiltonian is `H = ∑_Z J_Z σᶻ_Z`. -/
noncomputable def localSpins (J : Finset (Site N) → ℝ) : Interaction (Spins N) where
  term Z := (J Z : ℂ) • zString Z
  supported Z := (isSupportedOn_zString Z).smul _
  isSelfAdjoint Z := by
    rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal,
      (isSelfAdjoint_zString Z).star_eq]

/-- The energy `E(σ) = ∑_Z J_Z σ_Z` of the configuration `σ`. -/
def energy (J : Finset (Site N) → ℝ) (σ : Config (Spins N)) : ℝ := ∑ Z, J Z * zValue Z σ

/-- The energy depends only on the values on the sets that have a coupling. -/
theorem energy_congr {J : Finset (Site N) → ℝ} {σ τ : Config (Spins N)}
    (h : ∀ Z, J Z ≠ 0 → ∀ i ∈ Z, σ i = τ i) : energy J σ = energy J τ := by
  refine sum_congr rfl fun Z _ => ?_
  by_cases hZ : J Z = 0
  · rw [hZ, zero_mul, zero_mul]
  · rw [zValue_congr (h Z hZ)]

/-- The Hamiltonian is diagonal in the basis of configurations. -/
theorem coe_hamiltonian_localSpins (J : Finset (Site N) → ℝ) :
    ((localSpins J).hamiltonian : Op (Spins N)) = diagonal fun σ => (energy J σ : ℂ) := by
  ext σ τ
  change (∑ Z, (localSpins J).term Z) σ τ = _
  simp only [localSpins, Matrix.sum_apply, Matrix.smul_apply, zString, diagonal_apply, energy]
  split_ifs
  · simp
  · simp

/-- `e^{itH}` multiplies the configuration `σ` by the phase `e^{itE(σ)}`. -/
theorem coe_propagator_localSpins (J : Finset (Site N) → ℝ) (t : ℝ) :
    (propagator (localSpins J).hamiltonian t : Op (Spins N))
      = diagonal fun σ => oscillation (energy J σ) t := by
  rw [coe_propagator, coe_hamiltonian_localSpins, ← diagonal_smul, ← diagonal_smul,
    Matrix.exp_diagonal]
  refine congrArg diagonal (funext fun σ => ?_)
  rw [Pi.coe_exp, oscillation, ← Complex.exp_eq_exp_ℂ]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- The matrix elements of `τ_t A` turn with the differences of the energies. -/
theorem heisenberg_localSpins_apply (J : Finset (Site N) → ℝ) (t : ℝ) (A : Op (Spins N))
    (σ τ : Config (Spins N)) :
    heisenberg (localSpins J).hamiltonian t A σ τ
      = oscillation (energy J σ - energy J τ) t * A σ τ := by
  rw [heisenberg_apply, star_propagator, coe_propagator_localSpins, coe_propagator_localSpins,
    mul_diagonal, diagonal_mul, mul_right_comm]
  congr 1
  rw [oscillation, oscillation, oscillation, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **No transport**: every `σᶻ_Z`, in particular every `σᶻ_i`, is constant in time. -/
theorem heisenberg_zString (J : Finset (Site N) → ℝ) (t : ℝ) (Z : Finset (Site N)) :
    heisenberg (localSpins J).hamiltonian t (zString Z) = zString Z := by
  ext σ τ
  rw [heisenberg_localSpins_apply, zString, diagonal_apply]
  split_ifs with h
  · rw [h, sub_self, oscillation_zero_left, one_mul]
  · rw [mul_zero]

/-- The solution of the Schrödinger equation: the amplitude of the configuration `σ` turns with its
energy. -/
theorem apply_evolution (J : Finset (Site N) → ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ) (t : ℝ)
    (σ : Config (Spins N)) : ψ t σ = oscillation (energy J σ) (-t) * ψ 0 σ := by
  rw [eq_propagator_apply _ h t]
  change ((propagator (localSpins J).hamiltonian (-t) : Op (Spins N)) *ᵥ ⇑(ψ 0)) σ = _
  rw [coe_propagator_localSpins, mulVec_diagonal]

/-- **The memory of the initial state is kept for ever**: the probability `|ψ_t(σ)|²` of each
configuration in a measurement of all `σᶻ` never changes. -/
theorem norm_apply_evolution (J : Finset (Site N) → ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ) (t : ℝ)
    (σ : Config (Spins N)) : ‖ψ t σ‖ = ‖ψ 0 σ‖ := by
  rw [apply_evolution J h, norm_mul, norm_oscillation, one_mul]

/-- The expectation value of every `σᶻ_Z` never changes. -/
theorem expectation_zString_evolution (J : Finset (Site N) → ℝ)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ) (t : ℝ)
    (Z : Finset (Site N)) :
    expectation (toEuclideanCLM (𝕜 := ℂ) (zString Z)) (ψ t)
      = expectation (toEuclideanCLM (𝕜 := ℂ) (zString Z)) (ψ 0) := by
  rw [expectation_eq _ h, heisenberg_zString]

/-! ### Eigenstates -/

/-- **Every configuration is an eigenstate**, with the energy `E(σ)`, anywhere in the spectrum. -/
theorem toEuclideanCLM_hamiltonian_single (J : Finset (Site N) → ℝ) (σ : Config (Spins N)) :
    toEuclideanCLM (𝕜 := ℂ) ((localSpins J).hamiltonian : Op (Spins N))
        (EuclideanSpace.single σ 1)
      = (energy J σ : ℂ) • EuclideanSpace.single σ 1 := by
  refine PiLp.ext fun τ => ?_
  change (((localSpins J).hamiltonian : Op (Spins N)) *ᵥ Pi.single σ 1) τ
    = (energy J σ : ℂ) * (Pi.single σ 1 : Config (Spins N) → ℂ) τ
  rw [coe_hamiltonian_localSpins, mulVec_diagonal]
  by_cases h : τ = σ
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

/-- In the eigenstate of the configuration `σ` the expectation value of `σᶻ_i` is `σ_i = ±1`:
eigenstates of configurations that differ at the site `i` are told apart by an observable of this
site. -/
theorem expectation_sigmaZ_single (i : Site N) (σ : Config (Spins N)) :
    expectation (toEuclideanCLM (𝕜 := ℂ) (sigmaZ i)) (EuclideanSpace.single σ 1)
      = spinSign (σ i) := by
  have h : toEuclideanCLM (𝕜 := ℂ) (sigmaZ i) (EuclideanSpace.single σ (1 : ℂ))
      = (spinSign (σ i) : ℂ) • EuclideanSpace.single σ 1 := by
    refine PiLp.ext fun τ => ?_
    change (sigmaZ i *ᵥ Pi.single σ 1) τ
      = (spinSign (σ i) : ℂ) * (Pi.single σ 1 : Config (Spins N) → ℂ) τ
    rw [sigmaZ_eq_diagonal_spinSign, mulVec_diagonal]
    by_cases h : τ = σ
    · rw [h]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  rw [expectation, h, inner_smul_right, inner_self_eq_norm_sq_to_K, EuclideanSpace.single,
    PiLp.norm_single]
  simp

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
