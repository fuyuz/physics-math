module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Finitely many modes of a lattice, and the displacement that removes a linear coupling

The vibrations of the lattice are quantized: the mode `j` of the frequency `ω_j` has the lowering
operator `a_j` and its adjoint `a†_j`, with `[a_j, a†_l] = δ_jl` and `[a_j, a_l] = 0`. These are
unbounded operators, so they are given here on a common invariant domain `D`, a complex inner
product space that is not complete. All statements of this file are algebra in this structure, with
`ħ = 1`. A realization, with the domain of the families of numbers of quanta that decrease fast, is
in `NumberStates.lean`.

A coupling that is linear in the displacements, `∑ (ḡ_j a_j + g_j a†_j)`, is removed by the
displacement `b_j = a_j + g_j/ω_j`:

`∑ ω_j a†_j a_j + ∑ (ḡ_j a_j + g_j a†_j) = ∑ ω_j b†_j b_j - Δ`, `Δ = ∑ |g_j|²/ω_j`.

This is exact for this Hamiltonian.

## Physical input
Harmonic vibrations with finitely many modes and a coupling that is linear in the displacements are
inputs that describe the system; both are approximations to a real crystal. No new postulate.

## Main definitions
- `BosonModes κ D`: the operators `a_j`, `a†_j` on `D`
- `BosonModes.IsCoherent`: `a_j ψ = f_j ψ`
- `BosonModes.linearHamiltonian`: `∑ ω_j a†_j a_j + ∑ (ḡ_j a_j + g_j a†_j)`
- `BosonModes.displace`: the modes `b_j = a_j + h_j`
- `relaxationEnergy`: `Δ = ∑ |g_j|²/ω_j`

## Main results
- `BosonModes.inner_words`: mean values of normally ordered products in a coherent vector
- `BosonModes.inner_linearHamiltonian`: the energy of a vector
- `BosonModes.linearHamiltonian_eq_displace`: **the displacement removes the coupling**
- `BosonModes.neg_relaxationEnergy_le`, `BosonModes.energy_eq_iff`: the energy is at least `-Δ`,
  with equality exactly for the coherent vectors with the amplitudes `-g_j/ω_j`
- `BosonModes.linearHamiltonian_raise`: the excited states, with the energies `-Δ + ∑ ω_j n_j`

## Not covered
Infinitely many modes, self-adjointness of the Hamiltonians.

## References
- K. Huang, A. Rhys, *Theory of light absorption and non-radiative transitions in F-centres*, Proc.
  R. Soc. Lond. A 204, 406 (1950)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

/-- **Finitely or infinitely many modes of bosons** on a domain `D`: lowering operators `a_j` and
raising operators `a†_j` that are adjoint to each other and obey the canonical commutation
relations. -/
structure BosonModes (κ D : Type*) [DecidableEq κ] [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] where
  /-- The lowering operator of the mode `j`. -/
  a : κ → D →ₗ[ℂ] D
  /-- The raising operator of the mode `j`. -/
  adag : κ → D →ₗ[ℂ] D
  /-- `a†_j` is the adjoint of `a_j` on the domain. -/
  inner_adag : ∀ j φ ψ, ⟪adag j φ, ψ⟫_ℂ = ⟪φ, a j ψ⟫_ℂ
  /-- `[a_j, a†_l] = δ_jl`. -/
  comm_adag : ∀ j l ψ, a j (adag l ψ) - adag l (a j ψ) = (if j = l then (1 : ℂ) else 0) • ψ
  /-- `[a_j, a_l] = 0`. -/
  comm : ∀ j l ψ, a j (a l ψ) = a l (a j ψ)

/-- The **relaxation energy** `Δ = ∑ |g_j|²/ω_j`: the energy that the lattice gains by giving way
to the coupling. -/
noncomputable def relaxationEnergy {κ : Type*} [Fintype κ] (ω : κ → ℝ) (g : κ → ℂ) : ℝ :=
  ∑ j, ‖g j‖ ^ 2 / ω j

theorem relaxationEnergy_nonneg {κ : Type*} [Fintype κ] {ω : κ → ℝ} (hω : ∀ j, 0 ≤ ω j)
    (g : κ → ℂ) : 0 ≤ relaxationEnergy ω g :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hω j)

namespace BosonModes

variable {κ D : Type*} [DecidableEq κ] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
variable (M : BosonModes κ D)

/-- `a_j` is the adjoint of `a†_j`. -/
theorem inner_a (j : κ) (φ ψ : D) : ⟪M.a j φ, ψ⟫_ℂ = ⟪φ, M.adag j ψ⟫_ℂ := by
  rw [← inner_conj_symm, ← M.inner_adag, inner_conj_symm]

/-- `⟨φ, a†_j ψ⟩ = ⟨a_j φ, ψ⟩`. -/
theorem inner_adag_right (j : κ) (φ ψ : D) : ⟪φ, M.adag j ψ⟫_ℂ = ⟪M.a j φ, ψ⟫_ℂ :=
  (M.inner_a j φ ψ).symm

/-- `[a†_j, a†_l] = 0`. -/
theorem adag_comm (j l : κ) (ψ : D) : M.adag j (M.adag l ψ) = M.adag l (M.adag j ψ) := by
  have h : ∀ χ : D, ⟪χ, M.adag j (M.adag l ψ) - M.adag l (M.adag j ψ)⟫_ℂ = 0 := fun χ => by
    rw [inner_sub_right, M.inner_adag_right, M.inner_adag_right, M.inner_adag_right,
      M.inner_adag_right, M.comm, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h _))

/-- `a_j a†_l ψ = a†_l a_j ψ + δ_jl ψ`. -/
theorem a_adag (j l : κ) (ψ : D) :
    M.a j (M.adag l ψ) = M.adag l (M.a j ψ) + (if j = l then (1 : ℂ) else 0) • ψ := by
  rw [← M.comm_adag, add_sub_cancel]

/-- `‖a†_j ψ‖² = ‖a_j ψ‖² + ‖ψ‖²`. -/
theorem norm_sq_adag (j : κ) (ψ : D) : ‖M.adag j ψ‖ ^ 2 = ‖M.a j ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
  have h : ⟪M.adag j ψ, M.adag j ψ⟫_ℂ = ⟪M.a j ψ, M.a j ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
    rw [M.inner_adag, M.a_adag, ite_eq_left rfl, one_smul, inner_add_right, M.inner_adag_right]
  rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, h, map_add]

/-- A raising operator does not annihilate any vector. -/
theorem adag_ne_zero (j : κ) {ψ : D} (hψ : ψ ≠ 0) : M.adag j ψ ≠ 0 := by
  intro h
  have h1 := M.norm_sq_adag j ψ
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  have h2 : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.2 hψ) 2
  linarith [sq_nonneg ‖M.a j ψ‖]

/-! ### Coherent vectors -/

/-- A **coherent vector** with the amplitudes `f`: a common eigenvector `a_j ψ = f_j ψ`. -/
def IsCoherent (f : κ → ℂ) (ψ : D) : Prop := ∀ j, M.a j ψ = f j • ψ

variable {M}

/-- A word of lowering operators takes a coherent vector to the product of the amplitudes. -/
theorem IsCoherent.foldr_a {f : κ → ℂ} {ψ : D} (h : M.IsCoherent f ψ) (l : List κ) :
    l.foldr (fun j x => M.a j x) ψ = (l.map f).prod • ψ := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons, ih, map_smul, h j, smul_smul, List.map_cons, List.prod_cons, mul_comm]

/-- The adjoint of a word of lowering operators is the reversed word of raising operators. -/
theorem inner_foldr_a
    (l : List κ) (φ ψ : D) :
    ⟪l.foldr (fun j x => M.a j x) φ, ψ⟫_ℂ = ⟪φ, l.reverse.foldr (fun j x => M.adag j x) ψ⟫_ℂ := by
  induction l generalizing ψ with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons, M.inner_a, ih, List.reverse_cons, List.foldr_append]
    rfl

/-- **Mean values of normally ordered products** in a coherent vector: every lowering operator is
replaced by its amplitude and every raising operator by the conjugate amplitude,
`⟨ψ, a†_{l₁} ⋯ a_{m₁} ⋯ ψ⟩ = ∏ f̄_l ∏ f_m ‖ψ‖²`. -/
theorem inner_words {f : κ → ℂ} {ψ : D} (h : M.IsCoherent f ψ) (l m : List κ) :
    ⟪ψ, l.reverse.foldr (fun j x => M.adag j x) (m.foldr (fun j x => M.a j x) ψ)⟫_ℂ
      = conj (l.map f).prod * (m.map f).prod * (‖ψ‖ : ℂ) ^ 2 := by
  rw [← M.inner_foldr_a, h.foldr_a, h.foldr_a, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  exact (mul_assoc _ _ _).symm

/-! ### The Hamiltonian with a linear coupling -/

variable (M) [Fintype κ]

/-- The Hamiltonian `∑ ω_j a†_j a_j + ∑ (ḡ_j a_j + g_j a†_j)`. -/
noncomputable def linearHamiltonian (ω : κ → ℝ) (g : κ → ℂ) : D →ₗ[ℂ] D :=
  ∑ j, (ω j : ℂ) • (M.adag j ∘ₗ M.a j) + ∑ j, (conj (g j) • M.a j + g j • M.adag j)

/-- The values of the Hamiltonian. -/
theorem linearHamiltonian_apply (ω : κ → ℝ) (g : κ → ℂ) (ψ : D) :
    M.linearHamiltonian ω g ψ
      = ∑ j, (ω j : ℂ) • M.adag j (M.a j ψ)
        + ∑ j, (conj (g j) • M.a j ψ + g j • M.adag j ψ) := by
  simp [linearHamiltonian]

/-- **The energy of a vector**: `∑ ω_j ‖a_j ψ‖² + 2 Re ∑ ḡ_j ⟨ψ, a_j ψ⟩`. -/
theorem inner_linearHamiltonian (ω : κ → ℝ) (g : κ → ℂ) (ψ : D) :
    ⟪ψ, M.linearHamiltonian ω g ψ⟫_ℂ
      = ((∑ j, ω j * ‖M.a j ψ‖ ^ 2 + 2 * ∑ j, (conj (g j) * ⟪ψ, M.a j ψ⟫_ℂ).re : ℝ) : ℂ) := by
  have h1 : ∀ j, ⟪ψ, (ω j : ℂ) • M.adag j (M.a j ψ)⟫_ℂ = ((ω j * ‖M.a j ψ‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [inner_smul_right, M.inner_adag_right, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  have h2 : ∀ j, ⟪ψ, conj (g j) • M.a j ψ + g j • M.adag j ψ⟫_ℂ
      = ((2 * (conj (g j) * ⟪ψ, M.a j ψ⟫_ℂ).re : ℝ) : ℂ) := by
    intro j
    have h : g j * ⟪ψ, M.adag j ψ⟫_ℂ = conj (conj (g j) * ⟪ψ, M.a j ψ⟫_ℂ) := by
      rw [map_mul, Complex.conj_conj, inner_conj_symm, M.inner_adag_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, h, Complex.add_conj]
  rw [linearHamiltonian_apply, inner_add_right, inner_sum, inner_sum,
    Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_congr rfl fun j _ => h2 j]
  rw [Complex.ofReal_add, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum]

/-! ### The displacement -/

omit [Fintype κ] in
/-- The **displaced modes** `b_j = a_j + h_j`: again a system of modes. -/
def displace (h : κ → ℂ) : BosonModes κ D where
  a j := M.a j + h j • LinearMap.id
  adag j := M.adag j + conj (h j) • LinearMap.id
  inner_adag j φ ψ := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_conj,
      M.inner_adag]
  comm_adag j l ψ := by
    rw [← M.comm_adag j l ψ]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_add,
      map_smul]
    module
  comm j l ψ := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_add,
      map_smul, M.comm j l]
    module

omit [Fintype κ] in
theorem displace_a (h : κ → ℂ) (j : κ) (ψ : D) : (M.displace h).a j ψ = M.a j ψ + h j • ψ := rfl

omit [Fintype κ] in
theorem displace_adag (h : κ → ℂ) (j : κ) (ψ : D) :
    (M.displace h).adag j ψ = M.adag j ψ + conj (h j) • ψ := rfl

omit [Fintype κ] in
/-- The vectors annihilated by all `b_j = a_j + h_j` are the coherent vectors with `-h`. -/
theorem isCoherent_neg_iff (h : κ → ℂ) (ψ : D) :
    M.IsCoherent (-h) ψ ↔ ∀ j, (M.displace h).a j ψ = 0 := by
  refine forall_congr' fun j => ?_
  rw [displace_a, Pi.neg_apply, neg_smul, add_eq_zero_iff_eq_neg]

variable {ω : κ → ℝ} {g : κ → ℂ}

/-- **The displacement removes the coupling**:
`∑ ω a†a + ∑ (ḡ a + g a†) = ∑ ω b†b - Δ` with `b = a + g/ω`. -/
theorem linearHamiltonian_eq_displace (hω : ∀ j, ω j ≠ 0) (ψ : D) :
    M.linearHamiltonian ω g ψ
      = (M.displace fun j => g j / ω j).linearHamiltonian ω 0 ψ
        - (relaxationEnergy ω g : ℂ) • ψ := by
  have h : ∀ j, (ω j : ℂ) • (M.displace fun j => g j / ω j).adag j
        ((M.displace fun j => g j / ω j).a j ψ)
      = (ω j : ℂ) • M.adag j (M.a j ψ) + (conj (g j) • M.a j ψ + g j • M.adag j ψ)
        + ((‖g j‖ ^ 2 / ω j : ℝ) : ℂ) • ψ := by
    intro j
    have hw : (ω j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hω j)
    have hg : ((‖g j‖ ^ 2 / ω j : ℝ) : ℂ) = conj (g j) * g j / ω j := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    simp only [displace_a, displace_adag, map_add, map_smul, map_div₀, Complex.conj_ofReal, hg]
    match_scalars <;> field_simp
  rw [linearHamiltonian_apply, linearHamiltonian_apply]
  simp only [Pi.zero_apply, map_zero, zero_smul, add_zero, Finset.sum_const_zero]
  simp only [h, Finset.sum_add_distrib, relaxationEnergy, Complex.ofReal_sum, Finset.sum_smul]
  abel

/-- The energy is `∑ ω_j ‖b_j ψ‖² - Δ ‖ψ‖²`. -/
theorem re_inner_linearHamiltonian_eq (hω : ∀ j, ω j ≠ 0) (ψ : D) :
    (⟪ψ, M.linearHamiltonian ω g ψ⟫_ℂ).re
      = ∑ j, ω j * ‖(M.displace fun j => g j / ω j).a j ψ‖ ^ 2
        - relaxationEnergy ω g * ‖ψ‖ ^ 2 := by
  rw [M.linearHamiltonian_eq_displace hω, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_linearHamiltonian]
  simp only [Pi.zero_apply, map_zero, zero_mul, Complex.zero_re, Finset.sum_const_zero, mul_zero,
    add_zero, Complex.sub_re]
  have h : ((‖ψ‖ : ℂ) ^ 2) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by norm_cast
  rw [Complex.ofReal_re, RCLike.ofReal_eq_complex_ofReal, h,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The lowest energy** is at least `-Δ`. -/
theorem neg_relaxationEnergy_le (hω : ∀ j, 0 < ω j) (ψ : D) :
    -relaxationEnergy ω g * ‖ψ‖ ^ 2 ≤ (⟪ψ, M.linearHamiltonian ω g ψ⟫_ℂ).re := by
  rw [M.re_inner_linearHamiltonian_eq fun j => (hω j).ne']
  have h : 0 ≤ ∑ j, ω j * ‖(M.displace fun j => g j / ω j).a j ψ‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hω j).le (sq_nonneg _)
  linarith

/-- **The bound `-Δ` is attained exactly by the coherent vectors** with the amplitudes
`-g_j/ω_j`. -/
theorem energy_eq_iff (hω : ∀ j, 0 < ω j) (ψ : D) :
    (⟪ψ, M.linearHamiltonian ω g ψ⟫_ℂ).re = -relaxationEnergy ω g * ‖ψ‖ ^ 2
      ↔ M.IsCoherent (-fun j => g j / ω j) ψ := by
  rw [M.re_inner_linearHamiltonian_eq fun j => (hω j).ne', isCoherent_neg_iff, neg_mul,
    sub_eq_neg_self,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hω j).le (sq_nonneg _)]
  simp [(hω _).ne']

/-- A coherent vector with the amplitudes `-g_j/ω_j` is an eigenvector with the energy `-Δ`. -/
theorem linearHamiltonian_coherent (hω : ∀ j, ω j ≠ 0) {ψ : D}
    (h : M.IsCoherent (-fun j => g j / ω j) ψ) :
    M.linearHamiltonian ω g ψ = (-relaxationEnergy ω g : ℂ) • ψ := by
  rw [isCoherent_neg_iff] at h
  rw [M.linearHamiltonian_eq_displace hω, linearHamiltonian_apply]
  simp [h]

/-- `[∑ ω a†a, a†_l] = ω_l a†_l`. -/
theorem linearHamiltonian_zero_adag (l : κ) (ψ : D) :
    M.linearHamiltonian ω 0 (M.adag l ψ)
      = M.adag l (M.linearHamiltonian ω 0 ψ) + (ω l : ℂ) • M.adag l ψ := by
  have h : ∀ j, (ω j : ℂ) • M.adag j (M.a j (M.adag l ψ))
      = M.adag l ((ω j : ℂ) • M.adag j (M.a j ψ))
        + (if j = l then (ω l : ℂ) • M.adag l ψ else 0) := by
    intro j
    rw [M.a_adag, map_add, map_smul (M.adag j), M.adag_comm j l, map_smul (M.adag l)]
    split_ifs with hj
    · rw [hj, one_smul, smul_add]
    · simp
  simp only [linearHamiltonian_apply, Pi.zero_apply, map_zero, zero_smul, add_zero,
    Finset.sum_const_zero, h, Finset.sum_add_distrib, map_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **The excited states**: raising operators of the displaced modes, applied to a ground state,
give eigenvectors with the energies `-Δ + ∑ ω_j n_j`, where `n_j` is the number of times that the
mode `j` occurs in the word `l`. -/
theorem linearHamiltonian_raise (hω : ∀ j, ω j ≠ 0) {ψ : D}
    (h : M.IsCoherent (-fun j => g j / ω j) ψ) (l : List κ) :
    M.linearHamiltonian ω g (l.foldr (fun j x => (M.displace fun j => g j / ω j).adag j x) ψ)
      = (((l.map ω).sum - relaxationEnergy ω g : ℝ) : ℂ)
        • l.foldr (fun j x => (M.displace fun j => g j / ω j).adag j x) ψ := by
  set N := M.displace fun j => g j / ω j with hN
  have key : N.linearHamiltonian ω 0 (l.foldr (fun j x => N.adag j x) ψ)
      = ((l.map ω).sum : ℂ) • l.foldr (fun j x => N.adag j x) ψ := by
    induction l with
    | nil =>
      rw [isCoherent_neg_iff, ← hN] at h
      simp [linearHamiltonian_apply, h]
    | cons j l ih =>
      rw [List.foldr_cons, N.linearHamiltonian_zero_adag, ih, map_smul, List.map_cons,
        List.sum_cons, Complex.ofReal_add, add_smul, add_comm]
  rw [M.linearHamiltonian_eq_displace hω, ← hN, key, Complex.ofReal_sub, sub_smul]

omit [Fintype κ] in
/-- The excited states are not zero. -/
theorem foldr_adag_ne_zero {ψ : D} (hψ : ψ ≠ 0) (l : List κ) :
    l.foldr (fun j x => M.adag j x) ψ ≠ 0 := by
  induction l with
  | nil => exact hψ
  | cons j l ih => exact M.adag_ne_zero j ih

end BosonModes

end PhysicsMath.CondensedMatter.ElectronPhonon
