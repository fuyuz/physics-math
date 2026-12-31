module

public import PhysicsMath.CondensedMatter.ToricCode.Pauli

/-!
# Kitaev's honeycomb model: the lattice and the Hamiltonian

A spin `½` at every site of a honeycomb lattice with `L₁ × L₂` cells on a torus. The cell `v` has
the sites `(v, 0)` and `(v, 1)`. There are three kinds `γ = x, y, z` (here `0, 1, 2`) of links: the
link of the kind `γ` in the cell `v` joins `(v, 0)` and `(v + d_γ, 1)` with `d_x = (1, 0)`,
`d_y = (0, 1)`, `d_z = (0, 0)`. Along a link of the kind `γ` only the components `σ^γ` interact,

`H = - ∑_γ J_γ ∑_v σ^γ_(v,0) σ^γ_(v + d_γ, 1)`.

The Pauli matrices are those of `ToricCode/Pauli`: `σˣ = X`, `σʸ = i X Z`, `σᶻ = Z`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian is a model, an input that
describes the system.

## Main definitions
- `pauliSite γ j`: the Pauli matrix `σ^γ` at the site `j`
- `linkOp γ v`: `σ^γ_(v,0) σ^γ_(v + d_γ, 1)`
- `honeycombHamiltonian J`: the Hamiltonian

## Main results
- `pauliSite_comm`: two Pauli matrices anticommute exactly at the same site and different kinds
- `isHermitian_honeycombHamiltonian`

## Not covered
The flux with the lowest energy (Lieb's theorem), the projection on the physical states of all
sites and the parity of the fermions, braiding in a magnetic field, and whether a real material is
described by the model.

## References
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ToricCode

/-! ### Pauli matrices at a site -/

section Pauli

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The bit of `X` in `σ^γ`: `σˣ` and `σʸ` flip the spin. -/
def xBit : Fin 3 → ZMod 2 := ![1, 1, 0]

/-- The bit of `Z` in `σ^γ`: `σʸ` and `σᶻ` carry the sign of the spin. -/
def zBit : Fin 3 → ZMod 2 := ![0, 1, 1]

/-- The phase in `σ^γ`: `σʸ = i X Z`. -/
def pauliPhase : Fin 3 → ℂ := ![1, I, 1]

/-- The Pauli matrix `σ^γ` at the site `j`, `γ = 0, 1, 2` for `x, y, z`. -/
noncomputable def pauliSite (γ : Fin 3) (j : E) : QubitOp E :=
  pauliPhase γ • pauliOp (Pi.single j (xBit γ)) (Pi.single j (zBit γ))

/-- `σˣ_j = X_j`. -/
theorem pauliSite_zero (j : E) : pauliSite 0 j = xOp (Pi.single j 1) := by
  simp [pauliSite, pauliPhase, xBit, zBit, pauliOp]

/-- `σʸ_j = i X_j Z_j`. -/
theorem pauliSite_one (j : E) :
    pauliSite 1 j = I • (xOp (Pi.single j 1) * zOp (Pi.single j 1)) := by
  simp [pauliSite, pauliPhase, xBit, zBit, pauliOp]

/-- `σᶻ_j = Z_j`. -/
theorem pauliSite_two (j : E) : pauliSite 2 j = zOp (Pi.single j 1) := by
  simp [pauliSite, pauliPhase, xBit, zBit, pauliOp]

/-- The product of two strings of one site each. -/
theorem single_dotProduct_single (j k : E) (x z : ZMod 2) :
    Pi.single (M := fun _ => ZMod 2) j x ⬝ᵥ Pi.single k z = if j = k then x * z else 0 := by
  rw [single_dotProduct, Pi.single_apply]
  split_ifs <;> simp

/-- Two strings of Pauli matrices commute up to a sign. -/
theorem pauliOp_comm (a b a' b' : E → ZMod 2) :
    pauliOp a b * pauliOp a' b'
      = binSign (a' ⬝ᵥ b + a ⬝ᵥ b') • (pauliOp a' b' * pauliOp a b) := by
  rw [pauliOp_mul, pauliOp_mul, smul_smul, AddChar.map_add_eq_mul, mul_assoc, binSign_mul_self,
    mul_one, add_comm a', add_comm b']

/-- **Two Pauli matrices anticommute if they are at the same site and of different kinds, and
commute otherwise.** -/
theorem pauliSite_comm (γ α : Fin 3) (j k : E) :
    pauliSite γ j * pauliSite α k
      = (if j = k ∧ γ ≠ α then (-1 : ℂ) else 1) • (pauliSite α k * pauliSite γ j) := by
  have h : binSign (Pi.single (M := fun _ => ZMod 2) k (xBit α) ⬝ᵥ Pi.single j (zBit γ)
        + Pi.single j (xBit γ) ⬝ᵥ Pi.single k (zBit α))
      = if j = k ∧ γ ≠ α then (-1 : ℂ) else 1 := by
    rw [single_dotProduct_single, single_dotProduct_single]
    by_cases hjk : j = k
    · have key : ∀ γ α : Fin 3, xBit α * zBit γ + xBit γ * zBit α = if γ = α then 0 else 1 := by
        decide
      simp only [hjk, ite_true, true_and, key]
      split_ifs <;> simp_all
    · simp [hjk, Ne.symm hjk]
  rw [pauliSite, pauliSite, smul_mul_smul_comm, smul_mul_smul_comm, pauliOp_comm, h, smul_smul,
    smul_smul, mul_comm (pauliPhase γ), mul_comm (pauliPhase α * pauliPhase γ)]

/-- Pauli matrices at different sites commute. -/
theorem commute_pauliSite {j k : E} (h : j ≠ k) (γ α : Fin 3) :
    Commute (pauliSite γ j) (pauliSite α k) := by
  rw [commute_iff_eq, pauliSite_comm, ite_eq_right fun h' => h h'.1, one_smul]

/-- A Pauli matrix is Hermitian. -/
theorem isHermitian_pauliSite (γ : Fin 3) (j : E) : (pauliSite γ j).IsHermitian := by
  rw [IsHermitian]
  fin_cases γ
  · simp [pauliSite_zero]
  · simp only [Fin.mk_one, pauliSite_one, conjTranspose_smul, conjTranspose_mul,
      conjTranspose_xOp, conjTranspose_zOp, zOp_mul_xOp, star_def, conj_I]
    rw [single_dotProduct_single, ite_eq_left rfl, mul_one, binSign_one, smul_smul, neg_mul_neg,
      mul_one]
  · simp [pauliSite_two]

/-- A Pauli matrix squares to one. -/
theorem pauliSite_mul_self (γ : Fin 3) (j : E) : pauliSite γ j * pauliSite γ j = 1 := by
  have h : pauliPhase γ * pauliPhase γ * binSign (xBit γ * zBit γ) = 1 := by
    fin_cases γ <;> simp [pauliPhase, xBit, zBit]
  rw [pauliSite, smul_mul_smul_comm, pauliOp_mul, add_self_binary, add_self_binary,
    single_dotProduct_single, ite_eq_left rfl, smul_smul, h, one_smul, pauliOp, xOp_zero,
    zOp_zero, mul_one]

end Pauli

/-! ### The honeycomb lattice on a torus -/

/-- The cells of the torus. -/
abbrev Cell (L₁ L₂ : ℕ) := ZMod L₁ × ZMod L₂

/-- The sites: two in every cell. -/
abbrev Site (L₁ L₂ : ℕ) := Cell L₁ L₂ × Fin 2

variable {L₁ L₂ : ℕ}

/-- The offsets `d_γ`: the link of the kind `γ` joins `(v, 0)` and `(v + d_γ, 1)`. -/
def linkOffset : Fin 3 → Cell L₁ L₂ := ![(1, 0), (0, 1), (0, 0)]

variable [NeZero L₁] [NeZero L₂]

/-- The operator `σ^γ_(v,0) σ^γ_(v + d_γ, 1)` of a link. -/
noncomputable def linkOp (γ : Fin 3) (v : Cell L₁ L₂) : QubitOp (Site L₁ L₂) :=
  pauliSite γ (v, 0) * pauliSite γ (v + linkOffset γ, 1)

/-- **Kitaev's honeycomb model**, `H = - ∑_γ J_γ ∑_v σ^γ_(v,0) σ^γ_(v + d_γ, 1)`. -/
noncomputable def honeycombHamiltonian (J : Fin 3 → ℝ) : QubitOp (Site L₁ L₂) :=
  -∑ γ, (J γ : ℂ) • ∑ v, linkOp γ v

/-- A link operator is Hermitian. -/
theorem isHermitian_linkOp (γ : Fin 3) (v : Cell L₁ L₂) : (linkOp γ v).IsHermitian := by
  rw [IsHermitian, linkOp, conjTranspose_mul, (isHermitian_pauliSite _ _).eq,
    (isHermitian_pauliSite _ _).eq]
  exact (commute_pauliSite (by simp) γ γ).eq

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_honeycombHamiltonian (J : Fin 3 → ℝ) :
    (honeycombHamiltonian J : QubitOp (Site L₁ L₂)).IsHermitian := by
  rw [IsHermitian, honeycombHamiltonian, conjTranspose_neg, conjTranspose_sum]
  refine congrArg _ (sum_congr rfl fun γ _ => ?_)
  rw [conjTranspose_smul, conjTranspose_sum, star_def, conj_ofReal]
  exact congrArg _ (sum_congr rfl fun v _ => (isHermitian_linkOp γ v).eq)

end PhysicsMath.CondensedMatter.HoneycombModel
