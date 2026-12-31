module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.HubbardModel.EtaPairing
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.Pairs
public import PhysicsMath.QuantumMechanics.AngularMomentum.Basic

/-!
# The quasispin of nucleons in one shell

`Ω` pairs of states `m`, `m̄` have the same energy, and the pairing force acts between nucleons in
the time-reversed states of a pair,

`H = -G S₊ S₋`, `S₊ = ∑_m a†_m a†_m̄`.

`S₊`, `S₋ = S₊†` and `S_z = (N - Ω)/2` satisfy the algebra of an angular momentum (Kerman).

The fermion operators are those of the Hubbard model: the mode `(m, ↑)` is the state `m` and
`(m, ↓)` the state `m̄`. The operator `S₊` is Yang's `η†` with all signs equal, and the
Hamiltonian is that of Bardeen, Cooper and Schrieffer with equal one-particle energies.

## Physical assumptions
- Nucleons are fermions: canonical anticommutation relations.
- **Input that describes a model**: one shell of `Ω` pairs of degenerate states and the pairing
  Hamiltonian `-G S₊ S₋`.

## Main definitions
- `pairRaise Ω`, `pairSz Ω`, `pairingHamiltonian Ω G`, `HasNucleonNumber`, `pairQuasispin Ω`

## Main results
- `pairRaise_commutator`, `pairSz_commutator`: the algebra of the angular momentum
- `pairingHamiltonian_eq_bcs`

## References
- A. K. Kerman, *Pairing forces and nuclear collective motion*, Ann. Phys. **12**, 300 (1961),
  doi 10.1016/0003-4916(61)90008-2
-/

@[expose] public section

open Matrix Finset PhysicsMath.CondensedMatter.HubbardModel
  PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
  PhysicsMath.CondensedMatter
  PhysicsMath.QuantumMechanics.AngularMomentum

namespace PhysicsMath.NuclearPhysics

variable {Ω n ν : ℕ} {G : ℝ} {ψ : ModeSet Ω → ℂ}

/-! ### The operators -/

/-- `S₊ = ∑_m a†_m a†_m̄`, which creates a pair. -/
def pairRaise (Ω : ℕ) : HubbardOp Ω := etaCreate fun _ => 1

/-- `S_z = (N - Ω)/2`, diagonal in the basis of the occupied states. -/
noncomputable def pairSz (Ω : ℕ) : HubbardOp Ω :=
  diagonal fun S => ((S.card : ℂ) - Ω) / 2

/-- The **pairing Hamiltonian** `-G S₊ S₋`. -/
noncomputable def pairingHamiltonian (Ω : ℕ) (G : ℝ) : HubbardOp Ω :=
  (-G : ℂ) • (pairRaise Ω * (pairRaise Ω)ᴴ)

/-- The state `ψ` consists of basis states with `n` nucleons. -/
def HasNucleonNumber (ψ : ModeSet Ω → ℂ) (n : ℕ) : Prop := ∀ S, ψ S ≠ 0 → S.card = n

/-- `S₊` is the sum of the pairs. -/
theorem pairRaise_eq_sum : pairRaise Ω = ∑ x, pairCreate x := by
  simp [pairRaise, etaCreate]

private theorem sum_density : ∑ p, density p = diagonal fun S : ModeSet Ω => (S.card : ℂ) := by
  have h : ∀ S : ModeSet Ω, (S.card : ℂ) = ∑ p, if mode p ∈ S then (1 : ℂ) else 0 := by
    intro S
    rw [Equiv.sum_comp finProdFinEquiv fun j => if j ∈ S then (1 : ℂ) else 0, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
  ext S T
  rw [Matrix.sum_apply]
  simp only [density_eq_diagonal, diagonal_apply]
  split_ifs with hST
  · exact (h S).symm
  · exact sum_const_zero

private theorem star_pairOp_eq_pairCreate (x : Fin Ω) :
    star (Superconductivity.BCS.pairOp x) = pairCreate x := by
  rw [Superconductivity.BCS.pairOp, star_mul]
  rfl

/-- Pairs at different places commute, and at the same place `[b†, b] = n_m + n_m̄ - 1`. -/
private theorem pairCreate_commutator (x y : Fin Ω) :
    pairCreate x * (pairCreate y)ᴴ - (pairCreate y)ᴴ * pairCreate x
      = if x = y then density (x, 0) + density (x, 1) - 1 else 0 := by
  rw [← star_pairOp_eq_pairCreate, ← star_pairOp_eq_pairCreate, ← star_eq_conjTranspose,
    star_star, ← neg_sub, Superconductivity.BCS.pairOp_commutator]
  rcases eq_or_ne x y with rfl | h
  · rw [ite_eq_left rfl, ite_eq_left rfl, neg_sub]
    rfl
  · rw [ite_eq_right h.symm, ite_eq_right h, neg_zero]

/-- The pairing force is the reduced Hamiltonian of Bardeen, Cooper and Schrieffer with all
one-particle energies equal. -/
theorem pairingHamiltonian_eq_bcs :
    pairingHamiltonian Ω G = Superconductivity.BCS.pairingHamiltonian (fun _ => 0) G := by
  have h : star (Superconductivity.BCS.totalPairOp Ω) = pairRaise Ω := by
    rw [Superconductivity.BCS.totalPairOp, star_sum, pairRaise_eq_sum]
    exact sum_congr rfl fun x _ => star_pairOp_eq_pairCreate x
  have hk : Superconductivity.BCS.kineticHamiltonian (fun _ : Fin Ω => (0 : ℝ)) = 0 := by
    simp [Superconductivity.BCS.kineticHamiltonian]
  rw [pairingHamiltonian, Superconductivity.BCS.pairingHamiltonian, hk, zero_sub, ← neg_smul, ← h,
    ← star_eq_conjTranspose, star_star]

/-- **`[S₊, S₋] = 2 S_z`.** -/
theorem pairRaise_commutator :
    pairRaise Ω * (pairRaise Ω)ᴴ - (pairRaise Ω)ᴴ * pairRaise Ω = (2 : ℂ) • pairSz Ω := by
  have h : pairRaise Ω * (pairRaise Ω)ᴴ - (pairRaise Ω)ᴴ * pairRaise Ω
      = ∑ x, ∑ y, (pairCreate x * (pairCreate y)ᴴ - (pairCreate y)ᴴ * pairCreate x) := by
    rw [pairRaise_eq_sum, conjTranspose_sum, sum_mul_sum, sum_mul_sum]
    simp only [sum_sub_distrib]
    rw [sum_comm (f := fun y x => (pairCreate y)ᴴ * pairCreate x)]
  rw [h]
  simp only [pairCreate_commutator, sum_ite_eq, mem_univ, ite_true, sum_sub_distrib]
  have h2 : ∑ x : Fin Ω, (density (x, 0) + density (x, 1))
      = diagonal fun S : ModeSet Ω => (S.card : ℂ) := by
    rw [← sum_density, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => (Fin.sum_univ_two fun σ => density (x, σ)).symm
  rw [h2, sum_const, card_univ, Fintype.card_fin, pairSz, ← diagonal_smul]
  have h3 : (Ω • 1 : HubbardOp Ω) = diagonal fun _ => (Ω : ℂ) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext _
    simp
  rw [h3, diagonal_sub]
  congr 1
  funext S
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **`[S_z, S₊] = S₊`.** -/
theorem pairSz_commutator :
    pairSz Ω * pairRaise Ω - pairRaise Ω * pairSz Ω = pairRaise Ω := by
  set N : HubbardOp Ω := ∑ p, density p with hN
  have h1 : ∀ q : Fin Ω × Fin 2, N * (electron q)ᴴ - (electron q)ᴴ * N = (electron q)ᴴ := by
    intro q
    have h : ∀ p, density p * (electron q)ᴴ - (electron q)ᴴ * density p
        = if p = q then (electron p)ᴴ else 0 := fun p =>
      isAnticommuting_electron.bilinear_commutator_create p p q
    rw [hN, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
    simp only [h, sum_ite_eq', mem_univ, ite_true]
  have h2 : N * pairRaise Ω - pairRaise Ω * N = (2 : ℂ) • pairRaise Ω := by
    rw [pairRaise_eq_sum, mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun x _ => ?_
    have e : N * pairCreate x - pairCreate x * N
        = (N * (electron (x, 0))ᴴ - (electron (x, 0))ᴴ * N) * (electron (x, 1))ᴴ
          + (electron (x, 0))ᴴ * (N * (electron (x, 1))ᴴ - (electron (x, 1))ᴴ * N) := by
      rw [pairCreate]
      noncomm_ring
    rw [e, h1, h1, two_smul, pairCreate]
  have h3 : pairSz Ω = (2 : ℂ)⁻¹ • N - ((Ω : ℂ) / 2) • 1 := by
    rw [hN, sum_density, pairSz, ← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    congr 1
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  rw [h3, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right, ← smul_sub, h2,
    smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]

/-! ### The angular momentum -/

private theorem conjTranspose_pairSz : (pairSz Ω)ᴴ = pairSz Ω := by
  rw [pairSz, diagonal_conjTranspose]
  congr 1
  funext S
  simp

private theorem pairSz_commutator_lower :
    pairSz Ω * (pairRaise Ω)ᴴ - (pairRaise Ω)ᴴ * pairSz Ω = -(pairRaise Ω)ᴴ := by
  have h := congrArg conjTranspose (pairSz_commutator (Ω := Ω))
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_pairSz] at h
  rw [← neg_sub, h]

/-- The components `S_x`, `S_y`, `S_z` of the quasispin. -/
noncomputable def quasispinMatrix (Ω : ℕ) : Fin 3 → HubbardOp Ω :=
  ![(2 : ℂ)⁻¹ • (pairRaise Ω + (pairRaise Ω)ᴴ),
    (-Complex.I / 2) • (pairRaise Ω - (pairRaise Ω)ᴴ), pairSz Ω]

private theorem isHermitian_quasispinMatrix (k : Fin 3) : (quasispinMatrix Ω k)ᴴ
    = quasispinMatrix Ω k := by
  fin_cases k
  · simp [quasispinMatrix, conjTranspose_smul, add_comm]
  · have e : star (-Complex.I / 2) = Complex.I / 2 := by
      rw [Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    simp only [quasispinMatrix, Matrix.cons_val, Fin.reduceFinMk, conjTranspose_smul,
      conjTranspose_sub,
      conjTranspose_conjTranspose, e]
    module
  · exact conjTranspose_pairSz

/-- The operator of a matrix on the Hilbert space of the Fock states. -/
noncomputable abbrev fockOperator (Ω : ℕ) :=
  toEuclideanCLM (n := ModeSet Ω) (𝕜 := ℂ)

/-- **The quasispin** of the shell as an angular momentum with `ħ = 1` (Kerman). -/
noncomputable def pairQuasispin (Ω : ℕ) : Triple 1 (EuclideanSpace ℂ (ModeSet Ω)) where
  obs k := ⟨fockOperator Ω (quasispinMatrix Ω k), by
    rw [selfAdjoint.mem_iff, ← map_star, star_eq_conjTranspose, isHermitian_quasispinMatrix]⟩
  hbar_pos := one_pos
  comm₁₂ := by
    change ⁅fockOperator Ω _, fockOperator Ω _⁆ = (Complex.I * (1 : ℝ)) • fockOperator Ω _
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    have e : quasispinMatrix Ω 0 * quasispinMatrix Ω 1 - quasispinMatrix Ω 1 * quasispinMatrix Ω 0
        = (Complex.I / 2) • (pairRaise Ω * (pairRaise Ω)ᴴ - (pairRaise Ω)ᴴ * pairRaise Ω) := by
      simp only [quasispinMatrix, Matrix.cons_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      module
    rw [e, pairRaise_commutator, smul_smul]
    simp [quasispinMatrix]
  comm₂₃ := by
    change ⁅fockOperator Ω _, fockOperator Ω _⁆ = (Complex.I * (1 : ℝ)) • fockOperator Ω _
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    have e : quasispinMatrix Ω 1 * quasispinMatrix Ω 2 - quasispinMatrix Ω 2 * quasispinMatrix Ω 1
        = (-Complex.I / 2) • ((pairRaise Ω * pairSz Ω - pairSz Ω * pairRaise Ω)
          - ((pairRaise Ω)ᴴ * pairSz Ω - pairSz Ω * (pairRaise Ω)ᴴ)) := by
      simp only [quasispinMatrix, Matrix.cons_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.mul_sub]
      module
    rw [e, ← neg_sub (pairSz Ω * pairRaise Ω), pairSz_commutator,
      ← neg_sub (pairSz Ω * (pairRaise Ω)ᴴ), pairSz_commutator_lower]
    simp only [quasispinMatrix, Matrix.cons_val, Complex.ofReal_one, mul_one]
    module
  comm₃₁ := by
    change ⁅fockOperator Ω _, fockOperator Ω _⁆ = (Complex.I * (1 : ℝ)) • fockOperator Ω _
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
    congr 1
    have e : quasispinMatrix Ω 2 * quasispinMatrix Ω 0 - quasispinMatrix Ω 0 * quasispinMatrix Ω 2
        = (2 : ℂ)⁻¹ • ((pairSz Ω * pairRaise Ω - pairRaise Ω * pairSz Ω)
          + (pairSz Ω * (pairRaise Ω)ᴴ - (pairRaise Ω)ᴴ * pairSz Ω)) := by
      simp only [quasispinMatrix, Matrix.cons_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
        Matrix.mul_add]
      module
    rw [e, pairSz_commutator, pairSz_commutator_lower]
    simp only [quasispinMatrix, Matrix.cons_val, Complex.ofReal_one, mul_one, smul_smul]
    have h : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg, one_div]
    rw [h]
    module

/-- `J₊` of the quasispin is `S₊`. -/
theorem pairQuasispin_raise : (pairQuasispin Ω).raise = fockOperator Ω (pairRaise Ω) := by
  change fockOperator Ω (quasispinMatrix Ω 0) + Complex.I • fockOperator Ω (quasispinMatrix Ω 1) = _
  rw [← map_smul, ← map_add]
  congr 1
  have h : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg, one_div]
  simp only [quasispinMatrix, Matrix.cons_val, smul_smul, h]
  module

/-- `J₋` of the quasispin is `S₋`. -/
theorem pairQuasispin_lower : (pairQuasispin Ω).lower = fockOperator Ω (pairRaise Ω)ᴴ := by
  change fockOperator Ω (quasispinMatrix Ω 0) - Complex.I • fockOperator Ω (quasispinMatrix Ω 1) = _
  rw [← map_smul, ← map_sub]
  congr 1
  have h : Complex.I * (-Complex.I / 2) = (2 : ℂ)⁻¹ := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg, one_div]
  simp only [quasispinMatrix, Matrix.cons_val, smul_smul, h]
  module

theorem pairQuasispin_third (f : ModeSet Ω → ℂ) :
    (pairQuasispin Ω).J 2 (WithLp.toLp 2 f) = WithLp.toLp 2 (pairSz Ω *ᵥ f) :=
  toEuclideanCLM_toLp _ _

/-- A state with `n` nucleons is an eigenstate of `S_z`. -/
theorem pairSz_mulVec_eq (h : HasNucleonNumber ψ n) :
    pairSz Ω *ᵥ ψ = (((n : ℝ) - Ω) / 2 : ℂ) • ψ := by
  funext S
  rw [pairSz, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne (ψ S) 0 with h0 | h0
  · rw [h0, mul_zero, mul_zero]
  · rw [h S h0]
    norm_cast

/-- `J² = S₊S₋ + S_z² - S_z` on the Fock states. -/
theorem pairQuasispin_sq (f : ModeSet Ω → ℂ) :
    (pairQuasispin Ω).sq (WithLp.toLp 2 f)
      = WithLp.toLp 2 ((pairRaise Ω * (pairRaise Ω)ᴴ) *ᵥ f
        + pairSz Ω *ᵥ (pairSz Ω *ᵥ f) - pairSz Ω *ᵥ f) := by
  have h := (pairQuasispin Ω).raise_mul_lower
  have h2 : (pairQuasispin Ω).sq = (pairQuasispin Ω).raise * (pairQuasispin Ω).lower
      + (pairQuasispin Ω).J 2 * (pairQuasispin Ω).J 2 - (pairQuasispin Ω).J 2 := by
    rw [h, Complex.ofReal_one, one_smul]
    abel
  rw [h2, pairQuasispin_raise, pairQuasispin_lower, sub_apply, add_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, toEuclideanCLM_toLp, toEuclideanCLM_toLp, pairQuasispin_third,
    pairQuasispin_third,
    ← mulVec_mulVec]
  rfl

end PhysicsMath.NuclearPhysics
