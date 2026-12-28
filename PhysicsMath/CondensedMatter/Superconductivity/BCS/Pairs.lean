module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NoncommRing
public import PhysicsMath.CondensedMatter.TopologicalChains.Fermions
public import PhysicsMath.Mathematics.FermionPair

/-!
# Cooper pairs and the pairing Hamiltonian of Bardeen, Cooper and Schrieffer

Electrons in `n` pairs of one-particle states: the state `(k, ↑)` and its partner `(-k, ↓)`, which
is called `(k, ↓)` here. The operator `b k = c_{k↓} c_{k↑}` removes the pair `k` and `B = ∑ b k`.
The **reduced BCS Hamiltonian** is

`H = ∑ ξ_k (n_{k↑} + n_{k↓}) - G B* B`,

with the energies `ξ_k` of the one-particle states, measured from the chemical potential, and the
coupling `G`.

## Physical assumptions
- Electrons are fermions: their operators satisfy the canonical anticommutation relations (the
  operators of `TopologicalChains/Fermions.lean`).
- The Hamiltonian `H` is an input that describes the system; it is not derived and it is not a law.
  In particular **where the attraction `G > 0` comes from** (the exchange of phonons against the
  Coulomb repulsion) is not covered.
- Only pairs of **opposite momentum and spin** interact. The other parts of a two-body interaction
  are left out, and nothing here justifies that. There is no spatial variation.

## Main definitions
- `upOp`, `downOp`, `pairOp`, `totalPairOp`, `numberOp`
- `pairingHamiltonian ξ G`
- `phaseRotation θ`: the unitary `exp (iθN)` that rotates all electrons by the phase `e^{iθ}`

## Main results
- `pairOp_mul_self`: `b k² = 0`
- `commute_pairOp`, `commute_pairOp_star_pairOp`, `pairOp_commutator`: the commutation relations of
  the pairs; they are not bosons
- `isHermitian_pairingHamiltonian`, `commute_pairingHamiltonian_numberOp`
- `phaseRotation_conj_annihilate`, `phaseRotation_conj_pairOp`: electrons pick up `e^{-iθ}`, pairs
  `e^{-2iθ}`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n : ℕ}

/-- The many-body operators of `n` pairs of one-particle states, as matrices in the basis of the
occupied states. -/
abbrev FockOp (n : ℕ) := Matrix (Finset (Fin (n * 2))) (Finset (Fin (n * 2))) ℂ

/-- The one-particle state with momentum label `k` and spin `σ` (`0` is `↑`, `1` is `↓`). -/
def mode (k : Fin n) (σ : Fin 2) : Fin (n * 2) := finProdFinEquiv (k, σ)

theorem mode_inj {j k : Fin n} {σ τ : Fin 2} : mode j σ = mode k τ ↔ j = k ∧ σ = τ := by
  rw [mode, mode, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- A sum over all one-particle states is a sum over the pairs. -/
theorem sum_modes {M : Type*} [AddCommMonoid M] (f : Fin (n * 2) → M) :
    ∑ m, f m = ∑ k, (f (mode k 0) + f (mode k 1)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, mode]

/-- The annihilation operator `c_{k↑}`. -/
def upOp (k : Fin n) : FockOp n := annihilate (mode k 0)

/-- The annihilation operator of the partner state, `c_{-k↓}`. -/
def downOp (k : Fin n) : FockOp n := annihilate (mode k 1)

/-- The **pair annihilation operator** `b k = c_{k↓} c_{k↑}`. -/
def pairOp (k : Fin n) : FockOp n := downOp k * upOp k

/-- `B = ∑ b k`. -/
def totalPairOp (n : ℕ) : FockOp n := ∑ k, pairOp k

/-- The number of electrons in the pair of states `k`: `n_{k↑} + n_{k↓}`. -/
def occupation (k : Fin n) : FockOp n := star (upOp k) * upOp k + star (downOp k) * downOp k

/-- The **particle number** `N`. -/
def numberOp (n : ℕ) : FockOp n := ∑ k, occupation k

/-! ### Anticommutation relations -/

/-- The canonical anticommutation relations of `c_{k↑}` and `c_{k↓}`. -/
theorem isFermionPair (k : Fin n) : IsFermionPair (upOp k) (downOp k) := by
  have hself : ∀ m : Fin (n * 2), annihilate m * annihilate m = 0 := fun m => by
    have h := annihilate_anticomm m m
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  have hne : mode k 0 ≠ mode k 1 := by simp [mode_inj]
  refine ⟨hself _, hself _, annihilate_anticomm _ _, ?_, ?_, ?_⟩
  · simpa [upOp, downOp, star_eq_conjTranspose, hne] using
      annihilate_anticomm_create (mode k 0) (mode k 1)
  · simpa [upOp, star_eq_conjTranspose] using annihilate_anticomm_create (mode k 0) (mode k 0)
  · simpa [downOp, star_eq_conjTranspose] using annihilate_anticomm_create (mode k 1) (mode k 1)

/-- An operator that anticommutes with two operators commutes with their product. -/
private theorem commute_mul_of_anticomm {R : Type*} [Ring R] {a x y : R}
    (hx : a * x = -(x * a)) (hy : a * y = -(y * a)) : Commute a (x * y) := by
  unfold Commute SemiconjBy
  rw [← mul_assoc, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, mul_assoc]

private theorem anticomm_annihilate (l m : Fin (n * 2)) :
    (annihilate l : FockOp n) * annihilate m = -(annihilate m * annihilate l) :=
  eq_neg_of_add_eq_zero_left (annihilate_anticomm l m)

private theorem anticomm_annihilate_star {l m : Fin (n * 2)} (h : l ≠ m) :
    (annihilate l : FockOp n) * star (annihilate m)
      = -(star (annihilate m) * annihilate l) := by
  have := annihilate_anticomm_create l m
  rw [ite_eq_right h] at this
  exact eq_neg_of_add_eq_zero_left this

/-- Every annihilation operator commutes with every pair annihilation operator. -/
theorem commute_annihilate_pairOp (m : Fin (n * 2)) (k : Fin n) :
    Commute (annihilate m : FockOp n) (pairOp k) :=
  commute_mul_of_anticomm (anticomm_annihilate _ _) (anticomm_annihilate _ _)

/-- The annihilation operators of other states commute with the pair creation operator. -/
theorem commute_annihilate_star_pairOp {m : Fin (n * 2)} {k : Fin n}
    (h : ∀ σ, m ≠ mode k σ) : Commute (annihilate m : FockOp n) (star (pairOp k)) := by
  rw [pairOp, star_mul]
  exact commute_mul_of_anticomm (anticomm_annihilate_star (h 0)) (anticomm_annihilate_star (h 1))

/-- **`b k² = 0`**: a pair of states holds at most one pair. -/
theorem pairOp_mul_self (k : Fin n) : pairOp k * pairOp k = 0 := (isFermionPair k).pair_sq

/-- `b b* b = b`. -/
theorem pairOp_mul_star_mul (k : Fin n) : pairOp k * star (pairOp k) * pairOp k = pairOp k :=
  (isFermionPair k).pair_mul_star_mul

/-- Pair annihilation operators commute. -/
theorem commute_pairOp (j k : Fin n) : Commute (pairOp j) (pairOp k) :=
  (commute_annihilate_pairOp _ _).mul_left (commute_annihilate_pairOp _ _)

/-- Pairs of different momentum commute: `[b j, b k*] = 0` for `j ≠ k`. -/
theorem commute_pairOp_star_pairOp {j k : Fin n} (h : j ≠ k) :
    Commute (pairOp j) (star (pairOp k)) := by
  have hm : ∀ σ τ : Fin 2, mode j σ ≠ mode k τ := fun σ τ => by simp [mode_inj, h]
  exact (commute_annihilate_star_pairOp (hm 1)).mul_left (commute_annihilate_star_pairOp (hm 0))

/-- `b* b = n↑ n↓` and `b b* = (1 - n↑)(1 - n↓)` give `b* b - b b* = n↑ + n↓ - 1`. -/
theorem star_pairOp_commutator (k : Fin n) :
    star (pairOp k) * pairOp k - pairOp k * star (pairOp k) = occupation k - 1 := by
  have h := isFermionPair k
  rw [pairOp, occupation]
  generalize upOp k = a at h ⊢
  generalize downOp k = d at h ⊢
  have hstar : star d * star a + star a * star d = 0 := by
    have := congrArg star h.anticomm
    rwa [star_add, star_mul, star_mul, star_zero] at this
  have c1 : Commute a (star d * d) := commute_mul_of_anticomm
    (eq_neg_of_add_eq_zero_left h.anticomm_star) (eq_neg_of_add_eq_zero_left h.anticomm)
  have c2 : Commute (star a) (star d * d) := commute_mul_of_anticomm
    (eq_neg_of_add_eq_zero_right hstar) (eq_neg_of_add_eq_zero_right h.symm.anticomm_star)
  have c3 : Commute (star d) (star a * a) := commute_mul_of_anticomm
    (eq_neg_of_add_eq_zero_left hstar) (eq_neg_of_add_eq_zero_right h.anticomm_star)
  have c4 : Commute (star a * a) (star d * d) := c2.mul_left c1
  have h1 : star (d * a) * (d * a) = (star a * a) * (star d * d) := by
    rw [star_mul, mul_assoc, ← mul_assoc (star d), ← c1.eq, mul_assoc (star a)]
  have h2 : d * a * star (d * a) = (1 - star d * d) * (1 - star a * a) := by
    have hu : a * star a = 1 - star a * a := eq_sub_of_add_eq h.car_left
    have hv : d * star d = 1 - star d * d := eq_sub_of_add_eq h.car_right
    have c : Commute (1 - star a * a) (star d) := (Commute.one_left _).sub_left c3.symm
    rw [star_mul, mul_assoc, ← mul_assoc a, hu, c.eq, ← mul_assoc, hv]
  rw [h1, h2, c4.eq]
  noncomm_ring

/-- **The commutator of two pairs** `[b j, b k*] = δ_jk (1 - n↑ - n↓)`: it is not the one of
bosons. -/
theorem pairOp_commutator (j k : Fin n) :
    pairOp j * star (pairOp k) - star (pairOp k) * pairOp j
      = if j = k then 1 - occupation k else 0 := by
  split_ifs with h
  · rw [h, ← neg_sub, star_pairOp_commutator, neg_sub]
  · rw [(commute_pairOp_star_pairOp h).eq, sub_self]

/-! ### The phase of the electrons -/

/-- The number operator `c* c` of one state is diagonal in the occupation basis. -/
theorem star_annihilate_mul_annihilate (m : Fin (n * 2)) :
    star (annihilate m) * annihilate m
      = (diagonal fun S => if m ∈ S then 1 else 0 : FockOp n) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun f => funext fun S => ?_)
  rw [toLin'_apply', mulVecLin_apply, toLin'_apply', mulVecLin_apply, ← mulVec_mulVec,
    star_eq_conjTranspose, conjTranspose_annihilate_mulVec, mulVec_diagonal]
  split_ifs with h
  · have h' : m ∉ flipSite m S := by simp [mem_flipSite, h]
    have hs : jwSign m (flipSite m S) = jwSign m S := by
      rw [jwSign_flipSite, ite_eq_right (lt_irrefl m), one_mul]
    rw [annihilate_mulVec, ite_eq_right h', hs, flipSite_flipSite, ← mul_assoc, jwSign_mul_self]
  · rw [zero_mul]

/-- The number of electrons of the pair of states `k` in the basis state `S`. -/
def pairNumber (S : Finset (Fin (n * 2))) (k : Fin n) : ℝ :=
  (if mode k 0 ∈ S then 1 else 0) + (if mode k 1 ∈ S then 1 else 0)

theorem occupation_eq_diagonal (k : Fin n) :
    occupation k = diagonal fun S => (pairNumber S k : ℂ) := by
  rw [occupation, upOp, downOp, star_annihilate_mul_annihilate, star_annihilate_mul_annihilate,
    diagonal_add]
  congr 1
  funext S
  simp only [pairNumber, ofReal_add, apply_ite ofReal, ofReal_one, ofReal_zero]

/-- The number of particles is the number of occupied states of a basis state. -/
theorem numberOp_eq_diagonal (n : ℕ) : numberOp n = diagonal fun S => (S.card : ℂ) := by
  have hm := star_annihilate_mul_annihilate (n := n)
  have hsum : numberOp n = ∑ m : Fin (n * 2), star (annihilate m) * annihilate m := by
    simp only [sum_modes, numberOp, occupation, upOp, downOp]
  rw [hsum]
  simp only [hm]
  ext S T
  rw [Matrix.sum_apply]
  rcases eq_or_ne S T with rfl | h
  · simp only [diagonal_apply_eq]
    rw [Finset.sum_boole, Finset.filter_univ_mem]
  · simp only [diagonal_apply_ne _ h, Finset.sum_const_zero]

/-- The unitary `exp (iθN)` that multiplies the states of every electron by `e^{iθ}`. -/
noncomputable def phaseRotation (n : ℕ) (θ : ℝ) : FockOp n :=
  diagonal fun S => Complex.exp (((θ * S.card : ℝ) : ℂ) * I)

theorem star_phaseRotation (θ : ℝ) : star (phaseRotation n θ) = phaseRotation n (-θ) := by
  rw [star_eq_conjTranspose, phaseRotation, phaseRotation, diagonal_conjTranspose]
  congr 1
  funext S
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1
  push_cast
  ring

theorem phaseRotation_mem_unitary (θ : ℝ) : phaseRotation n θ ∈ unitary (FockOp n) := by
  have h : ∀ θ : ℝ, phaseRotation n (-θ) * phaseRotation n θ = 1 := by
    intro θ
    rw [phaseRotation, phaseRotation, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext S
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [Unitary.mem_iff, star_phaseRotation]
  refine ⟨h θ, ?_⟩
  have := h (-θ)
  rwa [neg_neg] at this

/-- **An electron picks up the phase**: `exp (iθN) c exp (-iθN) = e^{-iθ} c`. -/
theorem phaseRotation_conj_annihilate (θ : ℝ) (m : Fin (n * 2)) :
    phaseRotation n θ * annihilate m * star (phaseRotation n θ)
      = Complex.exp (-(θ * I)) • annihilate m := by
  rw [star_phaseRotation]
  ext S T
  rw [phaseRotation, phaseRotation, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : m ∉ S ∧ T = insert m S
  · have hT : T.card = S.card + 1 := by rw [h.2, Finset.card_insert_of_notMem h.1]
    rw [mul_right_comm, ← Complex.exp_add, hT]
    congr 2
    push_cast
    ring
  · have h0 : (annihilate m : FockOp n) S T = 0 := by rw [annihilate, of_apply, ite_eq_right h]
    rw [h0, mul_zero, zero_mul, mul_zero]

/-- Conjugation by a unitary of the rotation is multiplicative. -/
theorem phaseRotation_conj_mul (θ : ℝ) (X Y : FockOp n) :
    phaseRotation n θ * (X * Y) * star (phaseRotation n θ)
      = (phaseRotation n θ * X * star (phaseRotation n θ))
        * (phaseRotation n θ * Y * star (phaseRotation n θ)) := by
  have h := Unitary.star_mul_self_of_mem (phaseRotation_mem_unitary (n := n) θ)
  simp only [mul_assoc]
  rw [← mul_assoc (star (phaseRotation n θ)) (phaseRotation n θ), h, one_mul]

theorem phaseRotation_conj_star (θ : ℝ) (X : FockOp n) :
    phaseRotation n θ * star X * star (phaseRotation n θ)
      = star (phaseRotation n θ * X * star (phaseRotation n θ)) := by
  rw [star_mul, star_mul, star_star, mul_assoc]

/-- **A pair picks up twice the phase**: `exp (iθN) b exp (-iθN) = e^{-2iθ} b`. -/
theorem phaseRotation_conj_pairOp (θ : ℝ) (k : Fin n) :
    phaseRotation n θ * pairOp k * star (phaseRotation n θ)
      = Complex.exp (-(2 * θ * I)) • pairOp k := by
  rw [pairOp, phaseRotation_conj_mul, upOp, downOp, phaseRotation_conj_annihilate,
    phaseRotation_conj_annihilate, smul_mul_smul_comm, ← Complex.exp_add]
  congr 2
  ring

theorem phaseRotation_conj_occupation (θ : ℝ) (k : Fin n) :
    phaseRotation n θ * occupation k * star (phaseRotation n θ) = occupation k := by
  have h : ∀ m : Fin (n * 2),
      phaseRotation n θ * (star (annihilate m) * annihilate m) * star (phaseRotation n θ)
        = star (annihilate m) * annihilate m := by
    intro m
    rw [phaseRotation_conj_mul, phaseRotation_conj_star, phaseRotation_conj_annihilate,
      star_smul, smul_mul_smul_comm, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
      map_neg, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg, add_neg_cancel, Complex.exp_zero,
      one_smul]
  rw [occupation, upOp, downOp, mul_add, add_mul, h, h]

/-! ### The Hamiltonian -/

/-- The kinetic energy `∑ ξ_k (n_{k↑} + n_{k↓})`. -/
def kineticHamiltonian (ξ : Fin n → ℝ) : FockOp n := ∑ k, (ξ k : ℂ) • occupation k

/-- The **reduced BCS Hamiltonian** `∑ ξ_k (n_{k↑} + n_{k↓}) - G B* B`. -/
def pairingHamiltonian (ξ : Fin n → ℝ) (G : ℝ) : FockOp n :=
  kineticHamiltonian ξ - (G : ℂ) • (star (totalPairOp n) * totalPairOp n)

theorem star_occupation (k : Fin n) : star (occupation k) = occupation k := by
  simp only [occupation, star_add, star_mul, star_star]

theorem star_kineticHamiltonian (ξ : Fin n → ℝ) :
    star (kineticHamiltonian ξ) = kineticHamiltonian ξ := by
  simp only [kineticHamiltonian, star_sum, star_smul, star_occupation, Complex.star_def,
    conj_ofReal]

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_pairingHamiltonian (ξ : Fin n → ℝ) (G : ℝ) :
    (pairingHamiltonian ξ G).IsHermitian := by
  refine IsSelfAdjoint.sub (star_kineticHamiltonian ξ) ?_
  exact IsSelfAdjoint.smul (conj_ofReal G) (IsSelfAdjoint.star_mul_self _)

theorem phaseRotation_conj_kineticHamiltonian (θ : ℝ) (ξ : Fin n → ℝ) :
    phaseRotation n θ * kineticHamiltonian ξ * star (phaseRotation n θ)
      = kineticHamiltonian ξ := by
  simp only [kineticHamiltonian, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    phaseRotation_conj_occupation]

theorem phaseRotation_conj_totalPairOp (θ : ℝ) :
    phaseRotation n θ * totalPairOp n * star (phaseRotation n θ)
      = Complex.exp (-(2 * θ * I)) • totalPairOp n := by
  simp only [totalPairOp, Finset.mul_sum, Finset.sum_mul, phaseRotation_conj_pairOp,
    Finset.smul_sum]

/-- The Hamiltonian does not change if all electrons are rotated by the same phase. -/
theorem phaseRotation_conj_pairingHamiltonian (θ : ℝ) (ξ : Fin n → ℝ) (G : ℝ) :
    phaseRotation n θ * pairingHamiltonian ξ G * star (phaseRotation n θ)
      = pairingHamiltonian ξ G := by
  rw [pairingHamiltonian, mul_sub, sub_mul, phaseRotation_conj_kineticHamiltonian,
    mul_smul_comm, smul_mul_assoc, phaseRotation_conj_mul, phaseRotation_conj_star,
    phaseRotation_conj_totalPairOp, star_smul, smul_mul_smul_comm, Complex.star_def,
    ← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (-(2 * θ * I)) + -(2 * θ * I) = 0 := by
    rw [map_neg, map_mul, map_mul, conj_ofReal, conj_I, map_ofNat]
    ring
  rw [h, Complex.exp_zero, one_smul]

/-- **The particle number is conserved**: `[H, N] = 0`. -/
theorem commute_pairingHamiltonian_numberOp (ξ : Fin n → ℝ) (G : ℝ) :
    Commute (pairingHamiltonian ξ G) (numberOp n) := by
  set H := pairingHamiltonian ξ G with hH
  -- `H` has no matrix elements between states with different particle numbers
  have h0 : ∀ S T : Finset (Fin (n * 2)), S.card ≠ T.card → H S T = 0 := by
    intro S T hST
    -- the phase `θ` for which a difference of one particle number changes the sign
    have h := congrFun (congrFun (phaseRotation_conj_pairingHamiltonian
      (Real.pi / ((S.card : ℝ) - T.card)) ξ G) S) T
    rw [← hH, star_phaseRotation, phaseRotation, phaseRotation, mul_diagonal, diagonal_mul,
      mul_right_comm, ← Complex.exp_add] at h
    have hd : (S.card : ℝ) - T.card ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hST)
    have he : ((Real.pi / ((S.card : ℝ) - T.card) * S.card : ℝ) : ℂ) * I
        + ((-(Real.pi / ((S.card : ℝ) - T.card)) * T.card : ℝ) : ℂ) * I = Real.pi * I := by
      have : Real.pi / ((S.card : ℝ) - T.card) * S.card
          + -(Real.pi / ((S.card : ℝ) - T.card)) * T.card = Real.pi := by
        field_simp
        ring
      rw [← add_mul, ← Complex.ofReal_add, this]
    rw [he, Complex.exp_pi_mul_I, neg_one_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  rw [numberOp_eq_diagonal]
  ext S T
  rw [mul_diagonal, diagonal_mul]
  rcases eq_or_ne S.card T.card with h | h
  · rw [h, mul_comm]
  · rw [h0 S T h, zero_mul, mul_zero]

end PhysicsMath.CondensedMatter.Superconductivity.BCS
