module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.CondensedMatter.QuantumSpins.Heisenberg
public import PhysicsMath.Mathematics.OrderedProductSum

/-!
# The model of Affleck, Kennedy, Lieb and Tasaki

On a ring of spins `1` the Hamiltonian `∑_x P₂(x, x+1)`, where `P₂` projects two neighbouring
spins onto total spin `2`, is nonnegative. The matrix product state with the `2 × 2` matrices
`akltMatrix` is annihilated by every term, so it is a ground state. Its norm and its spin
correlations are computed exactly from the transfer matrix; on the infinite ring
`⟨S_0^z S_r^z⟩ = (4/3) (-1/3)^r`.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltBond x y`: `P₂(x, y) = (S_x·S_y + 1) (S_x·S_y + 2) / 6`
- `akltHamiltonian`
- `akltWord σ`: the ordered product `A_{σ_1} ⋯ A_{σ_n}`
- `akltState`: the matrix product state
- `akltTransfer`, `akltTransferZ`, `akltTransferProj`: the transfer matrix, with `S^z` inserted,
  and the projection onto its eigenvalue `3`

## Main results
- `akltBond_mul_self`, `posSemidef_akltHamiltonian`
- `akltHamiltonian_mulVec_akltState`: the state has the energy `0`
- `akltState_dotProduct_self`, `akltState_ne_zero`
- `akltState_correlation`, `tendsto_akltState_correlation`
- `sum_weight_akltWord_kronecker`: sums over words as products of transfer matrices

## Not covered
The uniqueness of the ground state and the gap above it are proved in `HaldaneGap/`.

## References
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, Phys. Rev. Lett. 59, 799 (1987)
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, Commun. Math. Phys. 115, 477 (1988)
-/

@[expose] public section

open Matrix Finset Filter
open scoped ComplexOrder Kronecker Topology

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum
  PhysicsMath.Mathematics

/-! ### Two spins one -/

/-- The matrix elements of `S·S` for two spins `1`, in the basis `k = 0, 1, 2` of `S^z = 1 - k`. -/
def pairEntry (a b k l : Fin 3) : ℂ :=
  (if k = a ∧ l = b then (1 - ((a : ℕ) : ℂ)) * (1 - ((b : ℕ) : ℂ)) else 0)
    + (if (k : ℕ) = a + 1 ∧ (l : ℕ) + 1 = b then 1 else 0)
    + (if (k : ℕ) + 1 = a ∧ (l : ℕ) = b + 1 then 1 else 0)

/-- `S·S` acting on a function of the two states. -/
def pairAction {M : Type*} [AddCommGroup M] [Module ℂ M] (g : Fin 3 → Fin 3 → M)
    (a b : Fin 3) : M :=
  ∑ k, ∑ l, pairEntry a b k l • g k l

/-- The raising matrix of a spin `1`. -/
theorem raiseMatrix_one_two_apply (i j : Fin 3) :
    raiseMatrix 1 2 i j = if (i : ℕ) + 1 = j then ((√2 : ℝ) : ℂ) else 0 := by
  unfold raiseMatrix
  refine ite_congr rfl (fun hij => ?_) fun _ => rfl
  have : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
  rcases this with h | h <;> rw [h] <;> norm_num

private theorem sum_spinMatrix_two_mul (a b k l : Fin 3) :
    ∑ c, spinMatrix 2 c a k * spinMatrix 2 c b l = pairEntry a b k l := by
  have hz := spinMatrix_two 2
  have hu := spinMatrix_raise 2
  have hd := spinMatrix_lower 2
  have h : ∑ c, spinMatrix 2 c a k * spinMatrix 2 c b l
      = spinMatrix 2 2 a k * spinMatrix 2 2 b l
        + (2⁻¹ : ℂ) * (raiseMatrix 1 2 a k * (raiseMatrix 1 2)ᴴ b l
          + (raiseMatrix 1 2)ᴴ a k * raiseMatrix 1 2 b l) := by
    rw [← hd, ← hu, Fin.sum_univ_three]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (spinMatrix 2 1 a k * spinMatrix 2 1 b l) * Complex.I_sq
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [h, hz]
  simp only [conjTranspose_apply, raiseMatrix_one_two_apply, pairEntry]
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;>
    simp [h2]

/-- `(S·S - 1)(S·S + 1)(S·S + 2) = 0` for two spins `1`. -/
private theorem pairAction_cubic {M : Type*} [AddCommGroup M] [Module ℂ M]
    (g : Fin 3 → Fin 3 → M) (a b : Fin 3) :
    pairAction (pairAction (pairAction g)) a b + (2 : ℂ) • pairAction (pairAction g) a b
      - pairAction g a b - (2 : ℂ) • g a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [pairAction, pairEntry, Fin.sum_univ_three] <;>
    norm_num <;> module

/-! ### The operators on the lattice -/

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The action of an operator of the site `x` on a function of the configurations. -/
theorem onSite_mulVec_apply {m : ℕ} (x : Λ) (a : Matrix (Fin m) (Fin m) ℂ)
    (v : (Λ → Fin m) → ℂ) (σ : Λ → Fin m) :
    (onSite (Q := fun _ : Λ => Fin m) x a *ᵥ v) σ
      = ∑ k, a (σ x) k * v (Function.update σ x k) := by
  have himg : ∀ τ : Λ → Fin m, (∀ y, y ≠ x → σ y = τ y) → τ = Function.update σ x (τ x) := by
    intro τ h
    funext y
    rcases eq_or_ne y x with rfl | hy
    · rw [Function.update_self]
    · rw [Function.update_of_ne hy, h y hy]
  rw [mulVec, dotProduct]
  refine (sum_of_injOn (fun k => Function.update σ x k) (fun k _ l _ h => ?_)
    (fun _ _ => mem_univ _) (fun τ _ hτ => ?_) fun k _ => ?_).symm
  · have := congrFun h x
    simpa using this
  · rw [onSite_apply, ite_eq_right, zero_mul]
    intro h
    exact hτ ⟨τ x, mem_univ _, (himg τ h).symm⟩
  · rw [onSite_apply, ite_eq_left, Function.update_self]
    exact fun y hy => (Function.update_of_ne hy _ _).symm

/-- `S_x · S_y` acts on the states of the two sites by `pairAction`. -/
theorem spinDot_two_mulVec {x y : Λ} (hxy : x ≠ y)
    (v : Config (fun _ : Λ => Fin (2 + 1)) → ℂ) (σ : Λ → Fin 3) (a b : Fin 3) :
    (spinDot 2 x y *ᵥ v) (Function.update (Function.update σ x a) y b)
      = pairAction (fun k l => v (Function.update (Function.update σ x k) y l)) a b := by
  have hupd : ∀ k l : Fin 3, Function.update
      (Function.update (Function.update (Function.update σ x a) y b) x k) y l
        = Function.update (Function.update σ x k) y l := by
    intro k l
    funext z
    simp only [Function.update_apply]
    split_ifs <;> rfl
  have h : ∀ c, ((spin 2 x c * spin 2 y c) *ᵥ v)
        (Function.update (Function.update σ x a) y b)
      = ∑ k, ∑ l, spinMatrix 2 c a k * spinMatrix 2 c b l
          * v (Function.update (Function.update σ x k) y l) := by
    intro c
    rw [← mulVec_mulVec]
    refine (onSite_mulVec_apply x _ _ _).trans (sum_congr rfl fun k _ => ?_)
    refine (congrArg _ (onSite_mulVec_apply y _ _ _)).trans ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Function.update_of_ne hxy, Function.update_of_ne hxy.symm, Function.update_self,
      Function.update_self, hupd, mul_assoc]
  rw [spinDot, sum_mulVec, Finset.sum_apply]
  simp only [h]
  rw [sum_comm, pairAction]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_mul, sum_spinMatrix_two_mul, smul_eq_mul]

/-- The projection of two spins `1` onto total spin `2`. -/
noncomputable def akltBond (x y : Λ) : SpinOp Λ 2 :=
  (6⁻¹ : ℂ) • ((spinDot 2 x y + 1) * (spinDot 2 x y + 2))

/-- The bond term as a polynomial in `S_x · S_y`. -/
theorem akltBond_eq (x y : Λ) : akltBond x y
    = (6⁻¹ : ℂ) • (spinDot 2 x y * spinDot 2 x y + (3 : ℂ) • spinDot 2 x y + (2 : ℂ) • 1) := by
  have h2 : (2 : SpinOp Λ 2) = (2 : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [akltBond, h2]
  simp only [add_mul, mul_add, mul_smul_comm, one_mul, mul_one]
  module

/-- The bond term is Hermitian. -/
theorem isHermitian_akltBond (x y : Λ) : (akltBond x y).IsHermitian := by
  have hX := (isHermitian_spinDot 2 x y).eq
  rw [Matrix.IsHermitian, akltBond_eq]
  simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, hX, conjTranspose_one,
    star_inv₀, star_ofNat]

/-- The bond term is a projection. -/
theorem akltBond_mul_self {x y : Λ} (hxy : x ≠ y) : akltBond x y * akltBond x y = akltBond x y := by
  set X := spinDot 2 x y with hX
  have hcubic : X * X * X + (2 : ℂ) • (X * X) - X - (2 : ℂ) • 1 = 0 := by
    refine ext_of_mulVec_single fun τ => ?_
    funext σ
    set v : Config (fun _ : Λ => Fin (2 + 1)) → ℂ := Pi.single τ 1 with hv
    have hσ : Function.update (Function.update σ x (σ x)) y (σ y) = σ := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have h1 : ∀ w : Config (fun _ : Λ => Fin (2 + 1)) → ℂ,
        (fun k l => (X *ᵥ w) (Function.update (Function.update σ x k) y l))
          = pairAction fun k l => w (Function.update (Function.update σ x k) y l) := fun w => by
      funext k l
      exact spinDot_two_mulVec hxy w σ k l
    have h := pairAction_cubic (fun k l => v (Function.update (Function.update σ x k) y l))
      (σ x) (σ y)
    rw [← h1, ← h1, ← h1] at h
    simp only [hσ] at h
    simpa only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, zero_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply] using h
  have h : akltBond x y * akltBond x y - akltBond x y
      = (36⁻¹ : ℂ) • ((X * X * X + (2 : ℂ) • (X * X) - X - (2 : ℂ) • 1) * (X + (4 : ℂ) • 1)) := by
    rw [akltBond_eq, ← hX]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_one, one_mul,
      smul_add, smul_sub, smul_smul, mul_assoc]
    module
  rw [hcubic, zero_mul, smul_zero, sub_eq_zero] at h
  exact h

/-- The bond term is nonnegative, also for `x = y`, where it is the number `2`. -/
theorem posSemidef_akltBond (x y : Λ) : (akltBond x y).PosSemidef := by
  rcases eq_or_ne x y with rfl | hxy
  · have h : akltBond x x = (2 : ℂ) • 1 := by
      have h2 : spinDot 2 x x = (2 : ℂ) • 1 := by
        rw [spinDot_self]
        congr 1
        push_cast
        ring
      rw [akltBond_eq, h2, smul_mul_smul_comm, one_mul]
      module
    rw [h]
    exact PosSemidef.one.smul (by simp)
  · have h := posSemidef_conjTranspose_mul_self (akltBond x y)
    rwa [(isHermitian_akltBond x y).eq, akltBond_mul_self hxy] at h

/-! ### The matrix product state -/

/-- The matrices of the matrix product state for `S^z = 1, 0, -1`. -/
def akltMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, -2; 0, 0], !![1, 0; 0, -1], !![0, 0; 1, 0]]

/-- The ordered product of the matrices of the matrix product state along a configuration. -/
def akltWord {n : ℕ} (σ : Fin n → Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun i => akltMatrix (σ i)).prod

/-- A word of which the last letter is split off. -/
theorem akltWord_snoc {n : ℕ} (σ : Fin n → Fin 3) (s : Fin 3) :
    akltWord (Fin.snoc σ s : Fin (n + 1) → Fin 3) = akltWord σ * akltMatrix s := by
  rw [akltWord, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    Fin.snoc_last]
  simp only [Fin.snoc_castSucc, akltWord]

/-- A word of which the first letter is split off. -/
theorem akltWord_cons {n : ℕ} (s : Fin 3) (σ : Fin n → Fin 3) :
    akltWord (Fin.cons s σ : Fin (n + 1) → Fin 3) = akltMatrix s * akltWord σ := by
  rw [akltWord, List.ofFn_succ, List.prod_cons, Fin.cons_zero]
  simp only [Fin.cons_succ, akltWord]

/-- The matrices of the matrix product state are real. -/
theorem map_conj_akltMatrix (a : Fin 3) :
    (starRingEnd ℂ).mapMatrix (akltMatrix a) = akltMatrix a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [akltMatrix, map_ofNat]

/-- The words are real. -/
theorem map_conj_akltWord {n : ℕ} (σ : Fin n → Fin 3) :
    (starRingEnd ℂ).mapMatrix (akltWord σ) = akltWord σ := by
  rw [akltWord, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, map_conj_akltMatrix]

/-- The **AKLT state** on the ring of `L` sites: the trace of the ordered product of the matrices
of the sites. -/
def akltState (L : ℕ) : Config (fun _ : Fin L => Fin (2 + 1)) → ℂ :=
  fun σ => trace (akltWord σ)

/-- The Hamiltonian `∑_x P₂(x, x+1)` on the ring. -/
noncomputable def akltHamiltonian (L : ℕ) [NeZero L] : SpinOp (Fin L) 2 :=
  ∑ x, akltBond x (x + 1)

/-- The two matrices of a bond are annihilated by the bond term. -/
private theorem pairAction_akltMatrix (R : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    pairAction (pairAction fun k l => trace (akltMatrix k * akltMatrix l * R)) a b
      + (3 : ℂ) • pairAction (fun k l => trace (akltMatrix k * akltMatrix l * R)) a b
      + (2 : ℂ) • trace (akltMatrix a * akltMatrix b * R) = 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pairAction, pairEntry, Fin.sum_univ_three, akltMatrix, trace_fin_two,
      Fin.sum_univ_two, vecMul, dotProduct] <;> ring

/-- The trace of an ordered product of matrices is invariant under rotations of the factors. -/
theorem trace_prod_ofFn_rotate {L : ℕ} [NeZero L] (f : Fin L → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin L) : trace (List.ofFn fun i => f (i + x)).prod = trace (List.ofFn f).prod := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have h1 : ∀ g : Fin (M + 1) → Matrix (Fin 2) (Fin 2) ℂ,
      trace (List.ofFn fun i => g (i + 1)).prod = trace (List.ofFn g).prod := by
    intro g
    rw [List.ofFn_succ', List.ofFn_succ (f := g), List.concat_eq_append, List.prod_append,
      List.prod_singleton, List.prod_cons, Fin.last_add_one, trace_mul_comm]
    simp only [Fin.coeSucc_eq_succ]
  induction x using Fin.induction with
  | zero => simp only [add_zero]
  | succ x ih =>
    refine Eq.trans ?_ ((h1 fun i => f (i + x.castSucc)).trans ih)
    simp only [add_assoc, add_comm (1 : Fin (M + 1)), Fin.coeSucc_eq_succ]

private theorem akltBond_mulVec_akltState {N : ℕ} (x : Fin (N + 2)) :
    akltBond x (x + 1) *ᵥ akltState (N + 2) = 0 := by
  have hxy : x ≠ x + 1 := left_eq_add.not.2 one_ne_zero
  set X := spinDot 2 x (x + 1) with hX
  funext σ
  set R := (List.ofFn fun i : Fin N => akltMatrix (σ (i.succ.succ + x))).prod with hR
  have hne : ∀ i : Fin N, i.succ.succ + x ≠ x ∧ i.succ.succ + x ≠ x + 1 := by
    intro i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Fin.succ_ne_zero _ (add_right_cancel (h.trans (zero_add x).symm))
    · rw [add_comm x] at h
      have := add_right_cancel h
      rw [← Fin.succ_zero_eq_one, Fin.succ_inj] at this
      exact Fin.succ_ne_zero _ this
  have hstate : (fun k l => akltState (N + 2)
        (Function.update (Function.update σ x k) (x + 1) l))
      = fun k l => trace (akltMatrix k * akltMatrix l * R) := by
    funext k l
    rw [akltState, akltWord, ← trace_prod_ofFn_rotate _ x, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons,
      List.prod_cons, ← mul_assoc, hR]
    congr 4
    · rw [zero_add, Function.update_of_ne hxy, Function.update_self]
    · rw [Fin.succ_zero_eq_one, add_comm (1 : Fin (N + 2)), Function.update_self]
    · funext i
      rw [Function.update_of_ne (hne i).2, Function.update_of_ne (hne i).1]
  have hσ : Function.update (Function.update σ x (σ x)) (x + 1) (σ (x + 1)) = σ := by
    rw [Function.update_eq_self, Function.update_eq_self]
  have h1 : ∀ w : Config (fun _ : Fin (N + 2) => Fin (2 + 1)) → ℂ,
      (fun k l => (X *ᵥ w) (Function.update (Function.update σ x k) (x + 1) l))
        = pairAction fun k l => w (Function.update (Function.update σ x k) (x + 1) l) := fun w => by
    funext k l
    exact spinDot_two_mulVec hxy w σ k l
  have h := pairAction_akltMatrix R (σ x) (σ (x + 1))
  have h2 := congrFun (congrFun hstate (σ x)) (σ (x + 1))
  rw [← h2, ← hstate, ← h1, ← h1] at h
  simp only [hσ] at h
  rw [akltBond_eq, ← hX, smul_mulVec, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, Pi.smul_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    h, smul_zero, Pi.zero_apply]

/-- The Hamiltonian is nonnegative. -/
theorem posSemidef_akltHamiltonian (L : ℕ) [NeZero L] : (akltHamiltonian L).PosSemidef :=
  posSemidef_sum univ fun _ _ => posSemidef_akltBond _ _

/-- **The AKLT state has the energy zero**, so it is a ground state. -/
theorem akltHamiltonian_mulVec_akltState (L : ℕ) [NeZero L] :
    akltHamiltonian L *ᵥ akltState L = 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  cases M with
  | zero =>
    have h : akltState 1 = 0 := by
      funext σ
      have : akltWord σ = akltMatrix (σ 0) := by simp [akltWord]
      rw [akltState, this, Pi.zero_apply]
      generalize σ 0 = a
      fin_cases a <;> simp [akltMatrix, trace_fin_two]
    rw [h, mulVec_zero]
  | succ N =>
    rw [akltHamiltonian, sum_mulVec]
    exact sum_eq_zero fun x _ => akltBond_mulVec_akltState x

/-! ### The transfer matrix -/

/-- The transfer matrix `∑_a A_a ⊗ A_a`. -/
def akltTransfer : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ a, akltMatrix a ⊗ₖ akltMatrix a

/-- The transfer matrix with `S^z` inserted. -/
def akltTransferZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ a : Fin 3, (1 - ((a : ℕ) : ℂ)) • (akltMatrix a ⊗ₖ akltMatrix a)

/-- The projection onto the eigenvalue `3` of the transfer matrix. -/
noncomputable def akltTransferProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (4⁻¹ : ℂ) • (akltTransfer + 1)

private theorem transfer_mul_self :
    akltTransfer * akltTransfer = (2 : ℂ) • akltTransfer + (3 : ℂ) • 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [akltTransfer, akltMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.add_apply, kroneckerMap_apply]
    <;> norm_num

/-- The powers of the transfer matrix, which has the eigenvalues `3` and `-1`. -/
theorem akltTransfer_pow (k : ℕ) :
    akltTransfer ^ k = (3 : ℂ) ^ k • akltTransferProj + (-1 : ℂ) ^ k • (1 - akltTransferProj) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, add_sub_cancel]
  | succ k ih =>
    have h1 : akltTransferProj * akltTransfer = (3 : ℂ) • akltTransferProj := by
      rw [akltTransferProj, smul_mul_assoc, add_mul, one_mul, transfer_mul_self]
      module
    have h2 : (1 - akltTransferProj) * akltTransfer = (-1 : ℂ) • (1 - akltTransferProj) := by
      rw [sub_mul, one_mul, h1, akltTransferProj]
      module
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, h1, h2, smul_smul, smul_smul,
      ← pow_succ, ← pow_succ]

/-- The eigenvalue `3` of the transfer matrix is simple, the eigenvalue `-1` threefold. -/
theorem trace_akltTransferProj :
    trace akltTransferProj = 1 ∧ trace (1 - akltTransferProj) = 3 := by
  have h : trace akltTransfer = 0 := by
    simp [akltTransfer, akltMatrix, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.sum_apply, kroneckerMap_apply]
  have h1 : trace akltTransferProj = 1 := by
    rw [akltTransferProj, trace_smul, trace_add, h, trace_one, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    norm_num
  refine ⟨h1, ?_⟩
  rw [trace_sub, h1, trace_one, Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem trace_transferZ :
    trace (akltTransferZ * akltTransferProj * akltTransferZ * akltTransferProj) = 0
      ∧ trace (akltTransferZ * akltTransferProj * akltTransferZ * (1 - akltTransferProj)) = -4
      ∧ trace (akltTransferZ * (1 - akltTransferProj) * akltTransferZ * akltTransferProj) = -4
      ∧ trace (akltTransferZ * (1 - akltTransferProj) * akltTransferZ * (1 - akltTransferProj))
        = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [akltTransferZ, akltTransferProj, akltTransfer, akltMatrix, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.add_apply, kroneckerMap_apply,
      Matrix.sub_apply, Matrix.smul_apply]
    norm_num

/-- The words and their squares, with weights at the sites: the sum over all words of
`akltWord σ ⊗ akltWord σ` is a product of weighted transfer matrices. -/
theorem sum_weight_akltWord_kronecker {n : ℕ} (w : Fin n → Fin 3 → ℂ) :
    ∑ σ : Fin n → Fin 3, (∏ i, w i (σ i)) • (akltWord σ ⊗ₖ akltWord σ)
      = (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a)).prod := by
  rw [← sum_prod_ofFn]
  refine sum_congr rfl fun σ _ => ?_
  rw [prod_ofFn_smul, prod_ofFn_kronecker]
  rfl

/-- The powers of the transfer matrix are the sums over all words. -/
theorem akltTransfer_pow_eq_sum (n : ℕ) :
    akltTransfer ^ n = ∑ σ : Fin n → Fin 3, akltWord σ ⊗ₖ akltWord σ := by
  have h := sum_weight_akltWord_kronecker (n := n) fun _ _ => 1
  simp only [prod_const_one, one_smul, List.ofFn_const, List.prod_replicate] at h
  exact h.symm

/-- The square of the state, with weights at the sites, as a trace of transfer matrices. -/
theorem sum_weight_akltState_sq {L : ℕ} (w : Fin L → Fin 3 → ℂ) :
    ∑ σ : Fin L → Fin 3, (∏ i, w i (σ i)) * (akltState L σ * akltState L σ)
      = trace (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a)).prod := by
  rw [← sum_weight_akltWord_kronecker, trace_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [trace_smul, smul_eq_mul, trace_kronecker]
  rfl

/-- The amplitudes of the AKLT state are real. -/
theorem star_akltState (L : ℕ) : star (akltState L) = akltState L := by
  funext σ
  rw [Pi.star_apply, akltState, ← starRingEnd_apply, AddMonoidHom.map_trace]
  exact congrArg trace (map_conj_akltWord σ)

/-- The square of the norm of the AKLT state. -/
theorem akltState_dotProduct_self (L : ℕ) :
    star (akltState L) ⬝ᵥ akltState L = 3 ^ L + 3 * (-1) ^ L := by
  have h := sum_weight_akltState_sq (L := L) fun _ _ => 1
  simp only [prod_const_one, one_mul, one_smul, List.ofFn_const, List.prod_replicate] at h
  rw [star_akltState]
  refine h.trans ?_
  rw [← akltTransfer, akltTransfer_pow, trace_add, trace_smul, trace_smul,
    trace_akltTransferProj.1, trace_akltTransferProj.2, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm]

/-- The AKLT state on a ring of at least two sites is not zero. -/
theorem akltState_ne_zero (N : ℕ) : akltState (N + 2) ≠ 0 := by
  intro h
  have h0 := akltState_dotProduct_self (N + 2)
  rw [h, dotProduct_zero] at h0
  have h1 : (3 : ℝ) < 3 ^ (N + 2) := by
    calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
      _ < 3 ^ (N + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : (-3 : ℝ) ≤ 3 * (-1) ^ (N + 2) := by
    rcases neg_one_pow_eq_or ℝ (N + 2) with h | h <;> rw [h] <;> norm_num
  have h3 : ((3 ^ (N + 2) + 3 * (-1) ^ (N + 2) : ℝ) : ℂ) = 0 := by
    push_cast
    exact h0.symm
  rw [Complex.ofReal_eq_zero] at h3
  linarith

private theorem akltState_correlation_aux (α β : ℕ) :
    star (akltState (α + β + 2)) ⬝ᵥ ((spin 2 (0 : Fin (α + β + 2)) 2
        * spin 2 (⟨α + 1, by omega⟩ : Fin (α + β + 2)) 2) *ᵥ akltState (α + β + 2))
      = 4 / 3 * (-1) ^ (α + 1) * (3 ^ (β + 1) + (-1) ^ (α + β + 2) * 3 ^ (α + 1)) := by
  set r : Fin (α + β + 2) := ⟨α + 1, by omega⟩ with hr
  have hr0 : (0 : Fin (α + β + 2)) ≠ r := fun h => by
    have := congrArg Fin.val h
    simp [hr] at this
  set w : Fin (α + β + 2) → Fin 3 → ℂ :=
    fun i a => if i = 0 ∨ i = r then 1 - ((a : ℕ) : ℂ) else 1 with hw
  have h1 : star (akltState (α + β + 2)) ⬝ᵥ ((spin 2 0 2 * spin 2 r 2) *ᵥ akltState (α + β + 2))
      = ∑ σ : Fin (α + β + 2) → Fin 3,
        (∏ i, w i (σ i)) * (akltState _ σ * akltState _ σ) := by
    rw [star_akltState, spin_two_eq_diagonal, spin_two_eq_diagonal, diagonal_mul_diagonal,
      dotProduct]
    refine sum_congr rfl fun σ _ => ?_
    have hprod : ∏ i, w i (σ i) = (1 - ((σ 0 : ℕ) : ℂ)) * (1 - ((σ r : ℕ) : ℂ)) := by
      rw [← prod_subset (subset_univ {0, r}) fun i _ hi => ?_, prod_pair hr0]
      · simp [hw]
      · rw [mem_insert, mem_singleton] at hi
        exact ite_eq_right hi
    rw [mulVec_diagonal, hprod]
    push_cast
    ring
  have h2 : (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a))
      = akltTransferZ :: List.replicate α akltTransfer
        ++ akltTransferZ :: List.replicate β akltTransfer := by
    have hentry : ∀ i, ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a)
        = if i = 0 ∨ i = r then akltTransferZ else akltTransfer := by
      intro i
      simp only [hw, akltTransferZ, akltTransfer]
      split_ifs
      · rfl
      · simp only [one_smul]
    refine List.ext_getElem (by simp; omega) fun j h _ => ?_
    rw [List.length_ofFn] at h
    simp only [List.getElem_ofFn, hentry, List.getElem_append, List.getElem_cons,
      List.getElem_replicate, List.length_cons, List.length_replicate, Fin.ext_iff, Fin.val_zero,
      hr]
    split_ifs <;> first | rfl | omega
  rw [h1, sum_weight_akltState_sq, h2, List.prod_append, List.prod_cons, List.prod_cons,
    List.prod_replicate, List.prod_replicate, akltTransfer_pow, akltTransfer_pow, ← mul_assoc]
  obtain ⟨t1, t2, t3, t4⟩ := trace_transferZ
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, t1, t2, t3,
    t4, smul_eq_mul]
  have h1 : (-1 : ℂ) ^ (α * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  ring_nf
  rw [h1]
  ring

/-- **The spin correlations of the AKLT state** on the ring of `L` sites, between sites at the
distance `r ≠ 0`. -/
theorem akltState_correlation {L : ℕ} [NeZero L] {r : Fin L} (hr : r ≠ 0) :
    star (akltState L) ⬝ᵥ ((spin 2 0 2 * spin 2 r 2) *ᵥ akltState L)
      = 4 / 3 * (-1) ^ (r : ℕ) * (3 ^ (L - r) + (-1) ^ L * 3 ^ (r : ℕ)) := by
  obtain ⟨α, hα⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.2 hr)
  obtain ⟨β, rfl⟩ : ∃ β, L = α + β + 2 := ⟨L - α - 2, by omega⟩
  have hlt : α + 1 < α + β + 2 := by omega
  obtain rfl : r = ⟨α + 1, hlt⟩ := Fin.ext hα
  rw [akltState_correlation_aux, show α + β + 2 - (α + 1) = β + 1 by omega]

/-- The ratio of the two eigenvalues of the transfer matrix is smaller than one. -/
theorem norm_neg_one_third_lt_one : ‖(-1 / 3 : ℂ)‖ < 1 := by
  rw [norm_div, norm_neg, norm_one, RCLike.norm_ofNat]
  norm_num

/-- **Exponential decay of the correlations**: on the infinite ring
`⟨S_0^z S_r^z⟩ = (4/3) (-1/3)^r`. -/
theorem tendsto_akltState_correlation (α : ℕ) :
    Tendsto (fun β : ℕ => star (akltState (α + β + 2)) ⬝ᵥ ((spin 2 (0 : Fin (α + β + 2)) 2
          * spin 2 (⟨α + 1, by omega⟩ : Fin (α + β + 2)) 2) *ᵥ akltState (α + β + 2))
        / (star (akltState (α + β + 2)) ⬝ᵥ akltState (α + β + 2)))
      atTop (𝓝 (4 / 3 * (-1 / 3) ^ (α + 1))) := by
  have hq : Tendsto (fun β : ℕ => (-1 / 3 : ℂ) ^ β) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_neg_one_third_lt_one
  set a : ℂ := 4 / 3 * (-1) ^ (α + 1) with ha
  set b : ℂ := (1 / 3) ^ (α + 1) with hb
  set d : ℂ := (-1) ^ (α + 2) * 3 ^ (α + 1) * (1 / 3) ^ (α + 2) with hd
  set e : ℂ := 3 * (1 / 3) ^ (α + 2) * (-1) ^ (α + 2) with he
  have h : Tendsto (fun β : ℕ => a * (b + d * (-1 / 3) ^ β) / (1 + e * (-1 / 3) ^ β)) atTop
      (𝓝 (a * (b + d * 0) / (1 + e * 0))) :=
    (((hq.const_mul d).const_add b).const_mul a).div ((hq.const_mul e).const_add 1)
      (by rw [mul_zero, add_zero]; exact one_ne_zero)
  have hlim : a * (b + d * 0) / (1 + e * 0) = 4 / 3 * (-1 / 3) ^ (α + 1) := by
    rw [mul_zero, add_zero, mul_zero, add_zero, div_one, ha, hb, mul_assoc, ← mul_pow]
    congr 2
    ring
  rw [hlim] at h
  refine h.congr fun β => ?_
  rw [akltState_correlation_aux, akltState_dotProduct_self]
  have h3 : (3 : ℂ) ^ (α + β + 2) ≠ 0 := pow_ne_zero _ three_ne_zero
  have hβ : (-1 / 3 : ℂ) ^ β = (-1) ^ β * (1 / 3) ^ β := by rw [← mul_pow]; ring
  have e : ∀ k : ℕ, (1 / 3 : ℂ) ^ k = (3 ^ k)⁻¹ := fun k => by rw [one_div, inv_pow]
  have hden : (3 : ℂ) ^ (α + β + 2) + 3 * (-1) ^ (α + β + 2)
      = 3 ^ (α + β + 2) * (1 + 3 * (1 / 3) ^ (α + 2) * (-1) ^ (α + 2) * (-1 / 3) ^ β) := by
    rw [hβ, e, e, show α + β + 2 = α + 2 + β by omega, pow_add (3 : ℂ), pow_add (-1 : ℂ)]
    field_simp
  have hnum : (3 : ℂ) ^ (β + 1) + (-1) ^ (α + β + 2) * 3 ^ (α + 1)
      = 3 ^ (α + β + 2) * ((1 / 3) ^ (α + 1)
        + (-1) ^ (α + 2) * 3 ^ (α + 1) * (1 / 3) ^ (α + 2) * (-1 / 3) ^ β) := by
    rw [hβ, e, e, e, show α + β + 2 = α + 2 + β by omega, pow_add (-1 : ℂ),
      pow_add (3 : ℂ) (α + 2), pow_succ (3 : ℂ) β, pow_succ (3 : ℂ) (α + 1)]
    field_simp
  rw [hden, hnum, mul_left_comm _ (3 ^ (α + β + 2) : ℂ), mul_div_mul_left _ _ h3]

end PhysicsMath.CondensedMatter.QuantumSpins
