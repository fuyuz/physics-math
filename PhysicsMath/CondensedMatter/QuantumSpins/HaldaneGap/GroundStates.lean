module

public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.Bond
public import PhysicsMath.Mathematics.PosSemidefMatrix

/-!
# The ground states of the AKLT chain

The open chain of `n ≥ 2` spins `1` has exactly the ground states `v(σ) = tr(B A_{σ_1} ⋯ A_{σ_n})`
with a `2 × 2` matrix `B`, and `B` is unique: **the ground states of the open chain form a space of
dimension four**. On a ring of `N ≥ 3` sites the bond that closes the ring forces `B` to be a
multiple of the identity: **the ground state of the ring is unique**. So the number of ground states
depends on whether the chain is closed.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltWord σ`: the ordered product `A_{σ_1} ⋯ A_{σ_n}`
- `akltOpenState n B`: the state `σ ↦ tr(B · akltWord σ)`
- `akltOpenHamiltonian n`: the Hamiltonian of the open chain of `n + 1` sites

## Main results
- `akltOpenHamiltonian_mulVec_eq_zero_iff`: the ground states of the open chain
- `akltOpenState_injective`, `finrank_ker_akltOpenHamiltonian`: there are four of them
- `akltHamiltonian_mulVec_eq_zero_iff`: the ground state of the ring is unique

## Not covered
The ring of two sites, on which the ground state is not unique.

## References
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, Commun. Math. Phys. 115, 477 (1988)
- M. Fannes, B. Nachtergaele, R. F. Werner, Commun. Math. Phys. 144, 443 (1992)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

/-! ### Words in the matrices -/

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

/-- The word of `n` sites with `S^z = 0` is `A_1ⁿ`. -/
theorem akltWord_const_one (n : ℕ) :
    akltWord (fun _ : Fin n => 1) = !![1, 0; 0, (-1) ^ n] := by
  induction n with
  | zero => simp [akltWord, one_fin_two]
  | succ n ih =>
    have h : (fun _ : Fin (n + 1) => (1 : Fin 3))
        = Fin.snoc (α := fun _ => Fin 3) (fun _ : Fin n => 1) 1 := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [h, akltWord_snoc, ih]
    simp [akltMatrix, pow_succ]

/-- A matrix with a vanishing row whose traces against all words of a fixed positive length vanish
is zero. -/
private theorem eq_zero_of_trace_mul_akltWord {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hrow : ∃ i, ∀ j, T i j = 0) {m : ℕ}
    (h : ∀ s : Fin (m + 1) → Fin 3, trace (T * akltWord s) = 0) : T = 0 := by
  have h0 := h (Fin.snoc (α := fun _ => Fin 3) (fun _ => 1) 0)
  have h1 := h fun _ => 1
  have h2 := h (Fin.snoc (α := fun _ => Fin 3) (fun _ => 1) 2)
  rw [akltWord_snoc, akltWord_const_one] at h0 h2
  rw [akltWord_const_one] at h1
  simp [akltMatrix, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 h2
  obtain ⟨i, hi⟩ := hrow
  have hdiag : T 0 0 = 0 ∧ T 1 1 = 0 := by
    fin_cases i
    · have h00 : T 0 0 = 0 := hi 0
      rw [h00, zero_add, mul_eq_zero] at h1
      exact ⟨h00, h1.resolve_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))⟩
    · have h11 : T 1 1 = 0 := hi 1
      rw [h11, zero_mul, add_zero] at h1
      exact ⟨h1, h11⟩
  ext a b
  fin_cases a <;> fin_cases b
  · exact hdiag.1
  · exact h2
  · exact h0
  · exact hdiag.2

/-! ### The states -/

/-- The state `σ ↦ tr(B A_{σ_1} ⋯ A_{σ_n})` of the open chain of `n` sites, linear in the matrix
`B` of the boundary. -/
def akltOpenState (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] (Config (fun _ : Fin n => Fin (2 + 1)) → ℂ) where
  toFun B σ := trace (B * akltWord σ)
  map_add' B C := by
    funext σ
    simp only [add_mul, trace_add, Pi.add_apply]
  map_smul' c B := by
    funext σ
    simp only [smul_mul_assoc, trace_smul, Pi.smul_apply, RingHom.id_apply]

/-- The amplitudes of `akltOpenState`. -/
theorem akltOpenState_apply {n : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin n → Fin 3) :
    akltOpenState n B σ = trace (B * akltWord σ) := rfl

/-- With the identity at the boundary the open state is the state of the ring. -/
theorem akltOpenState_one (n : ℕ) : akltOpenState n 1 = akltState n := by
  funext σ
  rw [akltOpenState_apply, one_mul]
  rfl

private theorem akltOpenState_snoc {n : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ) (σ : Fin n → Fin 3)
    (s : Fin 3) : akltOpenState (n + 1) B (Fin.snoc (α := fun _ => Fin 3) σ s)
      = akltOpenState n (akltMatrix s * B) σ := by
  rw [akltOpenState_apply, akltOpenState_apply, akltWord_snoc, ← mul_assoc, trace_mul_comm,
    ← mul_assoc]

/-- **The matrix of the boundary is determined by the state**, on at least two sites. -/
theorem akltOpenState_injective (n : ℕ) : Function.Injective (akltOpenState (n + 2)) := by
  refine (injective_iff_map_eq_zero _).2 fun B hB => ?_
  have h : ∀ a : Fin 3, (∃ i, ∀ j, (akltMatrix a * B) i j = 0) → akltMatrix a * B = 0 := by
    intro a ha
    refine eq_zero_of_trace_mul_akltWord ha (m := n) fun s => ?_
    rw [← akltOpenState_apply, ← akltOpenState_snoc, hB, Pi.zero_apply]
  have h0 := h 0 ⟨1, fun j => by simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h2 := h 2 ⟨0, fun j => by simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩
  ext i j
  fin_cases i
  · have := congrFun (congrFun h2 1) j
    simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two] using this
  · have := congrFun (congrFun h0 0) j
    simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two] using this

/-! ### The open chain -/

private theorem isSpinTwoFree_trace (R : Matrix (Fin 2) (Fin 2) ℂ) :
    IsSpinTwoFree fun k l => trace (akltMatrix k * akltMatrix l * R) := by
  constructor
  all_goals simp [akltMatrix, trace_fin_two, Fin.sum_univ_two, vecMul, dotProduct]
  ring

/-- A bond that does not contain the last site acts on each slice with a fixed state of that
site. -/
private theorem akltBond_castSucc_iff {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (v : Config (fun _ : Fin (n + 1) => Fin (2 + 1)) → ℂ) :
    akltBond x.castSucc y.castSucc *ᵥ v = 0
      ↔ ∀ s : Fin 3, akltBond x y *ᵥ (fun σ => v (Fin.snoc (α := fun _ => Fin 3) σ s)) = 0 := by
  rw [akltBond_mulVec_eq_zero_iff (Fin.castSucc_inj.not.2 hxy)]
  simp only [akltBond_mulVec_eq_zero_iff hxy, Fin.snoc_update]
  constructor
  · exact fun h s σ => h (Fin.snoc (α := fun _ => Fin 3) σ s)
  · intro h σ
    have := h (σ (Fin.last n)) (Fin.init σ)
    simpa only [Fin.snoc_update, Fin.snoc_init_self] using this

/-- The last bond of the chain acts on the last two letters. -/
private theorem akltBond_last_iff {n : ℕ}
    (v : Config (fun _ : Fin (n + 2) => Fin (2 + 1)) → ℂ) :
    akltBond (Fin.last n).castSucc (Fin.last (n + 1)) *ᵥ v = 0
      ↔ ∀ τ : Fin n → Fin 3, IsSpinTwoFree fun k l =>
          v (Fin.snoc (α := fun _ => Fin 3) (Fin.snoc (α := fun _ => Fin 3) τ k) l) := by
  have h : ∀ (σ : Fin (n + 2) → Fin 3) (k l : Fin 3),
      Function.update (Function.update σ (Fin.last n).castSucc k) (Fin.last (n + 1)) l
        = Fin.snoc (α := fun _ => Fin 3)
            (Fin.snoc (α := fun _ => Fin 3) (Fin.init (Fin.init σ)) k) l := by
    intro σ k l
    conv_lhs => rw [← Fin.snoc_init_self σ, ← Fin.snoc_init_self (Fin.init σ)]
    rw [← Fin.snoc_update, Fin.update_snoc_last, Fin.update_snoc_last]
  rw [akltBond_mulVec_eq_zero_iff (Fin.castSucc_lt_last _).ne]
  simp only [h]
  refine ⟨fun H τ => ?_, fun H σ => H _⟩
  have := H (Fin.snoc (α := fun _ => Fin 3) (Fin.snoc (α := fun _ => Fin 3) τ 0) 0)
  simpa only [Fin.init_snoc] using this

/-- The matrices of the slices of a ground state on `n + 3` sites are `A_s C`. -/
private theorem exists_eq_akltMatrix_mul {n : ℕ} (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ τ : Fin (n + 1) → Fin 3,
      IsSpinTwoFree fun k l => trace (akltMatrix k * B l * akltWord τ)) :
    ∃ C, ∀ s, B s = akltMatrix s * C := by
  have key : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, (∃ i, ∀ j, T i j = 0) →
      (∀ τ : Fin (n + 1) → Fin 3, trace (T * akltWord τ) = 0) → T = 0 :=
    fun T hT h => eq_zero_of_trace_mul_akltWord hT h
  have h00 : akltMatrix 0 * B 0 = 0 :=
    key _ ⟨1, fun j => by simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩
      fun τ => (h τ).two
  have h22 : akltMatrix 2 * B 2 = 0 :=
    key _ ⟨0, fun j => by simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two]⟩
      fun τ => (h τ).negTwo
  have b0 : ∀ j, B 0 1 j = 0 := fun j => by
    have := congrFun (congrFun h00 0) j
    simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] using this
  have b2 : ∀ j, B 2 0 j = 0 := fun j => by
    have := congrFun (congrFun h22 1) j
    simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] using this
  have h01 : akltMatrix 0 * B 1 + akltMatrix 1 * B 0 = 0 :=
    key _ ⟨1, fun j => by simp [akltMatrix, Fin.sum_univ_two, vecMul, dotProduct, b0]⟩
      fun τ => by rw [add_mul, trace_add]; exact (h τ).one
  have h12 : akltMatrix 1 * B 2 + akltMatrix 2 * B 1 = 0 :=
    key _ ⟨0, fun j => by simp [akltMatrix, Fin.sum_univ_two, vecMul, dotProduct, b2]⟩
      fun τ => by rw [add_mul, trace_add]; exact (h τ).negOne
  have b1 : ∀ j, B 1 1 j = B 0 0 j / 2 := fun j => by
    have := congrFun (congrFun h01 0) j
    simp [akltMatrix, Fin.sum_univ_two, vecMul, dotProduct] at this
    linear_combination (-1 / 2 : ℂ) * this
  have b1' : ∀ j, B 1 0 j = B 2 1 j := fun j => by
    have := congrFun (congrFun h12 1) j
    simp [akltMatrix, Fin.sum_univ_two, vecMul, dotProduct] at this
    linear_combination this
  refine ⟨!![B 2 1 0, B 2 1 1; -(B 0 0 0) / 2, -(B 0 0 1) / 2], fun s => ?_⟩
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, b0, b1, b1', b2] <;> ring

/-- A function is annihilated by all bond terms of the open chain exactly if it is a matrix product
state with some matrix at the boundary. -/
private theorem forall_akltBond_iff (n : ℕ)
    (v : Config (fun _ : Fin (n + 2) => Fin (2 + 1)) → ℂ) :
    (∀ x : Fin (n + 1), akltBond x.castSucc x.succ *ᵥ v = 0)
      ↔ ∃ B, akltOpenState (n + 2) B = v := by
  have hsnoc : ∀ (m : ℕ) (w : Config (fun _ : Fin (m + 1) => Fin (2 + 1)) → ℂ)
      (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ s, akltOpenState m (B s) = fun σ => w (Fin.snoc (α := fun _ => Fin 3) σ s)) →
      ∀ C, (∀ s, B s = akltMatrix s * C) → akltOpenState (m + 1) C = w := by
    intro m w B hB C hC
    funext σ
    have := congrFun (hB (σ (Fin.last m))) (Fin.init σ)
    rw [hC, ← akltOpenState_snoc, Fin.snoc_init_self] at this
    exact this
  induction n with
  | zero =>
    have hlast := akltBond_last_iff (n := 0) v
    constructor
    · intro h
      have h2 := (hlast.1 (h 0)) Fin.elim0
      -- the two letters are `tr(B A_a A_b)`
      set g : Fin 3 → Fin 3 → ℂ := fun k l => v (Fin.snoc (α := fun _ => Fin 3)
        (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 k) l) with hg
      refine ⟨!![-(g 0 2) / 2, g 2 1; g 0 1 / 2, -(g 2 0) / 2], funext fun σ => ?_⟩
      have hσ : σ = Fin.snoc (α := fun _ => Fin 3)
          (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 (σ 0)) (σ 1) := by
        funext i
        fin_cases i <;> rfl
      have hv : v σ = g (σ 0) (σ 1) := congrArg v hσ
      have hw : akltWord σ = akltMatrix (σ 0) * akltMatrix (σ 1) := by
        rw [akltWord, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_cons, List.prod_nil, mul_one]
        rfl
      have e10 : g 1 0 = -g 0 1 := by linear_combination h2.one
      have e11 : g 1 1 = -(g 0 2 + g 2 0) / 2 := by linear_combination (1 / 2 : ℂ) * h2.zero
      have e12 : g 1 2 = -g 2 1 := by linear_combination h2.negOne
      rw [akltOpenState_apply, hv, hw]
      generalize σ 0 = a
      generalize σ 1 = b
      fin_cases a <;> fin_cases b <;>
        simp [akltMatrix, trace_fin_two,
          h2.two, h2.negTwo, e10, e11, e12]
      ring
    · rintro ⟨B, rfl⟩ x
      obtain rfl : x = 0 := Fin.fin_one_eq_zero x
      refine hlast.2 fun τ => ?_
      have h := isSpinTwoFree_trace B
      have e : (fun k l => akltOpenState 2 B (Fin.snoc (α := fun _ => Fin 3)
          (Fin.snoc (α := fun _ => Fin 3) τ k) l))
          = fun k l => trace (akltMatrix k * akltMatrix l * B) := by
        funext k l
        rw [akltOpenState_apply, akltWord_snoc, akltWord_snoc, trace_mul_comm,
          Subsingleton.elim τ Fin.elim0]
        simp [akltWord]
      rw [e]
      exact h
  | succ n ih =>
    have hbond : ∀ x : Fin (n + 1), akltBond x.castSucc.castSucc x.castSucc.succ *ᵥ v = 0
        ↔ ∀ s : Fin 3, akltBond x.castSucc x.succ
          *ᵥ (fun σ => v (Fin.snoc (α := fun _ => Fin 3) σ s)) = 0 := fun x => by
      rw [Fin.succ_castSucc]
      exact akltBond_castSucc_iff Fin.castSucc_lt_succ.ne v
    have hlast := akltBond_last_iff (n := n + 1) v
    rw [← Fin.succ_last] at hlast
    rw [Fin.forall_fin_succ' (n := n + 1)]
    simp only [hbond]
    rw [forall_comm]
    simp only [ih]
    constructor
    · rintro ⟨h1, h2⟩
      choose B hB using h1
      have h3 := hlast.1 h2
      have e : ∀ τ : Fin (n + 1) → Fin 3,
          (fun k l => v (Fin.snoc (α := fun _ => Fin 3) (Fin.snoc (α := fun _ => Fin 3) τ k) l))
            = fun k l => trace (akltMatrix k * B l * akltWord τ) := by
        intro τ
        funext k l
        rw [← congrFun (hB l), akltOpenState_apply, akltWord_snoc, ← mul_assoc, trace_mul_comm,
          ← mul_assoc]
      obtain ⟨C, hC⟩ := exists_eq_akltMatrix_mul B fun τ => e τ ▸ h3 τ
      exact ⟨C, hsnoc _ v B hB C hC⟩
    · rintro ⟨B, rfl⟩
      refine ⟨fun s => ⟨akltMatrix s * B, funext fun σ => (akltOpenState_snoc B σ s).symm⟩,
        hlast.2 fun τ => ?_⟩
      have e : (fun k l => akltOpenState (n + 3) B (Fin.snoc (α := fun _ => Fin 3)
          (Fin.snoc (α := fun _ => Fin 3) τ k) l))
          = fun k l => trace (akltMatrix k * akltMatrix l * (B * akltWord τ)) := by
        funext k l
        rw [akltOpenState_apply, akltWord_snoc, akltWord_snoc, ← mul_assoc, ← mul_assoc,
          trace_mul_comm, ← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [e]
      exact isSpinTwoFree_trace _

/-- The Hamiltonian `∑_x P₂(x, x+1)` of the open chain of `n + 1` sites. -/
noncomputable def akltOpenHamiltonian (n : ℕ) : SpinOp (Fin (n + 1)) 2 :=
  ∑ x : Fin n, akltBond x.castSucc x.succ

/-- The Hamiltonian of the open chain is nonnegative. -/
theorem posSemidef_akltOpenHamiltonian (n : ℕ) : (akltOpenHamiltonian n).PosSemidef :=
  posSemidef_sum univ fun _ _ => posSemidef_akltBond Fin.castSucc_lt_succ.ne

/-- A state of the open chain has the energy zero exactly if every bond term annihilates it. -/
private theorem akltOpenHamiltonian_mulVec_eq_zero_iff_bonds (n : ℕ)
    (v : Config (fun _ : Fin (n + 1) => Fin (2 + 1)) → ℂ) :
    akltOpenHamiltonian n *ᵥ v = 0 ↔ ∀ x : Fin n, akltBond x.castSucc x.succ *ᵥ v = 0 := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · exact mulVec_eq_zero_of_sum_posSemidef
      (fun _ _ => posSemidef_akltBond Fin.castSucc_lt_succ.ne) h (mem_univ x)
  · rw [akltOpenHamiltonian, sum_mulVec]
    exact sum_eq_zero fun x _ => h x

/-- **The ground states of the open AKLT chain** of at least two sites are the matrix product states
with an arbitrary matrix at the boundary. -/
theorem akltOpenHamiltonian_mulVec_eq_zero_iff (n : ℕ)
    (v : Config (fun _ : Fin (n + 2) => Fin (2 + 1)) → ℂ) :
    akltOpenHamiltonian (n + 1) *ᵥ v = 0 ↔ ∃ B, akltOpenState (n + 2) B = v := by
  rw [akltOpenHamiltonian_mulVec_eq_zero_iff_bonds, forall_akltBond_iff]

/-- **The open AKLT chain has four ground states**: the space of states of energy zero has the
dimension `4`. -/
theorem finrank_ker_akltOpenHamiltonian (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker (akltOpenHamiltonian (n + 1)).mulVecLin) = 4 := by
  have h : LinearMap.ker (akltOpenHamiltonian (n + 1)).mulVecLin
      = LinearMap.range (akltOpenState (n + 2)) := by
    ext v
    exact akltOpenHamiltonian_mulVec_eq_zero_iff n v
  rw [h, LinearMap.finrank_range_of_inj (akltOpenState_injective n), Module.finrank_matrix]
  simp

/-! ### The ring -/

/-- **The ground state of the AKLT ring is unique**: on a ring of at least three sites a state has
the energy zero exactly if it is a multiple of the matrix product state. -/
theorem akltHamiltonian_mulVec_eq_zero_iff (N : ℕ)
    (ψ : Config (fun _ : Fin (N + 3) => Fin (2 + 1)) → ℂ) :
    akltHamiltonian (N + 3) *ᵥ ψ = 0 ↔ ∃ c : ℂ, ψ = c • akltState (N + 3) := by
  have hne : ∀ x : Fin (N + 3), x ≠ x + 1 := fun x h =>
    one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm))
  constructor
  · intro h
    have hbond : ∀ x : Fin (N + 3), akltBond x (x + 1) *ᵥ ψ = 0 := fun x =>
      mulVec_eq_zero_of_sum_posSemidef (fun y _ => posSemidef_akltBond (hne y)) h (mem_univ x)
    obtain ⟨B, hB⟩ := (forall_akltBond_iff (N + 1) ψ).1 fun x => by
      rw [← Fin.coeSucc_eq_succ]
      exact hbond x.castSucc
    -- the bond that closes the ring
    have hlast := hbond (Fin.last (N + 2))
    rw [Fin.last_add_one, akltBond_mulVec_eq_zero_iff (Fin.last_pos' (n := N + 2)).ne'] at hlast
    have hfree : ∀ τ : Fin (N + 1) → Fin 3,
        IsSpinTwoFree fun a b => trace (akltMatrix a * B * akltMatrix b * akltWord τ) := by
      intro τ
      have e : (fun a b => ψ (Function.update (Function.update
          (Fin.cons (α := fun _ => Fin 3) 0 (Fin.snoc (α := fun _ => Fin 3) τ 0))
          (Fin.last (N + 2)) a) 0 b))
          = fun a b => trace (akltMatrix a * B * akltMatrix b * akltWord τ) := by
        funext a b
        rw [← Fin.succ_last, ← Fin.cons_update, Fin.update_snoc_last, Fin.update_cons_zero, ← hB,
          akltOpenState_apply, akltWord_cons, akltWord_snoc, ← mul_assoc, ← mul_assoc,
          trace_mul_comm, ← mul_assoc, ← mul_assoc]
      exact e ▸ hlast _
    have key : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, (∃ i, ∀ j, T i j = 0) →
        (∀ τ : Fin (N + 1) → Fin 3, trace (T * akltWord τ) = 0) → T = 0 :=
      fun T hT h => eq_zero_of_trace_mul_akltWord hT h
    have h00 : akltMatrix 0 * B * akltMatrix 0 = 0 :=
      key _ ⟨1, fun j => by
        simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]⟩
        fun τ => (hfree τ).two
    have h22 : akltMatrix 2 * B * akltMatrix 2 = 0 :=
      key _ ⟨0, fun j => by
        simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]⟩
        fun τ => (hfree τ).negTwo
    have b10 : B 1 0 = 0 := by
      have := congrFun (congrFun h00 0) 1
      simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] using this
    have b01 : B 0 1 = 0 := by
      have := congrFun (congrFun h22 1) 0
      simpa [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] using this
    have h01 : akltMatrix 0 * B * akltMatrix 1 + akltMatrix 1 * B * akltMatrix 0 = 0 :=
      key _ ⟨1, fun j => by
        fin_cases j <;>
          simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, b10]⟩
        fun τ => by rw [add_mul, trace_add]; exact (hfree τ).one
    have b11 : B 1 1 = B 0 0 := by
      have := congrFun (congrFun h01 0) 1
      simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] at this
      linear_combination (1 / 2 : ℂ) * this
    have hBc : B = B 0 0 • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b01, b10, b11]
    exact ⟨B 0 0, by rw [← hB, hBc, map_smul, akltOpenState_one]; simp⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, akltHamiltonian_mulVec_akltState (N + 1), smul_zero]

end PhysicsMath.CondensedMatter.QuantumSpins
