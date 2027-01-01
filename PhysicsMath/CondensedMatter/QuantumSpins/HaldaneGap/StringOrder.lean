module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.GroundStates

/-!
# The hidden antiferromagnetic order of the AKLT chain

The spin correlations of the AKLT state decay exponentially, `(4/3) (-1/3)^r`
(`tendsto_akltState_correlation`). Still the state is ordered: in every configuration with a
nonzero amplitude the sites with `S^z ≠ 0` have alternating signs, with arbitrarily many sites
with `S^z = 0` between them. The string order parameter of den Nijs and Rommelse,
`⟨S^z_0 e^{iπ ∑_{0<k<r} S^z_k} S^z_r⟩`, measures this order: on a ring of `N` sites it equals
`-(4/9) (3^N + 9 (-1)^N) / (3^N + 3 (-1)^N)` for every `0 < r < N`, and tends to `-4/9`.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltPhase`: `e^{iπ S^z}` of one spin `1`
- `akltStringOperator r`: `S^z_0 (∏_{0<k<r} e^{iπ S^z_k}) S^z_r`

## Main results
- `akltState_alternating`: the hidden antiferromagnetic order
- `exp_spinMatrix_two`: `akltPhase = e^{iπ S^z}`
- `akltState_stringOrder`, `akltState_stringOrder_div`, `tendsto_akltState_stringOrder`

## References
- M. den Nijs, K. Rommelse, *Preroughening transitions in crystal surfaces and valence-bond phases
  in quantum spin chains*, Phys. Rev. B 40, 4709 (1989)
- T. Kennedy, H. Tasaki, *Hidden symmetry breaking and the Haldane phase in S=1 quantum spin
  chains*, Commun. Math. Phys. 147, 431 (1992)
-/

@[expose] public section

open Matrix Finset Filter
open scoped ComplexOrder Kronecker Topology

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

/-! ### The hidden order of the configurations -/

/-- Between two equal matrices `A_{S^z = ±1}` only matrices of `S^z = 0` give zero. -/
private theorem akltMatrix_mul_pow_mul {a : Fin 3} (ha : a ≠ 1) (k : ℕ) :
    akltMatrix a * akltMatrix 1 ^ k * akltMatrix a = 0 := by
  have h : akltMatrix 1 ^ k = !![1, 0; 0, (-1) ^ k] := by
    rw [← akltWord_const_one, akltWord, List.ofFn_const, List.prod_replicate]
  rw [h]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl ha
      | simp [akltMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Hidden antiferromagnetic order**: in a configuration with a nonzero amplitude, two sites with
`S^z ≠ 0` that have only sites with `S^z = 0` between them have opposite `S^z`. -/
theorem akltState_alternating {L : ℕ} {σ : Fin L → Fin 3} (h : akltState L σ ≠ 0) {i j : Fin L}
    (hij : i < j) (hi : σ i ≠ 1) (hbetween : ∀ k, i < k → k < j → σ k = 1) : σ i ≠ σ j := by
  intro he
  refine h ?_
  set l := List.ofFn fun k => akltMatrix (σ k) with hl
  have hlen : l.length = L := List.length_ofFn
  have hget : ∀ k (hk : k < l.length), l[k] = akltMatrix (σ ⟨k, hlen ▸ hk⟩) := fun k hk => by
    simp only [hl, List.getElem_ofFn]
  have hmid : (l.drop (i + 1)).take (j - i - 1)
      = List.replicate (j - i - 1) (akltMatrix 1) := by
    refine List.eq_replicate_iff.2 ⟨by simp [hlen]; omega, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [List.length_take, List.length_drop, hlen] at hk
    rw [List.getElem_take, List.getElem_drop, hget, hbetween]
    · exact Fin.lt_def.2 (by dsimp only; omega)
    · exact Fin.lt_def.2 (by dsimp only; omega)
  have hsplit : l = l.take i ++ (akltMatrix (σ i)
      :: List.replicate (j - i - 1) (akltMatrix 1) ++ akltMatrix (σ j) :: l.drop (j + 1)) := by
    have hi' : (i : ℕ) < l.length := hlen.symm ▸ i.2
    have hj' : (j : ℕ) < l.length := hlen.symm ▸ j.2
    have h1 : l.drop (i + 1) = (l.drop (i + 1)).take (j - i - 1) ++ l.drop j := by
      conv_lhs => rw [← List.take_append_drop (j - i - 1) (l.drop (i + 1))]
      rw [List.drop_drop]
      congr 2
      omega
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi', h1, hmid,
      List.drop_eq_getElem_cons hj', hget _ hi', hget _ hj']
    rw [List.cons_append]
  have hzero : akltMatrix (σ i) * akltMatrix 1 ^ (j - i - 1 : ℕ) * akltMatrix (σ j) = 0 := by
    rw [← he]
    exact akltMatrix_mul_pow_mul hi _
  rw [akltState, akltWord, ← hl, hsplit, List.prod_append, List.prod_append, List.prod_cons,
    List.prod_cons, List.prod_replicate, ← mul_assoc (akltMatrix (σ i) * _), hzero, zero_mul,
    mul_zero, trace_zero]

/-- The amplitudes of the ring are invariant under rotations of the ring, so
`akltState_alternating` also applies across the point where the ring is cut. -/
theorem akltState_rotate {L : ℕ} [NeZero L] (σ : Fin L → Fin 3) (x : Fin L) :
    akltState L (fun i => σ (i + x)) = akltState L σ :=
  trace_prod_ofFn_rotate (fun i => akltMatrix (σ i)) x

/-! ### The string order parameter -/

/-- `e^{iπ S^z}` of one spin `1`. -/
def akltPhase : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![-1, 1, -1]

/-- `akltPhase` is the exponential of `iπ S^z`. -/
theorem exp_spinMatrix_two :
    NormedSpace.exp ((Real.pi * Complex.I) • spinMatrix 2 2) = akltPhase := by
  have h : (Real.pi * Complex.I) • spinMatrix 2 2
      = diagonal ![(Real.pi * Complex.I), 0, -(Real.pi * Complex.I)] := by
    rw [spinMatrix_two, ← diagonal_smul]
    congr 1
    funext k
    fin_cases k <;> norm_num
  rw [h, Matrix.exp_diagonal, akltPhase]
  congr 1
  funext k
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases k <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The string operator `S^z_0 (∏_{0<k<r} e^{iπ S^z_k}) S^z_r`, as the ordered product over the
sites of the operators of the single sites. -/
noncomputable def akltStringOperator {L : ℕ} [NeZero L] (r : Fin L) : SpinOp (Fin L) 2 :=
  (List.ofFn fun i : Fin L =>
    if i = 0 ∨ i = r then spin 2 i 2 else if i < r then onSite i akltPhase else 1).prod

/-- The diagonal entries of the operators at the sites in `akltStringOperator`. -/
private def stringWeight {L : ℕ} [NeZero L] (r i : Fin L) (a : Fin 3) : ℂ :=
  if i = 0 ∨ i = r then 1 - ((a : ℕ) : ℂ) else if i < r then (![-1, 1, -1] : Fin 3 → ℂ) a else 1

private theorem akltStringOperator_eq_diagonal {L : ℕ} [NeZero L] (r : Fin L) :
    akltStringOperator r = diagonal fun σ => ∏ i, stringWeight r i (σ i) := by
  have hsite : ∀ i : Fin L,
      (if i = 0 ∨ i = r then spin 2 i 2 else if i < r then onSite i akltPhase else 1)
        = diagonalRingHom (Config fun _ : Fin L => Fin (2 + 1)) ℂ
            fun σ => stringWeight r i (σ i) := by
    intro i
    rw [diagonalRingHom_apply]
    unfold stringWeight
    split_ifs with h1 h2
    · rw [spin_two_eq_diagonal]
      congr 1
      funext σ
      norm_num
    · ext σ τ
      rw [onSite_apply, diagonal_apply, akltPhase]
      split_ifs with h3 h4 h4
      · rw [h4, diagonal_apply_eq]
      · rw [diagonal_apply_ne]
        exact fun hi => h4 (funext fun y => by
          rcases eq_or_ne y i with rfl | hy
          · exact hi
          · exact h3 y hy)
      · exact absurd (fun y _ => congrFun h4 y) h3
      · rfl
    · rw [diagonal_one]
  rw [akltStringOperator, funext hsite]
  have : ∀ f : Fin L → (Config fun _ : Fin L => Fin (2 + 1)) → ℂ,
      (List.ofFn fun i => diagonalRingHom _ ℂ (f i)).prod = diagonalRingHom _ ℂ (∏ i, f i) := by
    intro f
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  rw [this, diagonalRingHom_apply]
  congr 1
  funext σ
  rw [Finset.prod_apply]

/-- The transfer matrix with `e^{iπ S^z}` inserted is conjugate to the transfer matrix. -/
private theorem sum_phase_transfer :
    ∑ a, (![-1, 1, -1] : Fin 3 → ℂ) a • (akltMatrix a ⊗ₖ akltMatrix a)
      = (1 ⊗ₖ !![1, 0; 0, -1]) * akltTransfer * (1 ⊗ₖ !![1, 0; 0, -1]) := by
  rw [akltTransfer, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← kronecker_smul]
  congr 1
  fin_cases a <;> simp [akltMatrix]

private theorem phase_transfer_pow (k : ℕ) :
    ((1 ⊗ₖ !![1, 0; 0, -1] : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * akltTransfer
        * (1 ⊗ₖ !![1, 0; 0, -1])) ^ k
      = (1 ⊗ₖ !![1, 0; 0, -1]) * akltTransfer ^ k * (1 ⊗ₖ !![1, 0; 0, -1]) := by
  set J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ !![1, 0; 0, -1] with hJ
  have hJJ : J * J = 1 := by
    rw [hJ, ← mul_kronecker_mul, one_mul, show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
      * !![1, 0; 0, -1] = 1 by simp [one_fin_two], one_kronecker_one]
  have := Units.conj_pow (⟨J, J, hJJ, hJJ⟩ : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)ˣ)
    akltTransfer k
  exact this

private theorem trace_string :
    let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ !![1, 0; 0, -1]
    let P := akltTransferProj
    trace (akltTransferZ * (J * P * J) * akltTransferZ * P) = -4
      ∧ trace (akltTransferZ * (J * P * J) * akltTransferZ * (1 - P)) = 0
      ∧ trace (akltTransferZ * (J * (1 - P) * J) * akltTransferZ * P) = 0
      ∧ trace (akltTransferZ * (J * (1 - P) * J) * akltTransferZ * (1 - P)) = -4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [akltTransferZ, akltTransferProj, akltTransfer, akltMatrix, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply]
    norm_num

private theorem akltState_stringOrder_aux (α β : ℕ) :
    star (akltState (α + β + 2)) ⬝ᵥ (akltStringOperator (⟨α + 1, by omega⟩ : Fin (α + β + 2))
        *ᵥ akltState (α + β + 2))
      = -(4 / 9) * (3 ^ (α + β + 2) + 9 * (-1) ^ (α + β + 2)) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin (α + β + 2), (r : ℕ) = α + 1 := ⟨⟨α + 1, by omega⟩, rfl⟩
  rw [show (⟨α + 1, _⟩ : Fin (α + β + 2)) = r from Fin.ext hr.symm]
  have h1 : star (akltState (α + β + 2)) ⬝ᵥ (akltStringOperator r *ᵥ akltState (α + β + 2))
      = ∑ σ : Fin (α + β + 2) → Fin 3,
        (∏ i, stringWeight r i (σ i)) * (akltState _ σ * akltState _ σ) := by
    rw [star_akltState, akltStringOperator_eq_diagonal, dotProduct]
    refine sum_congr rfl fun σ _ => ?_
    rw [mulVec_diagonal]
    ring
  have h2 : (List.ofFn fun i => ∑ a, stringWeight r i a • (akltMatrix a ⊗ₖ akltMatrix a))
      = akltTransferZ
          :: List.replicate α (∑ a, (![-1, 1, -1] : Fin 3 → ℂ) a • (akltMatrix a ⊗ₖ akltMatrix a))
        ++ akltTransferZ :: List.replicate β akltTransfer := by
    have hentry : ∀ i, ∑ a, stringWeight r i a • (akltMatrix a ⊗ₖ akltMatrix a)
        = if i = 0 ∨ i = r then akltTransferZ else
            if i < r then ∑ a, (![-1, 1, -1] : Fin 3 → ℂ) a • (akltMatrix a ⊗ₖ akltMatrix a)
            else akltTransfer := by
      intro i
      simp only [stringWeight, akltTransferZ, akltTransfer]
      split_ifs
      · rfl
      · rfl
      · simp only [one_smul]
    refine List.ext_getElem (by simp; omega) fun j h _ => ?_
    rw [List.length_ofFn] at h
    simp only [List.getElem_ofFn, hentry, List.getElem_append, List.getElem_cons,
      List.getElem_replicate, List.length_cons, List.length_replicate, Fin.ext_iff, Fin.val_zero,
      Fin.lt_def, hr]
    split_ifs <;> first | rfl | omega
  rw [h1, sum_weight_akltState_sq, h2, List.prod_append, List.prod_cons, List.prod_cons,
    List.prod_replicate, List.prod_replicate, sum_phase_transfer, phase_transfer_pow,
    akltTransfer_pow, akltTransfer_pow, ← mul_assoc]
  obtain ⟨t1, t2, t3, t4⟩ := trace_string
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, t1, t2, t3,
    t4, smul_eq_mul]
  ring

/-- **The string order of the AKLT state** on the ring of `L` sites, between sites at the distance
`r ≠ 0`: the expectation value does not depend on the distance. -/
theorem akltState_stringOrder {L : ℕ} [NeZero L] {r : Fin L} (hr : r ≠ 0) :
    star (akltState L) ⬝ᵥ (akltStringOperator r *ᵥ akltState L)
      = -(4 / 9) * (3 ^ L + 9 * (-1) ^ L) := by
  obtain ⟨α, hα⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.2 hr)
  obtain ⟨β, rfl⟩ : ∃ β, L = α + β + 2 := ⟨L - α - 2, by omega⟩
  have hlt : α + 1 < α + β + 2 := by omega
  obtain rfl : r = ⟨α + 1, hlt⟩ := Fin.ext hα
  exact akltState_stringOrder_aux α β

/-- The string order parameter as the quotient by the norm of the state. -/
theorem akltState_stringOrder_div {L : ℕ} [NeZero L] {r : Fin L} (hr : r ≠ 0) :
    star (akltState L) ⬝ᵥ (akltStringOperator r *ᵥ akltState L)
        / (star (akltState L) ⬝ᵥ akltState L)
      = -(4 / 9) * (3 ^ L + 9 * (-1) ^ L) / (3 ^ L + 3 * (-1) ^ L) := by
  rw [akltState_stringOrder hr, akltState_dotProduct_self]

/-- **The string order does not decay**: for every distance `r = α + 1` it tends to `-4/9` on long
rings, while the spin correlation decays as `(-1/3)^r`. -/
theorem tendsto_akltState_stringOrder (α : ℕ) :
    Tendsto (fun β : ℕ => star (akltState (α + β + 2))
          ⬝ᵥ (akltStringOperator (⟨α + 1, by omega⟩ : Fin (α + β + 2)) *ᵥ akltState (α + β + 2))
        / (star (akltState (α + β + 2)) ⬝ᵥ akltState (α + β + 2)))
      atTop (𝓝 (-(4 / 9))) := by
  have hq : Tendsto (fun N : ℕ => (-1 / 3 : ℂ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_neg_one_third_lt_one
  have h : Tendsto (fun N : ℕ => -(4 / 9) * (1 + 9 * (-1 / 3 : ℂ) ^ N) / (1 + 3 * (-1 / 3) ^ N))
      atTop (𝓝 (-(4 / 9) * (1 + 9 * 0) / (1 + 3 * 0))) :=
    (((hq.const_mul 9).const_add 1).const_mul _).div ((hq.const_mul 3).const_add 1)
      (by rw [mul_zero, add_zero]; exact one_ne_zero)
  rw [mul_zero, add_zero, mul_zero, add_zero, mul_one, div_one] at h
  have hN : Tendsto (fun β : ℕ => α + β + 2) atTop atTop :=
    tendsto_atTop_mono (fun β => by simp only [id]; omega) tendsto_id
  refine (h.comp hN).congr fun β => ?_
  rw [Function.comp_apply, akltState_stringOrder_div fun h => by simpa using congrArg Fin.val h]
  have h3 : (3 : ℂ) ^ (α + β + 2) ≠ 0 := pow_ne_zero _ three_ne_zero
  have e : (-1 / 3 : ℂ) ^ (α + β + 2) = (-1) ^ (α + β + 2) / 3 ^ (α + β + 2) := div_pow _ _ _
  have h1 : (1 : ℂ) + 9 * (-1 / 3) ^ (α + β + 2)
      = (3 ^ (α + β + 2) + 9 * (-1) ^ (α + β + 2)) / 3 ^ (α + β + 2) := by
    rw [e, add_div, div_self h3, mul_div_assoc]
  have h2 : (1 : ℂ) + 3 * (-1 / 3) ^ (α + β + 2)
      = (3 ^ (α + β + 2) + 3 * (-1) ^ (α + β + 2)) / 3 ^ (α + β + 2) := by
    rw [e, add_div, div_self h3, mul_div_assoc]
  rw [h1, h2, ← mul_div_assoc, div_div_div_cancel_right₀ h3]

end PhysicsMath.CondensedMatter.QuantumSpins
