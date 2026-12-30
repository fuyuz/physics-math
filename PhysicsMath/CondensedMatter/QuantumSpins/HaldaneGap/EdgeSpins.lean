module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.GroundStates
public import PhysicsMath.CondensedMatter.QuantumSpins.SublatticeSinglet

/-!
# The spins one half at the ends of the open AKLT chain

Take the ground state `σ ↦ tr(E_{00} A_{σ_0} ⋯ A_{σ_{n-1}})` of the open chain of `n` sites
`0, …, n - 1`. Its magnetization is concentrated at the ends and decays exponentially into the
chain: on a long chain `⟨S^z_x⟩ → (2/3) (-1/3)^x`, and the sum over `x` is `1/2`. The end of a
chain of spins `1` carries a spin one half. On the finite chain the total `S^z` of this state is
zero, because the other end carries the opposite spin.

The four ground states form two multiplets of the total spin, a singlet and a triplet, as two
spins one half do.

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltEdgeState n`: the ground state with `E_{00}` at the boundary

## Main results
- `akltEdgeState_dotProduct_self`, `akltEdgeState_magnetization`
- `tendsto_akltEdgeState_magnetization`, `hasSum_akltEdge_spin`
- `totalSpinSq_mulVec_akltOpenState`: the total spins of the ground states are `0` and `1`

## References
- I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, Commun. Math. Phys. 115, 477 (1988)
- T. Kennedy, H. Tasaki, Commun. Math. Phys. 147, 431 (1992)
-/

@[expose] public section

open Matrix Finset Filter
open scoped ComplexOrder Kronecker Topology

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.AngularMomentum
  PhysicsMath.Mathematics

/-! ### The magnetization at the ends -/

/-- The ground state of the open chain of `n` sites with the matrix `E_{00}` at the boundary. -/
def akltEdgeState (n : ℕ) : Config (fun _ : Fin n => Fin (2 + 1)) → ℂ :=
  akltOpenState n !![1, 0; 0, 0]

/-- The edge state is a ground state of the open chain. -/
theorem akltOpenHamiltonian_mulVec_akltEdgeState (n : ℕ) :
    akltOpenHamiltonian (n + 1) *ᵥ akltEdgeState (n + 2) = 0 :=
  (akltOpenHamiltonian_mulVec_eq_zero_iff n _).2 ⟨_, rfl⟩

private theorem akltEdgeState_apply {n : ℕ} (σ : Fin n → Fin 3) :
    akltEdgeState n σ = akltWord σ 0 0 := by
  rw [akltEdgeState, akltOpenState_apply, trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem star_akltEdgeState (n : ℕ) : star (akltEdgeState n) = akltEdgeState n := by
  funext σ
  have h : ∀ a, (akltMatrix a).map (starRingEnd ℂ) = akltMatrix a := by
    intro a
    ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [akltMatrix, map_ofNat]
  have h' : (starRingEnd ℂ).mapMatrix (akltWord σ) = akltWord σ := by
    rw [akltWord, map_list_prod, List.map_ofFn]
    simp only [Function.comp_def, RingHom.mapMatrix_apply, h]
  rw [Pi.star_apply, akltEdgeState_apply, ← starRingEnd_apply]
  exact congrFun (congrFun h' 0) 0

/-- The square of the edge state, with weights at the sites, as an entry of a product of transfer
matrices. -/
private theorem sum_weight_akltEdgeState_sq {n : ℕ} (w : Fin n → Fin 3 → ℂ) :
    ∑ σ : Fin n → Fin 3, (∏ i, w i (σ i)) * (akltEdgeState n σ * akltEdgeState n σ)
      = (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a)).prod (0, 0) (0, 0) := by
  have h : ∀ {M : ℕ} (c : Fin M → ℂ) (B : Fin M → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (List.ofFn fun i => c i • B i).prod = (∏ i, c i) • (List.ofFn B).prod := by
    intro M c B
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
        smul_mul_smul_comm]
  rw [← sum_prod_ofFn, Matrix.sum_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [h, Matrix.smul_apply, smul_eq_mul, prod_ofFn_kronecker, kroneckerMap_apply,
    akltEdgeState_apply]
  rfl

private theorem akltTransferProj_corner : akltTransferProj (0, 0) (0, 0) = 1 / 2 := by
  simp [akltTransferProj, akltTransfer, akltMatrix, Fin.sum_univ_three, Matrix.add_apply,
    kroneckerMap_apply]
  norm_num

/-- **The norm of the edge state.** -/
theorem akltEdgeState_dotProduct_self (n : ℕ) :
    star (akltEdgeState n) ⬝ᵥ akltEdgeState n = (3 ^ n + (-1) ^ n) / 2 := by
  have h := sum_weight_akltEdgeState_sq (n := n) fun _ _ => 1
  simp only [prod_const_one, one_mul, one_smul, List.ofFn_const, List.prod_replicate] at h
  rw [star_akltEdgeState]
  refine h.trans ?_
  rw [← akltTransfer, akltTransfer_pow, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.sub_apply, akltTransferProj_corner, one_apply_eq, smul_eq_mul, smul_eq_mul]
  ring

private theorem corner_transferZ :
    let P := akltTransferProj
    (P * akltTransferZ * P) (0, 0) (0, 0) = 0
      ∧ (P * akltTransferZ * (1 - P)) (0, 0) (0, 0) = -1
      ∧ ((1 - P) * akltTransferZ * P) (0, 0) (0, 0) = 1
      ∧ ((1 - P) * akltTransferZ * (1 - P)) (0, 0) (0, 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [akltTransferZ, akltTransferProj, akltTransfer, akltMatrix, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.add_apply,
      kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply]
    norm_num

/-- **The magnetization of the edge state**: `⟨S^z_x⟩ ⟨ψ, ψ⟩` on the chain of `n` sites. -/
theorem akltEdgeState_magnetization {n : ℕ} (x : Fin n) :
    star (akltEdgeState n) ⬝ᵥ (spin 2 x 2 *ᵥ akltEdgeState n)
      = (-1) ^ (x : ℕ) * (3 ^ (n - 1 - x) + (-1) ^ n * 3 ^ (x : ℕ)) := by
  obtain ⟨β, hβ⟩ : ∃ β, n = x + β + 1 := ⟨n - 1 - x, by omega⟩
  set w : Fin n → Fin 3 → ℂ := fun i a => if i = x then 1 - ((a : ℕ) : ℂ) else 1 with hw
  have h1 : star (akltEdgeState n) ⬝ᵥ (spin 2 x 2 *ᵥ akltEdgeState n)
      = ∑ σ : Fin n → Fin 3, (∏ i, w i (σ i)) * (akltEdgeState n σ * akltEdgeState n σ) := by
    rw [star_akltEdgeState, spin_two_eq_diagonal, dotProduct]
    refine sum_congr rfl fun σ _ => ?_
    rw [mulVec_diagonal]
    simp only [hw, Finset.prod_ite_eq', mem_univ, ite_true]
    push_cast
    ring
  have h2 : (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a))
      = List.replicate x akltTransfer ++ akltTransferZ :: List.replicate β akltTransfer := by
    have hentry : ∀ i, ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a)
        = if i = x then akltTransferZ else akltTransfer := by
      intro i
      simp only [hw, akltTransferZ, akltTransfer]
      split_ifs
      · rfl
      · simp only [one_smul]
    refine List.ext_getElem (by simp; omega) fun j h _ => ?_
    rw [List.length_ofFn] at h
    simp only [List.getElem_ofFn, hentry, List.getElem_append, List.getElem_cons,
      List.getElem_replicate, List.length_replicate, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  rw [h1, sum_weight_akltEdgeState_sq, h2, List.prod_append, List.prod_cons, List.prod_replicate,
    List.prod_replicate, akltTransfer_pow, akltTransfer_pow, ← mul_assoc,
    show n - 1 - (x : ℕ) = β by omega]
  obtain ⟨t1, t2, t3, t4⟩ := corner_transferZ
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    t1, t2, t3, t4, smul_eq_mul]
  have h1 : ((-1 : ℂ) ^ (x : ℕ)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hpow : (-1 : ℂ) ^ n = (-1) ^ (x : ℕ) * (-1) ^ β * (-1) := by
    conv_lhs => rw [hβ]
    rw [pow_succ, pow_add]
  rw [hpow]
  linear_combination ((-1 : ℂ) ^ β * 3 ^ (x : ℕ)) * h1

/-- **The spin one half at the end of the chain**: on long chains `⟨S^z_x⟩ → (2/3) (-1/3)^x`. -/
theorem tendsto_akltEdgeState_magnetization (x : ℕ) :
    Tendsto (fun β : ℕ => star (akltEdgeState (x + β + 1))
          ⬝ᵥ (spin 2 (⟨x, by omega⟩ : Fin (x + β + 1)) 2 *ᵥ akltEdgeState (x + β + 1))
        / (star (akltEdgeState (x + β + 1)) ⬝ᵥ akltEdgeState (x + β + 1)))
      atTop (𝓝 (2 / 3 * (-1 / 3) ^ x)) := by
  have hq : Tendsto (fun β : ℕ => (-1 / 3 : ℂ) ^ β) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [norm_div, norm_neg, norm_one, RCLike.norm_ofNat]
    norm_num
  set c : ℂ := (-1 / 3) ^ (x + 1) with hc
  have h : Tendsto (fun β : ℕ => -2 * c * (1 + (-1) ^ (x + 1) * 3 ^ x * (-1 / 3) ^ β)
        / (1 + c * (-1 / 3) ^ β)) atTop
      (𝓝 (-2 * c * (1 + (-1) ^ (x + 1) * 3 ^ x * 0) / (1 + c * 0))) :=
    (((hq.const_mul _).const_add 1).const_mul _).div ((hq.const_mul c).const_add 1)
      (by rw [mul_zero, add_zero]; exact one_ne_zero)
  have hlim : -2 * c * (1 + (-1) ^ (x + 1) * 3 ^ x * 0) / (1 + c * 0)
      = 2 / 3 * (-1 / 3) ^ x := by
    rw [hc, pow_succ]
    ring
  rw [hlim] at h
  refine h.congr fun β => ?_
  rw [akltEdgeState_magnetization, akltEdgeState_dotProduct_self,
    show x + β + 1 - 1 - x = β by omega]
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have e : ∀ k : ℕ, (-1 / 3 : ℂ) ^ k = (-1) ^ k / 3 ^ k := fun k => div_pow _ _ _
  have hden : (1 : ℂ) + c * (-1 / 3) ^ β
      = (3 ^ (x + β + 1) + (-1) ^ (x + β + 1)) / 3 ^ (x + β + 1) := by
    rw [hc, ← pow_add, e, show x + 1 + β = x + β + 1 by omega, add_div,
      div_self (pow_ne_zero _ h3)]
  have hnum : -2 * c * (1 + (-1) ^ (x + 1) * 3 ^ x * (-1 / 3) ^ β)
      = 2 * ((-1) ^ x * (3 ^ β + (-1) ^ (x + β + 1) * 3 ^ x)) / 3 ^ (x + β + 1) := by
    rw [hc, e, e]
    simp only [pow_add, pow_one]
    field_simp
  rw [hden, hnum, div_div_div_cancel_right₀ (pow_ne_zero _ h3), div_div_eq_mul_div,
    mul_comm (2 : ℂ)]

/-- The magnetizations of one end of a long chain add up to the spin `1/2`. -/
theorem hasSum_akltEdge_spin : HasSum (fun x : ℕ => (2 / 3 * (-1 / 3) ^ x : ℂ)) (1 / 2) := by
  have h : ‖(-1 / 3 : ℂ)‖ < 1 := by
    rw [norm_div, norm_neg, norm_one, RCLike.norm_ofNat]
    norm_num
  have := (hasSum_geometric_of_norm_lt_one h).mul_left (2 / 3 : ℂ)
  rwa [show (2 / 3 : ℂ) * (1 - -1 / 3)⁻¹ = 1 / 2 by norm_num] at this

/-! ### The total spins of the ground states -/

/-- If `M` rotates the matrices `A_a` by the commutator with `t`, the sum of `M` over the sites
acts on a word by the commutator with `t`. -/
private theorem sum_update_akltWord {M : Matrix (Fin 3) (Fin 3) ℂ} {t : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ a, ∑ k, M a k • akltMatrix k = t * akltMatrix a - akltMatrix a * t) {n : ℕ}
    (σ : Fin n → Fin 3) :
    ∑ x, ∑ k, M (σ x) k • akltWord (Function.update σ x k) = t * akltWord σ - akltWord σ * t := by
  induction n with
  | zero => simp [akltWord]
  | succ n ih =>
    obtain ⟨s, τ, rfl⟩ : ∃ s τ, σ = Fin.cons (α := fun _ => Fin 3) s τ :=
      ⟨_, _, (Fin.cons_self_tail σ).symm⟩
    have h0 : ∑ k, M s k • akltWord (Fin.cons (α := fun _ => Fin 3) k τ)
        = (t * akltMatrix s - akltMatrix s * t) * akltWord τ := by
      rw [← h, sum_mul]
      exact sum_congr rfl fun k _ => by rw [akltWord_cons, smul_mul_assoc]
    have h1 : ∑ x : Fin n, ∑ k, M (τ x) k
          • akltWord (Fin.cons (α := fun _ => Fin 3) s (Function.update τ x k))
        = akltMatrix s * (t * akltWord τ - akltWord τ * t) := by
      rw [← ih, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [akltWord_cons, mul_smul_comm]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
    rw [h0, h1, akltWord_cons]
    noncomm_ring

/-- A sum over the sites of a one spin operator `M` acts on the ground states by a commutator of
the matrix at the boundary. -/
private theorem sum_onSite_mulVec_akltOpenState {M : Matrix (Fin 3) (Fin 3) ℂ}
    {t : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ a, ∑ k, M a k • akltMatrix k = t * akltMatrix a - akltMatrix a * t) (n : ℕ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ x : Fin n, onSite (Q := fun _ : Fin n => Fin (2 + 1)) x M) *ᵥ akltOpenState n B
      = akltOpenState n (B * t - t * B) := by
  funext σ
  have h1 : (∑ x : Fin n, onSite (Q := fun _ : Fin n => Fin (2 + 1)) x M
        *ᵥ akltOpenState n B) σ
      = trace (B * ∑ x, ∑ k, M (σ x) k • akltWord (Function.update σ x k)) := by
    rw [Finset.sum_apply, mul_sum, trace_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [onSite_mulVec_apply, mul_sum, trace_sum]
    exact sum_congr rfl fun k _ => by
      rw [mul_smul_comm, trace_smul, smul_eq_mul, akltOpenState_apply]
  rw [sum_mulVec, h1, sum_update_akltWord h, akltOpenState_apply, mul_sub, sub_mul, trace_sub,
    trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B (akltWord σ) t, mul_assoc t]

private theorem spinMatrix_two_two : spinMatrix 2 2 = diagonal ![1, 0, -1] := by
  rw [spinMatrix_two]
  congr 1
  funext k
  fin_cases k <;> norm_num

private theorem raise_akltMatrix (a : Fin 3) :
    ∑ k, (spinMatrix 2 0 + Complex.I • spinMatrix 2 1) a k • akltMatrix k
      = !![0, 0; ((√2 : ℝ) : ℂ) / 2, 0] * akltMatrix a
        - akltMatrix a * !![0, 0; ((√2 : ℝ) : ℂ) / 2, 0] := by
  have h3 : ∀ i j : Fin 3, raiseMatrix 1 2 i j
      = if (i : ℕ) + 1 = j then ((√2 : ℝ) : ℂ) else 0 := by
    intro i j
    unfold raiseMatrix
    refine ite_congr rfl (fun hij => ?_) fun _ => rfl
    have : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  rw [spinMatrix_raise]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [h3, akltMatrix, Fin.sum_univ_three]
  ring

private theorem lower_akltMatrix (a : Fin 3) :
    ∑ k, (spinMatrix 2 0 - Complex.I • spinMatrix 2 1) a k • akltMatrix k
      = !![0, ((√2 : ℝ) : ℂ); 0, 0] * akltMatrix a
        - akltMatrix a * !![0, ((√2 : ℝ) : ℂ); 0, 0] := by
  have h3 : ∀ i j : Fin 3, raiseMatrix 1 2 i j
      = if (i : ℕ) + 1 = j then ((√2 : ℝ) : ℂ) else 0 := by
    intro i j
    unfold raiseMatrix
    refine ite_congr rfl (fun hij => ?_) fun _ => rfl
    have : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  rw [spinMatrix_lower]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [h3, akltMatrix, Fin.sum_univ_three, conjTranspose_apply]
  ring

private theorem third_akltMatrix (a : Fin 3) :
    ∑ k, spinMatrix 2 2 a k • akltMatrix k
      = !![1 / 2, 0; 0, -(1 / 2)] * akltMatrix a - akltMatrix a * !![1 / 2, 0; 0, -(1 / 2)] := by
  rw [spinMatrix_two_two]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [akltMatrix, Fin.sum_univ_three] <;> ring

/-- **The total spins of the ground states** of the open chain: the state with the identity at the
boundary has total spin `0`, the states with a traceless matrix have total spin `1`. -/
theorem totalSpinSq_mulVec_akltOpenState (n : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    totalSpinSq 2 univ *ᵥ akltOpenState n B
      = akltOpenState n ((2 : ℂ) • B - trace B • 1) := by
  have hsum : ∀ (c : ℂ) (a b : Fin 3), totalSpin 2 (univ : Finset (Fin n)) a
        + c • totalSpin 2 univ b
      = ∑ x : Fin n, onSite x (spinMatrix 2 a + c • spinMatrix 2 b) := fun c a b => by
    simp only [totalSpin, spin, map_add, map_smul, sum_add_distrib, smul_sum]
  have hup : totalRaise 2 (univ : Finset (Fin n))
      = ∑ x : Fin n, onSite x (spinMatrix 2 0 + Complex.I • spinMatrix 2 1) := hsum _ _ _
  have hdown : totalLower 2 (univ : Finset (Fin n))
      = ∑ x : Fin n, onSite x (spinMatrix 2 0 - Complex.I • spinMatrix 2 1) := by
    simpa only [neg_smul, ← sub_eq_add_neg, totalLower] using hsum (-Complex.I) 0 1
  have hz : totalSpin 2 (univ : Finset (Fin n)) 2 = ∑ x : Fin n, onSite x (spinMatrix 2 2) := rfl
  rw [totalSpinSq_eq_lower_mul_raise, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    hup, hdown, hz, sum_onSite_mulVec_akltOpenState raise_akltMatrix,
    sum_onSite_mulVec_akltOpenState lower_akltMatrix,
    sum_onSite_mulVec_akltOpenState third_akltMatrix,
    sum_onSite_mulVec_akltOpenState third_akltMatrix, ← map_add, ← map_add]
  congr 1
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, vecMul, dotProduct] <;>
    ring_nf <;> rw [sq, h2] <;> ring

end PhysicsMath.CondensedMatter.QuantumSpins
