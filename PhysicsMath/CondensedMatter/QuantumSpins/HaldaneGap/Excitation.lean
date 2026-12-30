module

public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.Gap
public import PhysicsMath.CondensedMatter.QuantumSpins.HaldaneGap.StringOrder

/-!
# An excitation of the AKLT chain, and an upper bound for the gap

On a ring of even length `N ≥ 4` the staggered spin wave `u = ∑_x (-1)^x S^z_x ψ` on the ground
state `ψ` is orthogonal to `ψ`, and

`⟨u, H u⟩ / ⟨u, u⟩ = (10/27) (3^N - 9) / (3^N - 1) < 10/27`.

With the lower bound of `Gap.lean` this shows that **the lowest excitation energy of the ring lies
between `1/6` and `10/27`** (numerically it is `0.350` on long rings).

## Physical assumptions
None beyond the postulates of quantum mechanics; the Hamiltonian describes the system.

## Main definitions
- `akltSpinWave N`: the state `∑_x (-1)^x S^z_x ψ`

## Main results
- `akltState_dotProduct_akltSpinWave`: it is orthogonal to the ground state
- `akltSpinWave_dotProduct_self`, `akltSpinWave_energy`
- `exists_akltHamiltonian_excitation`: there is an energy in `[1/6, 10/27)`

## References
- D. P. Arovas, A. Auerbach, F. D. M. Haldane, Phys. Rev. Lett. 60, 531 (1988)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder Kronecker

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

/-- The staggered spin wave `∑_x (-1)^x S^z_x ψ` on the ground state of the ring. -/
noncomputable def akltSpinWave (N : ℕ) : Config (fun _ : Fin N => Fin (2 + 1)) → ℂ :=
  ∑ x : Fin N, (-1 : ℂ) ^ (x : ℕ) • (spin 2 x 2 *ᵥ akltState N)

/-! ### Invariance under rotations of the ring -/

/-- A bond term looks the same after a relabelling of the sites. -/
private theorem akltBond_relabel {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (e : Λ ≃ Λ) {i j : Λ}
    (hij : i ≠ j) (σ τ : Config fun _ : Λ => Fin (2 + 1)) :
    akltBond (e i) (e j) σ τ = akltBond i j (σ ∘ e) (τ ∘ e) := by
  have h : (∀ z, z ≠ e i → z ≠ e j → σ z = τ z) ↔ ∀ z, z ≠ i → z ≠ j → σ (e z) = τ (e z) := by
    refine ⟨fun h z hi hj => h _ (e.injective.ne hi) (e.injective.ne hj), fun h z hi hj => ?_⟩
    have := h (e.symm z) (fun h => hi (by rw [← h, e.apply_symm_apply]))
      fun h => hj (by rw [← h, e.apply_symm_apply])
    rwa [e.apply_symm_apply] at this
  rw [akltBond_apply hij, akltBond_apply (e.injective.ne hij)]
  simp only [Function.comp_apply, h]

/-- A sum over the configurations of the ring is invariant under rotations. -/
private theorem sum_rotate {L : ℕ} [NeZero L] (x : Fin L) (f : (Fin L → Fin 3) → ℂ) :
    ∑ σ : Fin L → Fin 3, f (fun i => σ (i + x)) = ∑ σ, f σ :=
  Equiv.sum_comp (Equiv.arrowCongr (Equiv.addRight x).symm (Equiv.refl (Fin 3))) f

/-! ### The norm -/

/-- The eigenvalue of `S^z` in the state `a`. -/
private def mz (a : Fin 3) : ℂ := 1 - ((a : ℕ) : ℂ)

private theorem spin_two_mulVec_apply {L : ℕ} (x : Fin L)
    (v : Config (fun _ : Fin L => Fin (2 + 1)) → ℂ) (σ : Fin L → Fin 3) :
    (spin 2 x 2 *ᵥ v) σ = mz (σ x) * v σ := by
  rw [spin_two_eq_diagonal, mulVec_diagonal, mz]
  norm_num

private theorem akltSpinWave_apply {N : ℕ} (σ : Fin N → Fin 3) :
    akltSpinWave N σ = (∑ x : Fin N, (-1) ^ (x : ℕ) * mz (σ x)) * akltState N σ := by
  rw [akltSpinWave, Finset.sum_apply, sum_mul]
  exact sum_congr rfl fun x _ => by
    rw [Pi.smul_apply, spin_two_mulVec_apply, smul_eq_mul, mul_assoc]

private theorem star_akltSpinWave (N : ℕ) : star (akltSpinWave N) = akltSpinWave N := by
  funext σ
  have hψ := congrFun (star_akltState N) σ
  rw [Pi.star_apply] at hψ
  rw [Pi.star_apply, akltSpinWave_apply, star_mul', hψ, star_sum]
  refine congrArg (· * _) (sum_congr rfl fun x _ => ?_)
  rw [mz, star_mul', star_pow, star_neg, star_one, star_sub, star_one, star_natCast]

/-- **The spin wave is orthogonal to the ground state.** -/
theorem akltState_dotProduct_akltSpinWave (m : ℕ) :
    star (akltState (2 * m + 4)) ⬝ᵥ akltSpinWave (2 * m + 4) = 0 := by
  set ψ := akltState (2 * m + 4) with hψ
  have h : ∀ x : Fin (2 * m + 4), star ψ ⬝ᵥ (spin 2 x 2 *ᵥ ψ)
      = star ψ ⬝ᵥ (spin 2 0 2 *ᵥ ψ) := by
    intro x
    rw [hψ, star_akltState]
    simp only [dotProduct, spin_two_mulVec_apply]
    rw [← sum_rotate x fun σ => akltState _ σ * (mz (σ 0) * akltState _ σ)]
    exact sum_congr rfl fun σ _ => by
      dsimp only
      rw [akltState_rotate, zero_add]
  rw [akltSpinWave, dotProduct_sum]
  simp only [← hψ, dotProduct_smul, h, smul_eq_mul]
  rw [← sum_mul, Fin.sum_neg_one_pow, ite_eq_left ⟨m + 2, by omega⟩, zero_mul]

/-- The sum over the distances of the staggered correlations. -/
private theorem sum_pow_three (n : ℕ) :
    ∑ a ∈ range n, ((3 : ℂ) ^ (n - a) + 3 ^ (a + 1)) = 3 ^ (n + 1) - 3 := by
  have h : ∑ a ∈ range n, (3 : ℂ) ^ (n - a) = ∑ a ∈ range n, 3 ^ (a + 1) := by
    rw [← sum_range_reflect fun a => (3 : ℂ) ^ (a + 1)]
    exact sum_congr rfl fun a ha => by
      rw [mem_range] at ha
      rw [show n - 1 - a + 1 = n - a by omega]
  rw [sum_add_distrib, h]
  induction n with
  | zero => simp
  | succ n ih =>
    clear h
    rw [sum_range_succ, pow_succ (3 : ℂ) (n + 1)]
    have := ih (by
      rw [← sum_range_reflect fun a => (3 : ℂ) ^ (a + 1)]
      exact sum_congr rfl fun a ha => by
        rw [mem_range] at ha
        rw [show n - 1 - a + 1 = n - a by omega])
    linear_combination this

/-- The expectation value of `(S^z_0)²`. -/
private theorem sum_mz_sq (m : ℕ) :
    ∑ σ : Fin (2 * m + 4) → Fin 3, mz (σ 0) * mz (σ 0) * (akltState _ σ * akltState _ σ)
      = 2 / 3 * (3 ^ (2 * m + 4) + 3) := by
  set w : Fin (2 * m + 3 + 1) → Fin 3 → ℂ := fun i a => if i = 0 then mz a * mz a else 1 with hw
  have h1 : ∑ σ : Fin (2 * m + 4) → Fin 3, mz (σ 0) * mz (σ 0) * (akltState _ σ * akltState _ σ)
      = ∑ σ : Fin (2 * m + 3 + 1) → Fin 3,
        (∏ i, w i (σ i)) * (akltState _ σ * akltState _ σ) := by
    refine sum_congr rfl fun σ _ => ?_
    simp only [hw, Finset.prod_ite_eq', mem_univ, ite_true]
  have h2 : (List.ofFn fun i => ∑ a, w i a • (akltMatrix a ⊗ₖ akltMatrix a))
      = (∑ a, (mz a * mz a) • (akltMatrix a ⊗ₖ akltMatrix a))
        :: List.replicate (2 * m + 3) akltTransfer := by
    rw [List.ofFn_succ, ← List.ofFn_const]
    congr 2
    funext i
    simp only [hw, Fin.succ_ne_zero, ite_false, one_smul, akltTransfer]
  have t : trace ((∑ a, (mz a * mz a) • (akltMatrix a ⊗ₖ akltMatrix a)) * akltTransferProj) = 2
      ∧ trace ((∑ a, (mz a * mz a) • (akltMatrix a ⊗ₖ akltMatrix a)) * (1 - akltTransferProj))
        = -2 := by
    constructor <;>
      simp [mz, akltTransferProj, akltTransfer, akltMatrix, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
      norm_num
  have hodd : (-1 : ℂ) ^ (2 * m + 3) = -1 := Odd.neg_one_pow ⟨m + 1, by ring⟩
  rw [h1, sum_weight_akltState_sq, h2, List.prod_cons, List.prod_replicate, akltTransfer_pow,
    mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_smul, trace_smul, t.1, t.2, hodd,
    pow_succ (3 : ℂ) (2 * m + 3), smul_eq_mul, smul_eq_mul]
  ring

/-- **The norm of the spin wave** on a ring of `N = 2m + 4` sites:
`⟨u, u⟩ = 2N (3^N - 1)`. -/
theorem akltSpinWave_dotProduct_self (m : ℕ) :
    star (akltSpinWave (2 * m + 4)) ⬝ᵥ akltSpinWave (2 * m + 4)
      = 2 * (2 * m + 4) * (3 ^ (2 * m + 4) - 1) := by
  set c : Fin (2 * m + 4) → Fin (2 * m + 4) → ℂ := fun x y =>
    ∑ σ : Fin (2 * m + 4) → Fin 3, mz (σ x) * mz (σ y) * (akltState _ σ * akltState _ σ) with hc
  have hexp : star (akltSpinWave (2 * m + 4)) ⬝ᵥ akltSpinWave (2 * m + 4)
      = ∑ x : Fin (2 * m + 4), ∑ y : Fin (2 * m + 4),
          (-1) ^ (x : ℕ) * (-1) ^ (y : ℕ) * c x y := by
    rw [star_akltSpinWave]
    simp only [dotProduct, akltSpinWave_apply, hc, mul_sum]
    conv_rhs => enter [2, x]; rw [sum_comm]
    rw [sum_comm (s := (univ : Finset (Fin (2 * m + 4))))]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_mul_mul_comm, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have hshift : ∀ x d, c x (d + x) = c 0 d := by
    intro x d
    simp only [hc]
    rw [← sum_rotate x fun σ => mz (σ 0) * mz (σ d) * (akltState _ σ * akltState _ σ)]
    exact sum_congr rfl fun σ _ => by
      dsimp only
      rw [akltState_rotate, zero_add]
  have hsign : ∀ x d : Fin (2 * m + 4),
      (-1 : ℂ) ^ (x : ℕ) * (-1) ^ ((d + x : Fin (2 * m + 4)) : ℕ) = (-1) ^ (d : ℕ) := by
    intro x d
    have h : (-1 : ℂ) ^ (((d : ℕ) + x) % (2 * m + 4)) = (-1) ^ ((d : ℕ) + x) := by
      rw [neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ ⟨m + 2, by ring⟩,
        ← neg_one_pow_eq_pow_mod_two]
    have h2 : (-1 : ℂ) ^ (x : ℕ) * (-1) ^ (x : ℕ) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [Fin.val_add, h, pow_add, mul_left_comm, h2, mul_one]
  have hdist : ∀ x : Fin (2 * m + 4), ∑ y : Fin (2 * m + 4),
        (-1) ^ (x : ℕ) * (-1) ^ (y : ℕ) * c x y
      = ∑ d : Fin (2 * m + 4), (-1) ^ (d : ℕ) * c 0 d := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addRight x)]
    exact sum_congr rfl fun d _ => by rw [Equiv.coe_addRight, hsign, hshift]
  have hcorr : ∀ a : Fin (2 * m + 3), (-1) ^ ((a.succ : Fin (2 * m + 4)) : ℕ) * c 0 a.succ
      = 4 / 3 * (3 ^ (2 * m + 3 - (a : ℕ)) + 3 ^ ((a : ℕ) + 1)) := by
    intro a
    obtain ⟨β, hβ⟩ : ∃ β, 2 * m + 4 = a + β + 2 := ⟨2 * m + 2 - a, by omega⟩
    have h := akltState_correlation a β
    have hc0 : c 0 a.succ = 4 / 3 * (-1) ^ ((a : ℕ) + 1)
        * (3 ^ (β + 1) + (-1) ^ ((a : ℕ) + β + 2) * 3 ^ ((a : ℕ) + 1)) := by
      rw [← h]
      have key : ∀ (L : ℕ) [NeZero L] (r : Fin L), star (akltState L) ⬝ᵥ
          ((spin 2 0 2 * spin 2 r 2) *ᵥ akltState L)
          = ∑ σ : Fin L → Fin 3, mz (σ 0) * mz (σ r) * (akltState L σ * akltState L σ) := by
        intro L _ r
        rw [star_akltState, dotProduct]
        refine sum_congr rfl fun σ _ => ?_
        rw [← mulVec_mulVec, spin_two_mulVec_apply, spin_two_mulVec_apply]
        ring
      have : ∀ (L : ℕ) [NeZero L] (hL : 2 * m + 4 = L) (r : Fin L), (r : ℕ) = a + 1 →
          c 0 a.succ = ∑ σ : Fin L → Fin 3,
            mz (σ 0) * mz (σ r) * (akltState L σ * akltState L σ) := by
        rintro L _ rfl r hr
        rw [show r = a.succ from Fin.ext (hr.trans (Fin.val_succ a).symm)]
      rw [key]
      exact this _ hβ _ rfl
    have heven : (-1 : ℂ) ^ ((a : ℕ) + β + 2) = 1 := by
      rw [← hβ]
      exact Even.neg_one_pow ⟨m + 2, by omega⟩
    have hsq : (-1 : ℂ) ^ ((a : ℕ) + 1) * (-1) ^ ((a : ℕ) + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [Fin.val_succ, hc0, heven, one_mul, show β + 1 = 2 * m + 3 - (a : ℕ) by omega]
    linear_combination (4 / 3 * (3 ^ (2 * m + 3 - (a : ℕ)) + 3 ^ ((a : ℕ) + 1)) : ℂ) * hsq
  rw [hexp]
  simp only [hdist, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : c 0 0 = 2 / 3 * (3 ^ (2 * m + 4) + 3) := sum_mz_sq m
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, h0]
  simp only [hcorr, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range fun a => (3 : ℂ) ^ (2 * m + 3 - a) + 3 ^ (a + 1), sum_pow_three]
  push_cast
  ring

/-! ### The energy -/

/-- The matrix `6⁻¹ ∑ akltPair · (S^z_k - S^z_l) A_k A_l` of the two sites of a bond. -/
private noncomputable def bondMatrix (a b : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (6⁻¹ : ℂ) • ∑ k, ∑ l, ((akltPair a b k l : ℂ) * (mz k - mz l)) • (akltMatrix k * akltMatrix l)

private theorem trace_sum_bondMatrix :
    let K := ∑ a, ∑ b, bondMatrix a b ⊗ₖ bondMatrix a b
    trace (K * akltTransferProj) = 20 / 3 ∧ trace (K * (1 - akltTransferProj)) = -(20 / 3) := by
  have h : ∑ a, ∑ b, bondMatrix a b ⊗ₖ bondMatrix a b
      = (8 : ℂ) • (!![0, 1; 0, 0] ⊗ₖ !![0, 1; 0, 0])
        + (2 : ℂ) • (!![0, 0; 1, 0] ⊗ₖ !![0, 0; 1, 0])
        + (8 / 3 : ℂ) • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1]) := by
    have h00 : bondMatrix 0 0 = 0 ∧ bondMatrix 2 2 = 0 := by
      constructor <;>
        simp [bondMatrix, akltPair, mz, Fin.sum_univ_three]
    have h01 : bondMatrix 0 1 = (2 : ℂ) • !![0, 1; 0, 0]
        ∧ bondMatrix 1 0 = (2 : ℂ) • !![0, 1; 0, 0] := by
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [bondMatrix, akltPair, mz, akltMatrix, Fin.sum_univ_three] <;> norm_num
    have h12 : bondMatrix 1 2 = (-1 : ℂ) • !![0, 0; 1, 0]
        ∧ bondMatrix 2 1 = (-1 : ℂ) • !![0, 0; 1, 0] := by
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [bondMatrix, akltPair, mz, akltMatrix, Fin.sum_univ_three] <;> norm_num
    have h02 : bondMatrix 0 2 = (-(2 / 3) : ℂ) • !![1, 0; 0, -1]
        ∧ bondMatrix 2 0 = (-(2 / 3) : ℂ) • !![1, 0; 0, -1]
        ∧ bondMatrix 1 1 = (-(4 / 3) : ℂ) • !![1, 0; 0, -1] := by
      refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [bondMatrix, akltPair, mz, akltMatrix, Fin.sum_univ_three] <;> norm_num
    simp only [Fin.sum_univ_three, h00.1, h00.2, h01.1, h01.2, h12.1, h12.2, h02.1, h02.2.1,
      h02.2.2, smul_kronecker, kronecker_smul, smul_smul, zero_kronecker]
    module
  intro K
  rw [show K = _ from h]
  constructor <;>
    simp [akltTransferProj, akltTransfer, akltMatrix, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply] <;>
    norm_num

/-- The bond term of the sites `0, 1` on `(S^z_0 - S^z_1) ψ`. -/
private theorem sqNorm_bond_zero (m : ℕ)
    (v : Config (fun _ : Fin (2 * m + 4) => Fin (2 + 1)) → ℂ)
    (hv : ∀ σ : Fin (2 * m + 4) → Fin 3, v σ = (mz (σ 0) - mz (σ 1)) * akltState _ σ) :
    star (akltBond 0 1 *ᵥ v) ⬝ᵥ (akltBond 0 1 *ᵥ v) = 20 / 3 * (3 ^ (2 * m + 2) - 1) := by
  have h01 : (0 : Fin (2 * m + 4)) ≠ 1 := by simp
  have happ : ∀ (a b : Fin 3) (τ : Fin (2 * m + 2) → Fin 3),
      (akltBond 0 1 *ᵥ v) (Fin.cons (α := fun _ => Fin 3) a
          (Fin.cons (α := fun _ => Fin 3) b τ))
        = trace (bondMatrix a b * akltWord τ) := by
    intro a b τ
    have hupd : ∀ k l : Fin 3, Function.update (Function.update
        (Fin.cons (α := fun _ => Fin 3) a (Fin.cons (α := fun _ => Fin 3) b τ) :
          Fin (2 * m + 4) → Fin 3) 0 k) 1 l
        = Fin.cons (α := fun _ => Fin 3) k (Fin.cons (α := fun _ => Fin 3) l τ) := by
      intro k l
      rw [Fin.update_cons_zero, ← Fin.succ_zero_eq_one, ← Fin.cons_update, Fin.update_cons_zero]
    have h := akltBond_mulVec_apply h01 v (Fin.cons (α := fun _ => Fin 3) a
      (Fin.cons (α := fun _ => Fin 3) b τ)) a b
    rw [hupd] at h
    rw [h, bondMatrix, smul_mul_assoc, trace_smul, smul_eq_mul, sum_mul, trace_sum]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [sum_mul, trace_sum]
    refine sum_congr rfl fun l _ => ?_
    have hw : akltState (2 * m + 4) (Fin.cons (α := fun _ => Fin 3) k
        (Fin.cons (α := fun _ => Fin 3) l τ)) = trace (akltWord (Fin.cons (α := fun _ => Fin 3) k
        (Fin.cons (α := fun _ => Fin 3) l τ))) := rfl
    rw [hupd, hv, hw, akltWord_cons, akltWord_cons, smul_mul_assoc, trace_smul, smul_eq_mul,
      Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero, mul_assoc (akltMatrix k),
      mul_assoc]
  have hreal : ∀ (a b : Fin 3) (τ : Fin (2 * m + 2) → Fin 3),
      star (trace (bondMatrix a b * akltWord τ)) = trace (bondMatrix a b * akltWord τ) := by
    intro a b τ
    have hA : ∀ a, (akltMatrix a).map (starRingEnd ℂ) = akltMatrix a := by
      intro a
      ext i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [akltMatrix, map_ofNat]
    have hW : (starRingEnd ℂ).mapMatrix (akltWord τ) = akltWord τ := by
      rw [akltWord, map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, RingHom.mapMatrix_apply, hA]
    have hC : (starRingEnd ℂ).mapMatrix (bondMatrix a b) = bondMatrix a b := by
      ext i j
      have hA' : ∀ k, (starRingEnd ℂ).mapMatrix (akltMatrix k) = akltMatrix k := hA
      simp only [bondMatrix, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, map_mul, map_sum]
      refine congrArg₂ _ (by rw [map_inv₀, map_ofNat]) (sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => ?_)
      have h := congrFun (congrFun (show (starRingEnd ℂ).mapMatrix (akltMatrix k * akltMatrix l)
        = akltMatrix k * akltMatrix l by rw [map_mul, hA', hA']) i) j
      rw [RingHom.mapMatrix_apply, map_apply] at h
      rw [h, map_intCast, mz, mz, map_sub, map_sub, map_sub, map_one, map_natCast, map_natCast]
    rw [← starRingEnd_apply, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_mul, hC, hW]
  have hsum : ∀ f : (Fin (2 * m + 4) → Fin 3) → ℂ, ∑ σ, f σ
      = ∑ a, ∑ b, ∑ τ : Fin (2 * m + 2) → Fin 3,
          f (Fin.cons (α := fun _ => Fin 3) a (Fin.cons (α := fun _ => Fin 3) b τ)) := by
    intro f
    rw [← (Fin.consEquiv fun _ : Fin (2 * m + 4) => Fin 3).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (2 * m + 3) => Fin 3).sum_comp, Fintype.sum_prod_type]
    rfl
  have htr : ∀ C : Matrix (Fin 2) (Fin 2) ℂ, ∑ τ : Fin (2 * m + 2) → Fin 3,
      trace (C * akltWord τ) * trace (C * akltWord τ)
        = trace ((C ⊗ₖ C) * akltTransfer ^ (2 * m + 2)) := by
    intro C
    have h : akltTransfer ^ (2 * m + 2)
        = ∑ τ : Fin (2 * m + 2) → Fin 3, akltWord τ ⊗ₖ akltWord τ := by
      rw [akltTransfer, ← List.prod_replicate, ← List.ofFn_const, ← sum_prod_ofFn]
      exact sum_congr rfl fun τ _ => prod_ofFn_kronecker _ _
    rw [h, mul_sum, trace_sum]
    exact sum_congr rfl fun τ _ => by rw [← mul_kronecker_mul, trace_kronecker]
  have heven : (-1 : ℂ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
  obtain ⟨t1, t2⟩ := trace_sum_bondMatrix
  rw [dotProduct, hsum]
  simp only [Pi.star_apply, happ, hreal, htr]
  simp only [← trace_sum, ← sum_mul]
  rw [akltTransfer_pow, heven, one_smul, mul_add, mul_smul_comm, trace_add, trace_smul, t1, t2,
    smul_eq_mul]
  ring

/-- **The energy of the spin wave** on a ring of `N = 2m + 4` sites:
`⟨u, H u⟩ = N (20/27) (3^N - 9)`. -/
private theorem akltSpinWave_dotProduct_hamiltonian (m : ℕ) :
    star (akltSpinWave (2 * m + 4)) ⬝ᵥ
        (akltHamiltonian (2 * m + 4) *ᵥ akltSpinWave (2 * m + 4))
      = (2 * m + 4) * (20 / 3 * (3 ^ (2 * m + 2) - 1)) := by
  have hne : ∀ x : Fin (2 * m + 4), x ≠ x + 1 := fun x h =>
    one_ne_zero (add_left_cancel (h.symm.trans (add_zero x).symm))
  set ψ := akltState (2 * m + 4) with hψ
  set v : Fin (2 * m + 4) → Config (fun _ : Fin (2 * m + 4) => Fin (2 + 1)) → ℂ :=
    fun b σ => (mz (σ b) - mz (σ (b + 1))) * ψ σ with hv
  -- only the two spins of the bond contribute
  have hbond : ∀ b, akltBond b (b + 1) *ᵥ akltSpinWave (2 * m + 4)
      = (-1 : ℂ) ^ (b : ℕ) • (akltBond b (b + 1) *ᵥ v b) := by
    intro b
    have hzero : akltBond b (b + 1) *ᵥ ψ = 0 := by
      have h := akltHamiltonian_mulVec_akltState (2 * m + 2)
      exact mulVec_eq_zero_of_sum_posSemidef (fun y _ => posSemidef_akltBond (hne y)) h
        (mem_univ b)
    have hsign : (-1 : ℂ) ^ ((b + 1 : Fin (2 * m + 4)) : ℕ) = -(-1) ^ (b : ℕ) := by
      have h : (-1 : ℂ) ^ (((b : ℕ) + 1) % (2 * m + 4)) = (-1) ^ ((b : ℕ) + 1) := by
        rw [neg_one_pow_eq_pow_mod_two, Nat.mod_mod_of_dvd _ ⟨m + 2, by ring⟩,
          ← neg_one_pow_eq_pow_mod_two]
      rw [Fin.val_add, Fin.val_one, h, pow_succ, mul_neg_one]
    have hvb : v b = spin 2 b 2 *ᵥ ψ - spin 2 (b + 1) 2 *ᵥ ψ := by
      funext σ
      rw [Pi.sub_apply, spin_two_mulVec_apply, spin_two_mulVec_apply]
      simp only [hv, sub_mul]
    rw [akltSpinWave, mulVec_sum, ← hψ]
    rw [← sum_subset (subset_univ {b, b + 1}) fun x _ hx => ?_, sum_pair (hne b), hsign, hvb,
      mulVec_smul, mulVec_smul, mulVec_sub, smul_sub, neg_smul, ← sub_eq_add_neg]
    rw [mem_insert, mem_singleton, not_or] at hx
    have hcomm : Commute (akltBond b (b + 1)) (spin 2 x 2) :=
      (isSupportedOn_akltBond b (b + 1)).commute (isSupportedOn_onSite x _)
        (by simp [hx.1, hx.2])
    rw [mulVec_smul, mulVec_mulVec, hcomm.eq, ← mulVec_mulVec, hzero, mulVec_zero, smul_zero]
  -- all bonds contribute the same
  have hrot : ∀ b, star (akltBond b (b + 1) *ᵥ v b) ⬝ᵥ (akltBond b (b + 1) *ᵥ v b)
      = star (akltBond 0 1 *ᵥ v 0) ⬝ᵥ (akltBond 0 1 *ᵥ v 0) := by
    intro b
    have h : ∀ σ : Fin (2 * m + 4) → Fin 3, (akltBond b (b + 1) *ᵥ v b) σ
        = (akltBond 0 1 *ᵥ v 0) fun i => σ (i + b) := by
      intro σ
      have h01 : (0 : Fin (2 * m + 4)) ≠ 1 := by simp
      simp only [mulVec, dotProduct]
      rw [← sum_rotate b fun τ => akltBond 0 1 (fun i => σ (i + b)) τ * v 0 τ]
      refine sum_congr rfl fun τ _ => ?_
      have h1 := akltBond_relabel (Equiv.addRight b) h01 σ τ
      simp only [Equiv.coe_addRight, zero_add, add_comm (1 : Fin (2 * m + 4)) b] at h1
      have h2 : v 0 (fun i => τ (i + b)) = v b τ := by
        simp only [hv]
        rw [hψ, akltState_rotate, zero_add (1 : Fin (2 * m + 4)), add_comm (1 : Fin (2 * m + 4)) b, zero_add b]
      rw [h1, h2]
      rfl
    simp only [dotProduct, Pi.star_apply, h]
    exact sum_rotate b fun σ => star ((akltBond 0 1 *ᵥ v 0) σ) * (akltBond 0 1 *ᵥ v 0) σ
  have hterm : ∀ b, star (akltSpinWave (2 * m + 4)) ⬝ᵥ
      (akltBond b (b + 1) *ᵥ akltSpinWave (2 * m + 4))
        = 20 / 3 * (3 ^ (2 * m + 2) - 1) := by
    intro b
    have hP : star (akltSpinWave (2 * m + 4)) ⬝ᵥ
        (akltBond b (b + 1) *ᵥ akltSpinWave (2 * m + 4))
        = star (akltBond b (b + 1) *ᵥ akltSpinWave (2 * m + 4))
          ⬝ᵥ (akltBond b (b + 1) *ᵥ akltSpinWave (2 * m + 4)) := by
      rw [star_mulVec, ← dotProduct_mulVec, (isHermitian_akltBond _ _).eq, mulVec_mulVec _
        (akltBond b (b + 1)), akltBond_mul_self (hne b)]
    have hsq : star ((-1 : ℂ) ^ (b : ℕ)) * (-1) ^ (b : ℕ) = 1 := by
      rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hP, hbond, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, hsq, one_smul, hrot]
    exact sqNorm_bond_zero m (v 0) fun σ => by simp only [hv, zero_add, hψ]
  rw [akltHamiltonian, sum_mulVec, dotProduct_sum]
  simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The energy of the spin wave**:
`⟨u, H u⟩ / ⟨u, u⟩ = (10/27) (3^N - 9) / (3^N - 1)` for `N = 2m + 4`. -/
theorem akltSpinWave_energy (m : ℕ) :
    quadForm (akltHamiltonian (2 * m + 4)) (akltSpinWave (2 * m + 4))
      = 10 / 27 * (3 ^ (2 * m + 4) - 9) / (3 ^ (2 * m + 4) - 1)
        * sqNorm (akltSpinWave (2 * m + 4)) := by
  have h1 : (1 : ℝ) < 3 ^ (2 * m + 4) := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (3 : ℝ) ^ (2 * m + 4) - 1 ≠ 0 := by linarith
  have hn : sqNorm (akltSpinWave (2 * m + 4))
      = 2 * (2 * m + 4) * (3 ^ (2 * m + 4) - 1) := by
    rw [sqNorm, akltSpinWave_dotProduct_self, ← Complex.ofReal_re
      (2 * (2 * m + 4) * (3 ^ (2 * m + 4) - 1))]
    push_cast
    rfl
  have he : quadForm (akltHamiltonian (2 * m + 4)) (akltSpinWave (2 * m + 4))
      = (2 * m + 4) * (20 / 3 * (3 ^ (2 * m + 2) - 1)) := by
    rw [quadForm, akltSpinWave_dotProduct_hamiltonian, ← Complex.ofReal_re
      ((2 * m + 4) * (20 / 3 * (3 ^ (2 * m + 2) - 1)))]
    push_cast
    rfl
  have h9 : (3 : ℝ) ^ (2 * m + 4) = 9 * 3 ^ (2 * m + 2) := by
    rw [pow_add (3 : ℝ) (2 * m + 2) 2]
    ring
  rw [hn, he]
  field_simp
  rw [h9]
  ring

/-- **The gap of the AKLT ring lies between `1/6` and `10/27`**: every ring of even length
`N ≥ 4` has an energy in `[1/6, 10/27)`, and none in `(0, 1/6)`
(`akltHamiltonian_eigenvalue_eq_zero_or_le`). -/
theorem exists_akltHamiltonian_excitation (m : ℕ) :
    ∃ (E : ℝ) (v : Config (fun _ : Fin (2 * m + 4) => Fin (2 + 1)) → ℂ), v ≠ 0
      ∧ akltHamiltonian (2 * m + 4) *ᵥ v = (E : ℂ) • v ∧ 6⁻¹ ≤ E ∧ E < 10 / 27 := by
  have h1 : (9 : ℝ) < 3 ^ (2 * m + 4) := by
    calc (9 : ℝ) < 3 ^ 4 := by norm_num
      _ ≤ 3 ^ (2 * m + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu : akltSpinWave (2 * m + 4) ≠ 0 := by
    intro h
    have h0 := akltSpinWave_dotProduct_self m
    rw [h, dotProduct_zero, eq_comm] at h0
    have h2 : ((2 * (2 * m + 4) * (3 ^ (2 * m + 4) - 1) : ℝ) : ℂ) = 0 := by
      push_cast
      exact h0
    rw [Complex.ofReal_eq_zero] at h2
    have : (0 : ℝ) < 2 * (2 * m + 4) * (3 ^ (2 * m + 4) - 1) :=
      mul_pos (by positivity) (by linarith)
    exact this.ne' h2
  have hker : ∀ v, akltHamiltonian (2 * m + 4) *ᵥ v = 0
      → star v ⬝ᵥ akltSpinWave (2 * m + 4) = 0 := by
    intro v hv
    obtain ⟨c, rfl⟩ := (akltHamiltonian_mulVec_eq_zero_iff (2 * m + 1) v).1 hv
    rw [star_smul, smul_dotProduct, akltState_dotProduct_akltSpinWave, smul_zero]
  obtain ⟨E, v, hv, hE, hE0, hle⟩ := exists_eigenvalue_of_quadForm_le
    (posSemidef_akltHamiltonian (2 * m + 2)).isHermitian hu hker (akltSpinWave_energy m).le
  refine ⟨E, v, hv, hE,
    (akltHamiltonian_eigenvalue_eq_zero_or_le (2 * m) hv hE).resolve_left hE0, hle.trans_lt ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

end PhysicsMath.CondensedMatter.QuantumSpins
