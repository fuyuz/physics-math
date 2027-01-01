module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.TopologicalChains.EdgeStates
public import PhysicsMath.CondensedMatter.TopologicalChains.FiniteChain
public import PhysicsMath.CondensedMatter.TopologicalChains.Kitaev

/-!
# Majorana edge modes of the Kitaev chain and their relation to Su–Schrieffer–Heeger

At `Δ = t` the commutator of the Kitaev Hamiltonian with a linear combination
`Γ x = ∑ x_i γ_i` of Majorana operators is again such a combination, and it is given by the
Su–Schrieffer–Heeger Hamiltonian with `v = μ` inside the cells and `w = 2t` between them:

`[H, Γ x] = Γ (D H_SSH D† x)`, with `D = diag(1 on a, i on b)`.

The `a` and `b` Majorana operators of the site `j` play the parts of the sites `A` and `B` of the
cell `j`. So the zero mode, its profile `(-μ / 2t)^j` and the exponentially small energy of the
finite chain carry over.

## Physical assumptions
Those of `Kitaev`, at `Δ = t`. The results on the edge mode, its commutator, the small
excitation energy and the zero mode need `t ≠ 0`.

## Main definitions
- `majoranaComb x`: `Γ x = ∑ x_i γ_i`
- `edgeMode n t μ`: `∑_j (-μ / 2t)^j a_j`

## Main results
- `commutator_kitaevHamiltonian_majoranaComb`: the equivalence with the SSH chain
- `commutator_kitaevHamiltonian_edgeMode`: `[H, Γ_edge] = i μ (-μ / 2t)^n b_n`, exactly
- `norm_commutator_edgeMode`: its operator norm is `|μ| |μ / 2t|^n`
- `edgeMode_mul_self`: `Γ_edge² = ∑_j (μ / 2t)^(2j)`
- `exists_small_excitation`: there is `x ≠ 0` with `[H, Γ x] = E Γ x` and
  `|E| ≤ 2 |t| |μ / 2t|^(n+1)`
- `kitaev_exists_zeroMode_iff`: the half-infinite SSH chain with `v = μ`, `w = 2t` has a
  normalizable zero mode ↔ `|μ| < 2 |t|`

## Not covered
`Δ ≠ t`; the Kitaev chain on a half-line (its Fock space is not constructed);
the many-body ground states away from `μ = 0` and the splitting between the two parity
sectors; interactions.

## References
- A. Kitaev, *Unpaired Majorana fermions in quantum wires*, Phys.-Usp. **44**, 131 (2001), §3
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Matrix Complex
open scoped ComplexConjugate

variable {n : ℕ}

/-- The linear combination `Γ x = ∑ x_i γ_i` of Majorana operators. -/
noncomputable def majoranaComb {N : ℕ} (x : Fin N ⊕ Fin N → ℂ) :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ :=
  ∑ i, x i • majorana i

theorem majoranaComb_eq {N : ℕ} (x : Fin N ⊕ Fin N → ℂ) :
    majoranaComb x = ∑ j, x (Sum.inl j) • majorana (Sum.inl j)
      + ∑ j, x (Sum.inr j) • majorana (Sum.inr j) :=
  Fintype.sum_sum_type _

/-- The commutator of a product of two Majorana operators with a linear combination. -/
theorem majorana_mul_commutator_comb {N : ℕ} (p q : Fin N ⊕ Fin N) (x : Fin N ⊕ Fin N → ℂ) :
    majorana p * majorana q * majoranaComb x - majoranaComb x * (majorana p * majorana q)
      = (2 * x q) • majorana p - (2 * x p) • majorana q := by
  rw [majoranaComb, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h : ∀ r, majorana p * majorana q * (x r • majorana r)
      - x r • majorana r * (majorana p * majorana q)
      = (if q = r then (2 * x r) • majorana p else 0)
        - (if p = r then (2 * x r) • majorana q else 0) := by
    intro r
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, majorana_mul_commutator, smul_sub,
      smul_smul, smul_smul]
    split_ifs <;> simp [mul_comm]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The phases `D = diag(1 on a, i on b)` that relate the two chains. -/
noncomputable def majoranaPhases (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => I))

/-- `D` is unitary. -/
theorem majoranaPhases_conjTranspose_mul (N : ℕ) :
    (majoranaPhases N)ᴴ * majoranaPhases N = 1 ∧ majoranaPhases N * (majoranaPhases N)ᴴ = 1 := by
  constructor <;>
  · rw [majoranaPhases, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases i with i | i <;> simp [conj_I]

/-- `D H_SSH D†` acts on the amplitudes `α` of the `a` and `β` of the `b` operators. -/
theorem phases_ssh_mulVec (v w : ℕ → ℂ) {N : ℕ} (α β : Fin N → ℂ) :
    majoranaPhases N *ᵥ (chainHamiltonian v w N *ᵥ
        ((majoranaPhases N)ᴴ *ᵥ Sum.elim α β))
      = Sum.elim (-I • ((chainBlock v w N)ᴴ *ᵥ β)) (I • (chainBlock v w N *ᵥ α)) := by
  have h1 : (majoranaPhases N)ᴴ *ᵥ Sum.elim α β = Sum.elim α (-I • β) := by
    funext i
    rw [majoranaPhases, diagonal_conjTranspose, mulVec_diagonal]
    rcases i with i | i <;> simp [conj_I]
  rw [h1, chainHamiltonian_mulVec, mulVec_smul]
  funext i
  rw [majoranaPhases, mulVec_diagonal]
  rcases i with i | i <;> simp

/-- The entries of `T†` in the first cell. -/
theorem chainBlock_conjTranspose_mulVec_zero (v w : ℕ → ℂ) (b : Fin (n + 1) → ℂ) :
    ((chainBlock v w (n + 1))ᴴ *ᵥ b) 0 = v 0 * b 0 := by
  have h : ∀ j : Fin (n + 1), (chainBlock v w (n + 1))ᴴ 0 j * b j
      = if j = 0 then v 0 * b 0 else 0 := by
    intro j
    rw [conjTranspose_apply, chainBlock, of_apply]
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  simp only [mulVec, dotProduct, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(T† b) (k + 1) = v (k + 1) b (k + 1) + w k b k`. -/
theorem chainBlock_conjTranspose_mulVec_succ (v w : ℕ → ℂ) (b : Fin (n + 1) → ℂ) (k : Fin n) :
    ((chainBlock v w (n + 1))ᴴ *ᵥ b) k.succ = v (k + 1) * b k.succ + w k * b k.castSucc := by
  have h : ∀ j : Fin (n + 1), (chainBlock v w (n + 1))ᴴ k.succ j * b j
      = (if j = k.succ then v (k + 1) * b j else 0)
        + (if j = k.castSucc then w k * b j else 0) := by
    intro j
    rw [conjTranspose_apply, chainBlock, of_apply]
    by_cases h1 : j = k.succ
    · subst h1
      simp [(Fin.castSucc_lt_succ (i := k)).ne']
    · by_cases h2 : j = k.castSucc
      · subst h2
        simp [h1, (Fin.castSucc_lt_succ (i := k)).ne']
      · have h3 : (k : ℕ) ≠ j := fun h => h2 (Fin.ext h.symm)
        simp [h1, h2, Ne.symm h1, h3]
  simp only [mulVec, dotProduct, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- At `Δ = t` the Hamiltonian is `-(iμ/2) ∑ a_j b_j + i t ∑ b_j a_{j+1}`. -/
theorem kitaevHamiltonian_pairing_eq_hopping (n : ℕ) (t μ : ℝ) :
    kitaevHamiltonian n t t μ
      = (-(I * μ / 2)) • ∑ j : Fin (n + 1), majorana (Sum.inl j) * majorana (Sum.inr j)
        + (I * t) • ∑ j : Fin n, majorana (Sum.inr j.castSucc) * majorana (Sum.inl j.succ) := by
  rw [kitaevHamiltonian_eq_majorana]
  simp only [sub_self, zero_smul, add_zero, ← Finset.smul_sum, smul_smul]
  congr 2
  · ring
  · ring

/-- **Equivalence with the Su–Schrieffer–Heeger chain**: at `Δ = t` the commutator of `H` with
`Γ x` is `Γ (D H_SSH D† x)`, where `H_SSH` is the chain with `v = μ`, `w = 2t`. -/
theorem commutator_kitaevHamiltonian_majoranaComb (t μ : ℝ) (x : Fin (n + 1) ⊕ Fin (n + 1) → ℂ) :
    kitaevHamiltonian n t t μ * majoranaComb x - majoranaComb x * kitaevHamiltonian n t t μ
      = majoranaComb (majoranaPhases (n + 1) *ᵥ
          (chainHamiltonian (fun _ => (μ : ℂ)) (fun _ => (2 * t : ℂ)) (n + 1) *ᵥ
            ((majoranaPhases (n + 1))ᴴ *ᵥ x))) := by
  set α : Fin (n + 1) → ℂ := x ∘ Sum.inl with hα
  set β : Fin (n + 1) → ℂ := x ∘ Sum.inr with hβ
  have hx : x = Sum.elim α β := (Sum.elim_comp_inl_inr x).symm
  have hcomm : ∀ (c : ℂ) (M : Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ),
      c • M * majoranaComb x - majoranaComb x * (c • M)
        = c • (M * majoranaComb x - majoranaComb x * M) := fun c M => by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hsum : ∀ {m : ℕ} (f : Fin m → Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ),
      (∑ j, f j) * majoranaComb x - majoranaComb x * ∑ j, f j
        = ∑ j, (f j * majoranaComb x - majoranaComb x * f j) := fun f => by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
  have hL : kitaevHamiltonian n t t μ * majoranaComb x
        - majoranaComb x * kitaevHamiltonian n t t μ
      = (-(I * μ / 2)) • ∑ j : Fin (n + 1),
          ((2 * β j) • majorana (Sum.inl j) - (2 * α j) • majorana (Sum.inr j))
        + (I * t) • ∑ j : Fin n, ((2 * α j.succ) • majorana (Sum.inr j.castSucc)
            - (2 * β j.castSucc) • majorana (Sum.inl j.succ)) := by
    rw [kitaevHamiltonian_pairing_eq_hopping, add_mul, mul_add, add_sub_add_comm, hcomm, hcomm,
      hsum, hsum]
    simp only [majorana_mul_commutator_comb]
    rfl
  have hTa : ∀ j : Fin (n + 1),
      (chainBlock (fun _ => (μ : ℂ)) (fun _ => (2 * t : ℂ)) (n + 1) *ᵥ α) j
        = μ * α j + if h : (j : ℕ) + 1 < n + 1 then 2 * t * α ⟨j + 1, h⟩ else 0 := by
    intro j
    rw [chainBlock_mulVec]
    simp only [conj_ofReal, map_mul, map_ofNat]
  have hB : ∑ j : Fin (n + 1),
        (chainBlock (fun _ => (μ : ℂ)) (fun _ => (2 * t : ℂ)) (n + 1) *ᵥ α) j
          • majorana (Sum.inr j)
      = (μ : ℂ) • ∑ j : Fin (n + 1), α j • majorana (Sum.inr j)
        + (2 * t : ℂ) • ∑ j : Fin n, α j.succ • majorana (Sum.inr j.castSucc) := by
    simp only [hTa, add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last n : ℕ) + 1 < n + 1) := by simp
    rw [dite_eq_right hlast, zero_smul, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j.castSucc : ℕ) + 1 < n + 1 := by simp
    rw [dite_eq_left hj, mul_smul]
    rfl
  have hA : ∑ j : Fin (n + 1),
        ((chainBlock (fun _ => (μ : ℂ)) (fun _ => (2 * t : ℂ)) (n + 1))ᴴ *ᵥ β) j
          • majorana (Sum.inl j)
      = (μ : ℂ) • ∑ j : Fin (n + 1), β j • majorana (Sum.inl j)
        + (2 * t : ℂ) • ∑ j : Fin n, β j.castSucc • majorana (Sum.inl j.succ) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => β j • majorana (Sum.inl j)),
      chainBlock_conjTranspose_mulVec_zero]
    simp only [chainBlock_conjTranspose_mulVec_succ, add_smul, Finset.sum_add_distrib, mul_smul,
      ← Finset.smul_sum, smul_add]
    module
  rw [hL]
  conv_rhs => rw [hx, phases_ssh_mulVec, majoranaComb_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_smul,
    ← Finset.smul_sum, hA, hB, Finset.sum_sub_distrib]
  module

/-- The **edge mode** `∑_j (-μ / 2t)^j a_j`, a combination of the `a` Majorana operators that is
concentrated at the left end when `|μ| < 2 |t|`. -/
noncomputable def edgeMode (n : ℕ) (t μ : ℝ) :
    Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ :=
  majoranaComb (Sum.elim (fun j : Fin (n + 1) => ((-μ / (2 * t) : ℝ) : ℂ) ^ (j : ℕ)) 0)

/-- The edge mode is Hermitian. -/
theorem isHermitian_edgeMode (n : ℕ) (t μ : ℝ) : Matrix.IsHermitian (edgeMode n t μ) := by
  unfold Matrix.IsHermitian edgeMode majoranaComb
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, (isHermitian_majorana i).eq]
  congr 1
  rcases i with i | i <;> simp

/-- **The commutator of the Hamiltonian with the edge mode** is exactly
`i μ (-μ / 2t)^n b_n`: it involves only the Majorana operator at the far end. -/
theorem commutator_kitaevHamiltonian_edgeMode {t : ℝ} (ht : t ≠ 0) (μ : ℝ) :
    kitaevHamiltonian n t t μ * edgeMode n t μ - edgeMode n t μ * kitaevHamiltonian n t t μ
      = (I * μ * ((-μ / (2 * t) : ℝ) : ℂ) ^ n) • majorana (Sum.inr (Fin.last n)) := by
  set r : ℂ := ((-μ / (2 * t) : ℝ) : ℂ) with hr
  set α : Fin (n + 1) → ℂ := fun j => r ^ (j : ℕ) with hα
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have hr' : 2 * t * r = -μ := by
    rw [hr]
    push_cast
    field_simp
  have hTa : chainBlock (fun _ => (μ : ℂ)) (fun _ => (2 * t : ℂ)) (n + 1) *ᵥ α
      = Pi.single (Fin.last n) (μ * r ^ n) := by
    funext j
    rw [chainBlock_mulVec]
    split_ifs with h
    · have hj : j ≠ Fin.last n := Fin.ne_of_val_ne (by simp; omega)
      have hw : conj (2 * t : ℂ) = 2 * t := by rw [map_mul, conj_ofReal, map_ofNat]
      rw [Pi.single_eq_of_ne hj, conj_ofReal, hw]
      simp only [hα, pow_succ']
      rw [← mul_assoc (2 * (t : ℂ)), hr']
      ring
    · have hj : j = Fin.last n := Fin.ext (by have := j.isLt; simp; omega)
      rw [hj, Pi.single_eq_same, add_zero, conj_ofReal]
      rfl
  rw [edgeMode, commutator_kitaevHamiltonian_majoranaComb]
  change majoranaComb (majoranaPhases (n + 1) *ᵥ (chainHamiltonian _ _ (n + 1) *ᵥ
    ((majoranaPhases (n + 1))ᴴ *ᵥ Sum.elim α 0))) = _
  rw [phases_ssh_mulVec, mulVec_zero, smul_zero, hTa, majoranaComb_eq]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [Pi.single_eq_same, mul_assoc]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero, zero_smul]
  · simp

open scoped Matrix.Norms.L2Operator in
/-- **The error decays exponentially**: the operator norm of `[H, Γ_edge]` is
`|μ| |μ / 2t|^n`. -/
theorem norm_commutator_edgeMode {t : ℝ} (ht : t ≠ 0) (μ : ℝ) :
    ‖kitaevHamiltonian n t t μ * edgeMode n t μ - edgeMode n t μ * kitaevHamiltonian n t t μ‖
      = |μ| * |μ / (2 * t)| ^ n := by
  have hu : majorana (Sum.inr (Fin.last n))
      ∈ unitary (Matrix (Finset (Fin (n + 1))) (Finset (Fin (n + 1))) ℂ) := by
    rw [Unitary.mem_iff]
    have h : star (majorana (Sum.inr (Fin.last n))) = majorana (Sum.inr (Fin.last n)) :=
      (isHermitian_majorana _).eq
    rw [h, majorana_mul_self]
    exact ⟨rfl, rfl⟩
  rw [commutator_kitaevHamiltonian_edgeMode ht, norm_smul, CStarRing.norm_of_mem_unitary hu,
    mul_one, norm_mul, norm_mul, norm_I, one_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, neg_div, abs_neg]

/-- The square of a combination of Majorana operators is the sum of the squares of its
coefficients. -/
theorem majoranaComb_mul_self {N : ℕ} (x : Fin N ⊕ Fin N → ℂ) :
    majoranaComb x * majoranaComb x = (∑ i, x i ^ 2) • 1 := by
  have h2 : majoranaComb x * majoranaComb x + majoranaComb x * majoranaComb x
      = (2 : ℂ) • ((∑ i, x i ^ 2) • 1) := by
    have hexp : majoranaComb x * majoranaComb x
        = ∑ i, ∑ j, (x i * x j) • (majorana i * majorana j) := by
      rw [majoranaComb, Finset.sum_mul_sum]
      simp only [smul_mul_smul_comm]
    have hexp' : majoranaComb x * majoranaComb x
        = ∑ i, ∑ j, (x i * x j) • (majorana j * majorana i) := by
      rw [hexp, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (x j)]
    conv_lhs =>
      congr
      · rw [hexp]
      · rw [hexp']
    rw [← Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [← smul_add, majorana_mul_self, ← two_smul ℂ (1 : Matrix _ _ ℂ), sq, smul_comm]
    · intro j _ hj
      rw [← smul_add, majorana_anticomm, ite_eq_right (Ne.symm hj), smul_zero]
    · simp
  rw [← two_smul ℂ] at h2
  exact smul_right_injective _ two_ne_zero h2

/-- The edge mode squares to a positive multiple of the identity: up to normalization it is a
Majorana operator. -/
theorem edgeMode_mul_self (n : ℕ) (t μ : ℝ) :
    edgeMode n t μ * edgeMode n t μ
      = ((∑ j : Fin (n + 1), (μ / (2 * t)) ^ (2 * (j : ℕ)) : ℝ) : ℂ) • 1 := by
  rw [edgeMode, majoranaComb_mul_self, Fintype.sum_sum_type]
  congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm (j : ℕ), pow_mul, pow_mul, neg_div, neg_sq]

/-- **An exponentially small excitation energy**: there is a nonzero combination `Γ x` of Majorana
operators with `[H, Γ x] = E Γ x` and `|E| ≤ 2 |t| |μ / 2t|^(n+1)`. So `Γ x` raises the energy of a
state by `E`. -/
theorem exists_small_excitation {t : ℝ} (ht : t ≠ 0) (μ : ℝ) :
    ∃ E : ℝ, |E| ≤ 2 * |t| * |μ / (2 * t)| ^ (n + 1) ∧ ∃ x ≠ 0,
      kitaevHamiltonian n t t μ * majoranaComb x - majoranaComb x * kitaevHamiltonian n t t μ
        = (E : ℂ) • majoranaComb x := by
  have hw : (2 * t : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ht)
  obtain ⟨E, hE, ψ, hψ, heig⟩ :=
    exists_eigenvalue_abs_le (v := (μ : ℂ)) hw (N := n + 1) n.succ_pos
  refine ⟨E, ?_, majoranaPhases (n + 1) *ᵥ ψ, fun h => hψ ?_, ?_⟩
  · simpa only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      RCLike.norm_ofNat, Nat.abs_ofNat] using hE
  · have := congrArg ((majoranaPhases (n + 1))ᴴ *ᵥ ·) h
    simpa only [mulVec_mulVec, (majoranaPhases_conjTranspose_mul _).1, one_mulVec,
      mulVec_zero] using this
  · rw [commutator_kitaevHamiltonian_majoranaComb, mulVec_mulVec _ (majoranaPhases (n + 1))ᴴ,
      (majoranaPhases_conjTranspose_mul _).1, one_mulVec, heig, mulVec_smul]
    simp only [majoranaComb, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

/-- **The phase diagram of the Majorana edge mode**: the half-infinite Su–Schrieffer–Heeger chain
with `v = μ`, `w = 2t`, the infinite-length form of the matrix that gives the commutators at
`Δ = t`, has a normalizable zero mode exactly if `|μ| < 2 |t|`. -/
theorem kitaev_exists_zeroMode_iff {t : ℝ} (ht : t ≠ 0) (μ : ℝ) :
    (∃ x ≠ 0, halfHamiltonian (constHopping μ) (constHopping (2 * t)) x = 0)
      ↔ |μ| < 2 * |t| := by
  rw [exists_zeroMode_iff (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ht)), norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.norm_ofNat]

end PhysicsMath.CondensedMatter.TopologicalChains
