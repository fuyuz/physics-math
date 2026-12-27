module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import PhysicsMath.CondensedMatter.TopologicalChains.Chiral

/-!
# The Su–Schrieffer–Heeger chain on a half-line

The cells are numbered `n = 0, 1, 2, …`; the cell `n` has the sites `A n` and `B n`. The hopping
amplitude `v n` joins the two sites of the cell `n`, and `w n` joins `B n` to `A (n + 1)`. The
amplitudes may be complex and may differ from cell to cell, as long as they are bounded:

`(Hψ)_A n = v n ψ_B n + w (n-1) ψ_B (n-1)` (the last term is absent for `n = 0`),
`(Hψ)_B n = conj (v n) ψ_A n + conj (w n) ψ_A (n+1)`.

The state space is `ℓ²(ℕ) ⊕ ℓ²(ℕ)`, the first summand for the sublattice `A`, and
`H = [[0, T†], [T, 0]]` with `T = conj v + conj w · S`, where `S` is the shift `(Sψ) n = ψ (n+1)`.

## Physical assumptions
Non-interacting electrons, one orbital per site, nearest-neighbour hopping: the Hamiltonian is an
input that describes the system.

## Main definitions
- `halfHamiltonian v w`: the bounded operator `H`
- `sublatticeSign`: the chiral symmetry `Γ`, `1` on `A` and `-1` on `B`

## Main results
- `isSelfAdjoint_halfHamiltonian`
- `isChiralSymmetry_halfHamiltonian`: `Γ H Γ = -H`
- `spectrum_neg_halfHamiltonian`, `halfHamiltonian_sublattice_zeroModes`
- `halfHamiltonian_apply_A_zero` and following: the action of `H` on the amplitudes

## References
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, Ch. 1
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open scoped Pointwise InnerProductSpace ComplexConjugate ENNReal

/-- Square summable sequences of amplitudes, `ℓ²(ℕ)`. -/
abbrev Seq := lp (fun _ : ℕ => ℂ) 2

/-- Bounded sequences of hopping amplitudes, `ℓ^∞(ℕ)`. -/
abbrev Hopping := lp (fun _ : ℕ => ℂ) ∞

/-- The state space `ℓ²(ℕ) ⊕ ℓ²(ℕ)` of the half-infinite chain: the amplitudes on the sites `A`
and on the sites `B`. -/
abbrev ChainSpace := WithLp 2 (Seq × Seq)

/-- The hopping amplitude that is the same in all cells. -/
def constHopping (v : ℂ) : Hopping :=
  ⟨fun _ => v, memℓp_infty ⟨‖v‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

@[simp] theorem constHopping_apply (v : ℂ) (n : ℕ) : constHopping v n = v := rfl

/-- Multiplication by a bounded sequence. -/
noncomputable def mulSeq (v : Hopping) : Seq →L[ℂ] Seq :=
  lp.mapCLM 2 (fun n => v n • ContinuousLinearMap.id ℂ ℂ) (norm_nonneg v) fun n => by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (lp.norm_apply_le_norm (by simp) v n)

@[simp] theorem mulSeq_apply (v : Hopping) (a : Seq) (n : ℕ) : mulSeq v a n = v n * a n := rfl

/-- A square summable sequence has summable squared norms. -/
theorem summable_norm_sq (a : Seq) : Summable fun n => ‖a n‖ ^ 2 := by
  simpa using (lp.memℓp a).summable (p := 2) (by norm_num)

/-- A sequence with summable squared norms is in `ℓ²`. -/
theorem memℓp_two_of_summable {f : ℕ → ℂ} (h : Summable fun n => ‖f n‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using h)

theorem memℓp_shiftLeft (a : Seq) : Memℓp (fun n => a (n + 1)) 2 :=
  memℓp_two_of_summable ((summable_nat_add_iff 1).mpr (summable_norm_sq a))

/-- The sequence `0, a 0, a 1, …`. -/
def shiftRightFun (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => a n

theorem memℓp_shiftRight (a : Seq) : Memℓp (shiftRightFun a) 2 :=
  memℓp_two_of_summable ((summable_nat_add_iff 1).mp (summable_norm_sq a))

/-- The left shift `(Sa) n = a (n + 1)`. -/
noncomputable def shiftLeft : Seq →L[ℂ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun n => a (n + 1), memℓp_shiftLeft a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun a => by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg a) fun s => ?_
      have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) a (s.map (addRightEmbedding 1))
      rwa [Finset.sum_map] at h

@[simp] theorem shiftLeft_apply (a : Seq) (n : ℕ) : shiftLeft a n = a (n + 1) := rfl

/-- If `b` is `a` shifted to the right and `d` is `c` shifted to the left, then
`⟪b, c⟫ = ⟪a, d⟫`. -/
theorem inner_shift {a b c d : Seq} (hb0 : b 0 = 0) (hb : ∀ n, b (n + 1) = a n)
    (hd : ∀ n, d n = c (n + 1)) : ⟪b, c⟫_ℂ = ⟪a, d⟫_ℂ := by
  have hsum : Summable (fun n => ⟪b n, c n⟫_ℂ) := lp.summable_inner b c
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, hsum.tsum_eq_zero_add, hb0, inner_zero_left, zero_add]
  exact tsum_congr fun n => by rw [hb, hd]

/-- The right shift `(S† a) 0 = 0`, `(S† a) (n + 1) = a n`. -/
noncomputable def shiftRight : Seq →L[ℂ] Seq := ContinuousLinearMap.adjoint shiftLeft

theorem shiftRight_eq (a : Seq) : (shiftRight a : ℕ → ℂ) = shiftRightFun a := by
  obtain ⟨b, hb⟩ : ∃ b : Seq, (b : ℕ → ℂ) = shiftRightFun a :=
    ⟨⟨shiftRightFun a, memℓp_shiftRight a⟩, rfl⟩
  have : shiftRight a = b := by
    refine ext_inner_right ℂ fun c => ?_
    rw [inner_shift (a := a) (b := b) (c := c) (d := shiftLeft c) (congrFun hb 0)
      (fun n => congrFun hb (n + 1)) (shiftLeft_apply c)]
    exact ContinuousLinearMap.adjoint_inner_left shiftLeft c a
  rw [this, hb]

/-- The adjoint of multiplication by `v` is multiplication by the conjugate of `v`. -/
theorem adjoint_mulSeq (v : Hopping) : ContinuousLinearMap.adjoint (mulSeq v) =
    mulSeq (star v) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  have : (star v : Hopping) n = conj (v n) := rfl
  simp only [mulSeq_apply, this, RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- The block `T = conj v + conj w · S` of the Hamiltonian, which maps the amplitudes on the sites
`A` to the sites `B`. -/
noncomputable def blockT (v w : Hopping) : Seq →L[ℂ] Seq :=
  mulSeq (star v) + (mulSeq (star w)).comp shiftLeft

theorem blockT_apply (v w : Hopping) (a : Seq) (n : ℕ) :
    blockT v w a n = conj (v n) * a n + conj (w n) * a (n + 1) := rfl

theorem adjoint_blockT (v w : Hopping) :
    ContinuousLinearMap.adjoint (blockT v w) = mulSeq v + shiftRight.comp (mulSeq w) := by
  rw [blockT, map_add, ContinuousLinearMap.adjoint_comp, adjoint_mulSeq, adjoint_mulSeq,
    star_star, star_star, shiftRight]

theorem adjoint_blockT_apply_zero (v w : Hopping) (b : Seq) :
    ContinuousLinearMap.adjoint (blockT v w) b 0 = v 0 * b 0 := by
  rw [adjoint_blockT]
  change mulSeq v b 0 + shiftRight (mulSeq w b) 0 = _
  rw [shiftRight_eq]
  exact add_zero _

theorem adjoint_blockT_apply_succ (v w : Hopping) (b : Seq) (n : ℕ) :
    ContinuousLinearMap.adjoint (blockT v w) b (n + 1) = v (n + 1) * b (n + 1) + w n * b n := by
  rw [adjoint_blockT]
  change mulSeq v b (n + 1) + shiftRight (mulSeq w b) (n + 1) = _
  rw [shiftRight_eq]
  rfl

/-- The **Hamiltonian** `[[0, T†], [T, 0]]` of the half-infinite chain. -/
noncomputable def halfHamiltonian (v w : Hopping) : ChainSpace →L[ℂ] ChainSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.adjoint (blockT v w)).comp (WithLp.sndL 2 ℂ Seq Seq)).prod
      ((blockT v w).comp (WithLp.fstL 2 ℂ Seq Seq)))

@[simp] theorem halfHamiltonian_fst (v w : Hopping) (x : ChainSpace) :
    (halfHamiltonian v w x).fst = ContinuousLinearMap.adjoint (blockT v w) x.snd := rfl

@[simp] theorem halfHamiltonian_snd (v w : Hopping) (x : ChainSpace) :
    (halfHamiltonian v w x).snd = blockT v w x.fst := rfl

theorem halfHamiltonian_apply_A_zero (v w : Hopping) (x : ChainSpace) :
    (halfHamiltonian v w x).fst 0 = v 0 * x.snd 0 :=
  adjoint_blockT_apply_zero v w x.snd

theorem halfHamiltonian_apply_A_succ (v w : Hopping) (x : ChainSpace) (n : ℕ) :
    (halfHamiltonian v w x).fst (n + 1) = v (n + 1) * x.snd (n + 1) + w n * x.snd n :=
  adjoint_blockT_apply_succ v w x.snd n

theorem halfHamiltonian_apply_B (v w : Hopping) (x : ChainSpace) (n : ℕ) :
    (halfHamiltonian v w x).snd n = conj (v n) * x.fst n + conj (w n) * x.fst (n + 1) := rfl

/-- **The Hamiltonian is self-adjoint.** -/
theorem isSelfAdjoint_halfHamiltonian (v w : Hopping) : IsSelfAdjoint (halfHamiltonian v w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, WithLp.prod_inner_apply, WithLp.ofLp_fst,
    WithLp.ofLp_snd, halfHamiltonian_fst, halfHamiltonian_snd,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  rw [add_comm]

/-- The **sublattice sign** `Γ`: `1` on the sites `A`, `-1` on the sites `B`. -/
noncomputable def sublatticeSign : ChainSpace →L[ℂ] ChainSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℂ Seq Seq).prod (-(WithLp.sndL 2 ℂ Seq Seq)))

@[simp] theorem sublatticeSign_fst (x : ChainSpace) : (sublatticeSign x).fst = x.fst := rfl

@[simp] theorem sublatticeSign_snd (x : ChainSpace) : (sublatticeSign x).snd = -x.snd := rfl

/-- Two states are equal if their amplitudes on both sublattices are. -/
theorem chainSpace_ext {x y : ChainSpace} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

/-- **The chain has the chiral symmetry** `Γ H Γ = -H`, for all hopping amplitudes. -/
theorem isChiralSymmetry_halfHamiltonian (v w : Hopping) :
    IsChiralSymmetry sublatticeSign (halfHamiltonian v w) where
  mul_self := by
    refine ContinuousLinearMap.ext fun x => chainSpace_ext rfl ?_
    exact neg_neg x.snd
  conj_eq_neg := by
    refine ContinuousLinearMap.ext fun x => chainSpace_ext ?_ ?_
    · change ContinuousLinearMap.adjoint (blockT v w) (-x.snd)
        = -ContinuousLinearMap.adjoint (blockT v w) x.snd
      exact map_neg _ _
    · rfl

/-- **The spectrum of the half-infinite chain is symmetric about zero.** -/
theorem spectrum_neg_halfHamiltonian (v w : Hopping) :
    -spectrum ℂ (halfHamiltonian v w) = spectrum ℂ (halfHamiltonian v w) :=
  (isChiralSymmetry_halfHamiltonian v w).spectrum_neg

/-- **Zero modes of the half-infinite chain can be chosen on one sublattice**: if `Hψ = 0`, then
the part of `ψ` on the sites `A` and the part on the sites `B` are zero modes by themselves. -/
theorem halfHamiltonian_sublattice_zeroModes {v w : Hopping} {x : ChainSpace}
    (hx : halfHamiltonian v w x = 0) :
    halfHamiltonian v w (WithLp.toLp 2 (x.fst, 0)) = 0 ∧
      halfHamiltonian v w (WithLp.toLp 2 (0, x.snd)) = 0 := by
  have h₁ : blockT v w x.fst = 0 := by rw [← halfHamiltonian_snd, hx]; rfl
  have h₂ : ContinuousLinearMap.adjoint (blockT v w) x.snd = 0 := by
    rw [← halfHamiltonian_fst, hx]; rfl
  exact ⟨chainSpace_ext (by exact map_zero (ContinuousLinearMap.adjoint (blockT v w))) h₁,
    chainSpace_ext h₂ (by exact map_zero (blockT v w))⟩

end PhysicsMath.CondensedMatter.TopologicalChains
