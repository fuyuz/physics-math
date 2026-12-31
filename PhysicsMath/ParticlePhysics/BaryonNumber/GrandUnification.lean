module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import PhysicsMath.ParticlePhysics.Unification.SU5

/-!
# The heavy gauge bosons of SU(5)

An adjoint Higgs field with the value `Φ = v diag (2, 2, 2, -3, -3)` commutes in `su(5)` exactly
with the image of the algebra of the Standard Model (`Unification/SU5.lean`): that is the unbroken
algebra. The mass term `-g² tr [Φ, T]²` vanishes on it and gives the twelve other gauge bosons the
mass `m_X² = 25 g² v²`. They have the electric charges `±4/3` and `±1/3`. In their couplings to
`5̄ ⊕ 10` they turn quarks into leptons: they change `B`, but a current of these bosons changes
`B - L` by the same amount `∓2/3` in every term, so that the exchange of one between two currents
**conserves `B - L`** (Buras, Ellis, Gaillard, Nanopoulos).

`SU(5)` is a **hypothetical** unification; neither its heavy bosons nor the decay of the proton has
been observed.

## Physical assumptions
The gauge group `SU(5)`, the fermions in `5̄ ⊕ 10` and an adjoint Higgs field with the value `Φ`
are **inputs** that describe a model. The normalization of the masses: Hermitian generators
`T = -i M` with `tr T² = 1/2` for a gauge field of canonical kinetic term, and the kinetic term
`tr (D Φ)²` of the real adjoint field, `D Φ = ∂Φ - i g [A, Φ]`.

## Main definitions
- `adjointHiggs v`, `gaugeMassForm g v M`
- `heavyGenerator Z`: the generators outside the Standard Model
- `baryonNumberState`, `leptonNumberState` on the basis of `5̄ ⊕ 10`

## Main results
- `commute_adjointHiggs_iff`
- `su5Decomposition`: `su(5)` is the Standard Model plus twelve real dimensions
- `gaugeMassForm_eq`: `25 g² v² tr (H† H)` for the heavy part `H`
- `bracket_charge_heavyGenerator`: the charges `-4/3` and `-1/3`
- `baryonNumberState_generationEquiv`, `leptonNumberState_generationEquiv`
- `heavyCurrent_sub_baryon_lepton`, `exists_baryon_violating_exchange`

## Not covered
The potential that gives `Φ`; the masses of fermions; the rate of the decay of the proton; the
heavy coloured scalars.

## References
- A. J. Buras, J. Ellis, M. K. Gaillard, D. V. Nanopoulos, *Aspects of the grand unification of
  strong, weak and electromagnetic interactions*, Nucl. Phys. B **135**, 66 (1978),
  doi 10.1016/0550-3213(78)90214-6
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.BaryonNumber

open Anomalies Electroweak Unification

/-- The diagonal of the adjoint Higgs field divided by `v`. -/
def higgsDiagonal : Fin 5 → ℝ := ![2, 2, 2, -3, -3]

/-- **The value `v diag (2, 2, 2, -3, -3)`** of the adjoint Higgs field. -/
noncomputable def adjointHiggs (v : ℝ) : CMatrix 5 :=
  diagonal fun i => ((v * higgsDiagonal i : ℝ) : ℂ)

/-- The mass term `-g² tr [Φ, T]²` of the gauge field `T = -i M`. -/
noncomputable def gaugeMassForm (g v : ℝ) (M : CMatrix 5) : ℝ :=
  -(g ^ 2) * (trace (⁅adjointHiggs v, -I • M⁆ ^ 2)).re

/-- The split of the five indices into three of colour and two of weak isospin. -/
def fiveSplit : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv

private theorem val_fiveSplit_inl (a : Fin 3) : (fiveSplit (.inl a)).val = a.val := rfl

private theorem val_fiveSplit_inr (b : Fin 2) : (fiveSplit (.inr b)).val = 3 + b.val := rfl

private theorem higgsDiagonal_eq (k : Fin 5) :
    higgsDiagonal k = if k.val < 3 then 2 else -3 := by
  fin_cases k <;> rfl

private theorem higgsDiagonal_inl_ne_inr (a : Fin 3) (b : Fin 2) :
    higgsDiagonal (fiveSplit (.inl a)) ≠ higgsDiagonal (fiveSplit (.inr b)) := by
  rw [higgsDiagonal_eq, higgsDiagonal_eq, val_fiveSplit_inl, val_fiveSplit_inr,
    ite_eq_left a.2, ite_eq_right (by omega)]
  norm_num

/-- The `5 × 5` matrix with `Z` in the block of the rows of colour and the columns of weak
isospin. -/
def cornerMatrix (Z : Matrix (Fin 3) (Fin 2) ℂ) : CMatrix 5 :=
  reindex fiveSplit fiveSplit (fromBlocks 0 Z 0 0)

private theorem cornerMatrix_apply (Z : Matrix (Fin 3) (Fin 2) ℂ) (i j : Fin 5) :
    cornerMatrix Z i j
      = if h : i.val < 3 ∧ 3 ≤ j.val then Z ⟨i, h.1⟩ ⟨j - 3, by omega⟩ else 0 := by
  have hl : ∀ (k : Fin 5) (h : k.val < 3), fiveSplit.symm k
      = (Sum.inl ⟨k, h⟩ : Fin 3 ⊕ Fin 2) := fun k h => by
    rw [Equiv.symm_apply_eq]
    rfl
  have hr : ∀ (k : Fin 5) (h : ¬k.val < 3), fiveSplit.symm k
      = (Sum.inr ⟨k - 3, by omega⟩ : Fin 3 ⊕ Fin 2) := fun k h => by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [val_fiveSplit_inr]; simp only; omega)
  rw [cornerMatrix, reindex_apply, submatrix_apply]
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · rw [hl i hi, hl j hj, fromBlocks_apply₁₁, dite_eq_right (fun h => by omega), Matrix.zero_apply]
  · rw [hl i hi, hr j hj, fromBlocks_apply₁₂, dite_eq_left ⟨hi, by omega⟩]
  · rw [hr i hi, hl j hj, fromBlocks_apply₂₁, dite_eq_right (fun h => hi h.1), Matrix.zero_apply]
  · rw [hr i hi, hr j hj, fromBlocks_apply₂₂, dite_eq_right (fun h => hi h.1), Matrix.zero_apply]

private theorem cornerMatrix_colour_weak (Z : Matrix (Fin 3) (Fin 2) ℂ) (a : Fin 3) (b : Fin 2) :
    cornerMatrix Z (fiveSplit (Sum.inl a)) (fiveSplit (Sum.inr b)) = Z a b := by
  rw [cornerMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, fromBlocks_apply₁₂]

/-- `[[0, Z], [-Z†, 0]]` is anti-Hermitian and traceless. -/
theorem heavyMatrix_mem (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    cornerMatrix Z - (cornerMatrix Z)ᴴ ∈ (specialUnitaryAlgebra 5).carrier := by
  refine mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_sub, conjTranspose_conjTranspose, neg_sub]
  · have h : trace (cornerMatrix Z) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [diag_apply, cornerMatrix_apply, dite_eq_right (fun h => by omega)]
    rw [trace_sub, trace_conjTranspose, h, star_zero, sub_zero]

/-- **The generators outside the Standard Model**: `[[0, Z], [-Z†, 0]]`. -/
noncomputable def heavyGenerator :
    Matrix (Fin 3) (Fin 2) ℂ →ₗ[ℝ] (specialUnitaryAlgebra 5).carrier where
  toFun Z := ⟨cornerMatrix Z - (cornerMatrix Z)ᴴ, heavyMatrix_mem Z⟩
  map_add' Z W := by
    have h : cornerMatrix (Z + W) = cornerMatrix Z + cornerMatrix W := by
      ext i j
      simp only [Matrix.add_apply, cornerMatrix_apply]
      split_ifs <;> simp
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, h, conjTranspose_add]
    abel
  map_smul' c Z := by
    have h : cornerMatrix (c • Z) = c • cornerMatrix Z := by
      ext i j
      simp only [Matrix.smul_apply, cornerMatrix_apply]
      split_ifs <;> simp
    refine Subtype.ext ?_
    simp only [RingHom.id_apply, Submodule.coe_smul, h, conjTranspose_smul, star_trivial,
      smul_sub]

/-- The entries of a heavy generator. -/
theorem heavyGenerator_apply (Z : Matrix (Fin 3) (Fin 2) ℂ) (i j : Fin 5) :
    (heavyGenerator Z : CMatrix 5) i j = cornerMatrix Z i j - conj (cornerMatrix Z j i) := rfl

/-! ### The unbroken algebra -/

private theorem su5Embedding_apply_eq_zero (X : GaugeLie 3) (i j : Fin 5)
    (h : higgsDiagonal i ≠ higgsDiagonal j) : (su5Embedding X : CMatrix 5) i j = 0 := by
  rw [coe_su5Embedding]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

private theorem commute_adjointHiggs_iff_apply {v : ℝ} (hv : v ≠ 0) (M : CMatrix 5) :
    Commute (adjointHiggs v) M ↔ ∀ i j, higgsDiagonal i ≠ higgsDiagonal j → M i j = 0 := by
  have h : ∀ i j, (adjointHiggs v * M - M * adjointHiggs v) i j
      = v * (higgsDiagonal i - higgsDiagonal j) * M i j := fun i j => by
    rw [Matrix.sub_apply, adjointHiggs, diagonal_mul, mul_diagonal]
    push_cast
    ring
  rw [commute_iff_eq, ← sub_eq_zero, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [h, Matrix.zero_apply, mul_eq_zero, ← ofReal_sub, ← ofReal_mul, ofReal_eq_zero,
    mul_eq_zero, or_iff_right hv, sub_eq_zero, or_iff_not_imp_left]

/-- **The unbroken algebra is that of the Standard Model**: an element of `su(5)` commutes with
`Φ` exactly if it lies in the image of the embedding. -/
theorem commute_adjointHiggs_iff {v : ℝ} (hv : v ≠ 0) (M : (specialUnitaryAlgebra 5).carrier) :
    Commute (adjointHiggs v) (M : CMatrix 5) ↔ M ∈ LinearMap.range su5Embedding := by
  rw [commute_adjointHiggs_iff_apply hv]
  constructor
  swap
  · rintro ⟨X, rfl⟩ i j h
    exact su5Embedding_apply_eq_zero X i j h
  intro h
  set N : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ :=
    (M : CMatrix 5).submatrix fiveSplit fiveSplit with hN
  obtain ⟨hstar, htr⟩ := mem_specialUnitaryAlgebra.1 M.2
  have hNs : Nᴴ = -N := by
    rw [hN, conjTranspose_submatrix, ← star_eq_conjTranspose (M : CMatrix 5), hstar]
    rfl
  have h12 : N.toBlocks₁₂ = 0 := by
    ext a b
    exact h _ _ (higgsDiagonal_inl_ne_inr a b)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext a b
    exact h _ _ (higgsDiagonal_inl_ne_inr b a).symm
  set P := N.toBlocks₁₁ with hP
  set Q := N.toBlocks₂₂ with hQ
  have hPs : Pᴴ = -P := by
    ext a b
    exact congrFun (congrFun hNs (.inl a)) (.inl b)
  have hQs : Qᴴ = -Q := by
    ext a b
    exact congrFun (congrFun hNs (.inr a)) (.inr b)
  have htrace : trace P + trace Q = 0 := by
    have h1 : trace (M : CMatrix 5) = trace N :=
      (fiveSplit.sum_comp fun i => (M : CMatrix 5) i i).symm
    rw [h1, ← fromBlocks_toBlocks N, trace_fromBlocks] at htr
    exact htr
  have him : conj (trace P) = -trace P := by
    have h1 := congrArg trace hPs
    rwa [trace_conjTranspose, trace_neg] at h1
  set t : ℝ := (I * trace P).re with ht
  have htC : (t : ℂ) = I * trace P := by
    refine conj_eq_iff_re.1 ?_
    rw [map_mul, conj_I, him, neg_mul_neg]
  have hI : I * (t : ℂ) = -trace P := by
    rw [htC, ← mul_assoc, I_mul_I, neg_one_mul]
  have hsm : ∀ (n : Type) [DecidableEq n] [Fintype n] (c : ℝ),
      ((I * (t : ℂ) * c) • (1 : Matrix n n ℂ))ᴴ = -((I * (t : ℂ) * c) • 1) := by
    intro n _ _ c
    rw [conjTranspose_smul, conjTranspose_one, ← neg_smul]
    simp only [star_def, map_mul, conj_I, conj_ofReal, neg_mul]
  have hA : P + (I * (t : ℂ) * (1 / 3 : ℝ)) • 1 ∈ (specialUnitaryAlgebra 3).carrier := by
    refine mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_add, hPs, hsm, neg_add]
    · rw [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hI]
      push_cast
      ring
  have hB : Q - (I * (t : ℂ) * (1 / 2 : ℝ)) • 1 ∈ (specialUnitaryAlgebra 2).carrier := by
    refine mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, conjTranspose_sub, hQs, hsm, neg_sub_neg, neg_sub]
    · rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, hI]
      push_cast
      linear_combination htrace
  refine ⟨(⟨_, hA⟩, ⟨_, hB⟩, t), Subtype.ext ?_⟩
  change fiveMatrix (⟨_, hA⟩, ⟨_, hB⟩, t) = (M : CMatrix 5)
  have hc : colour (N := 3) (⟨_, hA⟩, ⟨_, hB⟩, t) = P + (I * (t : ℂ) * (1 / 3 : ℝ)) • 1 := rfl
  have hw : weak (N := 3) (⟨_, hA⟩, ⟨_, hB⟩, t) = Q - (I * (t : ℂ) * (1 / 2 : ℝ)) • 1 := rfl
  have ha : abelian (N := 3) (⟨_, hA⟩, ⟨_, hB⟩, t) = t := rfl
  have h1 : colour (N := 3) (⟨_, hA⟩, ⟨_, hB⟩, t)
      + phaseRep 3 (Fin 3) (-(1 / 3)) (⟨_, hA⟩, ⟨_, hB⟩, t) = P := by
    rw [hc, phaseRep_apply, ha, add_assoc, ← add_smul]
    have h0 : I * (t : ℂ) * (1 / 3 : ℝ) + I * ((-(1 / 3) : ℝ) : ℂ) * (t : ℂ) = 0 := by
      push_cast
      ring
    rw [h0, zero_smul, add_zero]
  have h2 : doubletRep 3 (1 / 2) (⟨_, hA⟩, ⟨_, hB⟩, t) = Q := by
    rw [doubletRep_apply, hw, ha, mul_right_comm I, sub_add_cancel]
  rw [fiveMatrix_apply, h1, h2, ← h12, ← h21, hP, hQ, fromBlocks_toBlocks, hN, reindex_apply,
    submatrix_submatrix, show fiveSplit ∘ finSumFinEquiv.symm = id from
      finSumFinEquiv.self_comp_symm, submatrix_id_id]

/-! ### The twelve heavy bosons -/

private theorem cornerMatrix_su5Embedding_add (X : GaugeLie 3) (Z : Matrix (Fin 3) (Fin 2) ℂ)
    (a : Fin 3) (b : Fin 2) :
    ((su5Embedding X + heavyGenerator Z : (specialUnitaryAlgebra 5).carrier) : CMatrix 5)
      (fiveSplit (Sum.inl a)) (fiveSplit (Sum.inr b)) = Z a b := by
  have h0 : (su5Embedding X : CMatrix 5) (fiveSplit (Sum.inl a))
      (fiveSplit (Sum.inr b)) = 0 := by
    exact su5Embedding_apply_eq_zero X _ _ (higgsDiagonal_inl_ne_inr a b)
  have h1 : cornerMatrix Z (fiveSplit (Sum.inr b)) (fiveSplit (Sum.inl a)) = 0 := by
    rw [cornerMatrix_apply, dite_eq_right (fun h => by
      have := h.1
      rw [val_fiveSplit_inr] at this
      omega)]
  rw [Submodule.coe_add, Matrix.add_apply, h0, zero_add, heavyGenerator_apply,
    cornerMatrix_colour_weak, h1, map_zero, sub_zero]

private theorem heavy_part_unique (M : (specialUnitaryAlgebra 5).carrier)
    (Z : Matrix (Fin 3) (Fin 2) ℂ)
    (hZ : ∀ a b, Z a b = (M : CMatrix 5) (fiveSplit (Sum.inl a))
      (fiveSplit (Sum.inr b))) {v : ℝ} (hv : v ≠ 0) :
    M - heavyGenerator Z ∈ LinearMap.range su5Embedding := by
  rw [← commute_adjointHiggs_iff hv, commute_adjointHiggs_iff_apply hv]
  intro i j hij
  have hM : ∀ i j, conj ((M : CMatrix 5) j i) = -(M : CMatrix 5) i j := fun i j =>
    congrFun (congrFun (mem_specialUnitaryAlgebra.1 M.2).1 i) j
  have key : ∀ i j : Fin 5, i.val < 3 → 3 ≤ j.val →
      cornerMatrix Z i j = (M : CMatrix 5) i j := fun i j hi hj => by
    have h1 : fiveSplit (.inl ⟨i, hi⟩) = i := Fin.ext rfl
    have h2 : fiveSplit (.inr ⟨j - 3, by omega⟩) = j :=
      Fin.ext (by rw [val_fiveSplit_inr]; exact Nat.add_sub_cancel' hj)
    rw [cornerMatrix_apply, dite_eq_left ⟨hi, hj⟩, hZ, h1, h2]
  have h0 : ∀ i j : Fin 5, ¬(i.val < 3 ∧ 3 ≤ j.val) → cornerMatrix Z i j = 0 := fun i j h => by
    rw [cornerMatrix_apply, dite_eq_right h]
  rw [Submodule.coe_sub, Matrix.sub_apply, heavyGenerator_apply, sub_eq_zero]
  rw [higgsDiagonal_eq, higgsDiagonal_eq] at hij
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
  · simp [hi, hj] at hij
  · rw [key i j hi (by omega), h0 j i (fun h => hj h.1), map_zero, sub_zero]
  · rw [h0 i j (fun h => hi h.1), key j i hj (by omega), hM, zero_sub, neg_neg]
  · simp [hi, hj] at hij

/-- **`su(5)` is the algebra of the Standard Model plus the heavy generators**, one for each
complex `3 × 2` matrix `Z`: twelve real dimensions. -/
noncomputable def su5Decomposition :
    (GaugeLie 3 × Matrix (Fin 3) (Fin 2) ℂ) ≃ₗ[ℝ] (specialUnitaryAlgebra 5).carrier :=
  LinearEquiv.ofBijective (su5Embedding.coprod heavyGenerator) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [LinearMap.coprod_apply] at hp
      have hZ : p.2 = 0 := by
        ext a b
        rw [← cornerMatrix_su5Embedding_add p.1 p.2 a b, hp]
        rfl
      rw [hZ, map_zero, add_zero] at hp
      exact Prod.ext (su5Embedding_injective (hp.trans (map_zero _).symm)) hZ
    · intro M
      set Z : Matrix (Fin 3) (Fin 2) ℂ := of fun a b => (M : CMatrix 5)
        (fiveSplit (Sum.inl a)) (fiveSplit (Sum.inr b)) with hZ
      obtain ⟨X, hX⟩ := heavy_part_unique M Z (fun _ _ => rfl) (v := 1) one_ne_zero
      refine ⟨(X, Z), ?_⟩
      rw [LinearMap.coprod_apply]
      dsimp only
      rw [hX, sub_add_cancel]

theorem su5Decomposition_apply (X : GaugeLie 3) (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    su5Decomposition (X, Z) = su5Embedding X + heavyGenerator Z := rfl

/-- The heavy generators have twelve real dimensions. -/
theorem finrank_heavy : Module.finrank ℝ (Matrix (Fin 3) (Fin 2) ℂ) = 12 := by
  rw [Module.finrank_matrix, Complex.finrank_real_complex]
  rfl

/-- The mass term as a sum over the entries. -/
private theorem gaugeMassForm_eq_sum (g v : ℝ) (M : (specialUnitaryAlgebra 5).carrier) :
    gaugeMassForm g v M = g ^ 2 * v ^ 2
      * ∑ i, ∑ j, (higgsDiagonal i - higgsDiagonal j) ^ 2 * normSq ((M : CMatrix 5) i j) := by
  have hM : ∀ i j, (M : CMatrix 5) j i = -conj ((M : CMatrix 5) i j) := fun i j => by
    have h : conj ((M : CMatrix 5) i j) = -(M : CMatrix 5) j i :=
      congrFun (congrFun (mem_specialUnitaryAlgebra.1 M.2).1 j) i
    rw [h, neg_neg]
  have h : ∀ i j, ⁅adjointHiggs v, -I • (M : CMatrix 5)⁆ i j
      = -I * (v * (higgsDiagonal i - higgsDiagonal j)) * (M : CMatrix 5) i j := fun i j => by
    rw [Ring.lie_def, Matrix.sub_apply, adjointHiggs, diagonal_mul, mul_diagonal]
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h2 : trace (⁅adjointHiggs v, -I • (M : CMatrix 5)⁆ ^ 2)
      = ((-(v ^ 2 * ∑ i, ∑ j, (higgsDiagonal i - higgsDiagonal j) ^ 2
        * normSq ((M : CMatrix 5) i j)) : ℝ) : ℂ) := by
    push_cast
    rw [pow_two, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, h, hM i j, ← mul_conj]
    linear_combination ((v : ℂ) ^ 2 * ((higgsDiagonal i : ℂ) - higgsDiagonal j) ^ 2
      * (M : CMatrix 5) i j * conj ((M : CMatrix 5) i j)) * Complex.I_sq
  rw [gaugeMassForm, h2, ofReal_re]
  ring

/-- **The masses of the gauge bosons**: the mass term of `X + H`, with `X` in the Standard Model
and `H` heavy, is `25 g² v² tr (H† H)`. So the twelve bosons of the Standard Model stay massless,
and for a heavy one with `tr (H† H) = 1/2` the term is `m_X²/2` with `m_X² = 25 g² v²`. -/
theorem gaugeMassForm_eq (g v : ℝ) (X : GaugeLie 3) (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    gaugeMassForm g v (su5Decomposition (X, Z) : CMatrix 5)
      = 25 * g ^ 2 * v ^ 2
        * (trace ((heavyGenerator Z : CMatrix 5)ᴴ * (heavyGenerator Z : CMatrix 5))).re := by
  set M := su5Decomposition (X, Z) with hM
  -- only the entries between colour and weak isospin count, and there `M` is the heavy part
  have h : ∀ i j, (higgsDiagonal i - higgsDiagonal j) ^ 2 * normSq ((M : CMatrix 5) i j)
      = 25 * normSq ((heavyGenerator Z : CMatrix 5) i j) := fun i j => by
    have hX : higgsDiagonal i ≠ higgsDiagonal j → (M : CMatrix 5) i j
        = (heavyGenerator Z : CMatrix 5) i j := fun hij => by
      rw [hM, su5Decomposition_apply, Submodule.coe_add, Matrix.add_apply,
        su5Embedding_apply_eq_zero X i j hij, zero_add]
    have hH : higgsDiagonal i = higgsDiagonal j → (heavyGenerator Z : CMatrix 5) i j = 0 := by
      intro hij
      rw [heavyGenerator_apply, cornerMatrix_apply, cornerMatrix_apply]
      rw [higgsDiagonal_eq, higgsDiagonal_eq] at hij
      rw [dite_eq_right, dite_eq_right, map_zero, sub_zero] <;> intro h <;>
        rw [ite_eq_left h.1, ite_eq_right (by omega)] at hij <;> norm_num at hij
    by_cases hij : higgsDiagonal i = higgsDiagonal j
    · rw [hij, sub_self, hH hij, map_zero, zero_pow two_ne_zero, zero_mul, mul_zero]
    · rw [hX hij]
      congr 1
      have h5 : ∀ k : Fin 5, higgsDiagonal k = 2 ∨ higgsDiagonal k = -3 := fun k => by
        fin_cases k <;> simp [higgsDiagonal]
      rcases h5 i with hi | hi <;> rcases h5 j with hj | hj <;> rw [hi, hj] at hij ⊢
      all_goals first | exact absurd rfl hij | norm_num
  have htr : (trace ((heavyGenerator Z : CMatrix 5)ᴴ * (heavyGenerator Z : CMatrix 5))).re
      = ∑ i, ∑ j, normSq ((heavyGenerator Z : CMatrix 5) i j) := by
    rw [Finset.sum_comm]
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_def,
      ← normSq_eq_conj_mul_self, re_sum, ofReal_re]
  rw [gaugeMassForm_eq_sum, htr]
  simp only [h, ← Finset.mul_sum]
  ring

/-- **The charges of the heavy bosons**: the bracket with the electric charge multiplies the two
columns of `Z` by `i (-4/3)` and `i (-1/3)`; the conjugate block has `+4/3` and `+1/3`. -/
theorem bracket_charge_heavyGenerator (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    ⁅(su5Embedding (chargeGenerator 3 (1 / 2)) : CMatrix 5), (heavyGenerator Z : CMatrix 5)⁆
      = heavyGenerator (of fun a b => I * ((![-(4 / 3), -(1 / 3)] b : ℝ) : ℂ) * Z a b) := by
  rw [Ring.lie_def, coe_su5Embedding_chargeGenerator]
  ext i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [heavyGenerator_apply, cornerMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_I, map_ofNat] <;> ring

/-! ### Baryon and lepton number in `5̄ ⊕ 10` -/

/-- The baryon number of the basis states of `5̄ ⊕ 10`: `d^c` and `L` in `5̄`; `u^c`, `Q` and `e^c`
in `10`. -/
def baryonNumberState : Fin 5 ⊕ OrderedPairs 5 → ℚ :=
  Sum.elim (fun i => if i.val < 3 then -(1 / 3) else 0)
    fun p => if p.1.2.val < 3 then -(1 / 3) else if p.1.1.val < 3 then 1 / 3 else 0

/-- The lepton number of the basis states of `5̄ ⊕ 10`. -/
def leptonNumberState : Fin 5 ⊕ OrderedPairs 5 → ℚ :=
  Sum.elim (fun i => if i.val < 3 then 0 else 1)
    fun p => if p.1.1.val < 3 then 0 else -1

/-- The baryon numbers agree with those of the fields of one generation. -/
theorem baryonNumberState_generationEquiv (x : Generation 3) :
    baryonNumberState (generationEquiv x)
      = Sum.elim (Sum.elim (fun _ => 1 / 3) fun _ => -(1 / 3))
        (Sum.elim (fun _ => -(1 / 3)) fun _ => 0) x := by
  rw [generationEquiv, Equiv.ofBijective_apply]
  rcases x with (⟨i, a⟩ | k) | (k | a | e)
  · simp [generationMap, baryonNumberState]
  · fin_cases k <;> simp [generationMap, baryonNumberState]
  · simp [generationMap, baryonNumberState]
  · fin_cases a <;> simp [generationMap, baryonNumberState]
  · simp [generationMap, baryonNumberState]

/-- The lepton numbers agree with those of the fields of one generation. -/
theorem leptonNumberState_generationEquiv (x : Generation 3) :
    leptonNumberState (generationEquiv x)
      = Sum.elim (Sum.elim (fun _ => 0) fun _ => 0)
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => -1)) x := by
  rw [generationEquiv, Equiv.ofBijective_apply]
  rcases x with (⟨i, a⟩ | k) | (k | a | e)
  · simp [generationMap, leptonNumberState]
  · fin_cases k <;> simp [generationMap, leptonNumberState]
  · simp [generationMap, leptonNumberState]
  · fin_cases a <;> simp [generationMap, leptonNumberState]
  · simp [generationMap, leptonNumberState]

/-- The matrix by which a complexified generator `M` acts on `5̄ ⊕ 10`. -/
def complexRep (M : CMatrix 5) :
    Matrix (Fin 5 ⊕ OrderedPairs 5) (Fin 5 ⊕ OrderedPairs 5) ℂ :=
  fromBlocks (-Mᵀ) 0 0 (antisymmSquare M)

/-- On `su(5)` it is the representation `5̄ ⊕ 10`. -/
theorem su5Rep_eq_complexRep (M : (specialUnitaryAlgebra 5).carrier) :
    su5Rep M = complexRep M := rfl

/-- The heavy generators are the current of `Z` minus its adjoint. -/
theorem su5Rep_heavyGenerator (Z : Matrix (Fin 3) (Fin 2) ℂ) :
    su5Rep (heavyGenerator Z)
      = complexRep (cornerMatrix Z) - complexRep (cornerMatrix Z)ᴴ := by
  rw [su5Rep_eq_complexRep]
  change complexRep (cornerMatrix Z - (cornerMatrix Z)ᴴ) = _
  have h : antisymmSquare (cornerMatrix Z - (cornerMatrix Z)ᴴ)
      = antisymmSquare (cornerMatrix Z) - antisymmSquare (cornerMatrix Z)ᴴ := by
    have h1 := antisymmSquare_add (cornerMatrix Z - (cornerMatrix Z)ᴴ) (cornerMatrix Z)ᴴ
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  rw [complexRep, complexRep, complexRep, h, transpose_sub, neg_sub, sub_eq_add_neg
    (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, neg_neg, ← sub_eq_add_neg]
  congr 1
  rw [neg_add_eq_sub]

private theorem antisymmSquare_entry (M : CMatrix 5) (x y : OrderedPairs 5) :
    antisymmSquare M x y
      = M x.1.1 y.1.1 * (if x.1.2 = y.1.2 then 1 else 0)
        + (if x.1.1 = y.1.1 then 1 else 0) * M x.1.2 y.1.2
        - (M x.1.1 y.1.2 * (if x.1.2 = y.1.1 then 1 else 0)
          + (if x.1.1 = y.1.2 then 1 else 0) * M x.1.2 y.1.1) := by
  simp only [antisymmSquare, of_apply, Matrix.add_apply, kroneckerMap_apply]
  simp only [Matrix.one_apply, Prod.fst_swap, Prod.snd_swap]

/-- **Every term of a heavy current changes `B - L` by the same amount `-2/3`**: the boson carries
`B - L`, and `B - L` is conserved at the vertex. -/
theorem heavyCurrent_sub_baryon_lepton (Z : Matrix (Fin 3) (Fin 2) ℂ)
    {x y : Fin 5 ⊕ OrderedPairs 5} (h : complexRep (cornerMatrix Z) x y ≠ 0) :
    (baryonNumberState x - leptonNumberState x)
      - (baryonNumberState y - leptonNumberState y) = -(2 / 3) := by
  set h5 : Fin 5 → ℚ := fun i => if i.val < 3 then -(4 / 15) else 2 / 5 with hh
  have hsupp : ∀ i j, cornerMatrix Z i j ≠ 0 → h5 i - h5 j = -(2 / 3) := fun i j hij => by
    rw [cornerMatrix_apply] at hij
    split_ifs at hij with hc
    · simp only [hh, ite_eq_left hc.1, ite_eq_right (show ¬j.val < 3 by omega)]
      norm_num
    · exact absurd rfl hij
  have hfive : ∀ i, baryonNumberState (.inl i) - leptonNumberState (.inl i)
      = -h5 i - 3 / 5 := fun i => by
    simp only [baryonNumberState, leptonNumberState, Sum.elim_inl, hh]
    split_ifs <;> norm_num
  have hten : ∀ p : OrderedPairs 5, baryonNumberState (.inr p) - leptonNumberState (.inr p)
      = h5 p.1.1 + h5 p.1.2 + 1 / 5 := fun p => by
    have hp : p.1.1.val < p.1.2.val := p.2
    simp only [baryonNumberState, leptonNumberState, Sum.elim_inr, hh]
    split_ifs <;> first | omega | norm_num
  rcases x with i | p <;> rcases y with j | q
  · rw [complexRep, fromBlocks_apply₁₁, Matrix.neg_apply, transpose_apply, neg_ne_zero] at h
    have := hsupp _ _ h
    rw [hfive, hfive]
    linear_combination this
  · exact absurd rfl h
  · exact absurd rfl h
  · rw [complexRep, fromBlocks_apply₂₂, antisymmSquare_entry] at h
    rw [hten, hten]
    by_contra hne
    have zero : ∀ i j k l : Fin 5,
        (k = l → h5 p.1.1 + h5 p.1.2 - (h5 q.1.1 + h5 q.1.2) = h5 i - h5 j)
        → cornerMatrix Z i j * (if k = l then 1 else 0) = 0 := fun i j k l hkl => by
      split_ifs with he
      · rw [mul_one]
        by_contra h0
        exact hne (by rw [← hsupp i j h0, ← hkl he]; ring)
      · rw [mul_zero]
    refine h ?_
    rw [mul_comm (if p.1.1 = q.1.1 then (1 : ℂ) else 0),
      mul_comm (if p.1.1 = q.1.2 then (1 : ℂ) else 0),
      zero _ _ _ _ (fun e => by rw [e]; ring), zero _ _ _ _ (fun e => by rw [e]; ring),
      zero _ _ _ _ (fun e => by rw [e]; ring), zero _ _ _ _ (fun e => by rw [e]; ring)]
    ring

/-- **Baryon number is violated**: a current of a heavy boson and one of its conjugate can be
joined to a transition of four fermions that changes `B`. -/
theorem exists_baryon_violating_exchange :
    ∃ (Z : Matrix (Fin 3) (Fin 2) ℂ) (x y x' y' : Fin 5 ⊕ OrderedPairs 5),
      complexRep (cornerMatrix Z) x y ≠ 0 ∧ complexRep (cornerMatrix Z)ᴴ x' y' ≠ 0
        ∧ (baryonNumberState x - baryonNumberState y)
          + (baryonNumberState x' - baryonNumberState y') ≠ 0 := by
  set Z : Matrix (Fin 3) (Fin 2) ℂ := of fun _ _ => 1 with hZ
  have h1 : cornerMatrix Z 0 3 = 1 := by
    rw [cornerMatrix_apply, dite_eq_left (by decide)]
    rfl
  -- `d^c → L` in `5̄`, and `u^c → Q` in `10`
  refine ⟨Z, .inl 3, .inl 0, .inr ⟨(1, 3), by decide⟩, .inr ⟨(0, 1), by decide⟩, ?_, ?_, ?_⟩
  · rw [complexRep, fromBlocks_apply₁₁, Matrix.neg_apply, transpose_apply, h1]
    exact neg_ne_zero.2 one_ne_zero
  · rw [complexRep, fromBlocks_apply₂₂, antisymmSquare_entry]
    simp [h1]
  · norm_num [baryonNumberState]

end PhysicsMath.ParticlePhysics.BaryonNumber
