module

public import PhysicsMath.Mathematics.AntisymmetricSquare
public import PhysicsMath.ParticlePhysics.Anomalies.Charge
public import PhysicsMath.ParticlePhysics.Electroweak.Masses
public import PhysicsMath.ParticlePhysics.Unification.BetaCoefficients

/-!
# The group SU(5) of Georgi and Glashow

The gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` of the Standard Model is a subalgebra of `su(5)`:
`(A, B, t) ↦ diag(A - i t/3, B + i t/2)`. The conjugate `5̄` of the five-dimensional
representation and the antisymmetric part `10` of `5 ⊗ 5` restrict to exactly one generation of
left-handed fermions with the hypercharges of the Standard Model: `5̄ = d^c + L` and
`10 = Q + u^c + e^c`.

It follows that charges are quantized (the charge is a traceless matrix, so
`3 Q(d^c) + Q(e) + Q(ν) = 0`), that the anomalies of `5̄` and `10` cancel for all of `SU(5)`, and
that with one coupling constant at the scale of unification `sin² θ_W = 3/8`.

## Physical assumptions
That the gauge group is `SU(5)`, and the representations of the fermions, are inputs that describe
a model. For `sin² θ_W`: that the gauge fields of `SU(2)` and `U(1)` couple with the constant of
`SU(5)`, with generators of the same normalization.

## Main definitions
- `su5Embedding`, `su5Rep` (`5̄ ⊕ 10`)
- `generationEquiv`, `generationSign`: the relabelling of the basis

## Main results
- `su5Embedding_injective`, `su5Embedding_gaugeBracket`, `su5Rep_commutator`
- `su5Rep_su5Embedding`: **`5̄ ⊕ 10` is one generation**
- `isAnomalyFree_su5Rep`, `isAnomalyFree_smRep_standardHypercharges`
- `three_mul_charge_add_eq_zero`, `three_mul_chargeOf_down`: quantization of the charge
- `trace_sq_ratio`, `sq_sinWeinberg_unification`: `sin² θ_W = 3/8`

## Not covered
The masses of the fermions and right-handed neutrinos. The breaking of `SU(5)` by an adjoint Higgs
field and its additional gauge bosons are in `BaryonNumber/GrandUnification.lean`.

## References
- H. Georgi, S. L. Glashow, *Unity of all elementary-particle forces*, Phys. Rev. Lett. 32, 438
  (1974)
- H. Georgi, H. R. Quinn, S. Weinberg, *Hierarchy of interactions in unified gauge theories*,
  Phys. Rev. Lett. 33, 451 (1974)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped Kronecker

namespace PhysicsMath.ParticlePhysics.Unification

open Anomalies Electroweak

/-! ### The embedding of the gauge algebra -/

/-- The block diagonal `5 × 5` matrix `diag(A - i t/3, B + i t/2)`. -/
noncomputable def fiveMatrix : GaugeLie 3 →ₗ[ℝ] CMatrix 5 :=
  (reindexLinearEquiv ℝ ℂ finSumFinEquiv finSumFinEquiv).toLinearMap ∘ₗ
    blockSum (colour + phaseRep 3 (Fin 3) (-(1 / 3))) (doubletRep 3 (1 / 2))

theorem fiveMatrix_apply (X : GaugeLie 3) : fiveMatrix X =
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) 0 0 (doubletRep 3 (1 / 2) X)) :=
  rfl

private theorem star_phaseRep {n : Type*} [Fintype n] [DecidableEq n] (y : ℝ) (X : GaugeLie 3) :
    (phaseRep 3 n y X)ᴴ = -phaseRep 3 n y X := by
  rw [phaseRep_apply, conjTranspose_smul, conjTranspose_one, ← neg_smul]
  simp only [star_def, map_mul, conj_I, conj_ofReal, neg_mul]

theorem fiveMatrix_mem (X : GaugeLie 3) : fiveMatrix X ∈ (specialUnitaryAlgebra 5).carrier := by
  refine mem_specialUnitaryAlgebra.2 ⟨?_, ?_⟩
  · have hA : (colour X)ᴴ = -colour X := (mem_specialUnitaryAlgebra.1 X.1.2).1
    have hB : (weak X)ᴴ = -weak X := (mem_specialUnitaryAlgebra.1 X.2.1.2).1
    have hd : doubletRep 3 (1 / 2) X = weak X + phaseRep 3 (Fin 2) (1 / 2) X := rfl
    rw [star_eq_conjTranspose, fiveMatrix_apply, reindex_apply, conjTranspose_submatrix,
      fromBlocks_conjTranspose, hd, conjTranspose_add, conjTranspose_add, hA, hB, star_phaseRep,
      star_phaseRep, ← neg_add, ← neg_add]
    have hn : ∀ (P : CMatrix 3) (Q : CMatrix 2), fromBlocks (-P) 0ᴴ 0ᴴ (-Q)
        = -fromBlocks P 0 0 Q := fun P Q => by
      rw [fromBlocks_neg, conjTranspose_zero, conjTranspose_zero, neg_zero, neg_zero]
    rw [hn]
    rfl
  · have h : trace (fiveMatrix X)
        = trace (fromBlocks (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) 0 0
          (doubletRep 3 (1 / 2) X)) :=
      finSumFinEquiv.symm.sum_comp fun j => diag (fromBlocks
        (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) 0 0 (doubletRep 3 (1 / 2) X)) j
    rw [h, trace_fromBlocks, trace_add, trace_colour, trace_phaseRep, trace_doubletRep,
      Fintype.card_fin]
    push_cast
    ring

/-- **The embedding** of `su(3) ⊕ su(2) ⊕ u(1)` in `su(5)`. -/
noncomputable def su5Embedding : GaugeLie 3 →ₗ[ℝ] (specialUnitaryAlgebra 5).carrier :=
  fiveMatrix.codRestrict _ fiveMatrix_mem

/-- The matrix of the embedding, written out. -/
theorem coe_su5Embedding (X : GaugeLie 3) :
    let a : ℂ := I * abelian X * -(1 / 3)
    let b : ℂ := I * abelian X * (1 / 2)
    (su5Embedding X : CMatrix 5) =
      !![colour X 0 0 + a, colour X 0 1, colour X 0 2, 0, 0;
         colour X 1 0, colour X 1 1 + a, colour X 1 2, 0, 0;
         colour X 2 0, colour X 2 1, colour X 2 2 + a, 0, 0;
         0, 0, 0, weak X 0 0 + b, weak X 0 1;
         0, 0, 0, weak X 1 0, weak X 1 1 + b] := by
  intro a b
  have e0 : finSumFinEquiv.symm (0 : Fin (3 + 2)) = Sum.inl (0 : Fin 3) := by decide
  have e1 : finSumFinEquiv.symm (1 : Fin (3 + 2)) = Sum.inl (1 : Fin 3) := by decide
  have e2 : finSumFinEquiv.symm (2 : Fin (3 + 2)) = Sum.inl (2 : Fin 3) := by decide
  have e3 : finSumFinEquiv.symm (3 : Fin (3 + 2)) = Sum.inr (0 : Fin 2) := by decide
  have e4 : finSumFinEquiv.symm (4 : Fin (3 + 2)) = Sum.inr (1 : Fin 2) := by decide
  change fiveMatrix X = _
  ext i j
  rw [fiveMatrix_apply, reindex_apply, submatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [e0, e1, e2, e3, e4, a, b, phaseRep_apply, doubletRep_apply] <;> ring

/-- The embedding is injective. -/
theorem su5Embedding_injective : Function.Injective su5Embedding := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => ?_
  have h0 : fiveMatrix X = 0 := congrArg Subtype.val hX
  have h : fromBlocks (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) 0 0 (doubletRep 3 (1 / 2) X)
      = 0 := by
    rw [fiveMatrix_apply] at h0
    exact (reindex finSumFinEquiv finSumFinEquiv).injective (h0.trans rfl)
  rw [← fromBlocks_zero, fromBlocks_inj] at h
  obtain ⟨h1, -, -, h2⟩ := h
  have ht : abelian X = 0 := by
    have e := congrArg trace h2
    rw [trace_doubletRep, trace_zero] at e
    have e' : I * (abelian X : ℂ) = 0 := by
      push_cast at e
      linear_combination e
    exact_mod_cast (mul_eq_zero.1 e').resolve_left I_ne_zero
  have hc : colour X = 0 := by
    rwa [phaseRep_apply, ht, ofReal_zero, mul_zero, zero_smul, add_zero] at h1
  have hw : weak X = 0 := by
    rwa [doubletRep_apply, ht, ofReal_zero, mul_zero, zero_smul, add_zero] at h2
  exact Prod.ext (Subtype.ext hc) (Prod.ext (Subtype.ext hw) ht)

/-- The embedding respects the brackets. -/
theorem su5Embedding_gaugeBracket (X Y : GaugeLie 3) :
    (su5Embedding (gaugeBracket X Y) : CMatrix 5)
      = ⁅(su5Embedding X : CMatrix 5), (su5Embedding Y : CMatrix 5)⁆ := by
  have hb : ∀ {m : Type} [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) (a b : ℂ),
      (A + a • 1) * (B + b • 1) - (B + b • 1) * (A + a • 1) = A * B - B * A := by
    intro m _ _ A B a b
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul, mul_comm a b]
    abel
  have h0 : ∀ {m : Type} [DecidableEq m] (y : ℝ),
      phaseRep 3 m y (gaugeBracket X Y) = 0 := by
    intro m _ y
    rw [phaseRep_apply, abelian_gaugeBracket, ofReal_zero, mul_zero, zero_smul]
  have h1 : colour (gaugeBracket X Y) + phaseRep 3 (Fin 3) (-(1 / 3)) (gaugeBracket X Y)
      = (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) * (colour Y + phaseRep 3 (Fin 3) (-(1 / 3)) Y)
        - (colour Y + phaseRep 3 (Fin 3) (-(1 / 3)) Y)
          * (colour X + phaseRep 3 (Fin 3) (-(1 / 3)) X) := by
    rw [h0, add_zero, colour_gaugeBracket, Ring.lie_def]
    simp only [phaseRep_apply, hb]
  have h2 : doubletRep 3 (1 / 2) (gaugeBracket X Y)
      = doubletRep 3 (1 / 2) X * doubletRep 3 (1 / 2) Y
        - doubletRep 3 (1 / 2) Y * doubletRep 3 (1 / 2) X := by
    rw [doubletRep_lie, Ring.lie_def]
  change fiveMatrix (gaugeBracket X Y) = ⁅fiveMatrix X, fiveMatrix Y⁆
  simp only [Ring.lie_def, fiveMatrix_apply, ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_sub,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [h1, h2, sub_eq_add_neg (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]

/-! ### The representations `5̄` and `10` -/

/-- The conjugate `5̄` of the defining representation: `M ↦ -Mᵀ` for anti-Hermitian `M`. -/
noncomputable def antiFiveRep : (specialUnitaryAlgebra 5).carrier →ₗ[ℝ] CMatrix 5 where
  toFun M := -(M : CMatrix 5)ᵀ
  map_add' M N := by rw [Submodule.coe_add, transpose_add, neg_add]
  map_smul' c M := by rw [Submodule.coe_smul, transpose_smul, smul_neg, RingHom.id_apply]

theorem antiFiveRep_apply (M : (specialUnitaryAlgebra 5).carrier) :
    antiFiveRep M = -(M : CMatrix 5)ᵀ := rfl

/-- The representation `10` on the antisymmetric part of `5 ⊗ 5`. -/
noncomputable def tenRep :
    (specialUnitaryAlgebra 5).carrier →ₗ[ℝ] Matrix (OrderedPairs 5) (OrderedPairs 5) ℂ where
  toFun M := antisymmSquare (M : CMatrix 5)
  map_add' M N := by rw [Submodule.coe_add, antisymmSquare_add]
  map_smul' c M := by rw [Submodule.coe_smul, antisymmSquare_smul, RingHom.id_apply]

theorem tenRep_apply (M : (specialUnitaryAlgebra 5).carrier) :
    tenRep M = antisymmSquare (M : CMatrix 5) := rfl

/-- The representation `5̄ ⊕ 10` of `su(5)`. -/
noncomputable def su5Rep : (specialUnitaryAlgebra 5).carrier →ₗ[ℝ]
    Matrix (Fin 5 ⊕ OrderedPairs 5) (Fin 5 ⊕ OrderedPairs 5) ℂ :=
  blockSum antiFiveRep tenRep

/-- `5̄ ⊕ 10` is a representation of the Lie algebra. -/
theorem su5Rep_commutator (M N P : (specialUnitaryAlgebra 5).carrier)
    (h : (P : CMatrix 5) = M * N - N * M) :
    su5Rep P = su5Rep M * su5Rep N - su5Rep N * su5Rep M := by
  have h1 : antiFiveRep P = antiFiveRep M * antiFiveRep N - antiFiveRep N * antiFiveRep M := by
    simp only [antiFiveRep_apply]
    rw [h, transpose_sub, transpose_mul, transpose_mul, neg_mul_neg, neg_mul_neg, neg_sub]
  have h2 : tenRep P = tenRep M * tenRep N - tenRep N * tenRep M := by
    simp only [tenRep_apply]
    rw [h, antisymmSquare_commutator]
  simp only [su5Rep, blockSum_apply, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, h1, h2]
  rw [sub_eq_add_neg (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]

/-! ### The anomalies -/

/-- **The anomalies of `5̄` and `10` cancel** for all of `SU(5)`. -/
theorem isAnomalyFree_su5Rep : IsAnomalyFree su5Rep := by
  have htr : ∀ M : (specialUnitaryAlgebra 5).carrier, trace (M : CMatrix 5) = 0 := fun M =>
    (mem_specialUnitaryAlgebra.1 M.2).2
  refine ⟨fun M => ?_, fun M => ?_⟩
  · have h5 : trace (antiFiveRep M ^ 3) = -trace ((M : CMatrix 5) ^ 3) :=
      trace_neg_transpose_pow_three _
    have h10 : trace (tenRep M ^ 3) = trace ((M : CMatrix 5) ^ 3) := by
      rw [tenRep_apply, trace_antisymmSquare_pow_three, htr]
      push_cast
      ring
    rw [su5Rep, trace_blockSum_pow, h5, h10, neg_add_cancel]
  · have h5 : trace (antiFiveRep M) = 0 := by
      rw [antiFiveRep_apply, trace_neg, trace_transpose, htr, neg_zero]
    have h10 : trace (tenRep M) = 0 := by
      rw [tenRep_apply, trace_antisymmSquare, htr, mul_zero]
    rw [su5Rep, trace_blockSum, h5, h10, add_zero]

/-! ### One generation -/

/-- The position in `5̄ ⊕ 10` of the states of one generation: `Q` in the pairs of a colour and a
weak index, `u^c` in the pairs of colours, `d^c` and `L` in `5̄`, `e^c` in the pair of weak
indices. -/
def generationMap : Generation 3 → Fin 5 ⊕ OrderedPairs 5 :=
  Sum.elim
    (Sum.elim
      (fun p => .inr ⟨(Fin.castAdd 2 p.1, Fin.natAdd 3 p.2), by
        have := p.1.2
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        lia⟩)
      (fun k => .inr (![⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩] k)))
    (Sum.elim (fun k => .inl (Fin.castAdd 2 k))
      (Sum.elim (fun a => .inl (![4, 3] a)) (fun _ => .inr ⟨(3, 4), by decide⟩)))

theorem generationMap_bijective : Function.Bijective generationMap :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide, by decide⟩

/-- The relabelling of the basis. -/
noncomputable def generationEquiv : Generation 3 ≃ Fin 5 ⊕ OrderedPairs 5 :=
  Equiv.ofBijective generationMap generationMap_bijective

/-- The signs of the relabelling: they come from the antisymmetric symbols of `SU(3)` and
`SU(2)`. -/
def generationSign : Generation 3 → ℂ :=
  Sum.elim (Sum.elim (fun _ => 1) (![1, -1, 1]))
    (Sum.elim (fun _ => 1) (Sum.elim (![-1, 1]) (fun _ => 1)))

theorem generationSign_mul_self (x : Generation 3) :
    generationSign x * generationSign x = 1 := by
  rcases x with (p | k) | (k | a | e)
  · exact one_mul 1
  · fin_cases k <;> simp [generationSign]
  · exact one_mul 1
  · fin_cases a <;> simp [generationSign]
  · exact one_mul 1

private theorem antisymmSquare_apply (M : CMatrix 5) (x y : OrderedPairs 5) :
    antisymmSquare M x y
      = M x.1.1 y.1.1 * (if x.1.2 = y.1.2 then 1 else 0)
        + (if x.1.1 = y.1.1 then 1 else 0) * M x.1.2 y.1.2
        - (M x.1.1 y.1.2 * (if x.1.2 = y.1.1 then 1 else 0)
          + (if x.1.1 = y.1.2 then 1 else 0) * M x.1.2 y.1.1) := by
  simp only [antisymmSquare, of_apply, Matrix.add_apply, kroneckerMap_apply]
  simp only [Matrix.one_apply, Prod.fst_swap, Prod.snd_swap]

/-- **One generation of the Standard Model is `5̄ ⊕ 10`**: the representation of
`su(3) ⊕ su(2) ⊕ u(1)` obtained from `su(5)` is the one of the fields, with the hypercharges of
the Standard Model, in a relabelled basis. -/
theorem su5Rep_su5Embedding (X : GaugeLie 3) (x y : Generation 3) :
    su5Rep (su5Embedding X) (generationEquiv x) (generationEquiv y)
      = generationSign x * generationSign y * smRep 3 standardHypercharges X x y := by
  have hA : colour X 2 2 = -colour X 0 0 - colour X 1 1 := by
    have h := trace_colour X
    rw [trace_fin_three] at h
    linear_combination h
  have hB : weak X 1 1 = -weak X 0 0 := by
    have h := trace_weak X
    rw [trace_fin_two] at h
    linear_combination h
  have h5 : ∀ i j, su5Rep (su5Embedding X) (.inl i) (.inl j)
      = -(su5Embedding X : CMatrix 5) j i := fun i j => by
    simp only [su5Rep, blockSum_apply, fromBlocks_apply₁₁, antiFiveRep_apply, Matrix.neg_apply,
      transpose_apply]
  have h10 : ∀ i j, su5Rep (su5Embedding X) (.inr i) (.inr j)
      = antisymmSquare (su5Embedding X : CMatrix 5) i j := fun i j => by
    simp only [su5Rep, blockSum_apply, fromBlocks_apply₂₂, tenRep_apply]
  have h0 : ∀ i j, su5Rep (su5Embedding X) (.inl i) (.inr j) = 0 := fun i j => by
    simp only [su5Rep, blockSum_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
  have h0' : ∀ i j, su5Rep (su5Embedding X) (.inr i) (.inl j) = 0 := fun i j => by
    simp only [su5Rep, blockSum_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
  have hM := coe_su5Embedding X
  simp only at hM
  rw [generationEquiv, Equiv.ofBijective_apply, Equiv.ofBijective_apply]
  rcases x with (⟨i, a⟩ | k) | (k | a | e) <;>
    rcases y with (⟨j, b⟩ | l) | (l | b | f) <;>
    simp only [generationMap, Sum.elim_inl, Sum.elim_inr, h5, h10, h0, h0',
      antisymmSquare_apply, hM, generationSign, smRep, blockSum_apply, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero]
  all_goals try fin_cases i
  all_goals try fin_cases a
  all_goals try fin_cases k
  all_goals try fin_cases j
  all_goals try fin_cases b
  all_goals try fin_cases l
  all_goals
    simp [quarkDoubletRep_apply, antiquarkRep_apply, doubletRep_apply, phaseRep_apply,
      standardHypercharges, Matrix.one_apply, eq_iff_true_of_subsingleton, hA, hB]
  all_goals ring

/-- The representation of one generation is conjugate to `5̄ ⊕ 10`. -/
theorem smRep_standardHypercharges_eq (X : GaugeLie 3) :
    smRep 3 standardHypercharges X
      = diagonal generationSign
        * (su5Rep (su5Embedding X)).submatrix generationEquiv generationEquiv
        * diagonal generationSign := by
  ext x y
  rw [mul_diagonal, diagonal_mul, submatrix_apply, su5Rep_su5Embedding]
  linear_combination (-(smRep 3 standardHypercharges X x y)
    * (generationSign y * generationSign y)) * generationSign_mul_self x
    - smRep 3 standardHypercharges X x y * generationSign_mul_self y

private theorem trace_smRep_standard_pow (X : GaugeLie 3) (k : ℕ) :
    trace (smRep 3 standardHypercharges X ^ k) = trace (su5Rep (su5Embedding X) ^ k) := by
  set D : Matrix (Generation 3) (Generation 3) ℂ := diagonal generationSign with hD
  have hDD : D * D = 1 := by
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext generationSign_mul_self)
  set e := reindexAlgEquiv ℂ ℂ generationEquiv.symm with he
  have h : smRep 3 standardHypercharges X = D * e (su5Rep (su5Embedding X)) * D :=
    smRep_standardHypercharges_eq X
  have hp : ∀ k, (D * e (su5Rep (su5Embedding X)) * D) ^ k
      = D * e (su5Rep (su5Embedding X) ^ k) * D := fun k => by
    have h' := Units.conj_pow ⟨D, D, hDD, hDD⟩ (e (su5Rep (su5Embedding X))) k
    rw [map_pow]
    exact h'
  rw [h, hp, trace_mul_cycle, hDD, Matrix.one_mul]
  exact Fintype.sum_equiv generationEquiv _ _ fun _ => rfl

/-- The anomalies of one generation of the Standard Model cancel, as a consequence of those of
`SU(5)`. -/
theorem isAnomalyFree_smRep_standardHypercharges :
    IsAnomalyFree (smRep 3 standardHypercharges) := by
  refine ⟨fun X => ?_, fun X => ?_⟩
  · rw [trace_smRep_standard_pow]
    exact isAnomalyFree_su5Rep.cubic _
  · have h := trace_smRep_standard_pow X 1
    rw [pow_one, pow_one] at h
    rw [h]
    exact isAnomalyFree_su5Rep.gravitational _

/-! ### Quantization of the charge -/

/-- **A charge that is a generator of `SU(5)` is traceless**: if `M = i diag(q)` with `q` equal to
`qd` on the three colours, then `3 qd + q₃ + q₄ = 0`. -/
theorem three_mul_charge_add_eq_zero (M : (specialUnitaryAlgebra 5).carrier) (q : Fin 5 → ℝ)
    (hM : (M : CMatrix 5) = diagonal fun i => I * q i) {qd : ℝ} (h0 : q 0 = qd) (h1 : q 1 = qd)
    (h2 : q 2 = qd) : 3 * qd + q 3 + q 4 = 0 := by
  have h := (mem_specialUnitaryAlgebra.1 M.2).2
  rw [hM, trace_diagonal, ← Finset.mul_sum, mul_eq_zero, or_iff_right I_ne_zero,
    ← ofReal_sum, ofReal_eq_zero, Fin.sum_univ_five, h0, h1, h2] at h
  linear_combination h

/-- The electric charge in `su(5)`: `diag(-1/3, -1/3, -1/3, 1, 0)` times `i`. -/
theorem coe_su5Embedding_chargeGenerator :
    (su5Embedding (chargeGenerator 3 (1 / 2)) : CMatrix 5)
      = diagonal fun i => I * ((![-(1 / 3), -(1 / 3), -(1 / 3), 1, 0] i : ℝ) : ℂ) := by
  have hc : colour (chargeGenerator 3 (1 / 2)) = 0 := rfl
  have hw : weak (chargeGenerator 3 (1 / 2)) = (I / 2) • pauliSigma 2 := rfl
  have ha : abelian (chargeGenerator 3 (1 / 2)) = (2 * (1 / 2))⁻¹ := rfl
  have h1 : (2 * (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  rw [coe_su5Embedding, hc, hw, ha, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSigma] <;> ring

/-- **The charges of the down quark and of the leptons** of the Standard Model obey
`3 Q(d^c) + Q(ν) + Q(e) = 0`, because the charge is a generator of `SU(5)`. -/
theorem three_mul_chargeOf_down (c : Fin 3) :
    let Q := chargeOf 3 standardHypercharges (1 / 2)
    3 * Q (.inr (.inl c)) + Q (.inr (.inr (.inl 0))) + Q (.inr (.inr (.inl 1))) = 0 := by
  intro Q
  have h := three_mul_charge_add_eq_zero _ _ coe_su5Embedding_chargeGenerator
    (qd := -(1 / 3)) rfl rfl rfl
  have hd : Q (.inr (.inl c)) = 1 / 3 := by
    norm_num [Q, chargeOf, electricCharge, standardHypercharges]
  have hν : Q (.inr (.inr (.inl 0))) = 0 := by
    norm_num [Q, chargeOf, electricCharge, isospin, standardHypercharges]
  have he : Q (.inr (.inr (.inl 1))) = -1 := by
    norm_num [Q, chargeOf, electricCharge, isospin, standardHypercharges]
  rw [hd, hν, he]
  ring

/-! ### The weak mixing angle -/

/-- The generator `T₃ = σ₃/2` (times `i`) of `su(2)`. -/
noncomputable def isospinGenerator : GaugeLie 3 := (0, (chargeGenerator 3 1).2.1, 0)

/-- The generator of the hypercharge, which acts by `i y`. -/
noncomputable def hyperchargeGenerator : GaugeLie 3 := (0, 0, 1)

/-- `Q = T₃ + Y` for the normalization in which the Higgs field has hypercharge `1/2`. -/
theorem chargeGenerator_eq_add :
    chargeGenerator 3 (1 / 2) = isospinGenerator + hyperchargeGenerator := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [chargeGenerator, isospinGenerator, hyperchargeGenerator]

private theorem trace_weak_sq_isospin : trace (weak isospinGenerator ^ 2) = -(1 / 2) := by
  have hw : weak isospinGenerator = (I / 2) • pauliSigma 2 := rfl
  rw [hw, pow_two, trace_fin_two]
  simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  rw [I_sq]
  ring

/-- The traces over one generation: `tr T₃² = -2`, `tr Y² = -10/3`, `tr Q² = -16/3`. -/
theorem trace_sq_generators :
    trace (smRep 3 standardHypercharges isospinGenerator ^ 2) = -2 ∧
      trace (smRep 3 standardHypercharges hyperchargeGenerator ^ 2) = -(10 / 3) ∧
      trace (smRep 3 standardHypercharges (chargeGenerator 3 (1 / 2)) ^ 2) = -(16 / 3) := by
  have hc : colour (chargeGenerator 3 (1 / 2)) = 0 := rfl
  have hw : weak (chargeGenerator 3 (1 / 2)) = weak isospinGenerator := rfl
  have ha : abelian (chargeGenerator 3 (1 / 2)) = (2 * (1 / 2))⁻¹ := rfl
  have h1 : (2 * (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
  have hcI : colour isospinGenerator = 0 := rfl
  have haI : abelian isospinGenerator = 0 := rfl
  have hcY : colour hyperchargeGenerator = 0 := rfl
  have hwY : weak hyperchargeGenerator = 0 := rfl
  have haY : abelian hyperchargeGenerator = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_smRep_sq, hcI, haI, trace_weak_sq_isospin]
    simp [zero_pow two_ne_zero]
    ring
  · rw [trace_smRep_sq, hcY, hwY, haY]
    simp [zero_pow two_ne_zero, standardHypercharges]
    ring
  · rw [trace_smRep_sq, hc, hw, ha, h1, trace_weak_sq_isospin]
    simp [zero_pow two_ne_zero, standardHypercharges]
    ring_nf

/-- `tr T₃² / tr Q² = 3/8` over a generation. -/
theorem trace_sq_ratio :
    trace (smRep 3 standardHypercharges isospinGenerator ^ 2)
      / trace (smRep 3 standardHypercharges (chargeGenerator 3 (1 / 2)) ^ 2) = 3 / 8 := by
  rw [trace_sq_generators.1, trace_sq_generators.2.2]
  norm_num

/-- **`sin² θ_W = 3/8` at the scale of unification**: the `SU(2)` fields couple with `g`, and
`U(1)` with `g' = c g`, where `c Y` has the normalization of `T₃`, that is
`c² tr Y² = tr T₃²` (so `c² = 3/5`). -/
theorem sq_sinWeinberg_unification {g c : ℝ} (hg : g ≠ 0)
    (hc : (c : ℂ) ^ 2 * trace (smRep 3 standardHypercharges hyperchargeGenerator ^ 2)
      = trace (smRep 3 standardHypercharges isospinGenerator ^ 2)) :
    sinWeinberg g (c * g) ^ 2 = 3 / 8 := by
  rw [trace_sq_generators.1, trace_sq_generators.2.1] at hc
  have hc2 : c ^ 2 = 3 / 5 := by
    have h : ((c ^ 2 : ℝ) : ℂ) = ((3 / 5 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(3 : ℂ) / 10) * hc
    exact ofReal_injective h
  have hg2 : 0 < g ^ 2 := by positivity
  have hsum : g ^ 2 + (c * g) ^ 2 = 8 / 5 * g ^ 2 := by
    rw [mul_pow, hc2]
    ring
  rw [sinWeinberg, div_pow, Real.sq_sqrt (by positivity), hsum, mul_pow, hc2]
  field_simp

end PhysicsMath.ParticlePhysics.Unification
