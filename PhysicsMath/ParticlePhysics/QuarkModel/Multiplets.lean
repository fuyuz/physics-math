module

public import PhysicsMath.Mathematics.DefiningSU
public import PhysicsMath.Mathematics.OctetTensors
public import PhysicsMath.Mathematics.SupportedBasis
public import PhysicsMath.ParticlePhysics.QuarkModel.Quarks

/-!
# Flavour multiplets

With three light flavours the states of quarks and antiquarks fall into representations of the
flavour group `SU(3)`. The decompositions `3 ⊗ 3̄ = 1 ⊕ 8`, `3 ⊗ 3 = 6 ⊕ 3̄` and
`3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1` and the irreducibility of the pieces are theorems of
`Mathematics/` (`exists_eq_smul_one_add`, `exists_twoTensor_decomposition`,
`exists_threeTensor_decomposition`, `eq_symmetricTensors_of_le`, `eq_tracelessMatrices_of_le`,
`eq_mixedAltTensors_of_le`, `eq_mixedSymmTensors_of_le`). This file names the states of the octet
and of the decuplet and gives their weights: the flavour contents, with their multiplicities.

## Physical assumptions
None beyond the inputs: three flavours with the quantum numbers of `Quarks`. That `SU(3)` is a
symmetry of the strong interaction is only approximate and is not used here.

## Main definitions
- `OctetBaryon`, `octetMatrix`, `octetContent`: `p, n, Σ⁺, Σ⁰, Σ⁻, Λ, Ξ⁰, Ξ⁻`
- `flavourWeight m`: the tensors built from words with the content `m`

## Main results
- `octetBasis`: the eight matrices are a basis of the octet
- `octetTensor_octetMatrix_apply_ne_zero`: the flavour content of each octet state
- `finrank_octet_weight`: multiplicity two for `(1, 1, 1)`, one for the six other weights
- `finrank_decuplet_weight`: every content of three quarks occurs once in the decuplet
- `octet_charge_strangeness`: charges and strangeness of the octet baryons

## References
- M. Gell-Mann, *Symmetries of baryons and mesons*, Phys. Rev. 125, 1067 (1962)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix PhysicsMath.Mathematics

/-- The dimensions of `6`, `10` and `8`. -/
theorem finrank_multiplets :
    Module.finrank ℂ (symmetricTensors (Fin 2) (Fin 3)) = 6
      ∧ Module.finrank ℂ (symmetricTensors (Fin 3) (Fin 3)) = 10
      ∧ Module.finrank ℂ (tracelessMatrices (Fin 3)) = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_symmetricTensors, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
    rfl
  · rw [finrank_symmetricTensors, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_eq]
    rfl
  · rw [finrank_tracelessMatrices, Fintype.card_fin]
    rfl

/-! ### The octet -/

/-- The eight baryons of spin one half. -/
inductive OctetBaryon
  | proton
  | neutron
  | sigmaPlus
  | sigmaZero
  | sigmaMinus
  | lambda
  | xiZero
  | xiMinus
  deriving DecidableEq, Fintype

/-- The traceless flavour matrix of each octet baryon (not normalized). -/
def octetMatrix : OctetBaryon → Matrix (Fin 3) (Fin 3) ℂ
  | .proton => single 0 2 1
  | .neutron => single 1 2 1
  | .sigmaPlus => single 0 1 1
  | .sigmaZero => diagonal ![1, -1, 0]
  | .sigmaMinus => single 1 0 1
  | .lambda => diagonal ![1, 1, -2]
  | .xiZero => single 2 1 1
  | .xiMinus => single 2 0 1

/-- The numbers of `u`, `d` and `s` quarks of each octet baryon. -/
def octetContent : OctetBaryon → Fin 3 → ℕ
  | .proton => ![2, 1, 0]
  | .neutron => ![1, 2, 0]
  | .sigmaPlus => ![2, 0, 1]
  | .sigmaZero => ![1, 1, 1]
  | .sigmaMinus => ![0, 2, 1]
  | .lambda => ![1, 1, 1]
  | .xiZero => ![1, 0, 2]
  | .xiMinus => ![0, 1, 2]

theorem trace_octetMatrix (B : OctetBaryon) : trace (octetMatrix B) = 0 := by
  cases B <;> norm_num [octetMatrix, trace_fin_three, Fin.sum_univ_three]

/-- The octet matrix as an element of the traceless matrices. -/
def octetState (B : OctetBaryon) : tracelessMatrices (Fin 3) :=
  ⟨octetMatrix B, mem_tracelessMatrices.2 (trace_octetMatrix B)⟩

/-- The coefficients of a traceless matrix in the octet matrices. -/
noncomputable def octetCoeff (X : Matrix (Fin 3) (Fin 3) ℂ) : OctetBaryon → ℂ
  | .proton => X 0 2
  | .neutron => X 1 2
  | .sigmaPlus => X 0 1
  | .sigmaZero => (X 0 0 - X 1 1) / 2
  | .sigmaMinus => X 1 0
  | .lambda => -(X 2 2) / 2
  | .xiZero => X 2 1
  | .xiMinus => X 2 0

theorem sum_octetBaryon {M : Type*} [AddCommMonoid M] (f : OctetBaryon → M) :
    ∑ B, f B = f .proton + f .neutron + f .sigmaPlus + f .sigmaZero + f .sigmaMinus
      + f .lambda + f .xiZero + f .xiMinus := by
  have h : (Finset.univ : Finset OctetBaryon) = {.proton, .neutron, .sigmaPlus, .sigmaZero,
      .sigmaMinus, .lambda, .xiZero, .xiMinus} := by decide
  rw [h]
  simp [add_assoc]

/-- **The eight octet matrices are a basis of the traceless matrices.** -/
noncomputable def octetBasis : Module.Basis OctetBaryon ℂ (tracelessMatrices (Fin 3)) :=
  Module.Basis.ofEquivFun
    { toFun := fun X => octetCoeff X
      map_add' := fun X Y => by
        funext B
        cases B <;> simp [octetCoeff] <;> ring
      map_smul' := fun c X => by
        funext B
        cases B <;> simp [octetCoeff] <;> ring
      invFun := fun c => ∑ B, c B • octetState B
      left_inv := fun X => by
        refine Subtype.ext ?_
        have htr := mem_tracelessMatrices.1 X.2
        rw [trace_fin_three] at htr
        have h1 : (X : Matrix (Fin 3) (Fin 3) ℂ) 1 1
            = -(X : Matrix (Fin 3) (Fin 3) ℂ) 0 0 - (X : Matrix (Fin 3) (Fin 3) ℂ) 2 2 := by
          linear_combination htr
        rw [Submodule.coe_sum, sum_octetBaryon]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [octetState, octetMatrix, octetCoeff, h1] <;> ring
      right_inv := fun c => by
        funext B
        have h : ((∑ B, c B • octetState B : tracelessMatrices (Fin 3))
            : Matrix (Fin 3) (Fin 3) ℂ) = ∑ B, c B • octetMatrix B := by
          rw [Submodule.coe_sum]
          rfl
        change octetCoeff (_ : Matrix (Fin 3) (Fin 3) ℂ) B = c B
        rw [h, sum_octetBaryon]
        cases B <;> simp [octetMatrix, octetCoeff] }

theorem octetBasis_apply (B : OctetBaryon) : octetBasis B = octetState B := by
  rw [octetBasis, Module.Basis.coe_ofEquivFun]
  change ∑ C, (Pi.single B 1 : OctetBaryon → ℂ) C • octetState C = _
  rw [Finset.sum_eq_single B]
  · rw [Pi.single_eq_same, one_smul]
  · intro C _ hC
    rw [Pi.single_eq_of_ne hC, zero_smul]
  · simp

/-! ### Flavour contents -/

/-- The flavour content of a nonzero entry of the tensor of a matrix unit `E_cd`: one quark of
each flavour, with `d` replaced by `c`. -/
theorem letterCount_of_octetTensor_single {c d : Fin 3} {a : Fin 3 → Fin 3}
    (h : octetTensor (single c d 1) a ≠ 0) (x : Fin 3) :
    letterCount a x + (if d = x then 1 else 0) = 1 + if c = x then 1 else 0 := by
  have h' : ∑ e, leviCivita ![a 0, a 1, e] * single c d (1 : ℂ) (a 2) e ≠ 0 := h
  rw [Finset.sum_eq_single d] at h'
  rotate_left
  · intro e _ he
    rw [single_apply_of_col_ne (hj := he.symm), mul_zero]
  · simp
  rw [single_apply] at h'
  split_ifs at h' with hc
  swap
  · exact absurd (mul_zero _) h'
  have hinj : Function.Injective ![a 0, a 1, d] := by
    by_contra hn
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hn
    refine h' (mul_eq_zero_of_left (det_zero_of_row_eq hne (funext fun k => ?_)) _)
    rw [submatrix_apply, submatrix_apply, hij]
  have h1 : letterCount ![a 0, a 1, d] x = 1 := by
    have e := letterCount_comp_perm (id : Fin 3 → Fin 3)
      (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj))
    have h2 : (id : Fin 3 → Fin 3) ∘ (Equiv.ofBijective _
        (Finite.injective_iff_bijective.1 hinj)) = ![a 0, a 1, d] := rfl
    rw [h2] at e
    rw [e, letterCount]
    simp [Finset.filter_eq']
  have hsum : ∀ b : Fin 3 → Fin 3, letterCount b x
      = (if b 0 = x then 1 else 0) + (if b 1 = x then 1 else 0) + if b 2 = x then 1 else 0 := by
    intro b
    rw [letterCount, Finset.card_filter, Fin.sum_univ_three]
  rw [hsum] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  rw [hsum a, ← hc.1]
  by_cases h0 : a 0 = x <;> by_cases h2 : a 1 = x <;> by_cases h3 : c = x <;>
    by_cases h4 : d = x <;> simp [h0, h2, h3, h4] at h1 ⊢

/-- The flavour content of the tensor of a diagonal matrix: one quark of each flavour. -/
theorem letterCount_of_octetTensor_diagonal {h : Fin 3 → ℂ} {a : Fin 3 → Fin 3}
    (ha : octetTensor (diagonal h) a ≠ 0) (x : Fin 3) : letterCount a x = 1 := by
  have h' : ∑ e, leviCivita ![a 0, a 1, e] * diagonal h (a 2) e ≠ 0 := ha
  rw [Finset.sum_eq_single (a 2)] at h'
  rotate_left
  · intro e _ he
    rw [diagonal_apply_ne _ he.symm, mul_zero]
  · simp
  have hinj : Function.Injective a := by
    rw [eq_vec_three a]
    by_contra hn
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hn
    refine h' (mul_eq_zero_of_left (det_zero_of_row_eq hne (funext fun k => ?_)) _)
    rw [submatrix_apply, submatrix_apply, hij]
  have e := letterCount_comp_perm (id : Fin 3 → Fin 3)
    (Equiv.ofBijective a (Finite.injective_iff_bijective.1 hinj))
  have h2 : (id : Fin 3 → Fin 3) ∘ (Equiv.ofBijective a
      (Finite.injective_iff_bijective.1 hinj)) = a := rfl
  rw [h2] at e
  rw [e, letterCount]
  simp [Finset.filter_eq']

/-- **The quark content of the octet baryons.** -/
theorem octetTensor_octetMatrix_apply_ne_zero (B : OctetBaryon) {a : Fin 3 → Fin 3}
    (h : octetTensor (octetMatrix B) a ≠ 0) : letterCount a = octetContent B := by
  funext x
  cases B
  case sigmaZero =>
    rw [letterCount_of_octetTensor_diagonal h]
    fin_cases x <;> rfl
  case lambda =>
    rw [letterCount_of_octetTensor_diagonal h]
    fin_cases x <;> rfl
  all_goals
    have h' := letterCount_of_octetTensor_single h x
    fin_cases x <;> simp [octetContent] at h' ⊢ <;> omega

/-- The tensors that vanish on all words whose content is not `m`: the weight space of the
diagonal matrices. -/
def flavourWeight (m : Fin 3 → ℕ) : Submodule ℂ ((Fin 3 → Fin 3) → ℂ) :=
  Submodule.pi {a | letterCount a ≠ m} fun _ => ⊥

theorem mem_flavourWeight {m : Fin 3 → ℕ} {T : (Fin 3 → Fin 3) → ℂ} :
    T ∈ flavourWeight m ↔ ∀ a, letterCount a ≠ m → T a = 0 :=
  Iff.rfl

/-- The octet states as a basis of the tensors of `8_A`. -/
noncomputable def octetTensorBasis : Module.Basis OctetBaryon ℂ (mixedAltTensors (Fin 3)) :=
  octetBasis.map ((Submodule.equivMapOfInjective octetTensor octetTensor_injective _).trans
    (LinearEquiv.ofEq _ _ map_octetTensor_tracelessMatrices))

theorem coe_octetTensorBasis (B : OctetBaryon) :
    (octetTensorBasis B : (Fin 3 → Fin 3) → ℂ) = octetTensor (octetMatrix B) := by
  rw [octetTensorBasis, Module.Basis.map_apply, octetBasis_apply]
  rfl

/-- **The weights of the octet with their multiplicities**: the dimension of the weight space of
content `m` is the number of octet baryons with that content. -/
theorem finrank_octet_weight (m : Fin 3 → ℕ) :
    Module.finrank ℂ (mixedAltTensors (Fin 3) ⊓ flavourWeight m : Submodule ℂ _)
      = Fintype.card {B // octetContent B = m} :=
  finrank_inf_pi_of_basis _ octetTensorBasis letterCount octetContent
    (fun B a h => octetTensor_octetMatrix_apply_ne_zero B (by rwa [coe_octetTensorBasis] at h)) m

/-- The weight `(1, 1, 1)` occurs twice (`Λ` and `Σ⁰`), the six other weights once. -/
theorem card_octetContent (B : OctetBaryon) :
    Fintype.card {C // octetContent C = octetContent B}
      = if octetContent B = ![1, 1, 1] then 2 else 1 := by
  cases B <;> decide

/-- **The decuplet**: every content of three quarks occurs exactly once. -/
theorem finrank_decuplet_weight (m : Fin 3 → ℕ) (hm : ∑ x, m x = 3) :
    Module.finrank ℂ (symmetricTensors (Fin 3) (Fin 3) ⊓ flavourWeight m : Submodule ℂ _)
      = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → Fin 3, letterCount a = m := by
    have key : ∀ x y z : Fin 4, x.val + y.val + z.val = 3 → ∃ a : Fin 3 → Fin 3,
        letterCount a = ![x.val, y.val, z.val] := by decide
    rw [Fin.sum_univ_three] at hm
    obtain ⟨a, ha⟩ := key ⟨m 0, by omega⟩ ⟨m 1, by omega⟩ ⟨m 2, by omega⟩ hm
    refine ⟨a, ha.trans (funext fun x => ?_)⟩
    fin_cases x <;> rfl
  have hcount : ∀ b c : Fin 3 → Fin 3, letterCount b = letterCount c ↔
      Finset.univ.val.map b = Finset.univ.val.map c := by
    intro b c
    have h : ∀ (d : Fin 3 → Fin 3) x, (Finset.univ.val.map d).count x = letterCount d x := by
      intro d x
      rw [Multiset.count_map, letterCount, Finset.card_def, Finset.filter_val]
      simp only [eq_comm]
    rw [Multiset.ext, funext_iff]
    simp only [h]
  have hmem : orbitTensor a ∈ (symmetricTensors (Fin 3) (Fin 3) ⊓ flavourWeight m
      : Submodule ℂ _) := by
    refine ⟨orbitTensor_mem a, mem_flavourWeight.2 fun b hb => ?_⟩
    rw [orbitTensor, ite_eq_right]
    exact fun h => hb (((hcount b a).2 h).trans ha)
  have h1 : orbitTensor a a = 1 := ite_eq_left rfl
  refine finrank_eq_one ⟨_, hmem⟩ (fun h => ?_) fun T => ⟨(T : (Fin 3 → Fin 3) → ℂ) a, ?_⟩
  · have h' := congrFun (Subtype.ext_iff.1 h) a
    exact one_ne_zero (h1.symm.trans h')
  refine Subtype.ext (funext fun b => ?_)
  change (T : (Fin 3 → Fin 3) → ℂ) a * orbitTensor a b = (T : (Fin 3 → Fin 3) → ℂ) b
  rw [orbitTensor]
  split_ifs with h
  · rw [mul_one, apply_eq_of_mem_symmetricTensors T.2.1 h.symm]
  · rw [mul_zero, mem_flavourWeight.1 T.2.2 b fun e => h ((hcount b a).1 (e.trans ha.symm))]

/-- **Charges and strangeness of the octet**: `p, n` (`S = 0`), `Σ⁺, Σ⁰, Σ⁻, Λ` (`S = -1`),
`Ξ⁰, Ξ⁻` (`S = -2`). For the decuplet see `baryonCharge_eq` and `baryonStrangeness_eq`. -/
theorem octet_charge_strangeness :
    (fun B => (∑ x, (octetContent B x : ℝ) * quarkCharge x,
        ∑ x, (octetContent B x : ℝ) * strangeness x))
      = fun
        | .proton => (1, 0)
        | .neutron => (0, 0)
        | .sigmaPlus => (1, -1)
        | .sigmaZero => (0, -1)
        | .sigmaMinus => (-1, -1)
        | .lambda => (0, -1)
        | .xiZero => (0, -2)
        | .xiMinus => (-1, -2) := by
  funext B
  cases B <;> norm_num [octetContent, quarkCharge, strangeness, Fin.sum_univ_three]

end PhysicsMath.ParticlePhysics.QuarkModel
