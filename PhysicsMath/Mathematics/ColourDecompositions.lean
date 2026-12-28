module

public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Fin
public import PhysicsMath.Mathematics.AdjointSU
public import PhysicsMath.Mathematics.SingletTensors
public import PhysicsMath.Mathematics.SymmetricTensors

/-!
# Products of the defining representation of `SU(n)` and `SU(3)`

The decompositions `n ⊗ n̄ = 1 ⊕ (n² - 1)`, `3 ⊗ 3 = 6 ⊕ 3̄` and `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`.
The two octets are identified with the adjoint representation in `OctetTensors`. Pure
mathematics; no physical assumption is used.

## Main definitions
- `altTensors ι α`: the antisymmetric tensors
- `mixedSymmTensors`, `mixedAltTensors`: the two kinds of tensors with three indices of mixed
  symmetry
- `antiTriplet v`: the map from `3̄`

## Main results
- `exists_eq_smul_one_add`: a matrix is uniquely a multiple of `1` plus a traceless matrix
- `tensorPow_mulVec_antiTriplet`, `range_antiTriplet`: antisymmetric tensors with two indices
  form `3̄`
- `exists_threeTensor_decomposition`, `threeTensor_decomposition_unique`: the decomposition of
  three indices
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-! ### `n ⊗ n̄ = 1 ⊕ (n² - 1)` -/

/-- The multiples of `1` are invariant under `X ↦ g X g†`. -/
theorem conj_one_specialUnitary {g : Matrix α α ℂ} (hg : g ∈ specialUnitaryGroup α ℂ) :
    g * 1 * gᴴ = 1 := by
  rw [Matrix.mul_one, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hg).1]

/-- **`n ⊗ n̄ = 1 ⊕ (n² - 1)`**: every matrix is in exactly one way a multiple of `1` plus a
traceless matrix. -/
theorem exists_eq_smul_one_add [Nonempty α] (X : Matrix α α ℂ) :
    ∃! p : ℂ × tracelessMatrices α, X = p.1 • 1 + (p.2 : Matrix α α ℂ) := by
  have hn : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have htr : ∀ p : ℂ × tracelessMatrices α, X = p.1 • 1 + (p.2 : Matrix α α ℂ) →
      p.1 = trace X / Fintype.card α := by
    intro p hp
    rw [hp, trace_add, trace_smul, trace_one, mem_tracelessMatrices.1 p.2.2, add_zero,
      smul_eq_mul, mul_div_cancel_right₀ _ hn]
  have hmem : X - (trace X / Fintype.card α) • 1 ∈ tracelessMatrices α := by
    rw [mem_tracelessMatrices, trace_sub, trace_smul, trace_one, smul_eq_mul,
      div_mul_cancel₀ _ hn, sub_self]
  refine ⟨(trace X / Fintype.card α, ⟨_, hmem⟩), (add_sub_cancel _ _).symm, fun p hp => ?_⟩
  have h1 := htr p hp
  refine Prod.ext h1 (Subtype.ext ?_)
  change (p.2 : Matrix α α ℂ) = X - (trace X / Fintype.card α) • 1
  rw [← h1]
  exact (sub_eq_iff_eq_add'.2 hp).symm

/-! ### Antisymmetric tensors -/

/-- The tensors that change sign with the sign of a permutation of their indices. -/
def altTensors (ι α : Type*) [Fintype ι] [DecidableEq ι] : Submodule ℂ ((ι → α) → ℂ) where
  carrier := {T | ∀ (π : Equiv.Perm ι) a, T (a ∘ π) = Equiv.Perm.sign π * T a}
  add_mem' hS hT π a := by rw [Pi.add_apply, Pi.add_apply, hS, hT, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c T hT π a := by
    rw [Pi.smul_apply, Pi.smul_apply, hT, smul_eq_mul, smul_eq_mul, mul_left_comm]

omit [Fintype α] [DecidableEq α] in
theorem mem_altTensors {T : (ι → α) → ℂ} :
    T ∈ altTensors ι α ↔ ∀ (π : Equiv.Perm ι) a, T (a ∘ π) = Equiv.Perm.sign π * T a :=
  Iff.rfl

theorem isTensorInvariant_altTensors : IsTensorInvariant (altTensors ι α) := by
  intro g _ T hT π a
  have h : (fun b => T (b ∘ π)) = (Equiv.Perm.sign π : ℂ) • T := funext fun b => hT π b
  rw [← tensorPow_mulVec_comp_perm, h, mulVec_smul, Pi.smul_apply, smul_eq_mul]

omit [Fintype α] [DecidableEq α] in
/-- A tensor is antisymmetric if it changes sign under every exchange of two indices. -/
theorem mem_altTensors_of_swap {T : (ι → α) → ℂ}
    (h : ∀ i j, i ≠ j → ∀ a, T (a ∘ Equiv.swap i j) = -T a) : T ∈ altTensors ι α := by
  intro π
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap π i j hij ih =>
    intro a
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h i j hij, ih, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij]
    simp

/-- **The antisymmetric tensors with `n` indices are the multiples of `ε`.** -/
theorem eq_smul_leviCivita_of_mem_altTensors {T : (α → α) → ℂ} (hT : T ∈ altTensors α α) :
    T = T id • leviCivita := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : Function.Injective a
  · set π := Equiv.ofBijective a (Finite.injective_iff_bijective.1 ha)
    have h1 : a = id ∘ π := rfl
    rw [h1, hT π id, leviCivita_comp_perm, leviCivita_id, mul_one, mul_comm]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ha
    have ha' : a ∘ Equiv.swap i j = a := by
      funext k
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hij]
      · rw [h2, hij]
      · rfl
    have h0 : T a = 0 := by
      have h := hT (Equiv.swap i j) a
      rw [ha', Equiv.Perm.sign_swap hne] at h
      exact CharZero.eq_neg_self_iff.1 (by simpa using h)
    have hε : (leviCivita a : ℂ) = 0 := by
      refine det_zero_of_row_eq hne (funext fun k => ?_)
      rw [submatrix_apply, submatrix_apply, hij]
    rw [h0, hε, mul_zero]

/-! ### `SU(3)`: the Levi-Civita tensor -/

/-- Words of three letters are triples. -/
theorem eq_vec_three {β : Type*} (a : Fin 3 → β) : a = ![a 0, a 1, a 2] := by
  funext i
  fin_cases i <;> rfl

theorem sum_fin_three_words {β M : Type*} [Fintype β] [AddCommMonoid M]
    (F : (Fin 3 → β) → M) : ∑ a, F a = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  have h : ∀ a : Fin 3 → β, (Fin.consEquiv fun _ : Fin 3 => β) (a 0, fun i => a i.succ) = a :=
    fun a => (Fin.consEquiv fun _ : Fin 3 => β).apply_symm_apply a
  rw [← (Fin.consEquiv fun _ : Fin 3 => β).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => β).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.funUnique (Fin 1) β).symm.sum_comp]
  refine Finset.sum_congr rfl fun z _ => congrArg F ?_
  funext i
  fin_cases i <;> rfl

/-- The value of `ε` with three letters. -/
theorem leviCivita_three (x y z : Fin 3) :
    (leviCivita ![x, y, z] : ℂ)
      = (((y : ℤ) - x) * ((z : ℤ) - x) * ((z : ℤ) - y) : ℤ) / 2 := by
  rw [leviCivita, det_fin_three]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [Matrix.one_apply]

/-- Two factors `g` on `ε` give one factor `ḡ`. -/
theorem sum_mul_mul_leviCivita {g : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (a b d : Fin 3) :
    ∑ x, ∑ y, g a x * g b y * leviCivita ![x, y, d]
      = ∑ h, leviCivita ![a, b, h] * conj (g h d) := by
  have hinv : ∀ h, ∑ x, ∑ y, ∑ z, g a x * g b y * g h z * leviCivita ![x, y, z]
      = (leviCivita ![a, b, h] : ℂ) := by
    intro h
    have key := congrFun (isSingletTensor_leviCivita g hg) ![a, b, h]
    rw [mulVec, dotProduct, sum_fin_three_words] at key
    simpa [conjIf, tensorMatrix_apply, Fin.prod_univ_three] using key
  have hu : ∀ z, ∑ h, g h z * conj (g h d) = if z = d then 1 else 0 := by
    intro z
    have h := congrFun (congrFun
      (mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hg).1) d) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [star_apply, Complex.star_def] at h
    simp only [eq_comm (a := z), ← h, mul_comm]
  have h : ∑ h, (leviCivita ![a, b, h] : ℂ) * conj (g h d)
      = ∑ x, ∑ y, ∑ z, g a x * g b y * leviCivita ![x, y, z] * ∑ h, g h z * conj (g h d) := by
    simp only [← hinv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => by ring
  rw [h]
  simp only [hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### `3 ⊗ 3 = 6 ⊕ 3̄` -/

/-- The antisymmetric tensor with two indices made from a vector of `3̄`. -/
noncomputable def antiTriplet : (Fin 3 → ℂ) →ₗ[ℂ] ((Fin 2 → Fin 3) → ℂ) where
  toFun v a := ∑ d, leviCivita ![a 0, a 1, d] * v d
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm]

/-- **Antisymmetric tensors with two indices transform like antiquarks**: `g ⊗ g` acts on them by
`ḡ`. -/
theorem tensorPow_mulVec_antiTriplet {g : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    tensorPow (Fin 2) g *ᵥ antiTriplet v = antiTriplet (g.map conj *ᵥ v) := by
  funext a
  have hsum : ∀ F : (Fin 2 → Fin 3) → ℂ, ∑ b, F b = ∑ x, ∑ y, F ![x, y] := by
    intro F
    rw [← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  calc (tensorPow (Fin 2) g *ᵥ antiTriplet v) a
      = ∑ d, (∑ x, ∑ y, g (a 0) x * g (a 1) y * leviCivita ![x, y, d]) * v d := by
        rw [mulVec, dotProduct, hsum]
        simp only [antiTriplet, LinearMap.coe_mk, AddHom.coe_mk, tensorPow_apply,
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_three]
        ring
    _ = antiTriplet (g.map conj *ᵥ v) a := by
        rw [Finset.sum_congr rfl fun d _ => by rw [sum_mul_mul_leviCivita hg]]
        simp only [antiTriplet, LinearMap.coe_mk, AddHom.coe_mk,
          mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

theorem range_antiTriplet : LinearMap.range antiTriplet = altTensors (Fin 2) (Fin 3) := by
  refine le_antisymm ?_ fun T hT => ⟨![T ![1, 2], T ![2, 0], T ![0, 1]], ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_altTensors_of_swap fun i j hij a => ?_
    have h : ∀ d, (leviCivita ![a (Equiv.swap i j 0), a (Equiv.swap i j 1), d] : ℂ)
        = -leviCivita ![a 0, a 1, d] := by
      intro d
      have h01 : Equiv.swap i j = Equiv.swap (0 : Fin 2) 1 := by
        fin_cases i <;> fin_cases j <;> simp [Equiv.swap_comm] at hij ⊢
      rw [h01, Equiv.swap_apply_left, Equiv.swap_apply_right, leviCivita_three,
        leviCivita_three]
      push_cast
      ring
    simp only [antiTriplet, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, h, neg_mul,
      Finset.sum_neg_distrib]
  · have hanti : ∀ x y : Fin 3, T ![y, x] = -T ![x, y] := by
      intro x y
      have h := hT (Equiv.swap 0 1) ![x, y]
      have hs : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
        funext i
        fin_cases i <;> rfl
      rw [hs, Equiv.Perm.sign_swap (by decide)] at h
      simpa using h
    have h0 : ∀ x : Fin 3, T ![x, x] = 0 := fun x => CharZero.eq_neg_self_iff.1 (hanti x x)
    funext a
    have ha : a = ![a 0, a 1] := by
      funext i
      fin_cases i <;> rfl
    have key : ∀ x y : Fin 3,
        ∑ d, (leviCivita ![x, y, d] : ℂ) * ![T ![1, 2], T ![2, 0], T ![0, 1]] d
          = T ![x, y] := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        simp [Fin.sum_univ_three, leviCivita_three, h0, hanti 0 1, hanti 1 2, hanti 2 0] <;>
          ring
    change ∑ d, (leviCivita ![a 0, a 1, d] : ℂ) * _ = _
    rw [key, ← ha]

theorem antiTriplet_injective : Function.Injective antiTriplet := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext d
  have key : ∀ x y : Fin 3, ∑ d, (leviCivita ![x, y, d] : ℂ) * v d = 0 :=
    fun x y => congrFun hv ![x, y]
  have h0 := key 1 2
  have h1 := key 2 0
  have h2 := key 0 1
  norm_num [Fin.sum_univ_three, leviCivita_three] at h0 h1 h2
  fin_cases d <;> assumption

/-! ### `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1` -/

/-- Three indices: symmetric in the first two, and the sum over the cyclic permutations is
zero. -/
def mixedSymmTensors (α : Type*) : Submodule ℂ ((Fin 3 → α) → ℂ) where
  carrier := {T | ∀ a, T (a ∘ Equiv.swap 0 1) = T a
    ∧ T a + T (a ∘ finRotate 3) + T (a ∘ finRotate 3 ∘ finRotate 3) = 0}
  add_mem' hS hT a := by
    refine ⟨by rw [Pi.add_apply, Pi.add_apply, (hS a).1, (hT a).1], ?_⟩
    simp only [Pi.add_apply]
    linear_combination (hS a).2 + (hT a).2
  zero_mem' _ := by simp
  smul_mem' c T hT a := by
    refine ⟨by rw [Pi.smul_apply, Pi.smul_apply, (hT a).1], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * (hT a).2

/-- Three indices: antisymmetric in the first two, and the sum over the cyclic permutations is
zero. -/
def mixedAltTensors (α : Type*) : Submodule ℂ ((Fin 3 → α) → ℂ) where
  carrier := {T | ∀ a, T (a ∘ Equiv.swap 0 1) = -T a
    ∧ T a + T (a ∘ finRotate 3) + T (a ∘ finRotate 3 ∘ finRotate 3) = 0}
  add_mem' hS hT a := by
    refine ⟨by rw [Pi.add_apply, Pi.add_apply, (hS a).1, (hT a).1, neg_add], ?_⟩
    simp only [Pi.add_apply]
    linear_combination (hS a).2 + (hT a).2
  zero_mem' _ := by simp
  smul_mem' c T hT a := by
    refine ⟨by rw [Pi.smul_apply, Pi.smul_apply, (hT a).1, smul_neg], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination c * (hT a).2

private theorem comp_swap_vec {β : Type*} (x y z : β) :
    ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
  funext i
  fin_cases i <;> rfl

private theorem comp_rotate_vec {β : Type*} (x y z : β) :
    ![x, y, z] ∘ finRotate 3 = ![y, z, x] := by
  funext i
  fin_cases i <;> rfl

theorem mem_mixedSymmTensors {β : Type*} {T : (Fin 3 → β) → ℂ} :
    T ∈ mixedSymmTensors β ↔ ∀ x y z, T ![y, x, z] = T ![x, y, z]
      ∧ T ![x, y, z] + T ![y, z, x] + T ![z, x, y] = 0 := by
  refine ⟨fun h x y z => ?_, fun h a => ?_⟩
  · have := h ![x, y, z]
    simpa only [← Function.comp_assoc, comp_swap_vec, comp_rotate_vec] using this
  · rw [eq_vec_three a]
    simpa only [← Function.comp_assoc, comp_swap_vec, comp_rotate_vec] using h (a 0) (a 1) (a 2)

theorem mem_mixedAltTensors {β : Type*} {T : (Fin 3 → β) → ℂ} :
    T ∈ mixedAltTensors β ↔ ∀ x y z, T ![y, x, z] = -T ![x, y, z]
      ∧ T ![x, y, z] + T ![y, z, x] + T ![z, x, y] = 0 := by
  refine ⟨fun h x y z => ?_, fun h a => ?_⟩
  · have := h ![x, y, z]
    simpa only [← Function.comp_assoc, comp_swap_vec, comp_rotate_vec] using this
  · rw [eq_vec_three a]
    simpa only [← Function.comp_assoc, comp_swap_vec, comp_rotate_vec] using h (a 0) (a 1) (a 2)

theorem isTensorInvariant_mixedSymmTensors : IsTensorInvariant (mixedSymmTensors α) := by
  intro g _ T hT a
  have h1 : (fun b => T (b ∘ Equiv.swap 0 1)) = T := funext fun b => (hT b).1
  have h2 : T + (fun b => T (b ∘ finRotate 3))
      + (fun b => T (b ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3)))) = 0 :=
    funext fun b => (hT b).2
  have h3 := congrFun (congrArg (tensorPow (Fin 3) g *ᵥ ·) h2) a
  simp only [mulVec_add, mulVec_zero, Pi.add_apply, Pi.zero_apply,
    tensorPow_mulVec_comp_perm] at h3
  exact ⟨by rw [← tensorPow_mulVec_comp_perm, h1], h3⟩

theorem isTensorInvariant_mixedAltTensors : IsTensorInvariant (mixedAltTensors α) := by
  intro g _ T hT a
  have h1 : (fun b => T (b ∘ Equiv.swap 0 1)) = -T := funext fun b => (hT b).1
  have h2 : T + (fun b => T (b ∘ finRotate 3))
      + (fun b => T (b ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3)))) = 0 :=
    funext fun b => (hT b).2
  have h3 := congrFun (congrArg (tensorPow (Fin 3) g *ᵥ ·) h2) a
  simp only [mulVec_add, mulVec_zero, Pi.add_apply, Pi.zero_apply,
    tensorPow_mulVec_comp_perm] at h3
  exact ⟨by rw [← tensorPow_mulVec_comp_perm, h1, mulVec_neg, Pi.neg_apply], h3⟩

/-- **`3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`**, existence: every tensor with three indices is a sum of a
symmetric, an antisymmetric and two tensors of mixed symmetry. -/
theorem exists_threeTensor_decomposition {β : Type*} (T : (Fin 3 → β) → ℂ) :
    ∃ S ∈ symmetricTensors (Fin 3) β, ∃ A ∈ altTensors (Fin 3) β,
      ∃ M ∈ mixedSymmTensors β, ∃ N ∈ mixedAltTensors β, T = S + A + M + N := by
  let E : (Fin 3 → β) → ℂ := fun a =>
    T ![a 0, a 1, a 2] + T ![a 1, a 2, a 0] + T ![a 2, a 0, a 1]
  let O : (Fin 3 → β) → ℂ := fun a =>
    T ![a 1, a 0, a 2] + T ![a 2, a 1, a 0] + T ![a 0, a 2, a 1]
  let U : (Fin 3 → β) → ℂ := fun a => T ![a 0, a 1, a 2] - E a / 3
  let S : (Fin 3 → β) → ℂ := fun a => (E a + O a) / 6
  let A : (Fin 3 → β) → ℂ := fun a => (E a - O a) / 6
  let M : (Fin 3 → β) → ℂ := fun a => (U a + U ![a 1, a 0, a 2]) / 2
  let N : (Fin 3 → β) → ℂ := fun a => (U a - U ![a 1, a 0, a 2]) / 2
  have hS : ∀ x y z, S ![y, x, z] = S ![x, y, z] ∧ S ![y, z, x] = S ![x, y, z] := by
    intro x y z
    constructor <;> simp [S, E, O] <;> ring
  have hA : ∀ x y z, A ![y, x, z] = -A ![x, y, z] ∧ A ![y, z, x] = A ![x, y, z] := by
    intro x y z
    constructor <;> simp [A, E, O] <;> ring
  refine ⟨S, ?_, A, ?_, M, ?_, N, ?_, ?_⟩
  · have h01 : ∀ a, S (a ∘ Equiv.swap 0 1) = S a := by
      intro a
      rw [eq_vec_three a, comp_swap_vec]
      exact (hS _ _ _).1
    have h012 : ∀ a, S (a ∘ finRotate 3) = S a := by
      intro a
      rw [eq_vec_three a, comp_rotate_vec]
      exact (hS _ _ _).2
    intro π a
    have hgen : Subgroup.closure ({Equiv.swap 0 1, finRotate 3} : Set (Equiv.Perm (Fin 3)))
        = ⊤ := by
      have h := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := 1))
        (supportFinset_finRotate (n := 1)) (0 : Fin 3)
      rw [Set.pair_comm]
      exact h
    have hπ : π ∈ Subgroup.closure
        ({Equiv.swap 0 1, finRotate 3} : Set (Equiv.Perm (Fin 3))) := hgen ▸ Subgroup.mem_top π
    revert a
    induction hπ using Subgroup.closure_induction with
    | mem σ hσ =>
      rcases hσ with rfl | rfl
      exacts [h01, h012]
    | one => exact fun _ => rfl
    | mul σ τ _ _ hσ hτ =>
      intro a
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]
    | inv σ _ hσ =>
      intro a
      have h := hσ (a ∘ (σ⁻¹ : Equiv.Perm (Fin 3)))
      have hc : (a ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) ∘ σ = a := by
        funext i
        simp
      rw [hc] at h
      exact h.symm
  · refine mem_altTensors_of_swap fun i j hij a => ?_
    have hgen : ∀ x y z, A ![z, y, x] = -A ![x, y, z] ∧ A ![x, z, y] = -A ![x, y, z] := by
      intro x y z
      constructor <;> simp [A, E, O] <;> ring
    have h : ∀ x y z, A (![x, y, z] ∘ Equiv.swap i j) = -A ![x, y, z] := by
      intro x y z
      have hswap : ![x, y, z] ∘ Equiv.swap i j = ![y, x, z] ∨
          ![x, y, z] ∘ Equiv.swap i j = ![z, y, x] ∨
          ![x, y, z] ∘ Equiv.swap i j = ![x, z, y] := by
        have hfun : ∀ (b c : Fin 3 → β), b 0 = c 0 → b 1 = c 1 → b 2 = c 2 → b = c := by
          intro b c h0 h1 h2
          funext k
          fin_cases k <;> assumption
        fin_cases i <;> fin_cases j <;> simp at hij <;>
          first
          | exact Or.inl (hfun _ _ rfl rfl rfl)
          | exact Or.inr (Or.inl (hfun _ _ rfl rfl rfl))
          | exact Or.inr (Or.inr (hfun _ _ rfl rfl rfl))
      rcases hswap with e | e | e <;> rw [e]
      exacts [(hA x y z).1, (hgen x y z).1, (hgen x y z).2]
    rw [eq_vec_three a]
    exact h _ _ _
  · refine mem_mixedSymmTensors.2 fun x y z => ⟨?_, ?_⟩ <;> simp [M, U, E] <;> ring
  · refine mem_mixedAltTensors.2 fun x y z => ⟨?_, ?_⟩ <;> simp [N, U, E] <;> ring
  · funext a
    have hfin : T a = T ![a 0, a 1, a 2] := by rw [← eq_vec_three a]
    simp only [Pi.add_apply, S, A, M, N, U, hfin]
    ring

/-- **`3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`**, directness: the four pieces are independent. -/
theorem threeTensor_decomposition_unique {β : Type*} {S A M N : (Fin 3 → β) → ℂ}
    (hS : S ∈ symmetricTensors (Fin 3) β) (hA : A ∈ altTensors (Fin 3) β)
    (hM : M ∈ mixedSymmTensors β) (hN : N ∈ mixedAltTensors β) (h : S + A + M + N = 0) :
    S = 0 ∧ A = 0 ∧ M = 0 ∧ N = 0 := by
  have h' : ∀ a, S a + A a + M a + N a = 0 := congrFun h
  have hcyc : ∀ a, S a + A a = 0 := by
    intro a
    have hsign : Equiv.Perm.sign (finRotate 3) = 1 := by decide
    have s1 := hS (finRotate 3) a
    have s2 := hS (finRotate 3) (a ∘ finRotate 3)
    have a1 := hA (finRotate 3) a
    have a2 := hA (finRotate 3) (a ∘ finRotate 3)
    rw [s1] at s2
    rw [a1] at a2
    simp only [hsign, Units.val_one, Int.cast_one, one_mul] at a1 a2
    rw [Function.comp_assoc] at s2 a2
    have m := (hM a).2
    have n := (hN a).2
    have t0 := h' a
    have t1 := h' (a ∘ finRotate 3)
    have t2 := h' (a ∘ finRotate 3 ∘ finRotate 3)
    rw [s1, a1] at t1
    rw [s2, a2] at t2
    linear_combination (1 / 3 : ℂ) * (t0 + t1 + t2 - m - n)
  have hswap : ∀ a, S a - A a = 0 ∧ M a + N a = 0 ∧ M a - N a = 0 := by
    intro a
    have t := h' (a ∘ Equiv.swap 0 1)
    rw [hS, hA, (hM a).1, (hN a).1, Equiv.Perm.sign_swap (by decide)] at t
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at t
    have t0 := h' a
    have c := hcyc a
    have c' := hcyc (a ∘ Equiv.swap 0 1)
    rw [hS, hA, Equiv.Perm.sign_swap (by decide)] at c'
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at c'
    refine ⟨by linear_combination c', by linear_combination t0 - c, ?_⟩
    linear_combination t - c'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext a <;> rw [Pi.zero_apply]
  · linear_combination (1 / 2 : ℂ) * (hcyc a + (hswap a).1)
  · linear_combination (1 / 2 : ℂ) * (hcyc a - (hswap a).1)
  · linear_combination (1 / 2 : ℂ) * ((hswap a).2.1 + (hswap a).2.2)
  · linear_combination (1 / 2 : ℂ) * ((hswap a).2.1 - (hswap a).2.2)

end PhysicsMath.Mathematics
