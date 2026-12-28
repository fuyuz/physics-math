module

public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import PhysicsMath.Mathematics.TorusWeights

/-!
# Symmetric tensors are irreducible under `SU(n)`

The tensors with `k` indices that are invariant under all permutations of the indices form a
representation `Sym^k ℂⁿ` of `SU(n)` of dimension `(n + k - 1 choose k)`, and it is irreducible.
Pure mathematics; no physical assumption is used.

## Main definitions
- `tensorPow g`: the matrix `g ⊗ ⋯ ⊗ g`
- `IsTensorInvariant W`: the space of tensors `W` is stable under `SU(n)`
- `symmetricTensors ι α`: the tensors that are symmetric in their indices

## Main results
- `eq_symmetricTensors_of_le`: a nonzero invariant subspace of the symmetric tensors is everything
- `finrank_symmetricTensors`: their dimension
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The tensor power `g ⊗ ⋯ ⊗ g`. -/
def tensorPow (ι : Type*) [Fintype ι] (g : Matrix α α ℂ) : Matrix (ι → α) (ι → α) ℂ :=
  tensorMatrix fun _ => g

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem tensorPow_apply (g : Matrix α α ℂ) (a b : ι → α) :
    tensorPow ι g a b = ∏ i, g (a i) (b i) := rfl

/-- The space of tensors `W` is stable under `SU(n)`. -/
def IsTensorInvariant (W : Submodule ℂ ((ι → α) → ℂ)) : Prop :=
  ∀ g ∈ specialUnitaryGroup α ℂ, ∀ T ∈ W, tensorPow ι g *ᵥ T ∈ W

omit [DecidableEq α] in
/-- Renaming the indices commutes with the action of a tensor power. -/
theorem tensorPow_mulVec_comp_perm (g : Matrix α α ℂ) (T : (ι → α) → ℂ) (π : Equiv.Perm ι)
    (a : ι → α) :
    (tensorPow ι g *ᵥ fun b => T (b ∘ π)) a = (tensorPow ι g *ᵥ T) (a ∘ π) := by
  simp only [mulVec, dotProduct]
  rw [← (π.symm.arrowCongr (Equiv.refl α)).sum_comp fun b => tensorPow ι g (a ∘ π) b * T b]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : (π.symm.arrowCongr (Equiv.refl α)) b = b ∘ π := rfl
  have h2 : tensorPow ι g (a ∘ π) (b ∘ π) = tensorPow ι g a b := by
    rw [tensorPow_apply, tensorPow_apply]
    exact Equiv.prod_comp π fun i => g (a i) (b i)
  rw [h1, h2]

/-- The tensors that do not change when their indices are permuted. -/
def symmetricTensors (ι α : Type*) : Submodule ℂ ((ι → α) → ℂ) where
  carrier := {T | ∀ (π : Equiv.Perm ι) a, T (a ∘ π) = T a}
  add_mem' hS hT π a := by rw [Pi.add_apply, Pi.add_apply, hS, hT]
  zero_mem' _ _ := rfl
  smul_mem' c T hT π a := by rw [Pi.smul_apply, Pi.smul_apply, hT]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem mem_symmetricTensors {T : (ι → α) → ℂ} :
    T ∈ symmetricTensors ι α ↔ ∀ (π : Equiv.Perm ι) a, T (a ∘ π) = T a :=
  Iff.rfl

theorem isTensorInvariant_symmetricTensors : IsTensorInvariant (symmetricTensors ι α) := by
  intro g _ T hT π a
  rw [← tensorPow_mulVec_comp_perm]
  exact congrFun (congrArg _ (funext fun b => hT π b)) a

/-! ### Contents and orbits -/

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- Two words with the same letters are permutations of each other. -/
theorem exists_perm_of_map_univ_eq {a b : ι → α}
    (h : Finset.univ.val.map a = Finset.univ.val.map b) : ∃ π : Equiv.Perm ι, b = a ∘ π := by
  classical
  have hc : ∀ x, Fintype.card {i // b i = x} = Fintype.card {i // a i = x} := by
    intro x
    have key : ∀ f : ι → α, Fintype.card {i // f i = x}
        = (Finset.univ.val.map f).count x := by
      intro f
      rw [Fintype.card_subtype, Multiset.count_map, Finset.card_def, Finset.filter_val]
      simp only [eq_comm]
    rw [key, key, h]
  refine ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (hc x), funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map (fun x => Fintype.equivOfCardEq (hc x)) i).symm

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
theorem map_univ_comp_perm (a : ι → α) (π : Equiv.Perm ι) :
    Finset.univ.val.map (a ∘ π) = Finset.univ.val.map a := by
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv π)

/-- The sum of all basis words with the same letters as `a`. -/
def orbitTensor (a : ι → α) : (ι → α) → ℂ :=
  fun b => if Finset.univ.val.map b = Finset.univ.val.map a then 1 else 0

omit [DecidableEq ι] [Fintype α] in
theorem orbitTensor_mem (a : ι → α) : orbitTensor a ∈ symmetricTensors ι α :=
  fun π b => by rw [orbitTensor, orbitTensor, map_univ_comp_perm]

omit [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- A symmetric tensor depends only on the letters of the word. -/
theorem apply_eq_of_mem_symmetricTensors {T : (ι → α) → ℂ} (hT : T ∈ symmetricTensors ι α)
    {a b : ι → α} (h : Finset.univ.val.map a = Finset.univ.val.map b) : T b = T a := by
  classical
  obtain ⟨π, rfl⟩ := exists_perm_of_map_univ_eq h
  exact hT π a

/-! ### Irreducibility -/

omit [DecidableEq ι] [DecidableEq α] in
/-- The torus tells words with different letters apart. -/
theorem forall_isTorus_prod_eq_iff (a b : ι → α) :
    (∀ t : α → ℂ, IsTorus t → ∏ i, t (a i) = ∏ i, t (b i))
      ↔ Finset.univ.val.map a = Finset.univ.val.map b := by
  classical
  have hmap : ∀ (t : α → ℂ) (c : ι → α), ∏ i, t (c i) = ((Finset.univ.val.map c).map t).prod := by
    intro t c
    rw [Multiset.map_map]
    rfl
  refine ⟨fun h => ?_, fun h t _ => by rw [hmap, hmap, h]⟩
  set m : α → ℤ := fun x => (Finset.univ.val.map a).count x - (Finset.univ.val.map b).count x
    with hm
  have hsum : ∑ x, m x = 0 := by
    have key : ∀ c : ι → α, ∑ x, (Finset.univ.val.map c).count x = Fintype.card ι := by
      intro c
      rw [Multiset.sum_count_eq_card fun x _ => Finset.mem_univ x, Multiset.card_map]
      rfl
    simp only [hm, Finset.sum_sub_distrib, ← Nat.cast_sum, key, sub_self]
  by_cases hconst : ∀ x y, m x = m y
  · refine Multiset.ext.2 fun x => ?_
    have h0 : (Fintype.card α : ℤ) * m x = 0 := by
      rw [← hsum, Finset.sum_congr rfl fun y _ => hconst y x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have : Nonempty α := ⟨x⟩
    have h1 := (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    exact Nat.cast_injective (sub_eq_zero.1 h1)
  · obtain ⟨x, hx⟩ := not_forall.1 hconst
    obtain ⟨y, hxy⟩ := not_forall.1 hx
    obtain ⟨t, ht, hne⟩ := exists_isTorus_prod_zpow_ne_one hxy
    refine absurd ?_ hne
    have hpow : ∀ c : ι → α, ∏ i, t (c i) = ∏ z, t z ^ (Finset.univ.val.map c).count z := by
      intro c
      rw [hmap, Finset.prod_multiset_map_count]
      exact Finset.prod_subset (Finset.subset_univ _) fun z _ hz => by
        rw [Multiset.count_eq_zero.2 (by simpa using hz), pow_zero]
    have h1 := h t ht
    rw [hpow, hpow] at h1
    calc ∏ z, t z ^ m z
        = (∏ z, t z ^ (Finset.univ.val.map a).count z)
            / ∏ z, t z ^ (Finset.univ.val.map b).count z := by
          rw [← Finset.prod_div_distrib]
          exact Finset.prod_congr rfl fun z _ => by
            rw [hm, zpow_sub₀ (ht.ne_zero z), zpow_natCast, zpow_natCast]
      _ = 1 := by
          rw [h1, div_self]
          exact Finset.prod_ne_zero_iff.2 fun z _ => pow_ne_zero _ (ht.ne_zero z)

/-- A nonzero invariant space of symmetric tensors contains every orbit tensor it sees. -/
private theorem orbitTensor_mem_of_apply_ne_zero {W : Submodule ℂ ((ι → α) → ℂ)}
    (hW : W ≤ symmetricTensors ι α) (hinv : IsTensorInvariant W) {T : (ι → α) → ℂ}
    (hT : T ∈ W) {a : ι → α} (ha : T a ≠ 0) : orbitTensor a ∈ W := by
  classical
  let χ : {t : α → ℂ // IsTorus t} → (ι → α) → ℂ := fun t b => ∏ i, t.1 (b i)
  have hχ : ∀ t, ∀ S ∈ W, χ t * S ∈ W := by
    intro t S hS
    have h := hinv _ t.2.mem S hS
    have heq : tensorPow ι (monomialMatrix 1 t.1) *ᵥ S = χ t * S :=
      funext fun b => tensorMatrix_monomialMatrix_mulVec _ _ _ _
    rwa [heq] at h
  have h := weightComponent_mem W χ hχ hT a
  have heq : (fun b => if ∀ t, χ t b = χ t a then T b else 0) = T a • orbitTensor a := by
    funext b
    have hiff : (∀ t, χ t b = χ t a) ↔ Finset.univ.val.map b = Finset.univ.val.map a := by
      rw [← forall_isTorus_prod_eq_iff]
      exact ⟨fun h t ht => h ⟨t, ht⟩, fun h t => h t.1 t.2⟩
    rw [Pi.smul_apply, smul_eq_mul, orbitTensor]
    simp only [hiff]
    split_ifs with hb
    · rw [mul_one, apply_eq_of_mem_symmetricTensors (hW hT) hb.symm]
    · rw [mul_zero]
  rw [heq] at h
  have h' := W.smul_mem (T a)⁻¹ h
  rwa [inv_smul_smul₀ ha] at h'

/-- **The symmetric tensors are irreducible under `SU(n)`**: a nonzero invariant subspace of them
is all of them. -/
theorem eq_symmetricTensors_of_le {W : Submodule ℂ ((ι → α) → ℂ)}
    (hW : W ≤ symmetricTensors ι α) (hinv : IsTensorInvariant W) (h0 : W ≠ ⊥) :
    W = symmetricTensors ι α := by
  obtain ⟨T, hT, hT0⟩ := W.ne_bot_iff.1 h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hT0
  -- without colours there is at most one component
  cases isEmpty_or_nonempty α
  · refine le_antisymm hW fun S _ => ?_
    have h : S = (S a / T a) • T := funext fun b => by
      rw [Subsingleton.elim b a, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ha]
    rw [h]
    exact W.smul_mem _ hT
  obtain ⟨V, hV, hV0⟩ := exists_mem_specialUnitaryGroup_forall_ne_zero (α := α)
  obtain ⟨z⟩ := ‹Nonempty α›
  have hm := orbitTensor_mem_of_apply_ne_zero hW hinv hT ha
  have hz : orbitTensor (fun _ : ι => z) ∈ W := by
    refine orbitTensor_mem_of_apply_ne_zero hW hinv (hinv V hV _ hm) ?_
    have hval : (tensorPow ι V *ᵥ orbitTensor a) (fun _ => z)
        = ((Finset.univ.filter fun b : ι → α =>
            Finset.univ.val.map b = Finset.univ.val.map a).card : ℂ) * ∏ i, V z (a i) := by
      simp only [mulVec, dotProduct, orbitTensor, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun b hb => ?_
      obtain ⟨π, hπ⟩ := exists_perm_of_map_univ_eq (Finset.mem_filter.1 hb).2.symm
      rw [tensorPow_apply, hπ]
      exact Equiv.prod_comp π fun i => V z (a i)
    rw [hval]
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨a, by simp⟩)) ?_
    exact Finset.prod_ne_zero_iff.2 fun i _ => hV0 _ _
  have hall : ∀ b : ι → α, orbitTensor b ∈ W := by
    intro b
    refine orbitTensor_mem_of_apply_ne_zero hW hinv (hinv V hV _ hz) ?_
    have hconst : orbitTensor (fun _ : ι => z) = Pi.single (fun _ => z) 1 := by
      funext c
      rw [Pi.single_apply, orbitTensor]
      congr 1
      refine propext ⟨fun h => funext fun i => ?_, fun h => by rw [h]⟩
      have hi : c i ∈ Finset.univ.val.map fun _ : ι => z :=
        h ▸ Multiset.mem_map_of_mem c (Finset.mem_univ i)
      obtain ⟨_, _, e⟩ := Multiset.mem_map.1 hi
      exact e.symm
    rw [hconst, mulVec_single_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hV0 _ _
  refine le_antisymm hW fun S hS => ?_
  have hsum : S = ∑ b, (S b * ((Finset.univ.filter fun c : ι → α =>
      Finset.univ.val.map c = Finset.univ.val.map b).card : ℂ)⁻¹) • orbitTensor b := by
    funext c
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, orbitTensor, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hterm : ∀ b ∈ Finset.univ.filter fun b : ι → α =>
        Finset.univ.val.map c = Finset.univ.val.map b,
        S b * ((Finset.univ.filter fun d : ι → α =>
            Finset.univ.val.map d = Finset.univ.val.map b).card : ℂ)⁻¹
          = S c * ((Finset.univ.filter fun b : ι → α =>
            Finset.univ.val.map c = Finset.univ.val.map b).card : ℂ)⁻¹ := by
      intro b hb
      have hb' := (Finset.mem_filter.1 hb).2
      rw [apply_eq_of_mem_symmetricTensors hS hb']
      simp only [← hb', eq_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_left_comm,
      mul_inv_cancel₀, mul_one]
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨c, by simp⟩)
  rw [hsum]
  exact Submodule.sum_mem _ fun b _ => W.smul_mem _ (hall b)

/-! ### Dimension -/

/-- **`dim Sym^k ℂⁿ`** is the number of multisets of `k` letters out of `n`. -/
theorem finrank_symmetricTensors (k : ℕ) :
    Module.finrank ℂ (symmetricTensors (Fin k) α) = Fintype.card (Sym α k) := by
  let q : (Fin k → α) → Sym α k := fun a => ⟨Finset.univ.val.map a, by simp⟩
  have hq : Function.Surjective q := by
    rintro ⟨s, hs⟩
    induction s using Quotient.inductionOn with
    | h l =>
      have hl : l.length = k := hs
      subst hl
      refine ⟨l.get, Subtype.ext ?_⟩
      simp only [q, Fin.univ_val_map, List.ofFn_get, Multiset.quot_mk_to_coe]
  have hrange : LinearMap.range (LinearMap.funLeft ℂ ℂ q) = symmetricTensors (Fin k) α := by
    refine le_antisymm ?_ fun T hT => ⟨fun s => T (Function.surjInv hq s), funext fun a => ?_⟩
    · rintro _ ⟨f, rfl⟩ π a
      exact congrArg f (Subtype.ext (map_univ_comp_perm a π))
    · refine apply_eq_of_mem_symmetricTensors hT ?_
      exact congrArg Subtype.val (Function.surjInv_eq hq (q a)).symm
  rw [← hrange, LinearMap.finrank_range_of_inj
    (LinearMap.funLeft_injective_of_surjective ℂ ℂ q hq), Module.finrank_pi]

end PhysicsMath.Mathematics
