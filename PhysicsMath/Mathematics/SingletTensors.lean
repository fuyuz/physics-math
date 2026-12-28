module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Logic.Equiv.Fin.Basic
public import PhysicsMath.Mathematics.TorusWeights

/-!
# Invariant tensors of `SU(n)`

A tensor with several indices, each transforming with `g` or with its complex conjugate `ḡ`, is a
singlet if it is invariant under all `g ∈ SU(n)`. A nonzero singlet with `q` indices of the first
kind and `p` of the second exists if and only if `n` divides `q - p`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `conjIf σ g`: `ḡ` if `σ`, and `g` otherwise
- `IsSingletTensor σ T`: `T` is invariant under `⊗ᵢ conjIf (σ i) g`
- `kroneckerTensor`: the tensor `δ`

## Main results
- `IsSingletTensor.apply_eq_zero`: only words of constant weight occur
- `exists_isSingletTensor_iff_dvd`: a nonzero singlet exists iff `n ∣ q - p`
- `IsSingletTensor.eq_smul_kroneckerTensor`: the singlets of one index of each kind
- `IsSingletTensor.eq_smul_leviCivita`: the singlets of `n` indices of the first kind
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]
  [DecidableEq α]

/-- The complex conjugate matrix `ḡ` if `σ`, and `g` otherwise. -/
def conjIf (σ : Bool) (g : Matrix α α ℂ) : Matrix α α ℂ :=
  if σ then g.map conj else g

/-- The tensor `T` is invariant under `SU(n)`, where the index `i` transforms with the complex
conjugate matrix if `σ i`. -/
def IsSingletTensor (σ : ι → Bool) (T : (ι → α) → ℂ) : Prop :=
  ∀ g ∈ specialUnitaryGroup α ℂ, tensorMatrix (fun i => conjIf (σ i) g) *ᵥ T = T

/-- `+1` for an index transforming with `g` and `-1` for one transforming with `ḡ`. -/
def kindSign (σ : Bool) : ℤ := if σ then -1 else 1

/-- The weight of the word `a`: how often each value occurs, counted with the sign of the index. -/
def tensorWeight (σ : ι → Bool) (a : ι → α) (x : α) : ℤ :=
  ∑ i with a i = x, kindSign (σ i)

omit [DecidableEq ι] in
theorem sum_tensorWeight (σ : ι → Bool) (a : ι → α) :
    ∑ x, tensorWeight σ a x = ∑ i, kindSign (σ i) :=
  Finset.sum_fiberwise _ _ _

theorem tensorMatrix_torus_mulVec {t : α → ℂ} (ht : IsTorus t) (σ : ι → Bool) (T : (ι → α) → ℂ)
    (a : ι → α) :
    (tensorMatrix (fun i => conjIf (σ i) (monomialMatrix 1 t)) *ᵥ T) a
      = (∏ x, t x ^ tensorWeight σ a x) * T a := by
  have hc : ∀ i, conjIf (σ i) (monomialMatrix 1 t)
      = monomialMatrix 1 fun x => t x ^ kindSign (σ i) := by
    intro i
    unfold conjIf kindSign
    split_ifs
    · ext x y
      simp only [monomialMatrix, Matrix.map_apply, Matrix.of_apply, apply_ite conj, map_zero,
        ht.conj_eq_inv, _root_.zpow_neg_one]
    · simp
  rw [funext hc, tensorMatrix_monomialMatrix_mulVec]
  simp only [Equiv.Perm.one_apply]
  congr 1
  rw [← Finset.prod_fiberwise Finset.univ a]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hsum : ∀ s : Finset ι, ∏ i ∈ s, t x ^ kindSign (σ i) = t x ^ ∑ i ∈ s, kindSign (σ i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (ht.ne_zero x)]
  rw [tensorWeight, ← hsum]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- A singlet vanishes on every word whose weight is not constant. -/
theorem IsSingletTensor.apply_eq_zero {σ : ι → Bool} {T : (ι → α) → ℂ}
    (hT : IsSingletTensor σ T) {a : ι → α} {x y : α}
    (h : tensorWeight σ a x ≠ tensorWeight σ a y) : T a = 0 := by
  obtain ⟨t, ht, hne⟩ := exists_isTorus_prod_zpow_ne_one h
  have key := congrFun (hT _ ht.mem) a
  rw [tensorMatrix_torus_mulVec ht] at key
  by_contra h0
  exact hne ((mul_eq_right₀ h0).1 key)

/-- **A nonzero singlet of `q` indices and `p` conjugate indices needs `n ∣ q - p`**: the centre of
`SU(n)` multiplies the tensor by the `(q - p)`-th power of an `n`-th root of unity. -/
theorem IsSingletTensor.card_dvd {σ : ι → Bool} {T : (ι → α) → ℂ}
    (hT : IsSingletTensor σ T) (h0 : T ≠ 0) : (Fintype.card α : ℤ) ∣ ∑ i, kindSign (σ i) := by
  -- without colours a nonzero tensor has no indices
  cases isEmpty_or_nonempty α
  · obtain ⟨a, -⟩ := Function.ne_iff.1 h0
    have : IsEmpty ι := ⟨fun i => isEmptyElim (a i)⟩
    simp
  have hn : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hω := isPrimitiveRoot_exp _ hn
  set ω : ℂ := exp (2 * Real.pi * I / Fintype.card α) with hωdef
  have ht : IsTorus fun _ : α => ω := by
    refine ⟨fun _ => ?_, by rw [Finset.prod_const, Finset.card_univ, hω.pow_eq_one]⟩
    rw [mul_conj', hω.norm'_eq_one hn]
    simp
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  have key := congrFun (hT _ ht.mem) a
  rw [tensorMatrix_torus_mulVec ht] at key
  have h1 : ∏ x : α, ω ^ tensorWeight σ a x = ω ^ ∑ i, kindSign (σ i) := by
    have hsum : ∀ s : Finset α, ∏ x ∈ s, ω ^ tensorWeight σ a x
        = ω ^ ∑ x ∈ s, tensorWeight σ a x := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
          zpow_add₀ (hω.ne_zero hn)]
    rw [hsum, sum_tensorWeight]
  rw [h1] at key
  exact (hω.zpow_eq_one_iff_dvd _).1 ((mul_eq_right₀ ha).1 key)

/-! ### Invariant tensors -/

theorem isSingletTensor_of_isEmpty [IsEmpty ι] (σ : ι → Bool) (T : (ι → α) → ℂ) :
    IsSingletTensor σ T := by
  intro g _
  have h : tensorMatrix (fun i => conjIf (σ i) g) = 1 := by
    rw [← tensorMatrix_one]
    exact congrArg _ (funext fun i => isEmptyElim i)
  rw [h, one_mulVec]

/-- The tensor product of two singlets is a singlet. -/
theorem IsSingletTensor.prod {σ : ι → Bool} {τ : κ → Bool} {S : (ι → α) → ℂ}
    {T : (κ → α) → ℂ} (hS : IsSingletTensor σ S) (hT : IsSingletTensor τ T) :
    IsSingletTensor (Sum.elim σ τ) fun a => S (a ∘ Sum.inl) * T (a ∘ Sum.inr) := by
  intro g hg
  funext a
  have h1 := congrFun (hS g hg) (a ∘ Sum.inl)
  have h2 := congrFun (hT g hg) (a ∘ Sum.inr)
  simp only [mulVec, dotProduct] at h1 h2 ⊢
  rw [← h1, ← h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.sumArrowEquivProdArrow ι κ α).symm.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl : ∀ i, (Equiv.sumArrowEquivProdArrow ι κ α).symm b (Sum.inl i) = b.1 i := fun _ => rfl
  have hr : ∀ i, (Equiv.sumArrowEquivProdArrow ι κ α).symm b (Sum.inr i) = b.2 i := fun _ => rfl
  have hl' : (Equiv.sumArrowEquivProdArrow ι κ α).symm b ∘ Sum.inl = b.1 := funext hl
  have hr' : (Equiv.sumArrowEquivProdArrow ι κ α).symm b ∘ Sum.inr = b.2 := funext hr
  simp only [tensorMatrix_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, hl, hr, hl',
    hr', Function.comp_apply]
  ring

/-- Renaming the indices preserves singlets. -/
theorem IsSingletTensor.reindex {σ : ι → Bool} {T : (ι → α) → ℂ} (hT : IsSingletTensor σ T)
    (e : ι ≃ κ) : IsSingletTensor (σ ∘ e.symm) fun a => T (a ∘ e) := by
  intro g hg
  funext a
  have h := congrFun (hT g hg) (a ∘ e)
  simp only [mulVec, dotProduct] at h ⊢
  rw [← h, ← (e.arrowCongr (Equiv.refl α)).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (e.arrowCongr (Equiv.refl α)) b ∘ e = b := by
    funext i
    simp [Equiv.arrowCongr]
  rw [hb]
  congr 1
  rw [tensorMatrix_apply, tensorMatrix_apply, ← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Equiv.arrowCongr]

/-- The tensor `δ` with one index of each kind. -/
def kroneckerTensor : (Unit ⊕ Unit → α) → ℂ :=
  fun a => if a (.inl ()) = a (.inr ()) then 1 else 0

omit [DecidableEq α] in
private theorem sum_unitSum (F : (Unit ⊕ Unit → α) → ℂ) :
    ∑ b, F b = ∑ x, ∑ y, F (Sum.elim (fun _ => x) fun _ => y) := by
  rw [← Fintype.sum_prod_type', ← ((Equiv.sumArrowEquivProdArrow Unit Unit α).trans
    (Equiv.prodCongr (Equiv.funUnique _ _) (Equiv.funUnique _ _))).symm.sum_comp]
  rfl

theorem isSingletTensor_kroneckerTensor :
    IsSingletTensor (Sum.elim (fun _ => false) fun _ => true)
      (kroneckerTensor : (Unit ⊕ Unit → α) → ℂ) := by
  intro g hg
  funext a
  have hg' := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hg).1
  have h := congrFun (congrFun hg' (a (.inl ()))) (a (.inr ()))
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [mulVec, dotProduct, sum_unitSum, kroneckerTensor, ← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [kroneckerTensor, tensorMatrix_apply, conjIf, Fintype.prod_sum_type]
  · intro y _ hy
    simp [kroneckerTensor, Ne.symm hy]
  · simp

theorem isSingletTensor_leviCivita :
    IsSingletTensor (fun _ : α => false) (leviCivita : (α → α) → ℂ) := by
  intro g hg
  simp only [conjIf, Bool.false_eq_true, ite_false]
  rw [tensorMatrix_mulVec_leviCivita, (mem_specialUnitaryGroup_iff.1 hg).2, one_smul]

theorem conj_leviCivita (a : α → α) : conj (leviCivita a : ℂ) = leviCivita a := by
  have h : ((1 : Matrix α α ℂ).submatrix a id).map conj = (1 : Matrix α α ℂ).submatrix a id := by
    ext i j
    simp [Matrix.one_apply, apply_ite conj]
  rw [leviCivita, RingHom.map_det, RingHom.mapMatrix_apply, h]

theorem isSingletTensor_leviCivita_conj :
    IsSingletTensor (fun _ : α => true) (leviCivita : (α → α) → ℂ) := by
  intro g hg
  funext a
  have h := congrArg conj (congrFun (isSingletTensor_leviCivita g hg) a)
  simp only [conjIf, Bool.false_eq_true, ite_false, mulVec, dotProduct, map_sum, map_mul,
    conj_leviCivita] at h
  simpa only [conjIf, ite_true, mulVec, dotProduct, tensorMatrix_apply, Matrix.map_apply, map_prod]
    using h

/-! ### Which contents have a singlet -/

/-- There is a nonzero singlet for the index kinds `σ`. -/
def HasSinglet (α : Type*) [Fintype α] [DecidableEq α] (σ : ι → Bool) : Prop :=
  ∃ T : (ι → α) → ℂ, T ≠ 0 ∧ IsSingletTensor σ T

theorem HasSinglet.sum {σ : ι → Bool} {τ : κ → Bool} (hσ : HasSinglet α σ)
    (hτ : HasSinglet α τ) : HasSinglet α (Sum.elim σ τ) := by
  obtain ⟨S, hS0, hS⟩ := hσ
  obtain ⟨T, hT0, hT⟩ := hτ
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS0
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT0
  refine ⟨_, Function.ne_iff.2 ⟨Sum.elim a b, ?_⟩, hS.prod hT⟩
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact mul_ne_zero ha hb

theorem HasSinglet.reindex {σ : ι → Bool} {τ : κ → Bool} (h : HasSinglet α σ) (e : ι ≃ κ)
    (he : ∀ i, τ (e i) = σ i) : HasSinglet α τ := by
  obtain ⟨T, h0, hT⟩ := h
  have hτ : σ ∘ e.symm = τ := by
    funext k
    rw [Function.comp_apply, ← he, e.apply_symm_apply]
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
  refine ⟨_, Function.ne_iff.2 ⟨a ∘ e.symm, ?_⟩, hτ ▸ hT.reindex e⟩
  have h1 : (a ∘ e.symm) ∘ e = a := by
    funext i
    simp
  rw [h1]
  exact ha

/-- The kinds of `q` indices transforming with `g` and `p` with `ḡ`. -/
abbrev kinds (q p : ℕ) : Fin q ⊕ Fin p → Bool :=
  Sum.elim (fun _ => false) fun _ => true

theorem sum_kindSign_kinds (q p : ℕ) : ∑ i, kindSign (kinds q p i) = q - p := by
  simp [kinds, kindSign, Fintype.sum_sum_type, sub_eq_add_neg]

private theorem hasSinglet_add_pair [Nonempty α] {q p : ℕ} (h : HasSinglet α (kinds q p)) :
    HasSinglet α (kinds (q + 1) (p + 1)) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have hδ : HasSinglet α (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    refine ⟨_, Function.ne_iff.2 ⟨fun _ => x, ?_⟩, isSingletTensor_kroneckerTensor⟩
    simp [kroneckerTensor]
  let e : (Fin q ⊕ Fin p) ⊕ (Unit ⊕ Unit) ≃ Fin (q + 1) ⊕ Fin (p + 1) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv)
      ((Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv))
  refine (h.sum hδ).reindex e fun i => ?_
  rcases i with (i | i) | (i | i) <;> rfl

private theorem hasSinglet_add_colours [Nonempty α] {q p : ℕ} (h : HasSinglet α (kinds q p)) :
    HasSinglet α (kinds (q + Fintype.card α) p)
      ∧ HasSinglet α (kinds q (p + Fintype.card α)) := by
  have hne : (leviCivita : (α → α) → ℂ) ≠ 0 :=
    Function.ne_iff.2 ⟨id, by simp⟩
  have h1 : HasSinglet α (fun _ : α => false) := ⟨_, hne, isSingletTensor_leviCivita⟩
  have h2 : HasSinglet α (fun _ : α => true) := ⟨_, hne, isSingletTensor_leviCivita_conj⟩
  let f : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  constructor
  · let e : (Fin q ⊕ Fin p) ⊕ α ≃ Fin (q + Fintype.card α) ⊕ Fin p :=
      (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
          ((Equiv.sumCongr (Equiv.refl _) f).trans finSumFinEquiv) (Equiv.refl _))))
    refine (h.sum h1).reindex e fun i => ?_
    rcases i with (i | i) | i <;> rfl
  · let e : (Fin q ⊕ Fin p) ⊕ α ≃ Fin q ⊕ Fin (p + Fintype.card α) :=
      (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumCongr (Equiv.refl _) f).trans finSumFinEquiv))
    refine (h.sum h2).reindex e fun i => ?_
    rcases i with (i | i) | i <;> rfl

private theorem hasSinglet_kinds [Nonempty α] {q p : ℕ}
    (h : (Fintype.card α : ℤ) ∣ (q : ℤ) - p) : HasSinglet α (kinds q p) := by
  have h0 : HasSinglet α (kinds 0 0) := by
    refine ⟨fun _ => 1, Function.ne_iff.2 ⟨fun i => ?_, one_ne_zero⟩,
      isSingletTensor_of_isEmpty _ _⟩
    rcases i with i | i <;> exact i.elim0
  have hpair : ∀ m q p, HasSinglet α (kinds q p) → HasSinglet α (kinds (q + m) (p + m)) := by
    intro m
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih => exact fun q p h => hasSinglet_add_pair (ih q p h)
  have hcol : ∀ k, HasSinglet α (kinds (Fintype.card α * k) 0)
      ∧ HasSinglet α (kinds 0 (Fintype.card α * k)) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h0⟩
    | succ k ih =>
      exact ⟨(hasSinglet_add_colours ih.1).1, (hasSinglet_add_colours ih.2).2⟩
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hq : q = Fintype.card α * j + p := by
      have : (q : ℤ) = Fintype.card α * j + p := by omega
      exact_mod_cast this
    have := hpair p _ _ (hcol j).1
    rwa [zero_add, ← hq] at this
  · have hp : p = Fintype.card α * j + q := by
      have : (p : ℤ) = Fintype.card α * j + q := by
        rw [mul_neg] at hk
        omega
      exact_mod_cast this
    have := hpair q _ _ (hcol j).2
    rwa [zero_add, ← hp] at this

/-- **A nonzero singlet exists if and only if `n` divides `q - p`**, where `q` indices transform
with `g` and `p` with `ḡ`. -/
theorem exists_isSingletTensor_iff_dvd [Nonempty α] (σ : ι → Bool) :
    HasSinglet α σ ↔ (Fintype.card α : ℤ) ∣ ∑ i, kindSign (σ i) := by
  refine ⟨fun ⟨T, h0, hT⟩ => hT.card_dvd h0, fun h => ?_⟩
  set q := Fintype.card {i // σ i = false}
  set p := Fintype.card {i // ¬ σ i = false}
  let e : Fin q ⊕ Fin p ≃ ι :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl fun i => σ i = false)
  have he : ∀ i, σ (e i) = kinds q p i := by
    rintro (i | i)
    · exact ((Fintype.equivFin {i // σ i = false}).symm i).2
    · exact Bool.not_eq_false _ ▸ ((Fintype.equivFin {i // ¬ σ i = false}).symm i).2
  refine (hasSinglet_kinds ?_).reindex e he
  rwa [← sum_kindSign_kinds, ← Finset.sum_congr rfl fun i _ => by rw [← he], e.sum_comp
    fun i => kindSign (σ i)]

/-! ### Uniqueness -/

private theorem tensorMatrix_signedSwap_mulVec (v w : α) (T : (ι → α) → ℂ) (a : ι → α) :
    (tensorMatrix (fun _ => signedSwap v w) *ᵥ T) a
      = (∏ i, Function.update (1 : α → ℂ) v (-1) (a i)) * T (Equiv.swap v w ∘ a) :=
  tensorMatrix_monomialMatrix_mulVec _ _ _ _

omit [Fintype α] in
private theorem conjIf_signedSwap (σ : Bool) (v w : α) :
    conjIf σ (signedSwap v w) = signedSwap v w := by
  unfold conjIf signedSwap
  split_ifs
  · ext x y
    rcases eq_or_ne x v with rfl | hx <;> simp [monomialMatrix, apply_ite conj, *]
  · rfl

/-- The singlets of one index of each kind are the multiples of `δ`. -/
theorem IsSingletTensor.eq_smul_kroneckerTensor {T : (Unit ⊕ Unit → α) → ℂ}
    (hT : IsSingletTensor (Sum.elim (fun _ => false) fun _ => true) T) (x₀ : α) :
    T = T (fun _ => x₀) • kroneckerTensor := by
  funext a
  rw [Pi.smul_apply, smul_eq_mul, kroneckerTensor]
  split_ifs with h
  · have ha : a = fun _ => a (.inl ()) := by
      funext i
      rcases i with i | i
      · rfl
      · exact h.symm
    rw [mul_one, ha]
    rcases eq_or_ne (a (.inl ())) x₀ with hx | hx
    · rw [hx]
    · have key := congrFun (hT _ (signedSwap_mem_specialUnitaryGroup hx)) fun _ => a (.inl ())
      simp only [conjIf_signedSwap, tensorMatrix_signedSwap_mulVec] at key
      rw [← key]
      simp [Function.comp_def]
  · rw [mul_zero]
    refine hT.apply_eq_zero (x := a (.inl ())) (y := a (.inr ())) ?_
    simp [tensorWeight, kindSign, Finset.sum_filter, Fintype.sum_sum_type, h, Ne.symm h]

/-- **The singlets of `n` indices are the multiples of `ε`.** -/
theorem IsSingletTensor.eq_smul_leviCivita {T : (α → α) → ℂ}
    (hT : IsSingletTensor (fun _ : α => false) T) : T = T id • leviCivita := by
  have hperm : ∀ π : Equiv.Perm α, T π = Equiv.Perm.sign π * T id := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul π v w hvw ih =>
      have key := congrFun (hT _ (signedSwap_mem_specialUnitaryGroup hvw)) π
      simp only [conjIf_signedSwap, tensorMatrix_signedSwap_mulVec] at key
      have hsign : ∏ i, Function.update (1 : α → ℂ) v (-1) (π i) = -1 := by
        rw [Equiv.prod_comp π (Function.update (1 : α → ℂ) v (-1)),
          Finset.prod_update_of_mem (Finset.mem_univ v)]
        simp
      rw [hsign, neg_one_mul, neg_eq_iff_eq_neg] at key
      rw [Equiv.Perm.coe_mul, key, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hvw]
      simp
  funext a
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : Function.Injective a
  · have hbij := Finite.injective_iff_bijective.1 ha
    have h1 : (Equiv.ofBijective a hbij : α → α) = a := rfl
    rw [← h1, hperm, mul_comm]
    congr 1
    have h2 := leviCivita_comp_perm (R := ℂ) id (Equiv.ofBijective a hbij)
    rw [Function.id_comp, leviCivita_id, mul_one] at h2
    rw [h2]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 ha
    have hε : (leviCivita a : ℂ) = 0 := by
      refine det_zero_of_row_eq hne (funext fun k => ?_)
      rw [submatrix_apply, submatrix_apply, hij]
    rw [hε, mul_zero]
    obtain ⟨y, hy⟩ := not_forall.1 fun h => ha (Finite.injective_iff_surjective.2 h)
    have h0 : tensorWeight (fun _ : α => false) a y = 0 := by
      rw [tensorWeight, Finset.filter_eq_empty_iff.2 fun k _ hk => hy ⟨k, hk⟩,
        Finset.sum_empty]
    refine hT.apply_eq_zero (x := a i) (y := y) ?_
    rw [h0, tensorWeight]
    simp only [kindSign, Bool.false_eq_true, ite_false, Finset.sum_const, nsmul_eq_mul, mul_one,
      ne_eq, Int.natCast_eq_zero]
    exact Finset.card_ne_zero.2 ⟨i, by simp⟩

end PhysicsMath.Mathematics
