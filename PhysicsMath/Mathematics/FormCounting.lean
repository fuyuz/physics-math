module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting the eigenvalues of a pair of quadratic forms

For two functions `Q, R` on a vector space, `formCount Q R a` is the largest dimension of a
subspace on which `R ≤ a Q`. If `Q` and `R` are quadratic forms that are diagonalized by one basis,
`Q` with coefficients one and `R` with coefficients `μᵢ`, this is the number of `i` with `μᵢ ≤ a`
(the **min–max principle** in the form of a counting function). Comparing quadratic forms
therefore compares the numbers of eigenvalues below a bound, and hence the ordered eigenvalues.

## Main results
- `formCount_eq_card`: the min–max principle
- `formCount_le_of_injective`: comparison of two pairs of forms
- `sort_le_sort_of_card_le`: comparison of counting functions is comparison of ordered values
- `sum_le_sum_of_card_le`: sums of a decreasing function
-/

@[expose] public section

open Module

namespace PhysicsMath.Mathematics

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The largest dimension of a subspace on which `R ≤ a Q`. -/
noncomputable def formCount (Q R : E → ℝ) (a : ℝ) : ℕ :=
  sSup {n | ∃ W : Submodule ℝ E, finrank ℝ W = n ∧ ∀ w ∈ W, R w ≤ a * Q w}

theorem bddAbove_formCount [FiniteDimensional ℝ E] (Q R : E → ℝ) (a : ℝ) :
    BddAbove {n | ∃ W : Submodule ℝ E, finrank ℝ W = n ∧ ∀ w ∈ W, R w ≤ a * Q w} :=
  ⟨finrank ℝ E, fun _ ⟨W, h, _⟩ => h ▸ W.finrank_le⟩

theorem le_formCount [FiniteDimensional ℝ E] {Q R : E → ℝ} {a : ℝ} (W : Submodule ℝ E)
    (hW : ∀ w ∈ W, R w ≤ a * Q w) : finrank ℝ W ≤ formCount Q R a :=
  le_csSup (bddAbove_formCount Q R a) ⟨W, rfl, hW⟩

/-- To bound `formCount` it suffices to bound the dimension of every admissible subspace. -/
theorem formCount_le {Q R : E → ℝ} {a : ℝ} {n : ℕ} (hQ : Q 0 = 0) (hR : R 0 = 0)
    (h : ∀ W : Submodule ℝ E, (∀ w ∈ W, R w ≤ a * Q w) → finrank ℝ W ≤ n) :
    formCount Q R a ≤ n := by
  refine csSup_le ⟨0, ⊥, finrank_bot ℝ E, fun w hw => ?_⟩ fun m ⟨W, hm, hW⟩ => hm ▸ h W hW
  rw [(Submodule.mem_bot ℝ).1 hw, hR, hQ, mul_zero]

/-- **Comparison**: an injective linear map that sends vectors with `R ≤ a Q` to vectors with
`R' ≤ a' Q'` can only increase the count. -/
theorem formCount_le_of_injective [FiniteDimensional ℝ F] {Q R : E → ℝ} {Q' R' : F → ℝ}
    {a a' : ℝ} (hQ : Q 0 = 0) (hR : R 0 = 0) (P : E →ₗ[ℝ] F) (hP : Function.Injective P)
    (h : ∀ w, R w ≤ a * Q w → R' (P w) ≤ a' * Q' (P w)) :
    formCount Q R a ≤ formCount Q' R' a' := by
  refine formCount_le hQ hR fun W hW => ?_
  rw [(Submodule.equivMapOfInjective P hP W).finrank_eq]
  refine le_formCount _ fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
  exact h v (hW v hv)

/-- **The min–max principle** as a counting function: if `Q v = ∑ᵢ vᵢ²` and `R v = ∑ᵢ μᵢ vᵢ²`
in the coordinates of one basis, the largest dimension of a subspace with `R ≤ a Q` is the number
of `i` with `μᵢ ≤ a`. -/
theorem formCount_eq_card {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (μ : ι → ℝ)
    {Q R : E → ℝ} (hQ : ∀ v, Q v = ∑ i, b.repr v i ^ 2)
    (hR : ∀ v, R v = ∑ i, μ i * b.repr v i ^ 2) (a : ℝ) :
    formCount Q R a = Nat.card {i // μ i ≤ a} := by
  classical
  have := b.finiteDimensional_of_finite
  have hsub : ∀ v, R v - a * Q v = ∑ i, (μ i - a) * b.repr v i ^ 2 := fun v => by
    rw [hR, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hspan : ∀ (p : ι → Prop) (v : E), v ∈ Submodule.span ℝ (b '' {i | p i}) →
      ∀ i, ¬p i → b.repr v i = 0 := by
    intro p v hv i hi
    exact Finsupp.notMem_support_iff.1 fun h => hi (b.repr_support_subset_of_mem_span _ hv h)
  have hdim : ∀ (p : ι → Prop) [DecidablePred p],
      finrank ℝ (Submodule.span ℝ (b '' {i | p i})) = Fintype.card {i // p i} := by
    intro p _
    have hli : LinearIndependent ℝ fun i : {i // p i} => b i :=
      b.linearIndependent.comp _ Subtype.val_injective
    have hr : Set.range (fun i : {i // p i} => b i) = b '' {i | p i} :=
      (Set.image_eq_range b _).symm
    rw [← hr, finrank_span_eq_card hli]
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have h0 : b.repr (0 : E) = 0 := map_zero _
    refine formCount_le (by simp [hQ, h0]) (by simp [hR, h0]) fun W hW => ?_
    have hdis : Disjoint W (Submodule.span ℝ (b '' {i | ¬μ i ≤ a})) := by
      refine Submodule.disjoint_def.2 fun v hv hv' => ?_
      have h1 : ∀ i, 0 ≤ (μ i - a) * b.repr v i ^ 2 := fun i => by
        by_cases hi : μ i ≤ a
        · rw [hspan (fun i => ¬μ i ≤ a) v hv' i (not_not_intro hi)]
          simp
        · exact mul_nonneg (sub_nonneg.2 (not_le.1 hi).le) (sq_nonneg _)
      have h2 : ∑ i, (μ i - a) * b.repr v i ^ 2 = 0 :=
        le_antisymm (hsub v ▸ sub_nonpos.2 (hW v hv)) (Finset.sum_nonneg fun i _ => h1 i)
      refine b.ext_elem fun i => ?_
      rw [map_zero, _root_.zero_apply]
      by_cases hi : μ i ≤ a
      · exact hspan (fun i => ¬μ i ≤ a) v hv' i (not_not_intro hi)
      · have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h1 i).1 h2 i (Finset.mem_univ i)
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd (sub_eq_zero.1 h4).le hi
        · exact eq_zero_of_pow_eq_zero h4
    have h := Submodule.finrank_add_finrank_le_of_disjoint hdis
    rw [hdim (fun i => ¬μ i ≤ a), Fintype.card_subtype_compl, finrank_eq_card_basis b] at h
    have := Fintype.card_subtype_le fun i => μ i ≤ a
    omega
  · rw [← hdim fun i => μ i ≤ a]
    refine le_formCount _ fun v hv => sub_nonpos.1 ?_
    rw [hsub]
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : μ i ≤ a
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hi) (sq_nonneg _)
    · rw [hspan (fun i => μ i ≤ a) v hv i hi]
      simp

/-- If below every bound there are at least as many values `aᵢ` as values `bᵢ`, then the values in
increasing order satisfy `a₍ⱼ₎ ≤ b₍ⱼ₎`. -/
theorem sort_le_sort_of_card_le {n : ℕ} (a b : Fin n → ℝ)
    (h : ∀ t, Nat.card {i // b i ≤ t} ≤ Nat.card {i // a i ≤ t}) (j : Fin n) :
    a (Tuple.sort a j) ≤ b (Tuple.sort b j) := by
  classical
  have perm : ∀ (f : Fin n → ℝ) (t : ℝ),
      Nat.card {i // f (Tuple.sort f i) ≤ t} = Nat.card {i // f i ≤ t} := fun f t =>
    Nat.card_congr ((Tuple.sort f).subtypeEquiv fun _ => Iff.rfl)
  by_contra hlt
  rw [not_le] at hlt
  set t := b (Tuple.sort b j) with ht
  have h1 : (Finset.Iic j) ⊆ Finset.univ.filter fun i => b (Tuple.sort b i) ≤ t := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Tuple.monotone_sort b (Finset.mem_Iic.1 hi)⟩
  have h2 : (Finset.univ.filter fun i => a (Tuple.sort a i) ≤ t) ⊆ Finset.Iio j := fun i hi => by
    refine Finset.mem_Iio.2 (lt_of_not_ge fun hji => ?_)
    exact absurd (((Tuple.monotone_sort a hji).trans (Finset.mem_filter.1 hi).2)) (not_le.2 hlt)
  have h3 := h t
  rw [← perm a, ← perm b, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at h3
  have h4 := Finset.card_le_card h1
  have h5 := Finset.card_le_card h2
  rw [Fin.card_Iic] at h4
  rw [Fin.card_Iio] at h5
  omega

/-- If below every bound there are at least as many values `aᵢ` as values `bᵢ`, then
`∑ f(bᵢ) ≤ ∑ f(aᵢ)` for every decreasing `f`. -/
theorem sum_le_sum_of_card_le {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (h : ∀ t, Nat.card {i // b i ≤ t} ≤ Nat.card {i // a i ≤ t}) {f : ℝ → ℝ} (hf : Antitone f) :
    ∑ i, f (b i) ≤ ∑ i, f (a i) := by
  let e := (Fintype.equivFin ι).symm
  have hcard : ∀ (c : ι → ℝ) (t : ℝ), Nat.card {i // c (e i) ≤ t} = Nat.card {i // c i ≤ t} :=
    fun c t => Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have key := sort_le_sort_of_card_le (a ∘ e) (b ∘ e) fun t => by
    simpa only [Function.comp_apply, hcard] using h t
  have hsum : ∀ c : ι → ℝ, ∑ j, f (c (e (Tuple.sort (c ∘ e) j))) = ∑ i, f (c i) := fun c =>
    Equiv.sum_comp ((Tuple.sort (c ∘ e)).trans e) fun i => f (c i)
  rw [← hsum a, ← hsum b]
  exact Finset.sum_le_sum fun j _ => hf (key j)

end PhysicsMath.Mathematics
