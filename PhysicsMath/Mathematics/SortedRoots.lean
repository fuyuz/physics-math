module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.OrderClosed

/-!
# Finitely many real numbers given as the roots of a polynomial

Numbers that are known only as the roots of `∏ (X - fᵢ)` are determined up to their order. If the
order is known too, they are determined, and they depend continuously on the polynomial. Pure
mathematics; no physical assumption is used.

## Main results
- `lt_iff_lt_of_continuous_injective`: distinct numbers that move continuously keep their order
- `exists_perm_of_map_eq`: two tuples with the same values differ by a permutation
- `eq_of_map_eq_of_lt_iff`: two tuples with the same values and the same order are equal
- `tendsto_of_monotone_of_tendsto_prod`: convergence of ordered roots
-/

@[expose] public section

open Polynomial Finset Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {n : ℕ}

/-- Distinct real numbers that depend continuously on a real parameter keep their order. -/
theorem lt_iff_lt_of_continuous_injective {f : ℝ → Fin n → ℝ}
    (hc : ∀ i, Continuous fun t => f t i) (hinj : ∀ t, Function.Injective (f t)) (s t : ℝ)
    (i j : Fin n) : f s i < f s j ↔ f t i < f t j := by
  have key : ∀ s t, f s i < f s j → f t i < f t j := by
    intro s t h
    rcases eq_or_ne i j with rfl | hij
    · exact absurd h (lt_irrefl _)
    by_contra hc'
    obtain ⟨u, hu⟩ := intermediate_value_univ t s ((hc j).sub (hc i))
      (show (0 : ℝ) ∈ Set.Icc (f t j - f t i) (f s j - f s i) from
        ⟨by linarith, by linarith⟩)
    exact hij (hinj u (sub_eq_zero.1 hu).symm)
  exact ⟨key s t, key t s⟩

/-- Two tuples with the same values, with multiplicities, differ by a permutation. -/
theorem exists_perm_of_map_eq {a b : Fin n → ℝ} (hm : univ.val.map a = univ.val.map b) :
    ∃ σ : Equiv.Perm (Fin n), a = b ∘ σ := by
  have card : ∀ x, Fintype.card {i // a i = x} = Fintype.card {i // b i = x} := fun x => by
    have h := congrArg (Multiset.count x) hm
    rw [Multiset.count_map, Multiset.count_map] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (b := x)]
    exact h
  refine ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (card x), funext fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- Two tuples of distinct numbers with the same values and in the same order are equal. -/
theorem eq_of_map_eq_of_lt_iff {a b : Fin n → ℝ}
    (hm : univ.val.map a = univ.val.map b) (ho : ∀ i j, a i < a j ↔ b i < b j) : a = b := by
  have count : ∀ x, #{j | a j < x} = #{j | b j < x} := fun x => by
    have h := congrArg (Multiset.countP fun y => y < x) hm
    rwa [Multiset.countP_map, Multiset.countP_map] at h
  funext i
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.1 (hm ▸ Multiset.mem_map_of_mem a (mem_univ_val i))
  have h : #{j | b j < b k} = #{j | b j < b i} := by
    rw [hk, ← count, filter_congr fun j _ => ho j i]
  have mono : ∀ {x y : Fin n}, b x < b y → #{j | b j < b x} < #{j | b j < b y} := by
    intro x y hxy
    refine card_lt_card ⟨fun j hj => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hj ⊢
      exact ⟨mem_univ j, hj.2.trans hxy⟩
    · have := hsub (mem_filter.2 ⟨mem_univ x, hxy⟩)
      exact lt_irrefl _ (mem_filter.1 this).2
  rcases lt_trichotomy (b k) (b i) with h' | h' | h'
  · exact absurd h (mono h').ne
  · rw [← hk, h']
  · exact absurd h (mono h').ne'

/-- **Ordered roots depend continuously on the polynomial**: if the `f a` are bounded and ordered
and `∏ (x - f a i) → ∏ (x - λᵢ)` for every `x`, with ordered `λ`, then `f a → λ`. -/
theorem tendsto_of_monotone_of_tendsto_prod {α : Type*} {l : Filter α} {f : α → Fin n → ℝ}
    {lam : Fin n → ℝ} (hlam : Monotone lam) (hf : ∀ᶠ a in l, Monotone (f a)) {C : ℝ}
    (hb : ∀ᶠ a in l, ∀ i, |f a i| ≤ C)
    (h : ∀ x : ℝ, Tendsto (fun a => ∏ i, (x - f a i)) l (𝓝 (∏ i, (x - lam i)))) :
    Tendsto f l (𝓝 lam) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun u hu => ?_
  set K : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (-C) C
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨μ, -, hμ⟩ := hK.ultrafilter_le_nhds (u.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact hu (hb.mono fun a ha i _ => abs_le.1 (ha i)))
  have ht : Tendsto f u (𝓝 μ) := hμ
  have mono : Monotone μ := fun i j hij =>
    le_of_tendsto_of_tendsto (tendsto_pi_nhds.1 ht i) (tendsto_pi_nhds.1 ht j)
      (hu (hf.mono fun a ha => ha hij))
  have poly : (∏ i, (X - Polynomial.C (μ i)) : ℝ[X]) = ∏ i, (X - Polynomial.C (lam i)) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_prod, eval_sub, eval_X, eval_C]
    have h1 : Tendsto (fun a => ∏ i, (x - f a i)) u (𝓝 (∏ i, (x - μ i))) :=
      tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (tendsto_pi_nhds.1 ht i)
    exact tendsto_nhds_unique h1 ((h x).mono_left hu)
  have roots : univ.val.map μ = univ.val.map lam := by
    have e : ∀ g : Fin n → ℝ, (∏ i, (X - Polynomial.C (g i))).roots = univ.val.map g := by
      intro g
      rw [prod_eq_multiset_prod,
        ← Function.comp_def (fun a => X - Polynomial.C a) g, ← Multiset.map_map,
        roots_multiset_prod_X_sub_C]
    rw [← e, ← e, poly]
  have eq : μ = lam := by
    have sorted : ∀ g : Fin n → ℝ, Monotone g → (univ.val.map g).sort (· ≤ ·) = List.ofFn g := by
      intro g hg
      rw [Fin.univ_val_map, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (hg.sortedLE_ofFn.pairwise.imp fun h => by simpa using h)
    have e := congrArg (Multiset.sort · (· ≤ ·)) roots
    simp only [sorted _ mono, sorted _ hlam] at e
    exact List.ofFn_injective e
  exact eq ▸ ht

end PhysicsMath.Mathematics
