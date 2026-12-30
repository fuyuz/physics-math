module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Functions with given supports

If every vector of a basis of a space of functions lives on one fibre of a map `w`, then the part
of the space that lives on the fibre over `m` has as basis the basis vectors of that fibre. Pure
mathematics; no physical assumption is used.

## Main results
- `finrank_inf_pi_of_basis`: the dimension of that part
- `linearIndependent_of_disjoint_support`: nonzero functions with disjoint supports are linearly
  independent
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- Nonzero functions with pairwise disjoint supports are linearly independent. -/
theorem linearIndependent_of_disjoint_support {ι α K : Type*} [Field K] {φ : ι → α → K}
    (h0 : ∀ i, φ i ≠ 0) (hd : ∀ i j a, i ≠ j → φ i a ≠ 0 → φ j a = 0) :
    LinearIndependent K φ := by
  refine linearIndependent_iff'.2 fun s g hg i hi => ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (h0 i)
  have h := congrFun hg a
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i hi] at h
  · exact (mul_eq_zero.1 h).resolve_right ha
  · intro j _ hj
    rw [Pi.smul_apply, hd i j a hj.symm ha, smul_zero]

variable {X κ M : Type*} [Fintype κ] [DecidableEq M]

/-- The dimension of the part of `V` that vanishes outside the fibre `w⁻¹ m`, for a basis of `V`
whose vector `i` vanishes outside `w⁻¹ (c i)`. -/
theorem finrank_inf_pi_of_basis (V : Submodule ℂ (X → ℂ)) (b : Module.Basis κ ℂ V) (w : X → M)
    (c : κ → M) (h : ∀ i x, (b i : X → ℂ) x ≠ 0 → w x = c i) (m : M) :
    Module.finrank ℂ (V ⊓ Submodule.pi {x | w x ≠ m} fun _ => ⊥ : Submodule ℂ (X → ℂ))
      = Fintype.card {i // c i = m} := by
  set f : {i // c i = m} → (X → ℂ) := fun i => (b i : X → ℂ) with hf
  have hli : LinearIndependent ℂ f :=
    (b.linearIndependent.map' V.subtype V.ker_subtype).comp _ Subtype.val_injective
  have hspan : Submodule.span ℂ (Set.range f)
      = (V ⊓ Submodule.pi {x | w x ≠ m} fun _ => ⊥ : Submodule ℂ (X → ℂ)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨(b i).2, fun x hx => (Submodule.mem_bot ℂ).2 ?_⟩
      by_contra h0
      exact hx ((h i x h0).trans i.2)
    obtain ⟨hvV, hvS⟩ := hv
    set r := b.repr ⟨v, hvV⟩ with hr
    have hv : v = ∑ i, r i • (b i : X → ℂ) := by
      have h' := congrArg Subtype.val (b.sum_repr ⟨v, hvV⟩)
      rw [Submodule.coe_sum] at h'
      exact h'.symm
    have hzero : ∀ i, c i ≠ m → r i = 0 := by
      intro i hi
      have hrest : ∑ j, (if c j = c i then r j else 0) • b j = 0 := by
        refine Subtype.ext (funext fun x => ?_)
        rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
        by_cases hx : w x = c i
        · have hv0 : v x = 0 := (Submodule.mem_bot ℂ).1 (hvS x fun e => hi (hx.symm.trans e))
          rw [hv, Finset.sum_apply] at hv0
          refine (Finset.sum_congr rfl fun j _ => ?_).trans hv0
          rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply]
          split_ifs with hj
          · rfl
          · have h0 : (b j : X → ℂ) x = 0 := by
              by_contra h0
              exact hj ((h j x h0).symm.trans hx)
            rw [h0, smul_zero, smul_zero]
        · refine Finset.sum_eq_zero fun j _ => ?_
          rw [Submodule.coe_smul, Pi.smul_apply]
          split_ifs with hj
          · have h0 : (b j : X → ℂ) x = 0 := by
              by_contra h0
              exact hx ((h j x h0).trans hj)
            rw [h0, smul_zero]
          · rw [zero_smul]
      have := Fintype.linearIndependent_iff.1 b.linearIndependent _ hrest i
      rwa [ite_eq_left rfl] at this
    rw [hv]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : c i = m
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hzero i hi, zero_smul]
      exact Submodule.zero_mem _
  rw [← hspan, finrank_span_eq_card hli]

end PhysicsMath.Mathematics
