module

public import PhysicsMath.Mathematics.ColourDecompositions

/-!
# The defining representation of `SU(n)`, its conjugate and `3 ⊗ 3`

The vectors `ℂⁿ` are irreducible under `SU(n)`, acting by `g` or by the complex conjugate `ḡ`, and
`3 ⊗ 3 = 6 ⊕ 3̄`. Pure mathematics; no physical assumption is used.

## Main results
- `eq_top_of_mulVec_mem`, `eq_top_of_conj_mulVec_mem`: `n` and `n̄` are irreducible
- `exists_twoTensor_decomposition`, `twoTensor_decomposition_unique`: `3 ⊗ 3 = 6 ⊕ 3̄`
- `eq_altTensors_two_of_le`: the antisymmetric part is irreducible
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem map_conj_mem_specialUnitaryGroup {g : Matrix α α ℂ}
    (hg : g ∈ specialUnitaryGroup α ℂ) : g.map conj ∈ specialUnitaryGroup α ℂ := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hg
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    have h := congrArg (fun M : Matrix α α ℂ => M.map conj) (mem_unitaryGroup_iff.1 hu)
    have h1 : (g * star g).map conj = g.map conj * (star g).map conj :=
      Matrix.map_mul (f := starRingEnd ℂ)
    have h2 : (1 : Matrix α α ℂ).map conj = 1 :=
      Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)
    have h3 : (star g).map conj = star (g.map conj) := by
      ext i j
      simp [star_apply]
    rwa [h1, h2, h3] at h
  · have h := (RingHom.map_det (starRingEnd ℂ) g).symm
    rw [RingHom.mapMatrix_apply] at h
    rw [h, hd, map_one]

/-- **The vectors `ℂⁿ` are irreducible under `SU(n)`.** -/
theorem eq_top_of_mulVec_mem {W : Submodule ℂ (α → ℂ)}
    (hinv : ∀ g ∈ specialUnitaryGroup α ℂ, ∀ v ∈ W, g *ᵥ v ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  have : Nonempty α := not_isEmpty_iff.1 fun _ =>
    h0 ((Submodule.eq_bot_iff _).2 fun _ _ => Subsingleton.elim _ _)
  set e : ((Fin 1 → α) → ℂ) ≃ₗ[ℂ] (α → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.funUnique (Fin 1) α).symm
  have hsymm : symmetricTensors (Fin 1) α = ⊤ := by
    refine eq_top_iff.2 fun T _ π a => ?_
    rw [show π = 1 from Subsingleton.elim _ _]
    rfl
  have hact : ∀ (g : Matrix α α ℂ) (T : (Fin 1 → α) → ℂ),
      e (tensorPow (Fin 1) g *ᵥ T) = g *ᵥ e T := by
    intro g T
    funext x
    change ∑ b, tensorPow (Fin 1) g (fun _ => x) b * T b = ∑ y, g x y * T fun _ => y
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [tensorPow_apply, Fin.prod_univ_one]
    rfl
  set V := W.comap e.toLinearMap
  have hV : V = symmetricTensors (Fin 1) α := by
    refine eq_symmetricTensors_of_le (hsymm ▸ le_top) (fun g hg T hT => ?_) fun h => ?_
    · change e (tensorPow (Fin 1) g *ᵥ T) ∈ W
      rw [hact]
      exact hinv g hg _ hT
    · obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 h0
      have hmem : e.symm v ∈ V := by
        change e (e.symm v) ∈ W
        rwa [e.apply_symm_apply]
      rw [h, Submodule.mem_bot, e.symm.map_eq_zero_iff] at hmem
      exact hv0 hmem
  refine eq_top_iff.2 fun v _ => ?_
  have hmem : e.symm v ∈ V := by
    rw [hV, hsymm]
    exact Submodule.mem_top
  have h : e (e.symm v) ∈ W := hmem
  rwa [e.apply_symm_apply] at h

/-- **The conjugate representation `n̄` is irreducible.** -/
theorem eq_top_of_conj_mulVec_mem {W : Submodule ℂ (α → ℂ)}
    (hinv : ∀ g ∈ specialUnitaryGroup α ℂ, ∀ v ∈ W, g.map conj *ᵥ v ∈ W) (h0 : W ≠ ⊥) :
    W = ⊤ := by
  refine eq_top_of_mulVec_mem (fun g hg v hv => ?_) h0
  have h := hinv _ (map_conj_mem_specialUnitaryGroup hg) v hv
  have e : (g.map conj).map conj = g := by
    ext i j
    simp
  rwa [e] at h

/-! ### `3 ⊗ 3 = 6 ⊕ 3̄` -/

private theorem swap_two_eq (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  revert π
  decide

/-- **`3 ⊗ 3 = 6 ⊕ 3̄`**, existence: every tensor with two indices is a symmetric plus an
antisymmetric one. -/
theorem exists_twoTensor_decomposition {β : Type*} (T : (Fin 2 → β) → ℂ) :
    ∃ S ∈ symmetricTensors (Fin 2) β, ∃ A ∈ altTensors (Fin 2) β, T = S + A := by
  have hss : ∀ a : Fin 2 → β, (a ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = a := by
    intro a
    funext i
    simp
  refine ⟨fun a => (T a + T (a ∘ Equiv.swap 0 1)) / 2, fun π a => ?_,
    fun a => (T a - T (a ∘ Equiv.swap 0 1)) / 2, fun π a => ?_, funext fun a => ?_⟩
  · rcases swap_two_eq π with rfl | rfl
    · rfl
    · simp only [hss, add_comm]
  · rcases swap_two_eq π with rfl | rfl
    · simp
    · simp only [hss, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg,
        Units.val_one, Int.cast_neg, Int.cast_one]
      ring
  · simp only [Pi.add_apply]
    ring

/-- **`3 ⊗ 3 = 6 ⊕ 3̄`**, directness. -/
theorem twoTensor_decomposition_unique {β : Type*} {S A : (Fin 2 → β) → ℂ}
    (hS : S ∈ symmetricTensors (Fin 2) β) (hA : A ∈ altTensors (Fin 2) β) (h : S + A = 0) :
    S = 0 ∧ A = 0 := by
  have key : ∀ a, S a = 0 ∧ A a = 0 := by
    intro a
    have h1 : S a + A a = 0 := congrFun h a
    have h2 : S (a ∘ Equiv.swap 0 1) + A (a ∘ Equiv.swap 0 1) = 0 := congrFun h _
    rw [hS, hA, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h2
    exact ⟨by linear_combination (1 / 2 : ℂ) * (h1 + h2),
      by linear_combination (1 / 2 : ℂ) * (h1 - h2)⟩
  exact ⟨funext fun a => (key a).1, funext fun a => (key a).2⟩

/-- **The antisymmetric tensors with two indices are irreducible under `SU(3)`.** -/
theorem eq_altTensors_two_of_le {W : Submodule ℂ ((Fin 2 → Fin 3) → ℂ)}
    (hW : W ≤ altTensors (Fin 2) (Fin 3)) (hinv : IsTensorInvariant W) (h0 : W ≠ ⊥) :
    W = altTensors (Fin 2) (Fin 3) := by
  set V := W.comap antiTriplet with hV
  have hmap : V.map antiTriplet = W :=
    Submodule.map_comap_eq_of_le (by rw [range_antiTriplet]; exact hW)
  have hVtop : V = ⊤ := by
    refine eq_top_of_conj_mulVec_mem (fun g hg v hv => ?_) fun h => h0 ?_
    · rw [hV, Submodule.mem_comap, ← tensorPow_mulVec_antiTriplet hg]
      exact hinv g hg _ hv
    · rw [← hmap, h, Submodule.map_bot]
  rw [← hmap, hVtop, Submodule.map_top, range_antiTriplet]

theorem finrank_altTensors_two : Module.finrank ℂ (altTensors (Fin 2) (Fin 3)) = 3 := by
  rw [← range_antiTriplet, LinearMap.finrank_range_of_inj antiTriplet_injective,
    Module.finrank_fin_fun]

/-- **The antisymmetric tensors with three indices form the trivial representation.** -/
theorem finrank_altTensors_three : Module.finrank ℂ (altTensors (Fin 3) (Fin 3)) = 1 := by
  refine finrank_eq_one ⟨leviCivita, ?_⟩ (fun h => ?_) fun T => ⟨(T : (Fin 3 → Fin 3) → ℂ) id, ?_⟩
  · refine fun π a => leviCivita_comp_perm a π
  · have h' := congrFun (Subtype.ext_iff.1 h) id
    simp at h'
  · exact Subtype.ext (eq_smul_leviCivita_of_mem_altTensors T.2).symm

end PhysicsMath.Mathematics
