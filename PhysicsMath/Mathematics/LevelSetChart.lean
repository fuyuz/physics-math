module

public import Mathlib.Analysis.Calculus.Implicit

/-!
# Level sets of a map with surjective derivative

Near a point at which its strict derivative `f'` is surjective, the level set of a map between
finite dimensional spaces is the image of a neighbourhood of zero in `ker f'` under a
homeomorphism with the derivative `ker f' → E`: it is a manifold of the dimension
`dim E - dim G`. This is a form of the implicit function theorem. Pure analysis; no physical
assumption is used.

## Main results
- `exists_levelSet_chart`
-/

@[expose] public section

open Set Function
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The level set near a regular point**: there are neighbourhoods `U` of `a` and `V` of `0` in
`ker f'` and a homeomorphism `Φ` of `V` onto the part of the level set of `a` in `U`, with
`Φ 0 = a` and the derivative at `0` given by the inclusion of `ker f'`. -/
theorem exists_levelSet_chart {f : E → G} {f' : E →L[ℝ] G} {a : E}
    (hf : HasStrictFDerivAt f f' a) (hf' : Surjective f') :
    ∃ (U : Set E) (V : Set f'.ker) (φ : f'.ker → E), IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ 0 ∈ V
      ∧ φ 0 = a ∧ HasStrictFDerivAt φ f'.ker.subtypeL 0
      ∧ ∃ Φ : V ≃ₜ ↥(U ∩ {y | f y = f a}), ∀ k : V, (Φ k : E) = φ k := by
  have := FiniteDimensional.completeSpace ℝ E
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 hf'
  set e := hf.implicitToOpenPartialHomeomorph f f' hrange with he
  have hfst : ∀ y, (e y).1 = f y := hf.implicitToOpenPartialHomeomorph_fst hrange
  set V : Set f'.ker := (fun k => (f a, k)) ⁻¹' e.target with hV
  have hmem : ∀ k : V, e.symm (f a, (k : f'.ker)) ∈ e.source ∩ {y | f y = f a} := by
    intro k
    refine ⟨e.map_target k.2, ?_⟩
    rw [mem_ofPred_eq, ← hfst, e.right_inv k.2]
  have hpair : ∀ y ∈ e.source ∩ {y | f y = f a}, (f a, (e y).2) = e y := fun y hy =>
    Prod.ext (by rw [hfst]; exact hy.2.symm) rfl
  have hinv : ∀ y : ↥(e.source ∩ {y | f y = f a}), (e y).2 ∈ V := fun y => by
    rw [hV, mem_preimage, hpair _ y.2]
    exact e.map_source y.2.1
  -- the derivative is that of Mathlib's implicit function, which agrees with `e.symm (f a, ·)`
  have hzero : (0 : f'.ker) ∈ V := hf.mem_implicitToOpenPartialHomeomorph_target hrange
  have ha := hf.mem_implicitToOpenPartialHomeomorph_source hrange
  have hself : e a = (f a, 0) := hf.implicitToOpenPartialHomeomorph_self hrange
  have hφ0 : e.symm (f a, (0 : f'.ker)) = a := by rw [← hself, e.left_inv ha]
  have htend : Filter.Tendsto (fun k : f'.ker => e.symm (f a, k)) (𝓝 0) (𝓝 a) := by
    have h : ContinuousAt (fun k : f'.ker => e.symm (f a, k)) 0 :=
      (e.continuousAt_symm hzero).comp (f := fun k : f'.ker => (f a, k)) (by fun_prop)
    simpa only [ContinuousAt, hφ0] using h
  have hderiv : HasStrictFDerivAt (fun k : f'.ker => e.symm (f a, k)) f'.ker.subtypeL 0 := by
    refine (hf.to_implicitFunction hrange).congr_of_eventuallyEq ?_
    have hV0 : ∀ᶠ k in 𝓝 (0 : f'.ker), k ∈ V :=
      (e.open_target.preimage (by fun_prop)).mem_nhds hzero
    filter_upwards [htend.eventually (hf.eq_implicitFunction hrange), hV0] with k hk hkV
    have h1 : f (e.symm (f a, k)) = f a := (hmem ⟨k, hkV⟩).2
    have h2 : (e (e.symm (f a, k))).2 = k := congrArg Prod.snd (e.right_inv hkV)
    rwa [h1, ← he, h2] at hk
  refine ⟨e.source, V, fun k => e.symm (f a, k), e.open_source, ha,
    e.open_target.preimage (by fun_prop), hzero, hφ0, hderiv,
    { toFun := fun k => ⟨e.symm (f a, (k : f'.ker)), hmem k⟩
      invFun := fun y => ⟨(e y).2, hinv y⟩
      left_inv := fun k => Subtype.ext (congrArg Prod.snd (e.right_inv k.2))
      right_inv := fun y => Subtype.ext
        ((congrArg e.symm (hpair _ y.2)).trans (e.left_inv y.2.1))
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact e.continuousOn_symm.comp_continuous (by fun_prop) fun k => k.2
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_snd.comp ?_) _
        exact e.continuousOn.comp_continuous continuous_subtypeVal fun y => y.2.1 },
    fun _ => rfl⟩

end PhysicsMath.Mathematics
