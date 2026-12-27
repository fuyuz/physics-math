module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.Liouville
public import PhysicsMath.ClassicalMechanics.Hamiltonian.NaturalLagrangian

/-!
# Example: the flow of a free system

For `L = ½ M(v, v)` with a constant mass matrix, `H = ½ p(M⁻¹ p)` and the flow is
`(q, p) ↦ (q + t M⁻¹ p, p)`. It shows that the assumptions of Liouville's theorem and of
Hamilton's equations can be satisfied.

## Main results
- `freeHamiltonian`, `isHamiltonFlow_free`
-/

@[expose] public section

open Set MeasureTheory

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (M : E ≃L[ℝ] StrongDual ℝ E) (hM : ∀ v w, M v w = M w v)

/-- The Hamiltonian `½ p(M⁻¹ p)` of a free system with the mass matrix `M`. -/
noncomputable def freeHamiltonian : Hamiltonian E :=
  (Lagrangian.massInverseMomentum (V := fun _ => 0) (U := univ) (hU := isOpen_univ)
    (hV := contDiffOn_const) M hM).hamiltonian

/-- The free flow `(q, p) ↦ (q + t M⁻¹ p, p)`. -/
noncomputable def freeFlow (t : ℝ) (x : Phase E) : Phase E := (x.1 + t • M.symm x.2, x.2)

include hM in
/-- The free flow solves Hamilton's equations for `½ p(M⁻¹ p)`. -/
theorem isHamiltonFlow_free : IsHamiltonFlow (freeHamiltonian M hM) univ univ (freeFlow M) := by
  set I := Lagrangian.massInverseMomentum (V := fun _ => 0) (U := univ) (hU := isOpen_univ)
    (hV := contDiffOn_const) M hM with hI
  refine ⟨isOpen_univ, isOpen_univ, isPreconnected_univ, mem_univ _, ?_, fun x _ => by
    simp [freeFlow], fun _ _ _ _ => mem_univ _, fun t _ x _ => ?_⟩
  · have h : ContDiff ℝ 2 fun w : ℝ × Phase E => M.symm w.2.2 :=
      M.symm.contDiff.comp contDiff_snd.snd
    exact ((contDiff_snd.fst.add (contDiff_fst.smul h)).prodMk contDiff_snd.snd).contDiffOn
  · have hmem : (t, freeFlow M t x) ∈ (freeHamiltonian M hM).domain := mem_univ _
    have hq : (freeHamiltonian M hM).momentumDeriv t (x.1 + t • M.symm x.2) x.2
        = evalDual E (M.symm x.2) :=
      ContinuousLinearMap.ext fun π => I.momentumDeriv_apply (mem_univ _) π
    have hp : (freeHamiltonian M hM).positionDeriv t (x.1 + t • M.symm x.2) x.2
        = 0 := by
      refine (I.positionDeriv_eq (mem_univ _)).trans ?_
      rw [Lagrangian.force_massLagrangian]
      simp
    have hX : (freeHamiltonian M hM).vectorField t (freeFlow M t x) = (M.symm x.2, 0) := by
      refine ((freeHamiltonian M hM).vectorField_eq hmem).trans ?_
      rw [hq, hp, ContinuousLinearEquiv.symm_apply_apply, neg_zero]
    rw [hX]
    have h1 : HasDerivAt (fun s : ℝ => x.1 + s • M.symm x.2) (M.symm x.2) t := by
      simpa using ((hasDerivAt_id t).smul_const (M.symm x.2)).const_add x.1
    exact h1.prodMk (hasDerivAt_const t x.2)

/-- By Liouville's theorem the free flow preserves the volume of phase space. -/
theorem measure_image_freeFlow (hM : ∀ v w, M v w = M w v) [MeasurableSpace (Phase E)]
    [BorelSpace (Phase E)] (μ : Measure (Phase E)) [μ.IsAddHaarMeasure] (t : ℝ)
    {s : Set (Phase E)} (hs : MeasurableSet s) : μ (freeFlow M t '' s) = μ s :=
  (isHamiltonFlow_free M hM).measure_image μ (mem_univ t) hs (subset_univ _)

end PhysicsMath.ClassicalMechanics
