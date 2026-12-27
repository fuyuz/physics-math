module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.Examples.AngularMomentum

/-!
# Example: a free particle conserves momentum and angular momentum

`H = |p|²/2m` in space, `|p|² = ∑ᵢ pᵢ²`. It is invariant under translations, so the momentum is
conserved, and `{L(a), H} = 0`, so the angular momentum is conserved. It shows that the assumptions
of the conservation laws can be satisfied.

## Main results
- `freeParticle`
- `isConserved_momentum_freeParticle`, `isConserved_angularMomentum_freeParticle`
-/

@[expose] public section

namespace PhysicsMath.ClassicalMechanics

/-- The Hamiltonian `|p|²/2m` of a free particle of mass `m` in space. -/
noncomputable def freeParticle (m : ℝ) : Hamiltonian (Fin 3 → ℝ) where
  toFun := fun _ _ p => (∑ i, p (axis i) ^ 2) / (2 * m)
  domain := Set.univ
  isOpen_domain := isOpen_univ
  contDiffOn := ((ContDiff.sum fun _ _ =>
    ((contDiff_snd.snd).clm_apply contDiff_const).pow 2).div_const _).contDiffOn

/-- The momentum of a free particle is conserved: translation invariance. -/
theorem isConserved_momentum_freeParticle (m : ℝ) (a : Fin 3 → ℝ) :
    IsConserved (freeParticle m) (fun _ => momentumFn a) :=
  isConserved_momentum_of_translation_invariant _ a fun _ _ _ _ _ _ => rfl

/-- The angular momentum of a free particle is conserved: rotation invariance. -/
theorem isConserved_angularMomentum_freeParticle (m : ℝ) (a : Fin 3 → ℝ) :
    IsConserved (freeParticle m) (fun _ => angularMomentum a) := by
  change IsConserved _ (fun _ => linearGenerator (crossCLM a))
  rw [isConserved_iff_bracket_eq_zero fun w _ =>
    (hasFDerivAt_linearGenerator (crossCLM a) w.2).differentiableAt]
  intro t x _
  have hd : HasFDerivAt ((freeParticle m).slice t)
      ((2 * m)⁻¹ • ∑ i, (2 * x.2 (axis i)) •
        (ContinuousLinearMap.apply ℝ ℝ (axis i)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ)))) x := by
    have h : ∀ i : Fin 3, HasFDerivAt (fun y : Phase (Fin 3 → ℝ) => y.2 (axis i) ^ 2)
        ((2 * x.2 (axis i)) • (ContinuousLinearMap.apply ℝ ℝ (axis i)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (StrongDual ℝ (Fin 3 → ℝ)))) x := fun i => by
      refine ((hasFDerivAt_momentumFn (axis i) x).pow 2).congr_fderiv ?_
      simp [momentumFn, two_mul]
    have hs := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).mul_const (2 * m)⁻¹
    exact hs
  have hvec : poissonTensor (fderiv ℝ (angularMomentum a) x)
      = (crossCLM a x.1, -x.2.comp (crossCLM a)) :=
    poissonTensor_fderiv_linearGenerator (crossCLM a) x
  unfold angularMomentum at hvec
  rw [poissonBracket_antisymm, poissonBracket, PhysicsMath.Mathematics.bracket, hvec, hd.fderiv]
  have expand : ∀ v : Fin 3 → ℝ, x.2 v = ∑ j, v j * x.2 (axis j) := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [axis, map_sum]
  have key : ∑ i, x.2 (axis i) * x.2 (crossCLM a (axis i)) = 0 := by
    change ∑ i, x.2 (axis i) * x.2 (crossProduct a (axis i)) = 0
    simp only [expand (crossProduct a _), Fin.sum_univ_three]
    simp [axis, cross_apply]
    ring
  simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  change -((2 * m)⁻¹ * ∑ i, 2 * x.2 (axis i) * -(x.2 (crossCLM a (axis i)))) = 0
  simp only [mul_neg, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, key]
  simp

end PhysicsMath.ClassicalMechanics
