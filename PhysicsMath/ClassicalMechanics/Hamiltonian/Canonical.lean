module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.Evolution

/-!
# Canonical transformations

A linear map `A : E × E* → F × F*` between phase spaces is **symplectic** if `A J Aᵀ = J`, that is
`A (J (α ∘ A)) = J α` for all covectors `α`. In coordinates this is `M J Mᵀ = J` for the Jacobian
matrix `M`. A differentiable map of phase space preserves the Poisson brackets exactly if its
derivative is symplectic (a **canonical transformation**), and then it maps solutions of
Hamilton's equations for `H ∘ φ` to solutions for `H`. No physical assumption is used.

## Not covered
Transformations that depend on time, which need a generating function added to the Hamiltonian,
and the construction of canonical transformations from generating functions.

## Main definitions
- `IsSymplectic`
- `Hamiltonian.comp`: the transformed Hamiltonian `H ∘ φ`

## Main results
- `poissonBracket_comp`, `isSymplectic_iff_preserves_bracket`
- `IsHamiltonSolutionOn.map_canonical`
- `isSymplectic_pointTransformation`: point transformations are canonical

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §45
-/

@[expose] public section

open PhysicsMath.Mathematics Set
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A linear map of phase spaces is **symplectic** if `A J Aᵀ = J`. -/
def IsSymplectic (A : Phase E →L[ℝ] Phase F) : Prop :=
  ∀ α : StrongDual ℝ (Phase F), A (poissonTensor (α.comp A)) = poissonTensor α

theorem isSymplectic_id : IsSymplectic (ContinuousLinearMap.id ℝ (Phase E)) := fun _ => rfl

theorem IsSymplectic.comp {A : Phase F →L[ℝ] Phase G} {B : Phase E →L[ℝ] Phase F}
    (hA : IsSymplectic A) (hB : IsSymplectic B) : IsSymplectic (A.comp B) := fun α => by
  change A (B (poissonTensor ((α.comp A).comp B))) = _
  rw [hB, hA]

/-- A symplectic map is surjective, hence invertible between phase spaces of equal dimension. -/
theorem IsSymplectic.surjective {A : Phase E →L[ℝ] Phase F} (hA : IsSymplectic A) :
    Function.Surjective A := by
  intro y
  -- the Poisson tensor of `F` is surjective
  have h : Function.Surjective (poissonTensor : StrongDual ℝ (Phase F) → Phase F) := by
    intro z
    refine ⟨(ContinuousLinearMap.coprod (-z.2) (evalDual F z.1)), ?_⟩
    rw [poissonTensor_apply]
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => by simp)
    apply (evalDual F).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ContinuousLinearMap.ext fun π => by simp
  obtain ⟨α, rfl⟩ := h y
  exact ⟨_, hA α⟩

/-- A symplectic derivative preserves the bracket: `{f ∘ φ, g ∘ φ} = {f, g} ∘ φ`. -/
theorem poissonBracket_comp {φ : Phase E → Phase F} {x : Phase E} {f g : Phase F → ℝ}
    (hφ : DifferentiableAt ℝ φ x) (hs : IsSymplectic (fderiv ℝ φ x))
    (hf : DifferentiableAt ℝ f (φ x)) (hg : DifferentiableAt ℝ g (φ x)) :
    poissonBracket (f ∘ φ) (g ∘ φ) x = poissonBracket f g (φ x) := by
  rw [poissonBracket, poissonBracket, bracket, bracket, fderiv_comp x hf hφ,
    fderiv_comp x hg hφ, ContinuousLinearMap.comp_apply, hs]

/-- **Canonical transformations are those that preserve the Poisson brackets**: the derivative of
`φ` at `x` is symplectic if and only if `{f ∘ φ, g ∘ φ}(x) = {f, g}(φ x)` for all functions `f`,
`g` that are differentiable at `φ x`. -/
theorem isSymplectic_iff_preserves_bracket {φ : Phase E → Phase F} {x : Phase E}
    (hφ : DifferentiableAt ℝ φ x) :
    IsSymplectic (fderiv ℝ φ x) ↔
      ∀ f g : Phase F → ℝ, DifferentiableAt ℝ f (φ x) → DifferentiableAt ℝ g (φ x) →
        poissonBracket (f ∘ φ) (g ∘ φ) x = poissonBracket f g (φ x) := by
  refine ⟨fun hs f g hf hg => poissonBracket_comp hφ hs hf hg, fun h β => ?_⟩
  -- it is enough to use linear functions `f` and `g`
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun α => ?_
  have := h α β α.differentiableAt β.differentiableAt
  rw [poissonBracket, poissonBracket, bracket, bracket, fderiv_comp x α.differentiableAt hφ,
    fderiv_comp x β.differentiableAt hφ, α.fderiv, β.fderiv] at this
  exact this

/-- **A canonical transformation maps solutions for `H ∘ φ` to solutions for `H`.** Here `K` is a
Hamiltonian that agrees with `H ∘ φ` near the solution. -/
theorem IsHamiltonSolutionOn.map_canonical {H : Hamiltonian F} {K : Hamiltonian E} {I : Set ℝ}
    {z : ℝ → Phase E} {φ : Phase E → Phase F} (hz : IsHamiltonSolutionOn K I z)
    (hφ : ∀ t ∈ I, DifferentiableAt ℝ φ (z t))
    (hs : ∀ t ∈ I, IsSymplectic (fderiv ℝ φ (z t)))
    (hmem : ∀ t ∈ I, (t, φ (z t)) ∈ H.domain)
    (hK : ∀ t ∈ I, K.slice t =ᶠ[𝓝 (z t)] H.slice t ∘ φ) :
    IsHamiltonSolutionOn H I (φ ∘ z) := by
  intro t ht
  refine ⟨hmem t ht, ?_⟩
  have h := (hφ t ht).hasFDerivAt.comp_hasDerivAt t (hz t ht).2
  refine h.congr_deriv ?_
  have hH : DifferentiableAt ℝ (H.slice t) (φ (z t)) :=
    (H.contDiffAt_slice (hmem t ht)).differentiableAt two_ne_zero
  rw [Hamiltonian.vectorField, Hamiltonian.vectorField, (hK t ht).fderiv_eq,
    fderiv_comp _ hH (hφ t ht), hs t ht]
  rfl

/-- The transformed Hamiltonian `H ∘ φ` for a `C²` map `φ` of phase spaces that does not depend
on time. -/
def Hamiltonian.comp (H : Hamiltonian F) (φ : Phase E → Phase F) (hφ : ContDiff ℝ 2 φ) :
    Hamiltonian E where
  toFun := fun t q p => H.slice t (φ (q, p))
  domain := {w | (w.1, φ w.2) ∈ H.domain}
  isOpen_domain := H.isOpen_domain.preimage
    (continuous_fst.prodMk (hφ.continuous.comp continuous_snd))
  contDiffOn := H.contDiffOn.comp (contDiff_fst.prodMk (hφ.comp contDiff_snd)).contDiffOn
    fun _ hw => hw

/-- For a canonical transformation `φ`, a solution `z` for `H ∘ φ` gives the solution `φ ∘ z` for
`H`. -/
theorem IsHamiltonSolutionOn.map_comp {H : Hamiltonian F} {φ : Phase E → Phase F}
    {hφ : ContDiff ℝ 2 φ} {I : Set ℝ} {z : ℝ → Phase E}
    (hz : IsHamiltonSolutionOn (H.comp φ hφ) I z) (hs : ∀ x, IsSymplectic (fderiv ℝ φ x)) :
    IsHamiltonSolutionOn H I (φ ∘ z) :=
  hz.map_canonical (fun _ _ => (hφ.differentiable two_ne_zero) _) (fun _ _ => hs _)
    (fun t ht => (hz t ht).1) fun _ _ => Filter.EventuallyEq.rfl

/-- The **point transformation** `(q, p) ↦ (B q, p ∘ B⁻¹)` of an invertible linear map `B`. -/
noncomputable def pointTransformation (B : E ≃L[ℝ] F) : Phase E →L[ℝ] Phase F :=
  (B.toContinuousLinearMap.comp (.fst ℝ E (StrongDual ℝ E))).prod
    ((B.symm.toContinuousLinearMap.precomp ℝ).comp (.snd ℝ E (StrongDual ℝ E)))

/-- Point transformations are canonical. -/
theorem isSymplectic_pointTransformation (B : E ≃L[ℝ] F) :
    IsSymplectic (pointTransformation B) := by
  intro α
  have hq : (α.comp (pointTransformation B)).comp (.inl ℝ E (StrongDual ℝ E))
      = (α.comp (.inl ℝ F (StrongDual ℝ F))).comp B.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    change α (B v, (0 : StrongDual ℝ E).comp B.symm.toContinuousLinearMap) = α (B v, 0)
    rw [ContinuousLinearMap.zero_comp]
  have hp : ∀ π : StrongDual ℝ E,
      (α.comp (pointTransformation B)).comp (.inr ℝ E (StrongDual ℝ E)) π
        = α.comp (.inr ℝ F (StrongDual ℝ F)) (π.comp B.symm.toContinuousLinearMap) := by
    intro π
    change α (B 0, π.comp B.symm.toContinuousLinearMap)
      = α (0, π.comp B.symm.toContinuousLinearMap)
    rw [map_zero]
  have h1 : (evalDual E).symm ((α.comp (pointTransformation B)).comp
      (.inr ℝ E (StrongDual ℝ E)))
      = B.symm ((evalDual F).symm (α.comp (.inr ℝ F (StrongDual ℝ F)))) := by
    apply (evalDual E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine ContinuousLinearMap.ext fun π => ?_
    rw [hp, evalDual_apply]
    change _ = (π.comp B.symm.toContinuousLinearMap) _
    rw [apply_evalDual_symm]
  rw [poissonTensor_apply, poissonTensor_apply, h1, hq]
  refine Prod.ext (B.apply_symm_apply _) (ContinuousLinearMap.ext fun w => ?_)
  change -((α.comp (.inl ℝ F (StrongDual ℝ F))) (B (B.symm w))) = _
  rw [B.apply_symm_apply]
  rfl

end PhysicsMath.ClassicalMechanics
