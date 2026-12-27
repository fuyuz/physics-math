module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Dual.Basis
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Basic
public import PhysicsMath.Mathematics.PoissonBracket

/-!
# Phase space, the Hamiltonian vector field and the canonical brackets

For a finite-dimensional configuration space `E` the phase space is `E × E*`, with points
`x = (q, p)`. It carries a constant antisymmetric tensor `J`, the **Poisson tensor**: it turns the
derivative `dF = (∂F/∂q, ∂F/∂p)` of a function into the vector `J dF = (∂F/∂p, -∂F/∂q)`. No basis
and no inner product are needed.

**Sign convention.** The Poisson bracket is
`{F, G} = dF(J dG) = ∂F/∂q ∂G/∂p - ∂F/∂p ∂G/∂q`,
so that `{q_i, p_j} = δ_ij` and `dF/dt = {F, H} + ∂F/∂t`. (Landau and Lifshitz use the opposite
sign.)

The Hamiltonian vector field of `H` is `X_H = J dH`, and Hamilton's equations say `x' = X_H(x)`.

## Not covered
Phase spaces that are manifolds and position-dependent (non-canonical) Poisson tensors.

## Main definitions
- `Phase E`, `poissonTensor`, `poissonBracket`
- `Hamiltonian.slice`: `H` at a fixed time, as a function on phase space
- `Hamiltonian.vectorField`

## Main results
- `solvesHamilton_iff_hasDerivAt`: Hamilton's equations are `x' = J dH`
- `poissonBracket_antisymm`, `poissonBracket_jacobi` (the product rules are those of
  `Mathematics/PoissonBracket.lean`)
- `poissonBracket_position_momentum`: the canonical brackets
- `poissonBracket_eq_sum`: the bracket in the coordinates of a basis

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §42
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

/-- The phase space `E × E*` of the configuration space `E`: positions and momenta. -/
abbrev Phase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ := E × StrongDual ℝ E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Poisson tensor** `J (α_q, α_p) = (α_p, -α_q)`. -/
noncomputable def poissonTensor : StrongDual ℝ (Phase E) →L[ℝ] Phase E :=
  ((evalDual E).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)).precomp ℝ)).prod
    ((-ContinuousLinearMap.inl ℝ E (StrongDual ℝ E)).precomp ℝ)

theorem poissonTensor_apply (α : StrongDual ℝ (Phase E)) :
    poissonTensor α = ((evalDual E).symm (α.comp (.inr ℝ E (StrongDual ℝ E))),
      -α.comp (.inl ℝ E (StrongDual ℝ E))) := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_) <;> simp [poissonTensor]

omit [FiniteDimensional ℝ E] in
/-- A covector on phase space, split into its position and momentum parts. -/
theorem phaseCovector_apply (α : StrongDual ℝ (Phase E)) (v : E) (π : StrongDual ℝ E) :
    α (v, π) = α.comp (.inl ℝ E (StrongDual ℝ E)) v
      + α.comp (.inr ℝ E (StrongDual ℝ E)) π := by
  simp [← map_add]

/-- `α (J β) = β_p(α_q) - α_p(β_q)`. -/
theorem apply_poissonTensor (α β : StrongDual ℝ (Phase E)) :
    α (poissonTensor β) =
      β.comp (.inr ℝ E (StrongDual ℝ E)) (α.comp (.inl ℝ E (StrongDual ℝ E)))
      - α.comp (.inr ℝ E (StrongDual ℝ E)) (β.comp (.inl ℝ E (StrongDual ℝ E))) := by
  rw [poissonTensor_apply, phaseCovector_apply, apply_evalDual_symm, map_neg, ← sub_eq_add_neg]

/-- The Poisson tensor is antisymmetric. -/
theorem poissonTensor_antisymm (α β : StrongDual ℝ (Phase E)) :
    α (poissonTensor β) = -β (poissonTensor α) := by
  rw [apply_poissonTensor, apply_poissonTensor, neg_sub]

/-- The Poisson tensor is injective: the bracket is nondegenerate. -/
theorem poissonTensor_injective :
    Function.Injective (poissonTensor : StrongDual ℝ (Phase E) → Phase E) := by
  rw [injective_iff_map_eq_zero]
  intro α h
  rw [poissonTensor_apply, Prod.mk_eq_zero, neg_eq_zero,
    ContinuousLinearEquiv.map_eq_zero_iff] at h
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← Prod.mk.eta (p := x), phaseCovector_apply, h.1, h.2]
  simp

/-- The **Poisson bracket** `{F, G} = ∂F/∂q ∂G/∂p - ∂F/∂p ∂G/∂q` at the point `x`. -/
noncomputable abbrev poissonBracket (F G : Phase E → ℝ) (x : Phase E) : ℝ :=
  bracket poissonTensor F G x

variable {F G H : Phase E → ℝ} {x : Phase E}

/-- `{F, G} = -{G, F}`. -/
theorem poissonBracket_antisymm (F G : Phase E → ℝ) (x : Phase E) :
    poissonBracket F G x = -poissonBracket G F x :=
  bracket_antisymm poissonTensor_antisymm F G x

/-- `{F, F} = 0`. -/
@[simp]
theorem poissonBracket_self (F : Phase E → ℝ) (x : Phase E) : poissonBracket F F x = 0 :=
  bracket_self poissonTensor_antisymm F x

/-- **The Jacobi identity** `{{F, G}, H} + {{G, H}, F} + {{H, F}, G} = 0`. -/
theorem poissonBracket_jacobi (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x)
    (hH : ContDiffAt ℝ 2 H x) :
    poissonBracket (poissonBracket F G) H x + poissonBracket (poissonBracket G H) F x
      + poissonBracket (poissonBracket H F) G x = 0 :=
  bracket_jacobi poissonTensor_antisymm hF hG hH

/-- The coordinate function `(q, p) ↦ π(q)`. -/
def positionFn (π : StrongDual ℝ E) : Phase E → ℝ := fun x => π x.1

/-- The momentum component `(q, p) ↦ p(v)`. -/
def momentumFn (v : E) : Phase E → ℝ := fun x => x.2 v

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_positionFn (π : StrongDual ℝ E) (x : Phase E) :
    HasFDerivAt (positionFn π) (π.comp (.fst ℝ E (StrongDual ℝ E))) x :=
  (π.comp (.fst ℝ E (StrongDual ℝ E))).hasFDerivAt

omit [FiniteDimensional ℝ E] in
theorem hasFDerivAt_momentumFn (v : E) (x : Phase E) :
    HasFDerivAt (momentumFn v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (.snd ℝ E (StrongDual ℝ E))) x :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp (.snd ℝ E (StrongDual ℝ E))).hasFDerivAt

/-- `{F, p(v)}` is the derivative of `F` in the position direction `v`. -/
theorem poissonBracket_momentumFn (F : Phase E → ℝ) (v : E) (x : Phase E) :
    poissonBracket F (momentumFn v) x = fderiv ℝ F x (v, 0) := by
  rw [poissonBracket, bracket, (hasFDerivAt_momentumFn v x).fderiv, poissonTensor_apply]
  congr 2
  · apply (evalDual E).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ContinuousLinearMap.ext fun π => rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    simp

/-- `{π(q), G}` is the derivative of `G` in the momentum direction `π`. -/
theorem poissonBracket_positionFn (π : StrongDual ℝ E) (G : Phase E → ℝ) (x : Phase E) :
    poissonBracket (positionFn π) G x = fderiv ℝ G x (0, π) := by
  rw [poissonBracket_antisymm, poissonBracket, bracket, (hasFDerivAt_positionFn π x).fderiv,
    poissonTensor_apply, show ((0, π) : Phase E)
      = -(0, -π) by simp, map_neg]
  congr 3
  · rw [ContinuousLinearEquiv.map_eq_zero_iff]
    exact ContinuousLinearMap.ext fun ρ => by simp

/-- **The canonical bracket** `{π(q), p(v)} = π(v)`; in coordinates `{q_i, p_j} = δ_ij`. -/
theorem poissonBracket_position_momentum (π : StrongDual ℝ E) (v : E) (x : Phase E) :
    poissonBracket (positionFn π) (momentumFn v) x = π v := by
  rw [poissonBracket_momentumFn, (hasFDerivAt_positionFn π x).fderiv]
  rfl

/-- Positions commute: `{q_i, q_j} = 0`. -/
theorem poissonBracket_position_position (π ρ : StrongDual ℝ E) (x : Phase E) :
    poissonBracket (positionFn π) (positionFn ρ) x = 0 := by
  rw [poissonBracket_positionFn, (hasFDerivAt_positionFn ρ x).fderiv]
  simp

/-- Momenta commute: `{p_i, p_j} = 0`. -/
theorem poissonBracket_momentum_momentum (v w : E) (x : Phase E) :
    poissonBracket (momentumFn v) (momentumFn w) x = 0 := by
  rw [poissonBracket_momentumFn, (hasFDerivAt_momentumFn v x).fderiv]
  simp

/-- The bracket in the coordinates of a basis `b` of `E` and the dual basis of `E*`:
`{F, G} = ∑ᵢ (∂F/∂qᵢ ∂G/∂pᵢ - ∂F/∂pᵢ ∂G/∂qᵢ)`. -/
theorem poissonBracket_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (F G : Phase E → ℝ) (x : Phase E) :
    poissonBracket F G x = ∑ i,
      (fderiv ℝ F x (b i, 0) * fderiv ℝ G x (0, LinearMap.toContinuousLinearMap (b.coord i))
        - fderiv ℝ F x (0, LinearMap.toContinuousLinearMap (b.coord i))
          * fderiv ℝ G x (b i, 0)) := by
  -- every covector is `∑ᵢ π(bᵢ) b*ᵢ`
  have expand : ∀ (α : StrongDual ℝ (StrongDual ℝ E)) (π : StrongDual ℝ E),
      α π = ∑ i, π (b i) * α (LinearMap.toContinuousLinearMap (b.coord i)) := by
    intro α π
    have h : π = ∑ i, π (b i) • LinearMap.toContinuousLinearMap (b.coord i) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      conv_lhs => rw [← b.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    conv_lhs => rw [h]
    simp
  rw [poissonBracket, bracket, apply_poissonTensor,
    expand ((fderiv ℝ G x).comp (.inr ℝ E (StrongDual ℝ E))),
    expand ((fderiv ℝ F x).comp (.inr ℝ E (StrongDual ℝ E))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

namespace Hamiltonian

/-- The Hamiltonian at the time `t`, as a function on phase space. -/
def slice (H : Hamiltonian E) (t : ℝ) : Phase E → ℝ := fun x => H.toFun t x.1 x.2

/-- The **Hamiltonian vector field** `X_H = J dH = (∂H/∂p, -∂H/∂q)`. -/
noncomputable def vectorField (H : Hamiltonian E) (t : ℝ) (x : Phase E) : Phase E :=
  poissonTensor (fderiv ℝ (H.slice t) x)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_slice (H : Hamiltonian E) {t : ℝ} {x : Phase E} (h : (t, x) ∈ H.domain) :
    ContDiffAt ℝ 2 (H.slice t) x :=
  (H.contDiffAt h).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- The components of the Hamiltonian vector field. -/
theorem vectorField_eq (H : Hamiltonian E) {t : ℝ} {q : E} {p : StrongDual ℝ E}
    (h : (t, q, p) ∈ H.domain) :
    H.vectorField t (q, p)
      = ((evalDual E).symm (H.momentumDeriv t q p), -H.positionDeriv t q p) := by
  have hd := ((H.contDiffAt_slice (x := (q, p)) h).differentiableAt two_ne_zero).hasFDerivAt
  have hq : H.positionDeriv t q p
      = (fderiv ℝ (H.slice t) (q, p)).comp (.inl ℝ E (StrongDual ℝ E)) := by
    have h' : HasFDerivAt (fun y => H.toFun t y p)
        ((fderiv ℝ (H.slice t) (q, p)).comp (.inl ℝ E (StrongDual ℝ E))) q :=
      HasFDerivAt.comp (g := H.slice t) (f := fun y : E => (y, p)) q hd
        (hasFDerivAt_prodMk_left q p)
    exact h'.fderiv
  have hp : H.momentumDeriv t q p
      = (fderiv ℝ (H.slice t) (q, p)).comp (.inr ℝ E (StrongDual ℝ E)) := by
    have h' : HasFDerivAt (fun π => H.toFun t q π)
        ((fderiv ℝ (H.slice t) (q, p)).comp (.inr ℝ E (StrongDual ℝ E))) p :=
      HasFDerivAt.comp (g := H.slice t) (f := fun π : StrongDual ℝ E => (q, π)) p hd
        (hasFDerivAt_prodMk_right q p)
    exact h'.fderiv
  rw [vectorField, poissonTensor_apply, hq, hp]

end Hamiltonian

/-- **Hamilton's equations in phase space**: `(q, p)` solves them if and only if
`x = (q, p)` satisfies `x' = X_H(x)` in the domain of `H`. -/
theorem solvesHamilton_iff_hasDerivAt (H : Hamiltonian E) (q : ℝ → E) (p : ℝ → StrongDual ℝ E) :
    SolvesHamilton H q p ↔ ∀ t, (t, q t, p t) ∈ H.domain ∧
      HasDerivAt (fun s => (q s, p s)) (H.vectorField t (q t, p t)) t := by
  constructor
  · intro h t
    refine ⟨h.mem_domain t, ?_⟩
    rw [H.vectorField_eq (h.mem_domain t), ← h.deriv_position t]
    exact (h.differentiable_position t).hasDerivAt.prodMk (h.hasDerivAt_momentum t)
  · intro h
    have hq : ∀ t, HasDerivAt q ((evalDual E).symm (H.momentumDeriv t (q t) (p t))) t :=
      fun t => by
        have := (h t).2
        rw [H.vectorField_eq (h t).1] at this
        exact this.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp)
    refine ⟨fun t => (h t).1, fun t => (hq t).differentiableAt, fun t π => ?_, fun t => ?_⟩
    · rw [(hq t).deriv, apply_evalDual_symm]
    · have := (h t).2
      rw [H.vectorField_eq (h t).1] at this
      exact this.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)

end PhysicsMath.ClassicalMechanics
