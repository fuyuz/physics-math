module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hamiltonians and Hamilton's equations

A Hamiltonian `H(t, q, p)` lives on the phase space of the configuration space `E` used by the
Lagrangian files: the position `q` is in `E` and the momentum `p` is a covector, an element of the
dual `E*`, like `Lagrangian.momentum`. No inner product or basis is needed. As for a `Lagrangian`,
`H` is `C²` on an open `domain`, and its values outside the domain have no meaning.

**Hamilton's equations** are
`q' = ∂H/∂p`, `p' = -∂H/∂q`.
`∂H/∂p` is a functional on `E*`; the first equation says that it is evaluation at `q'`, that is
`π(q') = (∂H/∂p)(π)` for every covector `π`. They are a definition, not a postulate: that they
describe nature follows from the principle of stationary action (`Hamiltonian/Legendre.lean`,
`Hamiltonian/PhaseSpaceAction.lean`).

## Not covered
Constrained systems, where the momentum map is not invertible, and phase spaces that are manifolds.
Curves are defined for all times; local solutions are treated in `Hamiltonian/PoissonBracket.lean`.

## Main definitions
- `Hamiltonian`, `Hamiltonian.positionDeriv` (`∂H/∂q`), `Hamiltonian.momentumDeriv` (`∂H/∂p`)
- `SolvesHamilton`
- `evalDual`: the identification `E ≃ E**` of a finite-dimensional space

## Main results
- `SolvesHamilton.contDiff_position`, `SolvesHamilton.contDiff_momentum`: in finite dimensions,
  solutions are `C²`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §40
-/

@[expose] public section

open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

/-- A Hamiltonian `H(t, q, p)` on the phase space of the configuration space `E`, twice
continuously differentiable on an open domain. -/
structure Hamiltonian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The value `H(t, q, p)` at time `t`, position `q` and momentum `p`. -/
  toFun : ℝ → E → StrongDual ℝ E → ℝ
  /-- The states `(t, q, p)` at which the system is described. -/
  domain : Set (ℝ × E × StrongDual ℝ E)
  isOpen_domain : IsOpen domain
  contDiffOn : ContDiffOn ℝ 2 (fun z : ℝ × E × StrongDual ℝ E => toFun z.1 z.2.1 z.2.2) domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Hamiltonian

/-- At a point of the domain, `H` is twice continuously differentiable in all variables. -/
theorem contDiffAt (H : Hamiltonian E) {z : ℝ × E × StrongDual ℝ E} (hz : z ∈ H.domain) :
    ContDiffAt ℝ 2 (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) z :=
  H.contDiffOn.contDiffAt (H.isOpen_domain.mem_nhds hz)

/-- The derivative `∂H/∂q` at `(t, q, p)`, a covector. -/
noncomputable def positionDeriv (H : Hamiltonian E) (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    StrongDual ℝ E :=
  fderiv ℝ (fun y => H.toFun t y p) q

/-- The derivative `∂H/∂p` at `(t, q, p)`, a functional on covectors. -/
noncomputable def momentumDeriv (H : Hamiltonian E) (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    StrongDual ℝ (StrongDual ℝ E) :=
  fderiv ℝ (fun π => H.toFun t q π) p

/-- `∂H/∂q` is the derivative of `H`, as a function of all variables, in the direction of the
position. -/
theorem positionDeriv_eq_fderiv_comp (H : Hamiltonian E) {t : ℝ} {q : E} {p : StrongDual ℝ E}
    (h : (t, q, p) ∈ H.domain) :
    H.positionDeriv t q p =
      (fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) (t, q, p)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × StrongDual ℝ E)).comp
          (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E))) := by
  have hH := ((H.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt
  have hi : HasFDerivAt (fun y : E => (t, y, p))
      ((ContinuousLinearMap.inr ℝ ℝ (E × StrongDual ℝ E)).comp
        (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E))) q :=
    (hasFDerivAt_prodMk_right t (q, p)).comp q (hasFDerivAt_prodMk_left q p)
  exact (hH.comp q hi).fderiv

/-- `∂H/∂p` is the derivative of `H`, as a function of all variables, in the direction of the
momentum. -/
theorem momentumDeriv_eq_fderiv_comp (H : Hamiltonian E) {t : ℝ} {q : E} {p : StrongDual ℝ E}
    (h : (t, q, p) ∈ H.domain) :
    H.momentumDeriv t q p =
      (fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) (t, q, p)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (E × StrongDual ℝ E)).comp
          (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E))) := by
  have hH := ((H.contDiffAt h).differentiableAt two_ne_zero).hasFDerivAt
  have hi : HasFDerivAt (fun π : StrongDual ℝ E => (t, q, π))
      ((ContinuousLinearMap.inr ℝ ℝ (E × StrongDual ℝ E)).comp
        (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E))) p :=
    (hasFDerivAt_prodMk_right t (q, p)).comp p (hasFDerivAt_prodMk_right q p)
  exact (hH.comp p hi).fderiv

end Hamiltonian

/-- The curve `t ↦ (q t, p t)` in phase space stays in the domain of `H` and solves **Hamilton's
equations** `q' = ∂H/∂p`, `p' = -∂H/∂q`. -/
structure SolvesHamilton (H : Hamiltonian E) (q : ℝ → E) (p : ℝ → StrongDual ℝ E) : Prop where
  /-- At every time the state of the curve is one that `H` describes. -/
  mem_domain : ∀ t, (t, q t, p t) ∈ H.domain
  differentiable_position : Differentiable ℝ q
  /-- `q' = ∂H/∂p`: the functional `∂H/∂p` is evaluation at the velocity. -/
  velocity_eq : ∀ t (π : StrongDual ℝ E), H.momentumDeriv t (q t) (p t) π = π (deriv q t)
  /-- `p' = -∂H/∂q`. -/
  hasDerivAt_momentum : ∀ t, HasDerivAt p (-H.positionDeriv t (q t) (p t)) t

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- A finite-dimensional space is its own double dual: `x ↦ (π ↦ π x)`. -/
noncomputable def evalDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
  (LinearEquiv.ofInjectiveOfFinrankEq
    (NormedSpace.inclusionInDoubleDual ℝ E : E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ E))
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).injective (by
      have h : ∀ (V : Type _) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
          Module.finrank ℝ (StrongDual ℝ V) = Module.finrank ℝ V := fun V _ _ _ => by
        rw [← LinearEquiv.finrank_eq
          (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)]
        exact Subspace.dual_finrank_eq
      rw [h, h])).toContinuousLinearEquiv

@[simp]
theorem evalDual_apply (x : E) (π : StrongDual ℝ E) : evalDual E x π = π x := rfl

@[simp]
theorem apply_evalDual_symm (α : StrongDual ℝ (StrongDual ℝ E)) (π : StrongDual ℝ E) :
    π ((evalDual E).symm α) = α π := by
  rw [← evalDual_apply, ContinuousLinearEquiv.apply_symm_apply]

namespace SolvesHamilton

variable {H : Hamiltonian E} {q : ℝ → E} {p : ℝ → StrongDual ℝ E}

/-- The first Hamilton equation, solved for the velocity. -/
theorem deriv_position (h : SolvesHamilton H q p) (t : ℝ) :
    deriv q t = (evalDual E).symm (H.momentumDeriv t (q t) (p t)) := by
  apply (evalDual E).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext π
  exact (h.velocity_eq t π).symm

private theorem contDiff_derivs (h : SolvesHamilton H q p) {n : ℕ∞ω} (hn : n ≤ 1)
    (hq : ContDiff ℝ n q) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (deriv q) ∧ ContDiff ℝ n (deriv p) := by
  have hpath : ContDiff ℝ n fun t => (t, q t, p t) := contDiff_id.prodMk (hq.prodMk hp)
  have hdH : ContDiffOn ℝ n
      (fderiv ℝ fun z : ℝ × E × StrongDual ℝ E => H.toFun z.1 z.2.1 z.2.2) H.domain :=
    (H.contDiffOn.fderiv_of_isOpen H.isOpen_domain (m := 1) (by norm_num)).of_le hn
  have hc := hdH.comp_contDiff hpath h.mem_domain
  constructor
  · have : deriv q = fun t => (evalDual E).symm (H.momentumDeriv t (q t) (p t)) :=
      funext h.deriv_position
    rw [this]
    simp only [fun t => H.momentumDeriv_eq_fderiv_comp (h.mem_domain t)]
    exact (evalDual E).symm.contDiff.comp (hc.clm_comp contDiff_const)
  · have : deriv p = fun t => -H.positionDeriv t (q t) (p t) :=
      funext fun t => (h.hasDerivAt_momentum t).deriv
    rw [this]
    simp only [fun t => H.positionDeriv_eq_fderiv_comp (h.mem_domain t)]
    exact (hc.clm_comp contDiff_const).neg

private theorem contDiff_two (h : SolvesHamilton H q p) : ContDiff ℝ 2 q ∧ ContDiff ℝ 2 p := by
  have hp : Differentiable ℝ p := fun t => (h.hasDerivAt_momentum t).differentiableAt
  have h0 := h.contDiff_derivs (n := 0) zero_le_one
    (contDiff_zero.2 h.differentiable_position.continuous) (contDiff_zero.2 hp.continuous)
  have hq1 : ContDiff ℝ 1 q :=
    contDiff_one_iff_deriv.2 ⟨h.differentiable_position, contDiff_zero.1 h0.1⟩
  have hp1 : ContDiff ℝ 1 p := contDiff_one_iff_deriv.2 ⟨hp, contDiff_zero.1 h0.2⟩
  have h1 := h.contDiff_derivs le_rfl hq1 hp1
  have key : (1 : ℕ∞ω) + 1 = 2 := one_add_one_eq_two
  exact ⟨key ▸ contDiff_succ_iff_deriv.2 ⟨h.differentiable_position, by simp, h1.1⟩,
    key ▸ contDiff_succ_iff_deriv.2 ⟨hp, by simp, h1.2⟩⟩

/-- The position of a solution of Hamilton's equations is `C²`. -/
theorem contDiff_position (h : SolvesHamilton H q p) : ContDiff ℝ 2 q :=
  h.contDiff_two.1

/-- The momentum of a solution of Hamilton's equations is `C²`. -/
theorem contDiff_momentum (h : SolvesHamilton H q p) : ContDiff ℝ 2 p :=
  h.contDiff_two.2

end SolvesHamilton

end FiniteDimensional

end PhysicsMath.ClassicalMechanics
