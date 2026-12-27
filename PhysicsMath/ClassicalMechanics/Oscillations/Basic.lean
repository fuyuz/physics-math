module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.NaturalLagrangian
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction

/-!
# Small oscillations: the system and its equations of motion

A system with finitely many degrees of freedom near an equilibrium, with kinetic energy
`T = ½ M(q̇, q̇)` and potential energy `V = ½ K(q, q)`. The mass matrix `M` is symmetric and
positive definite, the stiffness matrix `K` symmetric. Both are bilinear forms on the
configuration space, written as maps `E → E*`, so no basis or inner product is needed. The
stationary paths of the action of `L = T - V` are the solutions of `M q̈ + K q = 0`.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

The quadratic Lagrangian is an input, a description of the system.

## Not covered
That the quadratic Lagrangian approximates a general one near an equilibrium, damping, external
forces, gyroscopic terms and continuous systems.

## Main results
- `OscillatingSystem.isStationary_iff`: stationary action ↔ `M q̈ + K q = 0`
- `OscillatingSystem.hamiltonian_apply`: `H = ½ p(M⁻¹ p) + ½ K(q, q)`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §23
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Lagrangian
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Oscillations

/-- A system near equilibrium, with mass matrix `M` and stiffness matrix `K`. -/
structure OscillatingSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The mass matrix: the kinetic energy is `½ M(v, v)`. -/
  mass : E →L[ℝ] StrongDual ℝ E
  mass_symm : ∀ v w, mass v w = mass w v
  mass_pos : ∀ v, v ≠ 0 → 0 < mass v v
  /-- The stiffness matrix: the potential energy is `½ K(q, q)`. -/
  stiffness : E →L[ℝ] StrongDual ℝ E
  stiffness_symm : ∀ v w, stiffness v w = stiffness w v

namespace OscillatingSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : OscillatingSystem E)

/-- The potential energy `½ K(q, q)`. -/
noncomputable def potential (q : E) : ℝ := S.stiffness q q / 2

theorem contDiff_potential : ContDiff ℝ 2 S.potential :=
  (S.stiffness.contDiff.clm_apply contDiff_id).div_const 2

/-- `dV = K q`. -/
theorem fderiv_potential (q : E) : fderiv ℝ S.potential q = S.stiffness q := by
  have h := ((S.stiffness.hasFDerivAt (x := q)).clm_apply (hasFDerivAt_id q)).mul_const (2 : ℝ)⁻¹
  refine h.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [S.stiffness_symm w q]
  ring

/-- The Lagrangian `L = ½ M(q̇, q̇) - ½ K(q, q)`. -/
noncomputable def lagrangian : Lagrangian E :=
  massLagrangian S.mass S.potential Set.univ isOpen_univ S.contDiff_potential.contDiffOn

/-- The curve `q` is `C²` and solves the **equation of motion** `M q̈ + K q = 0`. -/
structure IsSolution (q : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 q
  equation : ∀ t, S.mass (deriv (deriv q) t) + S.stiffness (q t) = 0

/-- The Euler–Lagrange equation of `L = T - V` is `M q̈ + K q = 0`. -/
theorem solvesEulerLagrange_iff (q : ℝ → E) :
    SolvesEulerLagrange S.lagrangian q ↔ S.IsSolution q := by
  have hmom : ∀ s x v, S.lagrangian.momentum s x v = S.mass v := fun s x v =>
    momentum_massLagrangian S.mass_symm s x v
  have hforce : ∀ t x v, S.lagrangian.force t x v = -S.stiffness x := fun t x v => by
    rw [lagrangian, force_massLagrangian, S.fderiv_potential]
  have hd : ContDiff ℝ 2 q → ∀ t, HasDerivAt
      (fun s => S.lagrangian.momentum s (q s) (deriv q s)) (S.mass (deriv (deriv q) t)) t := by
    intro hq t
    have hv : ContDiff ℝ 1 (deriv q) := hq.deriv'
    simp only [hmom]
    exact S.mass.hasFDerivAt.comp_hasDerivAt t ((hv.differentiable one_ne_zero) t).hasDerivAt
  constructor
  · intro h
    refine ⟨h.contDiff, fun t => ?_⟩
    have := (hd h.contDiff t).unique (h.equation t)
    rw [this, hforce, neg_add_cancel]
  · intro h
    refine ⟨h.contDiff, fun _ => Set.mem_univ _, fun t => ?_⟩
    rw [hforce, ← eq_neg_of_add_eq_zero_left (h.equation t)]
    exact hd h.contDiff t

/-- **Stationary action ↔ `M q̈ + K q = 0`**. -/
theorem isStationary_iff (q : ℝ → E) : IsStationary S.lagrangian q ↔ S.IsSolution q := by
  rw [isStationary_iff_solvesEulerLagrange, S.solvesEulerLagrange_iff]

/-- A positive definite mass matrix is invertible. -/
noncomputable def massEquiv [FiniteDimensional ℝ E] : E ≃L[ℝ] StrongDual ℝ E :=
  (LinearEquiv.ofInjectiveOfFinrankEq (S.mass : E →ₗ[ℝ] StrongDual ℝ E) (by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hne
      have h0 : S.mass v = 0 := hv
      exact (S.mass_pos v hne).ne' (by rw [h0, _root_.zero_apply]))
    (by
      rw [← LinearEquiv.finrank_eq
        (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ E)]
      exact Subspace.dual_finrank_eq.symm)).toContinuousLinearEquiv

/-- The Legendre transform of `L = T - V`. -/
noncomputable def inverseMomentum [FiniteDimensional ℝ E] : S.lagrangian.InverseMomentum :=
  massInverseMomentum (V := S.potential) (U := Set.univ) (hU := isOpen_univ)
    (hV := S.contDiff_potential.contDiffOn) S.massEquiv S.mass_symm

/-- `H = T + V = ½ p(M⁻¹ p) + ½ K(q, q)`. -/
theorem hamiltonian_apply [FiniteDimensional ℝ E] (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    S.inverseMomentum.hamiltonian.toFun t q p
      = p (S.massEquiv.symm p) / 2 + S.stiffness q q / 2 :=
  hamiltonian_mass (U := Set.univ) (hU := isOpen_univ) (hV := S.contDiff_potential.contDiffOn)
    S.massEquiv S.mass_symm t q p

end OscillatingSystem

end PhysicsMath.ClassicalMechanics.Oscillations
