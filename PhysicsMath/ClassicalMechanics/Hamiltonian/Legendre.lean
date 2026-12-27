module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Basic
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy

/-!
# The Legendre transformation

If the momentum map `v ↦ p = ∂L/∂v` of a Lagrangian is invertible, with a continuously
differentiable inverse `v(t, q, p)`, then `H(t, q, p) = p(v) - L(t, q, v)` is a Hamiltonian, and
Hamilton's equations for `H` are equivalent to the Euler–Lagrange equation of `L`. Hence they
follow from the principle of stationary action. No new physical assumption is used.

What is needed of the momentum map is stated in `Lagrangian.InverseMomentum`: the map
`(t, q, v) ↦ (t, q, ∂L/∂v)` is a bijection from the domain of `L` onto an open set, and its inverse
is `C¹` there. `C¹` is what makes `H` twice continuously differentiable, as a `Hamiltonian` has to
be. `Hamiltonian/NaturalLagrangian.lean` shows that natural Lagrangians satisfy this.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Not covered
Degenerate Lagrangians, whose momentum map is not invertible (constraints, gauge theories).

## Main results
- `InverseMomentum.hamiltonian`: the Legendre transform
- `InverseMomentum.positionDeriv_eq`, `InverseMomentum.momentumDeriv_apply`:
  `∂H/∂q = -∂L/∂q` and `∂H/∂p = v`
- `InverseMomentum.solvesHamilton_iff`: Hamilton's equations ↔ Euler–Lagrange equation and
  `p = ∂L/∂v`
- `InverseMomentum.isStationary_iff_solvesHamilton`: stationary action ↔ Hamilton's equations
- `InverseMomentum.hamiltonian_momentum`: on the momentum of a velocity, `H` is the energy
  function

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §40
-/

@[expose] public section

open scoped ContDiff Topology

namespace PhysicsMath.ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuously differentiable inverse `v(t, q, p)` of the momentum map `v ↦ ∂L/∂v`. -/
structure Lagrangian.InverseMomentum (L : Lagrangian E) where
  /-- The velocity `v(t, q, p)` of the state with momentum `p`. -/
  velocity : ℝ → E → StrongDual ℝ E → E
  /-- The states `(t, q, p)` that are reached. -/
  domain : Set (ℝ × E × StrongDual ℝ E)
  isOpen_domain : IsOpen domain
  momentum_mem : ∀ t q v, (t, q, v) ∈ L.domain → (t, q, L.momentum t q v) ∈ domain
  velocity_mem : ∀ t q p, (t, q, p) ∈ domain → (t, q, velocity t q p) ∈ L.domain
  velocity_momentum : ∀ t q v, (t, q, v) ∈ L.domain → velocity t q (L.momentum t q v) = v
  momentum_velocity : ∀ t q p, (t, q, p) ∈ domain → L.momentum t q (velocity t q p) = p
  contDiffOn : ContDiffOn ℝ 1
    (fun z : ℝ × E × StrongDual ℝ E => velocity z.1 z.2.1 z.2.2) domain

namespace Lagrangian.InverseMomentum

variable {L : Lagrangian E} (I : L.InverseMomentum)

/-- The derivative of `p(v(t, q, p)) - L(t, q, v(t, q, p))`: the terms with the derivative of `v`
cancel, because `p = ∂L/∂v`. -/
private theorem hasFDerivAt_legendre {z : ℝ × E × StrongDual ℝ E} (hz : z ∈ I.domain) :
    HasFDerivAt (fun z : ℝ × E × StrongDual ℝ E => z.2.2 (I.velocity z.1 z.2.1 z.2.2)
        - L.toFun z.1 z.2.1 (I.velocity z.1 z.2.1 z.2.2))
      ((ContinuousLinearMap.apply ℝ ℝ (I.velocity z.1 z.2.1 z.2.2)).comp
          ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
            (ContinuousLinearMap.snd ℝ ℝ (E × StrongDual ℝ E)))
        - (fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
            (z.1, z.2.1, I.velocity z.1 z.2.1 z.2.2)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap
            ((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod 0))) z := by
  have hv : HasFDerivAt (fun z : ℝ × E × StrongDual ℝ E => I.velocity z.1 z.2.1 z.2.2)
      (fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => I.velocity z.1 z.2.1 z.2.2) z) z :=
    ((I.contDiffOn.contDiffAt (I.isOpen_domain.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt
  set Dv := fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => I.velocity z.1 z.2.1 z.2.2) z
  have hmem := I.velocity_mem _ _ _ hz
  have hL := ((L.contDiffAt hmem).differentiableAt two_ne_zero).hasFDerivAt
  have hp : HasFDerivAt (fun z : ℝ × E × StrongDual ℝ E => z.2.2)
      ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
        (ContinuousLinearMap.snd ℝ ℝ (E × StrongDual ℝ E))) z := hasFDerivAt_snd.snd
  have hLv := hL.comp z (hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.fst).prodMk hv))
  refine ((hp.clm_apply hv).sub hLv).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have hsplit : ((h.1, h.2.1, Dv h) : ℝ × E × E) = (h.1, h.2.1, 0) + (0, 0, Dv h) := by simp
  have hmom : fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
      (z.1, z.2.1, I.velocity z.1 z.2.1 z.2.2) (0, 0, Dv h) = z.2.2 (Dv h) := by
    have := DFunLike.congr_fun (L.momentum_eq_fderiv_comp hmem) (Dv h)
    rw [I.momentum_velocity _ _ _ hz] at this
    exact this.symm
  change z.2.2 (Dv h) + h.2.2 (I.velocity z.1 z.2.1 z.2.2)
      - fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
          (z.1, z.2.1, I.velocity z.1 z.2.1 z.2.2) (h.1, h.2.1, Dv h)
    = h.2.2 (I.velocity z.1 z.2.1 z.2.2)
      - fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
          (z.1, z.2.1, I.velocity z.1 z.2.1 z.2.2) (h.1, h.2.1, 0)
  rw [hsplit, map_add, hmom]
  ring

/-- The **Legendre transform** `H(t, q, p) = p(v) - L(t, q, v)` with `v = v(t, q, p)`. -/
noncomputable def hamiltonian : Hamiltonian E where
  toFun := fun t q p => p (I.velocity t q p) - L.toFun t q (I.velocity t q p)
  domain := I.domain
  isOpen_domain := I.isOpen_domain
  contDiffOn := by
    have key : (1 : ℕ∞ω) + 1 = 2 := one_add_one_eq_two
    rw [← key, contDiffOn_succ_iff_fderiv_of_isOpen I.isOpen_domain]
    refine ⟨fun z hz => (I.hasFDerivAt_legendre hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun z hz => (I.hasFDerivAt_legendre hz).fderiv
    have hdL : ContDiffOn ℝ 1
        (fderiv ℝ fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2) L.domain :=
      L.contDiffOn.fderiv_of_isOpen L.isOpen_domain (by norm_num)
    have hpath : ContDiffOn ℝ 1 (fun z : ℝ × E × StrongDual ℝ E =>
        (z.1, z.2.1, I.velocity z.1 z.2.1 z.2.2)) I.domain :=
      contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk I.contDiffOn)
    have happ : ContDiff ℝ 1
        ⇑(ContinuousLinearMap.apply ℝ ℝ : E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    refine ContDiffOn.sub ?_ ?_
    · exact (happ.comp_contDiffOn I.contDiffOn).clm_comp contDiffOn_const
    · exact (hdL.comp hpath fun z hz => I.velocity_mem _ _ _ hz).clm_comp contDiffOn_const

/-- `H(t, q, p) = p(v) - L(t, q, v)`. -/
theorem hamiltonian_toFun (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    I.hamiltonian.toFun t q p = p (I.velocity t q p) - L.toFun t q (I.velocity t q p) := rfl

/-- On the momentum of a velocity, the Hamiltonian is the energy function `p(v) - L`. -/
theorem hamiltonian_momentum {t : ℝ} {q v : E} (h : (t, q, v) ∈ L.domain) :
    I.hamiltonian.toFun t q (L.momentum t q v) = L.energyFunction t q v := by
  rw [hamiltonian_toFun, I.velocity_momentum t q v h]
  rfl

variable {t : ℝ} {q : E} {p : StrongDual ℝ E}

/-- `∂H/∂p = v`: the derivative with respect to the momentum is the velocity. -/
theorem momentumDeriv_apply (h : (t, q, p) ∈ I.domain) (π : StrongDual ℝ E) :
    I.hamiltonian.momentumDeriv t q p π = π (I.velocity t q p) := by
  rw [I.hamiltonian.momentumDeriv_eq_fderiv_comp h]
  change fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => z.2.2 (I.velocity z.1 z.2.1 z.2.2)
      - L.toFun z.1 z.2.1 (I.velocity z.1 z.2.1 z.2.2)) (t, q, p) (0, 0, π) = _
  rw [(I.hasFDerivAt_legendre h).fderiv]
  change π (I.velocity t q p) - fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
    (t, q, I.velocity t q p) (0, 0, 0) = _
  rw [show ((0, 0, 0) : ℝ × E × E) = 0 from rfl, map_zero, sub_zero]

/-- `∂H/∂q = -∂L/∂q`. -/
theorem positionDeriv_eq (h : (t, q, p) ∈ I.domain) :
    I.hamiltonian.positionDeriv t q p = -L.force t q (I.velocity t q p) := by
  ext η
  rw [I.hamiltonian.positionDeriv_eq_fderiv_comp h]
  change fderiv ℝ (fun z : ℝ × E × StrongDual ℝ E => z.2.2 (I.velocity z.1 z.2.1 z.2.2)
      - L.toFun z.1 z.2.1 (I.velocity z.1 z.2.1 z.2.2)) (t, q, p) (0, η, 0) = _
  rw [(I.hasFDerivAt_legendre h).fderiv, _root_.neg_apply,
    L.force_eq_fderiv_comp (I.velocity_mem _ _ _ h)]
  change (0 : StrongDual ℝ E) (I.velocity t q p)
      - fderiv ℝ (fun w : ℝ × E × E => L.toFun w.1 w.2.1 w.2.2)
        (t, q, I.velocity t q p) (0, η, 0) = _
  rw [_root_.zero_apply, zero_sub]
  rfl

/-- **Hamilton's equations are the Euler–Lagrange equation**: `(q, p)` solves Hamilton's equations
for the Legendre transform of `L` if and only if `q` solves the Euler–Lagrange equation of `L` and
`p` is its momentum `∂L/∂v`. -/
theorem solvesHamilton_iff (x : ℝ → E) (p : ℝ → StrongDual ℝ E) :
    SolvesHamilton I.hamiltonian x p ↔
      SolvesEulerLagrange L x ∧ p = fun t => L.momentum t (x t) (deriv x t) := by
  constructor
  · intro h
    have hmem : ∀ t, (t, x t, p t) ∈ I.domain := h.mem_domain
    have hvel : deriv x = fun t => I.velocity t (x t) (p t) := by
      funext t
      refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun π => ?_
      rw [← h.velocity_eq t π, I.momentumDeriv_apply (hmem t)]
    have hLmem : ∀ t, (t, x t, deriv x t) ∈ L.domain := fun t => by
      rw [congrFun hvel t]
      exact I.velocity_mem _ _ _ (hmem t)
    have hp : p = fun t => L.momentum t (x t) (deriv x t) := by
      funext t
      rw [congrFun hvel t, I.momentum_velocity _ _ _ (hmem t)]
    have hpd : Differentiable ℝ p := fun t => (h.hasDerivAt_momentum t).differentiableAt
    have hpath : ∀ n : ℕ∞ω, ContDiff ℝ n x → ContDiff ℝ n p →
        ContDiff ℝ n (fun t => (t, x t, p t)) :=
      fun n hx hp => contDiff_id.prodMk (hx.prodMk hp)
    have hx0 : ContDiff ℝ 0 (deriv x) := by
      rw [hvel]
      exact (I.contDiffOn.of_le zero_le_one).comp_contDiff
        (hpath 0 (contDiff_zero.2 h.differentiable_position.continuous)
          (contDiff_zero.2 hpd.continuous)) hmem
    have hx1 : ContDiff ℝ 1 x :=
      contDiff_one_iff_deriv.2 ⟨h.differentiable_position, contDiff_zero.1 hx0⟩
    have hdp : deriv p = fun t => -I.hamiltonian.positionDeriv t (x t) (p t) :=
      funext fun t => (h.hasDerivAt_momentum t).deriv
    have hp1 : ContDiff ℝ 1 p := by
      refine contDiff_one_iff_deriv.2 ⟨hpd, ?_⟩
      rw [hdp]
      simp only [fun t => I.hamiltonian.positionDeriv_eq_fderiv_comp (h.mem_domain t)]
      have hdH := I.hamiltonian.contDiffOn.continuousOn_fderiv_of_isOpen
        I.hamiltonian.isOpen_domain (by norm_num)
      exact ((hdH.comp_continuous
        (hpath 0 (contDiff_zero.2 h.differentiable_position.continuous)
          (contDiff_zero.2 hpd.continuous)).continuous h.mem_domain).clm_comp
        continuous_const).neg
    have hx2 : ContDiff ℝ 2 x := by
      have key : (1 : ℕ∞ω) + 1 = 2 := one_add_one_eq_two
      rw [← key, contDiff_succ_iff_deriv]
      refine ⟨h.differentiable_position, by simp, ?_⟩
      rw [hvel]
      exact I.contDiffOn.comp_contDiff (hpath 1 hx1 hp1) hmem
    refine ⟨⟨hx2, hLmem, fun t => ?_⟩, hp⟩
    have := h.hasDerivAt_momentum t
    rw [I.positionDeriv_eq (hmem t), neg_neg, ← congrFun hvel t] at this
    rwa [hp] at this
  · rintro ⟨h, rfl⟩
    have hmem : ∀ t, (t, x t, L.momentum t (x t) (deriv x t)) ∈ I.domain :=
      fun t => I.momentum_mem _ _ _ (h.mem_domain t)
    have hvel : ∀ t, I.velocity t (x t) (L.momentum t (x t) (deriv x t)) = deriv x t :=
      fun t => I.velocity_momentum _ _ _ (h.mem_domain t)
    refine ⟨hmem, h.contDiff.differentiable two_ne_zero, fun t π => ?_, fun t => ?_⟩
    · rw [I.momentumDeriv_apply (hmem t), hvel]
    · rw [I.positionDeriv_eq (hmem t), neg_neg, hvel]
      exact h.equation t

/-- A solution of the Euler–Lagrange equation, with its momentum, solves Hamilton's equations. -/
theorem solvesHamilton_momentum {x : ℝ → E} (h : SolvesEulerLagrange L x) :
    SolvesHamilton I.hamiltonian x fun t => L.momentum t (x t) (deriv x t) :=
  (I.solvesHamilton_iff _ _).2 ⟨h, rfl⟩

/-- **Stationary action ↔ Hamilton's equations**: the path `x` makes the action of `L` stationary
if and only if `x` with its momentum solves Hamilton's equations. -/
theorem isStationary_iff_solvesHamilton (x : ℝ → E) :
    Lagrangian.IsStationary L x ↔
      SolvesHamilton I.hamiltonian x fun t => L.momentum t (x t) (deriv x t) := by
  rw [Lagrangian.isStationary_iff_solvesEulerLagrange, I.solvesHamilton_iff]
  simp

end Lagrangian.InverseMomentum

end PhysicsMath.ClassicalMechanics
