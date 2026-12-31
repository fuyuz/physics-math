module

public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.Optics.Rays.Basic

/-!
# Fermat's principle in a medium with a varying index

The optical length `∫ n(r) |r'| dt` of a curve is stationary under all variations with fixed ends
exactly if the curve is a ray. It is the action of the Lagrangian `L(x, v) = n(x) |v|`, so that
the statement follows from the equation of Euler and Lagrange.

## Physical assumptions
**Fermat's principle** in the form of stationary optical length, for an isotropic medium with an
index `n` that is twice continuously differentiable on an open set. Stationary means that the
first derivative under variations vanishes; it need not be a minimum.

Not covered: whether a stationary path is a minimum.

## Main definitions
- `opticalLagrangian`: its action is the optical length

## Main results
- `isStationaryOn_iff_isRayOn`: Fermat's principle is equivalent to the ray equation

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics
  PhysicsMath.ClassicalMechanics.Lagrangian
open scoped RealInnerProductSpace Gradient Topology ContDiff

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : E → ℝ} {U : Set E} {s : Set ℝ} {r : ℝ → E}

/-- The Lagrangian `n(x)|v|`, whose action is the **optical length** `∫ n(r)|r'| dt`, on the open
set `U` and for velocities that do not vanish. -/
noncomputable def opticalLagrangian (n : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hn : ContDiffOn ℝ 2 n U) : Lagrangian E where
  toFun _ x v := n x * ‖v‖
  domain := {p | p.2.1 ∈ U ∧ p.2.2 ≠ 0}
  isOpen_domain := (hU.preimage (continuous_fst.comp continuous_snd)).inter
    (isOpen_ne.preimage (continuous_snd.comp continuous_snd))
  contDiffOn := by
    refine ContDiffOn.mul (hn.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun p hp => hp.1)
      fun p hp => ?_
    exact ((contDiff_snd.comp contDiff_snd).contDiffAt.norm ℝ hp.2).contDiffWithinAt

omit [CompleteSpace E] in
/-- The action of `opticalLagrangian` is the optical length. -/
theorem action_opticalLagrangian (hU : IsOpen U) (hn : ContDiffOn ℝ 2 n U) (a b : ℝ) (r : ℝ → E) :
    (opticalLagrangian n U hU hn).action a b r = ∫ t in a..b, n (r t) * ‖deriv r t‖ := rfl

theorem momentum_opticalLagrangian (hU : IsOpen U) (hn : ContDiffOn ℝ 2 n U) (t : ℝ) (x : E)
    {v : E} (hv : v ≠ 0) :
    (opticalLagrangian n U hU hn).momentum t x v = rieszReal ((n x / ‖v‖) • v) := by
  have h : HasFDerivAt (fun w => n x * ‖w‖) (n x • ‖v‖⁻¹ • innerSL ℝ v) v :=
    (hasFDerivAt_norm_of_ne_zero hv).const_mul (n x)
  refine h.fderiv.trans ?_
  ext w
  simp only [smul_apply, coe_innerSL_apply, smul_eq_mul, rieszReal_apply, real_inner_smul_left]
  ring

theorem force_opticalLagrangian (hU : IsOpen U) (hn : ContDiffOn ℝ 2 n U) (t : ℝ) {x : E}
    (hx : x ∈ U) (v : E) :
    (opticalLagrangian n U hU hn).force t x v = rieszReal (‖v‖ • gradient n x) := by
  have h : HasFDerivAt (fun y => n y * ‖v‖) (‖v‖ • fderiv ℝ n x) x :=
    ((hn.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt.mul_const ‖v‖
  refine h.fderiv.trans ?_
  ext w
  simp only [smul_apply, smul_eq_mul, rieszReal_apply, real_inner_smul_left, inner_gradient]

/-- **Fermat's principle**: the optical length of a curve in `U` is stationary under all
variations with fixed ends exactly if the curve is a ray. -/
theorem isStationaryOn_iff_isRayOn (hU : IsOpen U) (hn : ContDiffOn ℝ 2 n U) :
    IsStationaryOn (opticalLagrangian n U hU hn) s r ↔ IsRayOn n s r ∧ ∀ t ∈ s, r t ∈ U := by
  rw [isStationaryOn_iff_solvesEulerLagrangeOn]
  have key : IsOpen s → (∀ t ∈ s, r t ∈ U ∧ deriv r t ≠ 0) → ∀ t ∈ s,
      (HasDerivAt (fun u => (opticalLagrangian n U hU hn).momentum u (r u) (deriv r u))
          ((opticalLagrangian n U hU hn).force t (r t) (deriv r t)) t
        ↔ HasDerivAt (fun u => (n (r u) / ‖deriv r u‖) • deriv r u)
          (‖deriv r t‖ • gradient n (r t)) t) := by
    intro hs h t ht
    have heq : (fun u => (opticalLagrangian n U hU hn).momentum u (r u) (deriv r u))
        =ᶠ[𝓝 t] fun u => rieszReal ((n (r u) / ‖deriv r u‖) • deriv r u) := by
      filter_upwards [hs.mem_nhds ht] with w hw
      exact momentum_opticalLagrangian hU hn w (r w) (h w hw).2
    rw [heq.hasDerivAt_iff, force_opticalLagrangian hU hn t (h t ht).1,
      hasDerivAt_rieszReal_iff]
  constructor
  · intro h
    have hm : ∀ t ∈ s, r t ∈ U ∧ deriv r t ≠ 0 := h.mem_domain
    exact ⟨⟨h.isOpen, h.contDiffOn, fun t ht => (hm t ht).2,
      fun t ht => (hn.contDiffAt (hU.mem_nhds (hm t ht).1)).differentiableAt two_ne_zero,
      fun t ht => (key h.isOpen hm t ht).1 (h.equation t ht)⟩, fun t ht => (hm t ht).1⟩
  · rintro ⟨h, hrU⟩
    have hm : ∀ t ∈ s, r t ∈ U ∧ deriv r t ≠ 0 := fun t ht => ⟨hrU t ht, h.deriv_ne_zero t ht⟩
    exact ⟨h.isOpen, h.contDiffOn, hm, fun t ht => (key h.isOpen hm t ht).2 (h.equation t ht)⟩

end PhysicsMath.Optics.Rays
