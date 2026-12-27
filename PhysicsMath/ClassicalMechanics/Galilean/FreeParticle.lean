module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import PhysicsMath.ClassicalMechanics.Galilean.Postulates

/-!
# The Lagrangian of a free particle

The Lagrangian of a free particle does not have to be postulated: the symmetries in
`Galilean/Postulates.lean` force `L = a‖v‖² + b` with constants `a`, `b`, and every such function
has these symmetries. The constant `b` does not affect the equations of motion. Writing
`a = m/2` *defines* the mass `m` of the particle.

This argument does **not** show that `m > 0`: the statement holds for every real `a`. The sign
needs another argument, namely that for short times the action of the actual motion is a minimum
and not only stationary.

No smoothness, not even continuity, of `L` is assumed. Galilean relativity says that
`L(v + u) - L(v)` is an affine function of `v`, so `L(u + v) - L(u) - L(v) + L(0)` is linear in
`v`; it is symmetric in `u` and `v`, hence bilinear. Isotropy under `v ↦ -v` then removes the
linear part of `L`.

## Main results
- `isFreeParticle_iff`: **the free-particle Lagrangian** is `a‖v‖² + b`
- `boost_sub_eq_fderiv`: under a boost `u`, `a‖v‖² + b` changes by the total time derivative of
  `boostBoundary a u`
- `IsFreeParticle.contDiff`: in particular, a free-particle Lagrangian is smooth

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

open Function
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Galilean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The function `K(t, x) = 2a⟪u, x⟫ + a‖u‖² t` whose total time derivative is the change of
`a‖v‖²` under the boost `v ↦ v + u`. For `a = m/2` it is `m⟪u, x⟫ + m‖u‖² t / 2`. -/
noncomputable def boostBoundary (a : ℝ) (u : E) (t : ℝ) (x : E) : ℝ :=
  2 * a * ⟪u, x⟫_ℝ + a * ‖u‖ ^ 2 * t

/-- `boostBoundary` is differentiable in `(t, x)`. -/
theorem differentiable_boostBoundary (a : ℝ) (u : E) :
    Differentiable ℝ (uncurry (boostBoundary a u)) :=
  (((innerSL ℝ u).differentiable.comp differentiable_snd).const_mul (2 * a)).add
    (differentiable_fst.const_mul (a * ‖u‖ ^ 2))

/-- Under the boost `v ↦ v + u`, the Lagrangian `a‖v‖² + b` changes by the total time derivative
of `boostBoundary a u`. -/
theorem boost_sub_eq_fderiv (a b : ℝ) (u : E) (t : ℝ) (x v : E) :
    (a * ‖v + u‖ ^ 2 + b) - (a * ‖v‖ ^ 2 + b)
      = fderiv ℝ (uncurry (boostBoundary a u)) (t, x) (1, v) := by
  have h : HasFDerivAt (uncurry (boostBoundary a u))
      ((2 * a) • (innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ E)
        + (a * ‖u‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ E) (t, x) :=
    ((((innerSL ℝ u).comp (ContinuousLinearMap.snd ℝ ℝ E)).hasFDerivAt).const_mul (2 * a)).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E)).const_mul (a * ‖u‖ ^ 2))
  rw [h.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_eq_mul]
  rw [norm_add_sq_real, real_inner_comm u v]
  ring

/-- Every Lagrangian `a‖v‖² + b` has the symmetries of a free particle, for any real `a`, `b`. -/
theorem isFreeParticle_norm_sq (a b : ℝ) :
    IsFreeParticle fun (_ : ℝ) (_ : E) (v : E) => a * ‖v‖ ^ 2 + b where
  homogeneous _ _ _ _ _ := rfl
  isotropic R _ _ v := by simp only [R.norm_map]
  galilean u :=
    ⟨boostBoundary a u, differentiable_boostBoundary a u, boost_sub_eq_fderiv a b u⟩

/-- An isotropic function of the velocity takes the same value on velocities of equal length:
a reflection maps one to the other. -/
private theorem eq_of_norm_eq {f : E → ℝ} (hf : ∀ (R : E ≃ₗᵢ[ℝ] E) v, f (R v) = f v)
    {v w : E} (h : ‖v‖ = ‖w‖) : f v = f w := by
  rw [← Submodule.reflection_sub h, hf]

/-- The symmetries of a free particle force its Lagrangian to be `a‖v‖² + b`. -/
theorem IsFreeParticle.exists_eq_norm_sq {L : ℝ → E → E → ℝ} (hL : IsFreeParticle L) :
    ∃ a b : ℝ, ∀ t x v, L t x v = a * ‖v‖ ^ 2 + b := by
  -- By homogeneity, `L` is a function `f` of the velocity alone.
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ, f = L 0 0 := ⟨_, rfl⟩
  have hLf : ∀ t x v, L t x v = f v := fun t x v => hf ▸ hL.homogeneous t 0 x 0 v
  have hiso : ∀ (R : E ≃ₗᵢ[ℝ] E) v, f (R v) = f v := fun R v => hf ▸ hL.isotropic R 0 0 v
  -- Galilean relativity at one point `(t, x)`: the second difference of `f` is linear in `v`.
  have hlin : ∀ u : E, ∃ ℓ : E →L[ℝ] ℝ, ∀ v, f (u + v) - f u - f v + f 0 = ℓ v := by
    intro u
    obtain ⟨K, -, hK⟩ := hL.galilean u
    obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℝ (uncurry K) (0, 0) := ⟨_, rfl⟩
    have h : ∀ v, f (v + u) - f v = D (1, 0) + D (0, v) := by
      intro v
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hD, ← hLf 0 0, ← hLf 0 0]
      exact hK 0 0 v
    refine ⟨D.comp (ContinuousLinearMap.inr ℝ ℝ E), fun v => ?_⟩
    have h0 := h 0
    rw [zero_add, Prod.mk_zero_zero, map_zero, add_zero] at h0
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, add_comm u v]
    linarith [h v]
  choose ℓ hℓ using hlin
  have hsymm : ∀ u v, ℓ u v = ℓ v u := fun u v => by
    rw [← hℓ, ← hℓ, add_comm u v]
    ring
  -- Isotropy under `v ↦ -v` removes the linear part.
  have hquad : ∀ v, f v = f 0 + ℓ v v / 2 := by
    intro v
    have heven : f (-v) = f v := hiso (LinearIsometryEquiv.neg ℝ) v
    have h := hℓ v (-v)
    rw [add_neg_cancel, heven, map_neg] at h
    linarith
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨0, f 0, fun t x v => ?_⟩
    rw [hLf, Subsingleton.elim v 0]
    ring
  -- Isotropy: `f v` is the value on the vector of the same length on a fixed line.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have he' : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  refine ⟨ℓ e e / 2 / ‖e‖ ^ 2, f 0, fun t x v => ?_⟩
  have hnorm : ‖v‖ = ‖(‖v‖ / ‖e‖) • e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ he']
  have hscale : ∀ c : ℝ, ℓ (c • e) (c • e) = c ^ 2 * ℓ e e := fun c => by
    rw [map_smul, hsymm, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hLf, eq_of_norm_eq hiso hnorm, hquad, hscale]
  ring

/-- **The free-particle Lagrangian**: `L(t, x, v)` has the symmetries of a free particle if and
only if `L = a‖v‖² + b` for constants `a`, `b`. The mass of the particle is `m = 2a`; its sign is
not determined by these symmetries. -/
theorem isFreeParticle_iff (L : ℝ → E → E → ℝ) :
    IsFreeParticle L ↔ ∃ a b : ℝ, ∀ t x v, L t x v = a * ‖v‖ ^ 2 + b := by
  refine ⟨IsFreeParticle.exists_eq_norm_sq, fun ⟨a, b, h⟩ => ?_⟩
  obtain rfl : L = fun _ _ v => a * ‖v‖ ^ 2 + b := by
    funext t x v
    exact h t x v
  exact isFreeParticle_norm_sq a b

/-- A free-particle Lagrangian is smooth in `(t, x, v)`, although this was not assumed. -/
theorem IsFreeParticle.contDiff {L : ℝ → E → E → ℝ} (hL : IsFreeParticle L) {n : ℕ∞} :
    ContDiff ℝ n fun p : ℝ × E × E => L p.1 p.2.1 p.2.2 := by
  obtain ⟨a, b, h⟩ := hL.exists_eq_norm_sq
  simp only [h]
  exact (contDiff_const.mul (contDiff_snd.snd.norm_sq ℝ)).add contDiff_const

end PhysicsMath.ClassicalMechanics.Galilean
