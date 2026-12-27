module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.ClassicalMechanics.Galilean.FreeParticle
public import PhysicsMath.ClassicalMechanics.Lagrangian.Examples.FreeParticle

/-!
# Newton's first law from Galilean symmetry and stationary action

The symmetries of a free particle force its Lagrangian to be `a‖v‖² + b` (`FreeParticle.lean`).
Here this function is used as a Lagrangian: if `a ≠ 0`, the stationary paths of its action are
exactly the uniform motions `x(t) = x₀ + t v₀`.

The condition `a ≠ 0` does not follow from the symmetries: with `a = 0` the Lagrangian is constant
and does not determine the motion. The sign of `a`, the sign of the mass, does not matter for which
paths are stationary.

## Physical assumptions
- The symmetries of a free particle, `IsFreeParticle` (from `Galilean/Postulates.lean`).
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Main results
- `IsFreeParticle.lagrangian`: a free-particle function `L` as a `Lagrangian`
- `IsFreeParticle.isStationary_iff_uniform`: **Newton's first law**
- `IsFreeParticle.isStationary_iff_natural`: for `a > 0` the stationary paths are those of the
  Newtonian free particle of mass `m = 2a`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §3, §4
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Galilean

open Lagrangian Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : ℝ → E → E → ℝ} {a b : ℝ} {x : ℝ → E}

/-- The Lagrangian of a free particle: a function with its symmetries is smooth
(`IsFreeParticle.contDiff`), so it is a `Lagrangian` on all times, positions and velocities. -/
def IsFreeParticle.lagrangian (hL : IsFreeParticle L) : Lagrangian E :=
  .ofContDiff L hL.contDiff

/-- A `C²` path without acceleration is a uniform motion. -/
private theorem exists_uniform (hx : ContDiff ℝ 2 x) (hacc : ∀ t, deriv (deriv x) t = 0) :
    ∃ x₀ v₀ : E, x = fun t => x₀ + t • v₀ := by
  have hvel (t : ℝ) : deriv x t = deriv x 0 :=
    is_const_of_deriv_eq_zero hx.differentiable_deriv_two hacc t 0
  refine ⟨x 0, deriv x 0, funext fun t => ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun s => x s - s • deriv x 0) 0 s := by
    have := ((hx.differentiable two_ne_zero s).hasDerivAt).sub
      ((hasDerivAt_id s).smul_const (deriv x 0))
    rwa [one_smul, hvel s, sub_self] at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [zero_smul, sub_zero] at this
  exact sub_eq_iff_eq_add.1 this

/-- **Newton's first law**: if the Lagrangian of a free particle is `a‖v‖² + b` with `a ≠ 0`, its
stationary paths are exactly the uniform motions `x(t) = x₀ + t v₀`. -/
theorem IsFreeParticle.isStationary_iff_uniform (hL : IsFreeParticle L) (ha : a ≠ 0)
    (h : ∀ t y v, L t y v = a * ‖v‖ ^ 2 + b) :
    IsStationary hL.lagrangian x ↔ ∃ x₀ v₀ : E, x = fun t => x₀ + t • v₀ := by
  have hmom (t : ℝ) (y v : E) : hL.lagrangian.momentum t y v = (2 * a) • innerSL ℝ v := by
    have hd := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul a).add_const b).fderiv
    change fderiv ℝ (fun w => L t y w) v = _
    simp only [h]
    rw [hd, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_ofNat, mul_comm]
  have hforce (t : ℝ) (y v : E) : hL.lagrangian.force t y v = 0 := by
    change fderiv ℝ (fun z => L t z v) y = 0
    simp only [h]
    exact fderiv_const_apply _
  -- the momentum `2a v` along a `C²` path
  have hpath (hx : ContDiff ℝ 2 x) (t : ℝ) :
      HasDerivAt (fun s => hL.lagrangian.momentum s (x s) (deriv x s))
        ((2 * a) • innerSL ℝ (deriv (deriv x) t)) t := by
    simp only [hmom]
    exact ((innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t
      (hx.differentiable_deriv_two t).hasDerivAt).const_smul (2 * a)
  rw [isStationary_iff_solvesEulerLagrange]
  constructor
  · intro hx
    have hacc (t : ℝ) : deriv (deriv x) t = 0 := by
      have heq := (hpath hx.contDiff t).unique (hx.equation t)
      rw [hforce] at heq
      have h0 := DFunLike.congr_fun heq (deriv (deriv x) t)
      rw [smul_apply, innerSL_apply_apply, zero_apply, smul_eq_mul] at h0
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (mul_ne_zero two_ne_zero ha))
    exact exists_uniform hx.contDiff hacc
  · rintro ⟨x₀, v₀, rfl⟩
    have hx : ContDiff ℝ 2 fun t : ℝ => x₀ + t • v₀ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hderiv : deriv (fun t : ℝ => x₀ + t • v₀) = fun _ => v₀ := funext fun t => by
      simpa using (((hasDerivAt_id t).smul_const v₀).const_add x₀).deriv
    refine ⟨hx, fun _ => Set.mem_univ _, fun t => ?_⟩
    simp only [hforce, hmom, hderiv]
    exact hasDerivAt_const t _

/-- For `a > 0`, the free-particle Lagrangian `a‖v‖² + b` has the same stationary paths as the
natural Lagrangian `m‖v‖²/2` of the free particle of mass `m = 2a`. -/
theorem IsFreeParticle.isStationary_iff_natural [CompleteSpace E] (hL : IsFreeParticle L)
    (ha : 0 < a) (h : ∀ t y v, L t y v = a * ‖v‖ ^ 2 + b) :
    IsStationary hL.lagrangian x ↔
      IsStationary (natural (freeParticle E (2 * a) (mul_pos two_pos ha)) contDiffOn_const) x := by
  rw [hL.isStationary_iff_uniform ha.ne' h]
  constructor
  · rintro ⟨x₀, v₀, rfl⟩
    exact isStationary_freeMotion (2 * a) (mul_pos two_pos ha) x₀ v₀
  · intro hx
    -- every motion of a force-free particle is uniform
    have hsol := (solvesEulerLagrange_natural_iff _ _ x).1 hx.solvesEulerLagrange
    have hacc (t : ℝ) : deriv (deriv x) t = 0 := by
      have h2 := hsol.2.2 t
      have hF : (freeParticle E (2 * a) (mul_pos two_pos ha)).force (x t) = 0 := by
        simp [ConservativeSystem.force, freeParticle, ConservativeSystem.ofDifferentiable]
      rw [hF] at h2
      exact (smul_eq_zero.1 h2).resolve_left (mul_pos two_pos ha).ne'
    exact exists_uniform hsol.1 hacc

end PhysicsMath.ClassicalMechanics.Galilean
