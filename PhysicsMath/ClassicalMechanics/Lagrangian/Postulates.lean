module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Basic

/-!
# Postulate: the principle of stationary action

This is the only physical postulate of Lagrangian mechanics: the paths realized in nature make the
action stationary under variations that vanish at the end points.

The action is taken between two times, so the principle makes sense on every open set `s` of times,
whether or not the motion can be described at other times: `IsStationaryOn L s x`. A body that falls
into the centre of a `-k/x` potential is an example (`Lagrangian/Examples/RadialFall.lean`).
`IsStationary L x` is the case where the motion lasts for all times, `s = univ`
(`isStationary_iff_isStationaryOn_univ`).

On the set `s` the path must be `C²` and in the domain of the Lagrangian. Its values outside `s` do
not matter (`IsStationaryOn.congr_path`). This is why `s` has to be open: then the velocity at a
time in `s` is determined by the positions at times in `s`. Variations are not restricted: on a
bounded time interval, every small enough variation of such a path stays in the domain, and only the
derivative at `ε = 0` enters (`eventually_variation_mem_domain`).

## Physical assumptions
- The principle of stationary action, stated as `IsStationaryOn`, with `IsStationary` as its special
  case for all times.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2
-/

@[expose] public section

open Set
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Principle of stationary action** on an open set `s` of times: during `s` the path `x` stays in
the domain of `L` and makes the action of `L` stationary. That is, on every time interval `[a, b]`
contained in `s` and for every smooth variation `η` vanishing at `a` and `b`, the derivative of
`ε ↦ S[x + ε η]` at `ε = 0` is zero. -/
structure IsStationaryOn (L : Lagrangian E) (s : Set ℝ) (x : ℝ → E) : Prop where
  /-- The set of times is open. -/
  isOpen : IsOpen s
  /-- During `s` the path is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 x s
  /-- At every time in `s` the state of the path is one that `L` describes. -/
  mem_domain : ∀ t ∈ s, (t, x t, deriv x t) ∈ L.domain
  stationary : ∀ a b : ℝ, a < b → Icc a b ⊆ s → ∀ η : ℝ → E, ContDiff ℝ ∞ η → η a = 0 → η b = 0 →
    HasDerivAt (fun ε : ℝ => L.action a b fun t => x t + ε • η t) 0 0

/-- **Principle of stationary action** for a motion that lasts for all times: the path `x` stays in
the domain of `L` and makes the action of `L` stationary. That is, on every time interval `[a, b]`
and for every smooth variation `η` vanishing at `a` and `b`, the derivative of `ε ↦ S[x + ε η]` at
`ε = 0` is zero. -/
structure IsStationary (L : Lagrangian E) (x : ℝ → E) : Prop where
  contDiff : ContDiff ℝ 2 x
  /-- At every time the state of the path is one that `L` describes. -/
  mem_domain : ∀ t, (t, x t, deriv x t) ∈ L.domain
  stationary : ∀ a b : ℝ, a < b → ∀ η : ℝ → E, ContDiff ℝ ∞ η → η a = 0 → η b = 0 →
    HasDerivAt (fun ε : ℝ => L.action a b fun t => x t + ε • η t) 0 0

variable {L : Lagrangian E} {x y : ℝ → E} {s u : Set ℝ}

/-- `IsStationary` is the principle of stationary action on all times. -/
theorem isStationary_iff_isStationaryOn_univ : IsStationary L x ↔ IsStationaryOn L univ x :=
  ⟨fun h => ⟨isOpen_univ, h.contDiff.contDiffOn, fun t _ => h.mem_domain t,
      fun a b hab _ => h.stationary a b hab⟩,
    fun h => ⟨contDiffOn_univ.1 h.contDiffOn, fun t => h.mem_domain t trivial,
      fun a b hab => h.stationary a b hab (subset_univ _)⟩⟩

/-- A path that is stationary on `s` is stationary on every smaller open set. -/
theorem IsStationaryOn.mono (hx : IsStationaryOn L s x) (hu : IsOpen u) (h : u ⊆ s) :
    IsStationaryOn L u x :=
  ⟨hu, hx.contDiffOn.mono h, fun t ht => hx.mem_domain t (h ht),
    fun a b hab hsub => hx.stationary a b hab (hsub.trans h)⟩

/-- The values of a path outside `s` do not matter for being stationary on `s`. -/
theorem IsStationaryOn.congr_path (hx : IsStationaryOn L s x) (h : EqOn x y s) :
    IsStationaryOn L s y := by
  refine ⟨hx.isOpen, hx.contDiffOn.congr h.symm, fun t ht => ?_, fun a b hab hsub η hη ha hb => ?_⟩
  · rw [← h ht, ← (h.eventuallyEq_of_mem (hx.isOpen.mem_nhds ht)).deriv_eq]
    exact hx.mem_domain t ht
  · have heq : (fun ε : ℝ => L.action a b fun t => y t + ε • η t)
        = fun ε => L.action a b fun t => x t + ε • η t := by
      funext ε
      refine L.action_congr hx.isOpen (by rwa [uIcc_of_le hab.le]) fun t ht => ?_
      simp only [h ht]
    rw [heq]
    exact hx.stationary a b hab hsub η hη ha hb

end PhysicsMath.ClassicalMechanics.Lagrangian
