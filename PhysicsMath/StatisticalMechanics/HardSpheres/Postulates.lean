module

public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Instances.Real.Lemmas
public import PhysicsMath.Mathematics.SphereThree

/-!
# Postulates of the gas of hard spheres

## Physical assumptions
`N` equal spheres of diameter `ε` and mass `1` move in the whole three-dimensional space
(`IsHardSphereMotion`). The position `x t i` is the centre of the sphere `i`.

- Two spheres never overlap: `|x_i - x_j| ≥ ε`.
- The velocities are constant between contacts: before and after every time all spheres move on
  straight lines for a while. A sphere without contact keeps its velocity. This **excludes motions
  whose collisions accumulate** at some time; that almost every initial state has a motion without
  such an accumulation is part of Alexander's theorem.
- At a contact of **exactly two** spheres, which touch no other sphere, the momentum transferred
  to one is opposite to that transferred to the other (Newton's third law) and along the line of
  the centres (the spheres are smooth), the kinetic energy of the pair is conserved, and the two
  do not approach each other afterwards.
- At every time the total momentum and the total kinetic energy are conserved. At the end `T` of
  the interval, two spheres in contact do not approach each other; at earlier times this is a
  theorem (`IsHardSphereMotion.leaves`), because the spheres move on for a while without
  overlapping. At a contact of **three or more** spheres nothing
  else is required: such a motion need not be unique. Several separate pairs may collide at the
  same time. As long as all contacts are contacts of two, the conservation of the totals follows
  from the other postulates; it is assumed for the contacts of three or more.

That the centres move continuously is a theorem (`IsHardSphereMotion.continuousOn`), because they
move on straight lines before and after every time. The law of the collision
`v_i' = v_i - ((v_i - v_j)·n) n` is a theorem (`IsHardSphereMotion.collision`), and so is the fact
that almost every initial state has a unique motion (`Alexander.lean`).

## Not covered
- Unequal masses or diameters.
- Rotation of the spheres, friction between their surfaces.
- Inelastic collisions.
- Walls and external forces.
- Bounds on the total number of collisions (Burago, Ferleger and Kononenko).
- Infinitely many spheres (Alexander).
- The Boltzmann–Grad limit (Lanford's theorem).

## References
- R. K. Alexander, *Time evolution for infinitely many hard spheres*, Commun. Math. Phys. **49**
  (1976) 217
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- D. Burago, S. Ferleger, A. Kononenko, *Uniform estimates on the number of collisions in
  semi-dispersing billiards*, Ann. of Math. **147** (1998) 695
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ}

/-- The spheres `i` and `j` with the diameter `ε` and the centres `x` touch each other. -/
def InContact (ε : ℝ) (x : Fin N → Space3) (i j : Fin N) : Prop :=
  i ≠ j ∧ radiusSq (x i - x j) = ε ^ 2

/-- The spheres `i` and `j` touch each other and no other sphere. -/
def IsBinaryContact (ε : ℝ) (x : Fin N → Space3) (i j : Fin N) : Prop :=
  InContact ε x i j ∧ ∀ k, k ≠ i → k ≠ j → ¬InContact ε x i k ∧ ¬InContact ε x j k

/-- `w` are the velocities with which the spheres arrive at the time `t`: shortly before `t` they
move on straight lines with the velocities `w`. -/
def IsIncomingVelocity (x v : ℝ → Fin N → Space3) (t : ℝ) (w : Fin N → Space3) : Prop :=
  ∀ᶠ s in 𝓝[<] t, v s = w ∧ x s = x t + (s - t) • w

/-- **The motion of `N` hard spheres** of diameter `ε` and mass `1` during the times
`0 ≤ t ≤ T`. The velocities `v t` at a collision are those after it. -/
structure IsHardSphereMotion (ε T : ℝ) (x v : ℝ → Fin N → Space3) : Prop where
  /-- The spheres do not overlap. -/
  outside : ∀ t ∈ Icc 0 T, ∀ i j, i ≠ j → ε ^ 2 ≤ radiusSq (x t i - x t j)
  /-- After every time all spheres move freely for a while. -/
  free_after : ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[≥] t, v s = v t ∧ x s = x t + (s - t) • v t
  /-- Before every time all spheres move freely for a while. -/
  free_before : ∀ t ∈ Ioc 0 T, ∃ w, IsIncomingVelocity x v t w
  /-- A sphere without contact keeps its velocity. -/
  velocity_of_no_contact : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → ∀ i,
    (∀ j, ¬InContact ε (x t) i j) → v t i = w i
  /-- At a contact of two spheres the momentum transferred to one is opposite to that transferred
  to the other, and along the line of the centres. -/
  momentum_transfer : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → ∀ i j,
    IsBinaryContact ε (x t) i j →
    ∃ κ : ℝ, v t i - w i = κ • (x t i - x t j) ∧ v t j - w j = -(κ • (x t i - x t j))
  /-- A collision of two spheres conserves their kinetic energy. -/
  pair_energy : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → ∀ i j,
    IsBinaryContact ε (x t) i j →
    radiusSq (v t i) + radiusSq (v t j) = radiusSq (w i) + radiusSq (w j)
  /-- The total momentum is conserved. -/
  momentum : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w → ∑ i, v t i = ∑ i, w i
  /-- The total kinetic energy is conserved. -/
  energy : ∀ t ∈ Ioc 0 T, ∀ w, IsIncomingVelocity x v t w →
    ∑ i, radiusSq (v t i) = ∑ i, radiusSq (w i)
  /-- At the end of the interval the velocities are those after the collision: two spheres in
  contact do not approach each other. At earlier times this follows
  (`IsHardSphereMotion.leaves`). -/
  leaves_end : 0 < T → ∀ i j, InContact ε (x T) i j → 0 ≤ (x T i - x T j) ⬝ᵥ (v T i - v T j)

end PhysicsMath.StatisticalMechanics.HardSpheres
