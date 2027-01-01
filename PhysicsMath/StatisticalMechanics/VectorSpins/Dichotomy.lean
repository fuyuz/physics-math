module

public import PhysicsMath.Mathematics.UnitSphereUniform
public import PhysicsMath.StatisticalMechanics.VectorSpins.LowDimensions

/-!
# The dimension decides whether a continuous symmetry can be broken

Plane rotators, Heisenberg spins and in general spins with `N ≥ 2` components, uniformly
distributed on the unit sphere a priori, on the torus `(ℤ/L)^d` with nearest neighbour coupling:

* `d ≥ 3`: for `β > N` they order, `⟨‖M‖²⟩ ≥ 1 - N/β > 0` for every even `L`;
* `d = 1, 2`: at every temperature `⟨‖M‖²⟩ → 0` for `L → ∞`.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`): the state is the canonical
  density `exp (-β H) / Z`.

The energy of nearest neighbours and the uniform measure of the orientations of one spin are an
input that describes the system.

## Main results
- `order_in_three_dimensions_none_in_two`: the two statements together
- `le_torusMean_norm_sq_magnetization_sphere`: order for every `N ≥ 1`, Ising spins included

## Not covered
The quantum case (Dyson, Lieb and Simon), the infinite-volume states, the absence of order at high
temperature in `d ≥ 3`, and the critical temperature.

## References
- J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Commun. Math. Phys. **50**, 79 (1976)
- O. A. McBryan, T. Spencer, *On the decay of correlations in SO(n)-symmetric ferromagnets*, Commun.
  Math. Phys. **53**, 299 (1977)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.Mathematics

variable {N : ℕ} {β : ℝ}

/-- The uniform measure of the sphere is invariant under the orthogonal maps. -/
theorem isRotationInvariant_unitSphereMeasure :
    IsRotationInvariant (unitSphereMeasure N) :=
  measurePreserving_unitSphereMeasure N

/-- **Order in three dimensions and more** for spins uniformly distributed on the sphere, for
every number `N ≥ 1` of components. -/
theorem le_torusMean_norm_sq_magnetization_sphere [NeZero N] {d L : ℕ} [NeZero L] (hd : 3 ≤ d)
    (hL : Even L) (hβ : 0 < β) :
    1 - N / β ≤ torusMean (unitSphereMeasure N) β
      (fun φ : PhysicsMath.CondensedMatter.LatticeVibrations.Site d L → Spin N =>
        ‖magnetization φ‖ ^ 2) := by
  have : NeZero (unitSphereMeasure N) := ⟨unitSphereMeasure_ne_zero N⟩
  exact le_torusMean_norm_sq_magnetization hd hL (ae_norm_unitSphereMeasure N) hβ

/-- **A continuous symmetry is broken in three dimensions and more, and never in one or two**:
for spins with `N ≥ 2` components, uniformly distributed on the sphere a priori. -/
theorem order_in_three_dimensions_none_in_two (hN : 2 ≤ N) :
    (∀ (d : ℕ), 3 ≤ d → ∀ β : ℝ, (N : ℝ) < β → ∃ m : ℝ, 0 < m ∧ ∀ (L : ℕ) [NeZero L], Even L →
      m ≤ torusMean (unitSphereMeasure N) β
        (fun φ : PhysicsMath.CondensedMatter.LatticeVibrations.Site d L → Spin N =>
          ‖magnetization φ‖ ^ 2))
    ∧ ∀ (d : ℕ), 1 ≤ d → d ≤ 2 → ∀ β : ℝ, 0 < β → ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        torusMean (unitSphereMeasure N) β
          (fun φ : PhysicsMath.CondensedMatter.LatticeVibrations.Site d L → Spin N =>
            ‖magnetization φ‖ ^ 2) < ε := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (unitSphereMeasure N) := ⟨unitSphereMeasure_ne_zero N⟩
  refine ⟨fun d hd β hβ => ?_, fun d hd1 hd β hβ ε hε => ?_⟩
  · have hβ0 : 0 < β := (Nat.cast_nonneg N).trans_lt hβ
    exact ⟨1 - N / β, sub_pos.2 ((div_lt_one hβ0).2 hβ), fun L _ hL =>
      le_torusMean_norm_sq_magnetization_sphere hd hL hβ0⟩
  · exact exists_torusMean_norm_sq_magnetization_lt hd1 hd hN
      isRotationInvariant_unitSphereMeasure (ae_norm_unitSphereMeasure N) hβ hε

end PhysicsMath.StatisticalMechanics.VectorSpins
