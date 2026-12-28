module

public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.PhaseDiagram.PartitionFunction
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Representation
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Uniqueness

/-!
# The density inside a long chain with open ends

Take chains of `a + b + 1` sites and the site with `a` sites to its left and `b` to its right, and
let `a` and `b` become large. The mean occupation of this site tends to

- `α` in the **low density** phase (`α < β`, `α < 1/2`),
- `1 - β` in the **high density** phase (`β < α`, `β < 1/2`),
- `1/2` in the phase of **maximal current** (`α, β > 1/2`),
- `α + (1 - 2α) s` on the **coexistence line** `α = β < 1/2`, where `a / (a + b) → s`.

So as `β` passes `α < 1/2`, the density in the bulk jumps from `α` to `1 - α`: a phase transition
of first order in a one-dimensional system, caused by its ends. On the line itself the profile is
linear in the position, as for a sharp step from `α` to `1 - α` at a place that is uniformly
distributed; this interpretation is not proved here.

The sites are given by two families `a, b : ι → ℕ` along any filter, for instance all pairs along
`atTop ×ˢ atTop`.

## Physical assumptions
Those of `MatrixAnsatz.lean`.

## Main results
- `tendsto_density_low`, `tendsto_density_high`, `tendsto_density_max`,
  `tendsto_density_coexistence`

## Not covered
The profile within a finite distance of the ends and the lines between the maximal current and the
other phases. The correlations between sites.

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
- G. Schütz, E. Domany, *Phase transitions in an exactly soluble one-dimensional exclusion
  process*, J. Stat. Phys. **72**, 277 (1993)
- A. B. Kolomeisky, G. M. Schütz, E. B. Kolomeisky, J. P. Straley, *Phase diagram of
  one-dimensional driven lattice gases with open boundaries*, J. Phys. A **31**, 6911 (1998)
-/

@[expose] public section

open Filter
open scoped Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {α β s : ℝ} {ι : Type*} {l : Filter ι} {a b : ι → ℕ}
  {p : ∀ i, (Fin (a i + b i + 1) → Bool) → ℝ}

/-- The density of a stationary state is given by the sums of `BallotBulk.lean`. -/
private theorem density_eq_ballotBulk (hα : 0 < α) (hβ : 0 < β)
    (hp : ∀ i, IsDistribution (p i))
    (hstat : ∀ i, IsStationaryDistribution (tasepRates α β) (p i)) (i : ι) :
    density (p i) ⟨a i, by omega⟩ = ballotBulk α⁻¹ β⁻¹ (a i) (b i) := by
  rw [(bidiagonalAnsatz α β).eq_distribution hα hβ (hp i) (hstat i),
    (bidiagonalAnsatz α β).density_distribution hα hβ]

private theorem two_lt_inv (hα : 0 < α) (h : α < 1 / 2) : 2 < α⁻¹ := by
  rw [lt_inv_comm₀ two_pos hα, inv_eq_one_div]
  exact h

private theorem inv_lt_two (hα : 1 / 2 < α) : α⁻¹ < 2 := by
  rw [inv_lt_comm₀ (lt_trans (by norm_num) hα) two_pos, inv_eq_one_div]
  exact hα

/-- **Low density**: far from the exit the density is `α`. -/
theorem tendsto_density_low (hα : 0 < α) (hαβ : α < β) (h : α < 1 / 2)
    (hp : ∀ i, IsDistribution (p i))
    (hstat : ∀ i, IsStationaryDistribution (tasepRates α β) (p i)) (hb : Tendsto b l atTop) :
    Tendsto (fun i => density (p i) ⟨a i, by omega⟩) l (𝓝 α) := by
  have hβ := hα.trans hαβ
  have h1 := tendsto_ballotBulk_of_lt (a := a) (inv_pos.2 hβ) (inv_strictAnti₀ hα hαβ)
    (two_lt_inv hα h) hb
  rw [inv_inv] at h1
  exact h1.congr fun i => (density_eq_ballotBulk hα hβ hp hstat i).symm

/-- **High density**: far from both ends the density is `1 - β`. -/
theorem tendsto_density_high (hβ : 0 < β) (hβα : β < α) (h : β < 1 / 2)
    (hp : ∀ i, IsDistribution (p i))
    (hstat : ∀ i, IsStationaryDistribution (tasepRates α β) (p i)) (ha : Tendsto a l atTop)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i => density (p i) ⟨a i, by omega⟩) l (𝓝 (1 - β)) := by
  have hα := hβ.trans hβα
  have h1 := tendsto_ballotBulk_of_gt (inv_pos.2 hα) (inv_strictAnti₀ hβ hβα)
    (two_lt_inv hβ h) ha hb
  rw [inv_inv] at h1
  exact h1.congr fun i => (density_eq_ballotBulk hα hβ hp hstat i).symm

/-- **Maximal current**: far from both ends the density is `1/2`, whatever the rates are. -/
theorem tendsto_density_max (hα : 1 / 2 < α) (hβ : 1 / 2 < β) (hp : ∀ i, IsDistribution (p i))
    (hstat : ∀ i, IsStationaryDistribution (tasepRates α β) (p i)) (ha : Tendsto a l atTop)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i => density (p i) ⟨a i, by omega⟩) l (𝓝 (1 / 2)) := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα
  have hβ0 : 0 < β := lt_trans (by norm_num) hβ
  exact (tendsto_ballotBulk_of_lt_two (inv_pos.2 hα0) (inv_pos.2 hβ0) (inv_lt_two hα)
    (inv_lt_two hβ) ha hb).congr fun i => (density_eq_ballotBulk hα0 hβ0 hp hstat i).symm

/-- **The coexistence line** `α = β < 1/2`: the profile is linear, `α + (1 - 2α) s` at the fraction
`s` of the chain. -/
theorem tendsto_density_coexistence (hα : 0 < α) (h : α < 1 / 2)
    (hp : ∀ i, IsDistribution (p i))
    (hstat : ∀ i, IsStationaryDistribution (tasepRates α α) (p i)) (ha : Tendsto a l atTop)
    (hb : Tendsto b l atTop) (hs : Tendsto (fun i => (a i : ℝ) / (a i + b i)) l (𝓝 s)) :
    Tendsto (fun i => density (p i) ⟨a i, by omega⟩) l (𝓝 (α + (1 - 2 * α) * s)) := by
  have h1 := tendsto_ballotBulk_self (two_lt_inv hα h) ha hb hs
  rw [inv_inv, mul_comm s] at h1
  exact h1.congr fun i => (density_eq_ballotBulk hα hα hp hstat i).symm

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
