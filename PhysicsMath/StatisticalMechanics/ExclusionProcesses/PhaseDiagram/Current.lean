module

public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.PhaseDiagram.PartitionFunction
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Representation
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Uniqueness

/-!
# The current of a long chain with open ends

For every entry rate `α > 0` and exit rate `β > 0` the stationary current of the totally asymmetric
exclusion process tends, as the chain becomes long, to `J = m (1 - m)` with `m = min(α, β, 1/2)`.
This holds in all phases and on the lines between them.

## Physical assumptions
Those of `MatrixAnsatz.lean`.

## Main definitions
- `limitCurrent α β`

## Main results
- `MatrixAnsatz.tendsto_partition_div`: `Z_L / Z_(L+1) → J`
- `tendsto_current_left`, `tendsto_current_bond`, `tendsto_current_right`: **the current of every
  stationary state** tends to `J`, at both ends and through the bonds

## Not covered
Fluctuations of the current, the rate of convergence, chains in which particles also jump to the
left.

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
- G. Schütz, E. Domany, *Phase transitions in an exactly soluble one-dimensional exclusion
  process*, J. Stat. Phys. **72**, 277 (1993)
-/

@[expose] public section

open Filter
open scoped Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {α β : ℝ}

/-- **The current of an infinitely long chain**, `m (1 - m)` with `m = min(α, β, 1/2)`. -/
noncomputable def limitCurrent (α β : ℝ) : ℝ :=
  min (min α β) (1 / 2) * (1 - min (min α β) (1 / 2))

private theorem max_inv_inv_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max a⁻¹ b⁻¹ = (min a b)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h)]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h)]

private theorem inv_ballotRate_eq_limitCurrent (hα : 0 < α) (hβ : 0 < β) :
    (ballotRate (max (max α⁻¹ β⁻¹) 2))⁻¹ = limitCurrent α β := by
  have h2 : (2 : ℝ) = (1 / 2)⁻¹ := by norm_num
  have hm : 0 < min (min α β) (1 / 2) := lt_min (lt_min hα hβ) (by norm_num)
  have hX : max (max α⁻¹ β⁻¹) 2 = (min (min α β) (1 / 2))⁻¹ := by
    rw [max_inv_inv_eq hα hβ]
    conv_lhs => rw [h2]
    exact max_inv_inv_eq (lt_min hα hβ) (by norm_num)
  have h1 : 1 - min (min α β) (1 / 2) ≠ 0 := by
    have := min_le_right (min α β) (1 / 2)
    linarith
  rw [hX, limitCurrent, ballotRate]
  have h0 := hm.ne'
  field_simp

/-- The ratio of the partition functions, which is the current, tends to `limitCurrent α β`. -/
theorem MatrixAnsatz.tendsto_partition_div {M : Type*} [AddCommGroup M] [Module ℝ M]
    (A : MatrixAnsatz α β M) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun n => A.partition n / A.partition (n + 1)) atTop (𝓝 (limitCurrent α β)) := by
  rw [← inv_ballotRate_eq_limitCurrent hα hβ]
  refine (tendsto_ballotSum_div_succ (inv_pos.2 hα) (inv_pos.2 hβ)).congr fun n => ?_
  rw [A.partition_eq_ballotSum, A.partition_eq_ballotSum, mul_div_mul_right _ _ A.pos.ne']

section Stationary

variable {p : ∀ n, (Fin (n + 1) → Bool) → ℝ}

/-- **The current that enters a long chain** is `m (1 - m)` with `m = min(α, β, 1/2)`. -/
theorem tendsto_current_left (hα : 0 < α) (hβ : 0 < β) (hp : ∀ n, IsDistribution (p n))
    (hstat : ∀ n, IsStationaryDistribution (tasepRates α β) (p n)) :
    Tendsto (fun n => α * (1 - density (p n) 0)) atTop (𝓝 (limitCurrent α β)) := by
  refine ((bidiagonalAnsatz α β).tendsto_partition_div hα hβ).congr fun n => ?_
  rw [(bidiagonalAnsatz α β).eq_distribution hα hβ (hp n) (hstat n),
    ((bidiagonalAnsatz α β).current_eq hα hβ n).1]

/-- The current through any bonds `x n` of chains of `n + 2` sites tends to the same limit. -/
theorem tendsto_current_bond (hα : 0 < α) (hβ : 0 < β) (hp : ∀ n, IsDistribution (p n))
    (hstat : ∀ n, IsStationaryDistribution (tasepRates α β) (p n)) (x : ∀ n, Fin (n + 1)) :
    Tendsto (fun n => meanOf (p (n + 1))
        (fun η => occupation η (x n).castSucc * (1 - occupation η (x n).succ))) atTop
      (𝓝 (limitCurrent α β)) := by
  refine ((tendsto_add_atTop_iff_nat 1).2
    ((bidiagonalAnsatz α β).tendsto_partition_div hα hβ)).congr fun n => ?_
  rw [(bidiagonalAnsatz α β).eq_distribution hα hβ (hp (n + 1)) (hstat (n + 1)),
    ((bidiagonalAnsatz α β).current_eq hα hβ (n + 1)).2.1]

/-- The current that leaves a long chain tends to the same limit. -/
theorem tendsto_current_right (hα : 0 < α) (hβ : 0 < β) (hp : ∀ n, IsDistribution (p n))
    (hstat : ∀ n, IsStationaryDistribution (tasepRates α β) (p n)) :
    Tendsto (fun n => β * density (p n) (Fin.last n)) atTop (𝓝 (limitCurrent α β)) := by
  refine ((bidiagonalAnsatz α β).tendsto_partition_div hα hβ).congr fun n => ?_
  rw [(bidiagonalAnsatz α β).eq_distribution hα hβ (hp n) (hstat n),
    ((bidiagonalAnsatz α β).current_eq hα hβ n).2.2]

end Stationary

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
