module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.StatisticalMechanics.Canonical.Temperature
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# A hotter equilibrium state is farther from the bath

The relative entropy `D = D(π_β ∣ π_b)` of the canonical distribution at the inverse temperature
`β` to that of the bath has the derivative `dD/dβ = (β - β_b) Var_β E`. For energies that are not
all equal it increases strictly with the temperature above that of the bath: before the relaxation
starts, the hotter of two warm systems is farther from equilibrium.

## Physical assumptions
Canonical distributions of a system with finitely many states (`Canonical`).

## Main results
- `hasDerivAt_relEntropy_canonical`
- `strictAntiOn_relEntropy_canonical`, `strictMonoOn_relEntropy_temperature`

## References
- Z. Lu, O. Raz, *Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse*,
  Proc. Natl. Acad. Sci. USA **114**, 5083 (2017)
-/

@[expose] public section

open Set
open Real (log)

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical FluctuationTheorems

variable {ι : Type*} [Fintype ι] (E : ι → ℝ) (βb : ℝ)

/-- `D(π_β ∣ π_b) = (β_b - β) U(β) - log Z(β) + log Z(β_b)`. -/
theorem relEntropy_canonical (β : ℝ) :
    relEntropy (canonical E β) (canonical E βb)
      = (βb - β) * meanEnergy E (canonical E β) - log (partitionFunction E β)
        + log (partitionFunction E βb) := by
  rcases isEmpty_or_nonempty ι
  · simp [relEntropy, meanEnergy, partitionFunction]
  have h1 := neg_sum_mul_log_canonical E βb (sum_canonical E β)
  have h2 := neg_sum_mul_log_canonical E β (sum_canonical E β)
  have e : ∀ i, canonical E β i * log (canonical E β i / canonical E βb i)
      = canonical E β i * log (canonical E β i)
        - canonical E β i * log (canonical E βb i) := fun i => by
    rw [Real.log_div (canonical_pos E β i).ne' (canonical_pos E βb i).ne', mul_sub]
  simp only [relEntropy, e, Finset.sum_sub_distrib]
  linear_combination h1 - h2

/-- **`dD/dβ = (β - β_b) Var_β E`.** -/
theorem hasDerivAt_relEntropy_canonical (β : ℝ) :
    HasDerivAt (fun b => relEntropy (canonical E b) (canonical E βb))
      ((β - βb) * energyVariance E (canonical E β)) β := by
  rcases isEmpty_or_nonempty ι
  · simpa [relEntropy, energyVariance] using hasDerivAt_const β (0 : ℝ)
  rw [funext (relEntropy_canonical E βb)]
  have h := (((hasDerivAt_id β).const_sub βb).mul
    (hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt).sub
    (hasDerivAt_log_partitionFunction E β)
  refine (h.add_const (log (partitionFunction E βb))).congr_deriv ?_
  simp only [id_eq]
  ring

/-- The relative entropy to the bath decreases strictly with the inverse temperature up to that of
the bath. -/
theorem strictAntiOn_relEntropy_canonical (hE : ∃ i j, E i ≠ E j) :
    StrictAntiOn (fun β => relEntropy (canonical E β) (canonical E βb)) (Iic βb) := by
  have : Nonempty ι := hE.nonempty
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic βb)
    (fun β _ => (hasDerivAt_relEntropy_canonical E βb β).continuousAt.continuousWithinAt)
    (fun β _ => (hasDerivAt_relEntropy_canonical E βb β).hasDerivWithinAt) fun β hβ => ?_
  rw [interior_Iic] at hβ
  exact mul_neg_of_neg_of_pos (sub_neg.2 hβ) (energyVariance_canonical_pos hE β)

/-- **The hotter system starts farther from equilibrium**: `D(π_T ∣ π_b)` increases strictly with
the temperature `T ≥ T_b`. -/
theorem strictMonoOn_relEntropy_temperature (hE : ∃ i j, E i ≠ E j) {Tb : ℝ} (hTb : 0 < Tb) :
    StrictMonoOn (fun T => relEntropy (canonical E (1 / T)) (canonical E (1 / Tb))) (Ici Tb) := by
  intro T hT T' hT' h
  have hT0 : 0 < T := hTb.trans_le hT
  exact strictAntiOn_relEntropy_canonical E (1 / Tb) hE
    (one_div_le_one_div_of_le hTb hT') (one_div_le_one_div_of_le hTb hT)
    (one_div_lt_one_div_of_lt hT0 h)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
