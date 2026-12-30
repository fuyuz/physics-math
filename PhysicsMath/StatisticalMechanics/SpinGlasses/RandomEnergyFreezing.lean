module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import PhysicsMath.Mathematics.ConvexDerivativeLimit
public import PhysicsMath.StatisticalMechanics.SpinGlasses.RandomEnergyLimit

/-!
# The freezing transition of the random energy model

What the limit `remLimit` of `RandomEnergyLimit.lean` means. The energy per spin tends to `-β / 2`
up to `β_c = 2 √(log 2)` and stays at `-√(log 2)` beyond; the entropy per spin `log 2 - β² / 4`
vanishes at `β_c` and stays zero (the *entropy crisis*). The first derivative of the limit is
continuous at `β_c` and the second jumps from `1/2` to `0`.

Below the critical temperature the system *freezes*: two copies of it with the same disorder are in
the same state with a probability that tends to `1 - β_c / β`, although there are `2^N` states.
Above the critical temperature this probability tends to zero.

## Physical assumptions
No new postulate, see `RandomEnergy.lean`.

## Not covered
The distribution of the overlap for typical disorder, and the statistics of the weights of the
states that carry the weight below the critical temperature (Poisson–Dirichlet).

## Main results
- `hasDerivAt_remLimit`: the derivative of the limit is `min β β_c / 2`
- `hasDerivWithinAt_Iic_deriv_remLimit`, `hasDerivWithinAt_Ici_deriv_remLimit`: the jump of the
  second derivative
- `tendsto_energy_rem`, `tendsto_entropy_rem`: energy and entropy per spin
- `tendsto_sum_canonical_sq_rem`: freezing

## References
- B. Derrida, *Random-energy model: an exactly solvable model of disordered systems*, Phys. Rev. B
  **24**, 2613 (1981)
-/

@[expose] public section

open MeasureTheory Real Finset Filter Set PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {β : ℝ}

theorem remLimit_of_le (h : β ≤ remCriticalBeta) : remLimit β = log 2 + β ^ 2 / 4 :=
  ite_eq_left h

theorem remLimit_of_ge (h : remCriticalBeta ≤ β) : remLimit β = β * √(log 2) := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [remLimit_of_le le_rfl, remCriticalBeta_sq, remCriticalBeta_mul_sqrt]
    ring
  · exact ite_eq_right (not_le.2 hlt)

/-- The limit of the pressure is differentiable everywhere, with derivative `min β β_c / 2`: there
is no jump of the energy at the transition. -/
theorem hasDerivAt_remLimit (β : ℝ) : HasDerivAt remLimit (min β remCriticalBeta / 2) β := by
  set bc := remCriticalBeta with hbc
  have hs : √(log 2) = bc / 2 := by
    rw [hbc, remCriticalBeta]
    ring
  have hlo : ∀ x, HasDerivAt (fun β : ℝ => log 2 + β ^ 2 / 4) (x / 2) x := fun x =>
    (((hasDerivAt_pow 2 x).div_const 4).const_add (log 2)).congr_deriv (by push_cast; ring)
  have hhi : ∀ x, HasDerivAt (fun β : ℝ => β * √(log 2)) (bc / 2) x := fun x =>
    ((hasDerivAt_id x).mul_const _).congr_deriv (by rw [hs, one_mul])
  rcases lt_trichotomy β bc with h | rfl | h
  · rw [min_eq_left h.le]
    refine (hlo β).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact remLimit_of_le hx.le
  · rw [min_self]
    have h1 : HasDerivWithinAt remLimit (bc / 2) (Iic bc) bc :=
      (hlo bc).hasDerivWithinAt.congr_of_mem (fun x hx => remLimit_of_le hx) self_mem_Iic
    have h2 : HasDerivWithinAt remLimit (bc / 2) (Ici bc) bc :=
      (hhi bc).hasDerivWithinAt.congr_of_mem (fun x hx => remLimit_of_ge hx) self_mem_Ici
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h1.union h2
  · rw [min_eq_right h.le]
    refine (hhi β).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with x hx
    exact remLimit_of_ge hx.le

theorem deriv_remLimit : deriv remLimit = fun β => min β remCriticalBeta / 2 :=
  funext fun β => (hasDerivAt_remLimit β).deriv

/-- Just above the critical temperature the second derivative of the limit is `1/2`. -/
theorem hasDerivWithinAt_Iic_deriv_remLimit :
    HasDerivWithinAt (deriv remLimit) (1 / 2) (Iic remCriticalBeta) remCriticalBeta := by
  rw [deriv_remLimit]
  refine ((hasDerivAt_id remCriticalBeta).div_const 2).hasDerivWithinAt.congr_of_mem
    (fun x hx => ?_) self_mem_Iic
  rw [id_eq, min_eq_left (show x ≤ remCriticalBeta from hx)]

/-- Below the critical temperature the second derivative of the limit vanishes. -/
theorem hasDerivWithinAt_Ici_deriv_remLimit :
    HasDerivWithinAt (deriv remLimit) 0 (Ici remCriticalBeta) remCriticalBeta := by
  rw [deriv_remLimit]
  refine (hasDerivWithinAt_const remCriticalBeta _ (remCriticalBeta / 2)).congr_of_mem
    (fun x hx => ?_) self_mem_Ici
  rw [min_eq_right (show remCriticalBeta ≤ x from hx)]

/-- The derivatives of the pressures converge to the derivative of the limit. -/
theorem tendsto_deriv_remPressure (hβ : 0 < β) :
    Tendsto (fun N => deriv (remPressure N) β) atTop (𝓝 (min β remCriticalBeta / 2)) :=
  tendsto_hasDerivAt_of_convexOn (S := Ici 0)
    (fun N => (convexOn_remPressure N).subset (subset_univ _) (convex_Ici 0))
    (by rwa [interior_Ici]) (fun _ hx => tendsto_remPressure hx) (hasDerivAt_remLimit β)
    fun N => (hasDerivAt_remPressure N β).differentiableAt.hasDerivAt

/-- **The energy per spin** tends to `-β / 2` for `β ≤ β_c`, and to `-β_c / 2 = -√(log 2)` for
all lower temperatures. -/
theorem tendsto_energy_rem (hβ : 0 < β) :
    Tendsto (fun N : ℕ => (∫ g, meanEnergy (remEnergy N g) (canonical (remEnergy N g) β)
        ∂stdGaussianPi (RemState N)) / N)
      atTop (𝓝 (-(min β remCriticalBeta / 2))) := by
  refine (tendsto_deriv_remPressure hβ).neg.congr fun N => ?_
  rw [(hasDerivAt_remPressure N β).deriv, neg_div, neg_neg]

/-- The mean entropy of the canonical distribution is `N (p_N - β p_N')`. -/
theorem integral_entropy_rem (N : ℕ) (β : ℝ) :
    (∫ g, entropy (canonical (remEnergy N g) β) ∂stdGaussianPi (RemState N)) / N
      = remPressure N β - β * deriv (remPressure N) β := by
  have hU : Integrable (fun g => meanEnergy (remEnergy N g) (canonical (remEnergy N g) β))
      (stdGaussianPi (RemState N)) := by
    refine integrable_finsetSum _ fun σ _ => ?_
    have h : HasExpGrowth (fun g : RemState N → ℝ => canonical (remEnergy N g) β σ
        * remEnergy N g σ) := by
      refine .mul ?_ (.of_abs_le (fun g => ?_)
        (.mul (.const (√(N / 2))) (.eval σ)))
      · simpa only [expWeight_remCoeff] using
          hasExpGrowth_expWeight (w := (1 : RemState N → ℝ)) (c := remCoeff N β)
            (fun _ => one_pos) σ
      · rw [remEnergy, abs_neg]
    refine h.integrable (Measurable.aestronglyMeasurable ?_)
    unfold canonical partitionFunction remEnergy
    fun_prop
  simp only [entropy_canonical]
  rw [integral_add (hU.const_mul β) (integrable_log_partitionFunction_rem N β),
    integral_const_mul, (hasDerivAt_remPressure N β).deriv, remPressure]
  ring

/-- **The entropy per spin** tends to `log 2 - β² / 4` for `β ≤ β_c` and vanishes for all lower
temperatures. -/
theorem tendsto_entropy_rem (hβ : 0 < β) :
    Tendsto (fun N : ℕ => (∫ g, entropy (canonical (remEnergy N g) β)
        ∂stdGaussianPi (RemState N)) / N)
      atTop (𝓝 (if β ≤ remCriticalBeta then log 2 - β ^ 2 / 4 else 0)) := by
  have h := (tendsto_remPressure hβ.le).sub ((tendsto_deriv_remPressure hβ).const_mul β)
  have e : remLimit β - β * (min β remCriticalBeta / 2)
      = if β ≤ remCriticalBeta then log 2 - β ^ 2 / 4 else 0 := by
    split_ifs with hc
    · rw [remLimit_of_le hc, min_eq_left hc]
      ring
    · have hc' := (not_le.1 hc).le
      rw [remLimit_of_ge hc', min_eq_right hc', remCriticalBeta]
      ring
  rw [e] at h
  exact h.congr fun N => (integral_entropy_rem N β).symm

/-- **Freezing**: the probability that two copies of the system with the same disorder are in the
same state tends to `0` for `β ≤ β_c` and to `1 - β_c / β` for `β > β_c`. -/
theorem tendsto_sum_canonical_sq_rem (hβ : 0 < β) :
    Tendsto (fun N => ∫ g, ∑ σ, canonical (remEnergy N g) β σ ^ 2 ∂stdGaussianPi (RemState N))
      atTop (𝓝 (if β ≤ remCriticalBeta then 0 else 1 - remCriticalBeta / β)) := by
  have h := (((tendsto_deriv_remPressure hβ).const_mul 2).div_const β).const_sub 1
  have e : 1 - 2 * (min β remCriticalBeta / 2) / β
      = if β ≤ remCriticalBeta then 0 else 1 - remCriticalBeta / β := by
    have : β ≠ 0 := hβ.ne'
    split_ifs with hc
    · rw [min_eq_left hc]
      field_simp
      ring
    · rw [min_eq_right (not_le.1 hc).le]
      field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  exact (integral_sum_canonical_sq_rem hN hβ.ne').symm

end PhysicsMath.StatisticalMechanics.SpinGlasses
