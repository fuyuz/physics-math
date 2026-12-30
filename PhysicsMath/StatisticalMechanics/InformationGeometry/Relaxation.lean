module

public import PhysicsMath.Mathematics.LagrangeRemainder
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy
public import PhysicsMath.StatisticalMechanics.InformationGeometry.SpeedLimit
public import PhysicsMath.StatisticalMechanics.InformationGeometry.Thermometer

/-!
# Entropy production and the thermodynamic length

A system in equilibrium at `β₀` is put in contact with baths at `β₁, …, βₙ` one after the other and
relaxes completely each time. The entropy produced in a step is the relative entropy of the two
equilibrium distributions. With `Θ = 2 arccos ∑ √(p q)`, twice the Bhattacharyya angle between the
initial and the final distribution, the total is at least `Θ²/(4n)`. For steps along a path
`β = b(s)`, `n` times the total tends to `½ ∫₀¹ I(b) b'² ds ≥ ½ 𝓛²`, where `I(β)` is the Fisher
information, the variance of the energy, and `𝓛 = ∫ √I |b'| ds` is the thermodynamic length
(Salamon and Berry; Crooks). So the process is reversible only in the limit `n → ∞`, and the least
dissipation is given by the length, reached for constant speed.

## Physical assumptions
The system relaxes completely to the canonical distribution of the bath after each step; this is an
input. The entropy produced in a step is the change of the entropy of the system minus the heat that
it takes from the bath divided by the temperature of the bath, with `k_B = 1`.

## Main definitions
- `stepEntropyProduction E β β'`, `thermodynamicLength E b b'`

## Main results
- `stepEntropyProduction_eq_relEntropy`
- `sq_angle_le_mul_sum_stepEntropyProduction`
- `tendsto_mul_sum_stepEntropyProduction`
- `sq_thermodynamicLength_le`, `sq_thermodynamicLength_eq_iff`, `angle_le_thermodynamicLength`

## Not covered
Incomplete relaxation, optimal control on curved spaces of several parameters.

## References
- P. Salamon, R. S. Berry, *Thermodynamic Length and Dissipated Availability*, Phys. Rev. Lett. 51,
  1127 (1983)
- G. E. Crooks, *Measuring Thermodynamic Length*, Phys. Rev. Lett. 99, 100602 (2007)
-/

@[expose] public section

open Finset Set Real MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.InformationGeometry

open Mathematics Canonical FluctuationTheorems

variable {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ)

/-- The **entropy produced** when a system in equilibrium at `β` relaxes in contact with a bath at
`β'`: the change of its entropy minus `β'` times the heat that it takes from the bath. -/
noncomputable def stepEntropyProduction (β β' : ℝ) : ℝ :=
  entropy (canonical E β') - entropy (canonical E β)
    - β' * (meanEnergy E (canonical E β') - meanEnergy E (canonical E β))

theorem stepEntropyProduction_eq_log (β β' : ℝ) :
    stepEntropyProduction E β β'
      = log (partitionFunction E β') - log (partitionFunction E β)
        + (β' - β) * meanEnergy E (canonical E β) := by
  rw [stepEntropyProduction, entropy_canonical, entropy_canonical]
  ring

/-- **The entropy production of a step is the relative entropy** `D(p_β ‖ p_β')`. -/
theorem stepEntropyProduction_eq_relEntropy (β β' : ℝ) :
    stepEntropyProduction E β β' = relEntropy (canonical E β) (canonical E β') := by
  have h : ∀ i, log (canonical E β i / canonical E β' i)
      = (β' - β) * E i + (log (partitionFunction E β') - log (partitionFunction E β)) := by
    intro i
    rw [log_div (canonical_pos E β i).ne' (canonical_pos E β' i).ne', canonical, canonical,
      log_div (exp_pos _).ne' (partitionFunction_pos E β).ne',
      log_div (exp_pos _).ne' (partitionFunction_pos E β').ne', log_exp, log_exp]
    ring
  have hU : ∑ i, canonical E β i * ((β' - β) * E i)
      = (β' - β) * meanEnergy E (canonical E β) := by
    rw [meanEnergy, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [stepEntropyProduction_eq_log, relEntropy]
  simp only [h, mul_add, sum_add_distrib, ← sum_mul, sum_canonical, hU]
  ring

/-- **Every choice of `n` steps produces at least** `Θ²/(4n)`, where `Θ` is twice the angle between
the initial and the final distribution. -/
theorem sq_angle_le_mul_sum_stepEntropyProduction (β : ℕ → ℝ) (n : ℕ) :
    (2 * bhattacharyyaAngle (canonical E (β 0)) (canonical E (β n))) ^ 2
      ≤ 4 * n * ∑ i ∈ range n, stepEntropyProduction E (β i) (β (i + 1)) := by
  have h := sq_bhattacharyyaAngle_le_mul_sum (p := fun i => canonical E (β i)) (n := n)
    (fun i _ x => canonical_pos E (β i) x) fun i _ => sum_canonical E (β i)
  have h1 : ∀ i, stepEntropyProduction E (β i) (β (i + 1))
      = ∑ x, canonical E (β i) x * log (canonical E (β i) x / canonical E (β (i + 1)) x) :=
    fun i => stepEntropyProduction_eq_relEntropy E _ _
  simp only [h1]
  linear_combination 4 * h

/-- A step is the second order remainder of `log Z`: `D = I(ξ) (β' - β)²/2` for a `ξ` between the
two inverse temperatures. -/
theorem exists_stepEntropyProduction_eq (β β' : ℝ) :
    ∃ ξ ∈ uIcc β β',
      stepEntropyProduction E β β' = energyVariance E (canonical E ξ) * (β' - β) ^ 2 / 2 := by
  obtain ⟨ξ, hξ, h⟩ := exists_lagrange_remainder_two
    (f := fun b => log (partitionFunction E b)) (f' := fun b => -meanEnergy E (canonical E b))
    (f'' := fun b => energyVariance E (canonical E b))
    (fun x => hasDerivAt_log_partitionFunction E x)
    (fun x => by
      have h := (hasStrictDerivAt_meanEnergy_canonical E x).hasDerivAt.neg
      rwa [neg_neg] at h) β β'
  refine ⟨ξ, hξ, ?_⟩
  rw [stepEntropyProduction_eq_log, ← h]
  ring

private theorem continuous_canonical_apply (i : ι) : Continuous fun β => canonical E β i :=
  continuous_iff_continuousAt.mpr fun β => (hasDerivAt_canonical E β i).continuousAt

private theorem continuous_meanEnergy : Continuous fun β => meanEnergy E (canonical E β) :=
  continuous_iff_continuousAt.mpr fun β =>
    (hasStrictDerivAt_meanEnergy_canonical E β).hasDerivAt.continuousAt

private theorem continuous_energyVariance :
    Continuous fun β => energyVariance E (canonical E β) := by
  unfold energyVariance
  exact continuous_finsetSum _ fun i _ => (continuous_canonical_apply E i).mul
    ((continuous_const.sub (continuous_meanEnergy E)).pow 2)

/-- **Slow relaxation**: for `n` steps along a continuously differentiable path `b`, `n` times the
entropy production tends to `½ ∫₀¹ I(b) b'² ds`. -/
theorem tendsto_mul_sum_stepEntropyProduction {b b' : ℝ → ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b (b' s) s) (hb' : ContinuousOn b' (Icc 0 1)) :
    Tendsto (fun n : ℕ => n * ∑ i ∈ range n,
        stepEntropyProduction E (b (i / n)) (b ((i + 1) / n)))
      atTop (𝓝 ((∫ s in (0 : ℝ)..1, energyVariance E (canonical E (b s)) * b' s ^ 2) / 2)) := by
  have hbc : ContinuousOn b (Icc 0 1) := fun s hs => (hb s hs).continuousAt.continuousWithinAt
  set g : ℝ × ℝ → ℝ := fun x => energyVariance E (canonical E (b x.1)) * b' x.2 ^ 2 with hg
  have hgc : ContinuousOn g (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    ((continuous_energyVariance E).comp_continuousOn
      (hbc.comp continuousOn_fst fun _ hx => (Set.mem_prod.mp hx).1)).mul
      ((hb'.comp continuousOn_snd fun _ hx => (Set.mem_prod.mp hx).2).pow 2)
  have hcell : ∀ n i : ℕ, i < n → ∃ ζ η : ℝ,
      ζ ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∧ η ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ∧
      (n : ℝ) * stepEntropyProduction E (b (i / n)) (b ((i + 1) / n)) = g (ζ, η) / n / 2 := by
    intro n i hi
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
    have hlt : (i : ℝ) / n < ((i : ℝ) + 1) / n := div_lt_div_of_pos_right (lt_add_one _) hn
    have hsub : Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n) ⊆ Icc 0 1 :=
      Icc_subset_Icc (by positivity) ((div_le_one hn).mpr (by exact_mod_cast hi))
    obtain ⟨ξ, hξ, hD⟩ := exists_stepEntropyProduction_eq E (b (i / n)) (b ((i + 1) / n))
    have hivt := intermediate_value_uIcc (f := b) (a := (i : ℝ) / n) (b := ((i : ℝ) + 1) / n)
      (by rw [uIcc_of_le hlt.le]; exact hbc.mono hsub)
    obtain ⟨ζ, hζ, hζξ⟩ := hivt hξ
    rw [uIcc_of_le hlt.le] at hζ
    obtain ⟨η, hη, hmv⟩ := exists_hasDerivAt_eq_slope b b' hlt (hbc.mono hsub)
      fun x hx => hb x (hsub (Ioo_subset_Icc_self hx))
    refine ⟨ζ, η, hζ, Ioo_subset_Icc_self hη, ?_⟩
    have hlen : ((i : ℝ) + 1) / n - (i : ℝ) / n = (n : ℝ)⁻¹ := by ring
    have hinc : b ((i + 1) / n) - b (i / n) = b' η / n := by
      rw [hmv, hlen, div_inv_eq_mul, mul_div_cancel_right₀ _ hn.ne']
    rw [hD, hinc, ← hζξ]
    simp only [hg]
    field_simp
  choose! ζ η hζ hη heq using hcell
  have h := (tendsto_taggedRiemannSum hgc hζ hη).div_const 2
  refine h.congr fun n => ?_
  rw [sum_div, sum_div, mul_sum]
  exact sum_congr rfl fun i hi => (heq n i (mem_range.mp hi)).symm

/-- The **thermodynamic length** `∫₀¹ √I(b) |b'| ds` of the path `b` of inverse temperatures. -/
noncomputable def thermodynamicLength (b b' : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, √(energyVariance E (canonical E (b s))) * |b' s|

private theorem continuousOn_speed {b b' : ℝ → ℝ} (hbc : ContinuousOn b (Icc 0 1))
    (hb' : ContinuousOn b' (Icc 0 1)) :
    ContinuousOn (fun s => √(energyVariance E (canonical E (b s))) * |b' s|) (Icc 0 1) :=
  (((continuous_energyVariance E).comp_continuousOn hbc).sqrt).mul hb'.abs

private theorem integral_speed_sq (b b' : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..1, (√(energyVariance E (canonical E (b s))) * |b' s|) ^ 2
      = ∫ s in (0 : ℝ)..1, energyVariance E (canonical E (b s)) * b' s ^ 2 := by
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [mul_pow, sq_abs, sq_sqrt]
  exact sum_nonneg fun i _ => mul_nonneg (canonical_pos E _ i).le (sq_nonneg _)

/-- **The dissipation is at least half the square of the length**: `𝓛² ≤ ∫ I(b) b'² ds`. -/
theorem sq_thermodynamicLength_le {b b' : ℝ → ℝ} (hbc : ContinuousOn b (Icc 0 1))
    (hb' : ContinuousOn b' (Icc 0 1)) :
    thermodynamicLength E b b' ^ 2
      ≤ ∫ s in (0 : ℝ)..1, energyVariance E (canonical E (b s)) * b' s ^ 2 := by
  have h := sq_integral_le_mul_integral_sq zero_le_one (continuousOn_speed E hbc hb')
  rwa [integral_speed_sq, sub_zero, one_mul] at h

/-- **The bound is reached exactly for constant speed** `√I(b) |b'|`. -/
theorem sq_thermodynamicLength_eq_iff {b b' : ℝ → ℝ} (hbc : ContinuousOn b (Icc 0 1))
    (hb' : ContinuousOn b' (Icc 0 1)) :
    thermodynamicLength E b b' ^ 2
        = ∫ s in (0 : ℝ)..1, energyVariance E (canonical E (b s)) * b' s ^ 2
      ↔ ∃ c, ∀ s ∈ Icc (0 : ℝ) 1, √(energyVariance E (canonical E (b s))) * |b' s| = c := by
  have h := sq_integral_eq_mul_integral_sq_iff zero_lt_one (continuousOn_speed E hbc hb')
  rwa [integral_speed_sq, sub_zero, one_mul] at h

/-- **The length is at least the angle** between the initial and the final distribution. -/
theorem angle_le_thermodynamicLength {b b' : ℝ → ℝ}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt b (b' s) s) (hb' : ContinuousOn b' (Icc 0 1)) :
    2 * bhattacharyyaAngle (canonical E (b 0)) (canonical E (b 1))
      ≤ thermodynamicLength E b b' := by
  have hbc : ContinuousOn b (Icc 0 1) := fun s hs => (hb s hs).continuousAt.continuousWithinAt
  set dp : ℝ → ι → ℝ := fun s i => b' s
    * (canonical E (b s) i * (meanEnergy E (canonical E (b s)) - E i)) with hdp
  have h := bhattacharyyaAngle_le_integral_sqrt_fisherInformation
    (p := fun s => canonical E (b s)) (dp := dp) zero_le_one
    (fun s _ i => canonical_pos E (b s) i) (fun s _ => sum_canonical E (b s))
    (fun i => (continuous_canonical_apply E i).comp_continuousOn hbc)
    (fun s hs i => by
      refine ((hasDerivAt_canonical E (b s) i).comp s
        (hb s (Ioo_subset_Icc_self hs))).congr_deriv ?_
      rw [hdp, mul_comm])
    (fun i => hb'.mul (((continuous_canonical_apply E i).comp_continuousOn hbc).mul
      (((continuous_meanEnergy E).comp_continuousOn hbc).sub continuousOn_const)))
  refine h.trans_eq (intervalIntegral.integral_congr fun s _ => ?_)
  rw [fisherInformation_smul, fisherInformation_canonical, sqrt_mul (sq_nonneg _),
    sqrt_sq_eq_abs, mul_comm]

end PhysicsMath.StatisticalMechanics.InformationGeometry
