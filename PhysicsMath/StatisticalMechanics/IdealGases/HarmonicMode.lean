module

public import PhysicsMath.StatisticalMechanics.IdealGases.Bosons

/-!
# One harmonic mode

A harmonic oscillator, or one mode of a field, of angular frequency `ω`, in thermal equilibrium at
temperature `T = 1/β`. Its microstates are the numbers `n` of quanta, of energy `n ħω`; the zero
point energy is left out. The number of quanta is not conserved, so the chemical potential is zero:
this is the Bose gas with a single one-particle state of energy `ħω` at `μ = 0`. Everything depends
on `ħ` and `ω` through the quantum `ħω`, which is assumed positive; `β > 0`.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The energy levels `n ħω` of the mode, an input from quantum mechanics.

## Main results
- `modeEnergy_eq`: the mean energy is `ħω/(exp (β ħω) - 1)`
- `modeEnergy_le`, `le_modeEnergy`: `T - ħω ≤ U ≤ T`
- `tendsto_modeEnergy_div_temperature`: `U/T → 1` at high temperature
- `tendsto_modeEnergy_zero`, `tendsto_modeEnergy_div_exp`: at low temperature `U → 0`, with
  `U ≈ ħω exp (-ħω/T)`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §49, §63
-/

@[expose] public section

open Real MeasureTheory Filter PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

/-- The equilibrium distribution of the number of quanta of a mode with quantum `q = ħω`. -/
noncomputable def modeDistribution (q β : ℝ) : (Unit → ℕ) → ℝ :=
  boseDistribution (fun _ : Unit => q) β 0

/-- The mean energy of a mode with quantum `q = ħω` at inverse temperature `β`. -/
noncomputable def modeEnergy (q β : ℝ) : ℝ :=
  expectation Measure.count (modeDistribution q β) (bosonEnergy fun _ : Unit => q)

variable {q β : ℝ}

/-- Only `β q` enters the distribution of a mode: at `q r` and `β / r` the mean energy is `r` times
that at `q` and `β`. -/
theorem modeEnergy_mul_inv (q β : ℝ) {r : ℝ} (hr : r ≠ 0) :
    modeEnergy (q * r) (β * r⁻¹) = r * modeEnergy q β := by
  have hE : ∀ (q : ℝ) (n : Unit → ℕ),
      grandEnergy (bosonEnergy fun _ : Unit => q) bosonNumber 0 n = bosonEnergy (fun _ => q) n :=
    fun q n => by simp [grandEnergy]
  have hn : ∀ n : Unit → ℕ,
      bosonEnergy (fun _ => q * r) n = bosonEnergy (fun _ => q) n * r := fun n => by
    simp [bosonEnergy, mul_assoc]
  have h : ∀ n : Unit → ℕ, -(β * r⁻¹) * bosonEnergy (fun _ => q * r) n
      = -β * bosonEnergy (fun _ => q) n := fun n => by
    rw [hn]
    field_simp
  simp only [modeEnergy, modeDistribution, boseDistribution, expectation, gibbsDensity,
    statePartitionFunction, hE, h]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun n => by simp only [hn]; ring)

/-- **The mean energy of a harmonic mode** is `ħω/(exp (β ħω) - 1)`. -/
theorem modeEnergy_eq (hq : 0 < q) (hβ : 0 < β) : modeEnergy q β = q / (exp (β * q) - 1) := by
  rw [modeEnergy, modeDistribution, meanEnergy_boson hβ fun _ => hq]
  simp [boseOccupation, div_eq_mul_inv]

private theorem exp_sub_one_pos (hq : 0 < q) (hβ : 0 < β) : 0 < exp (β * q) - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ hq))

/-- The mean energy is at most the classical value `T`. -/
theorem modeEnergy_le (hq : 0 < q) (hβ : 0 < β) : modeEnergy q β ≤ β⁻¹ := by
  rw [modeEnergy_eq hq hβ, div_le_iff₀ (exp_sub_one_pos hq hβ), inv_mul_eq_div, le_div_iff₀ hβ,
    mul_comm]
  linarith [add_one_le_exp (β * q)]

/-- The mean energy is at least `T - ħω`. -/
theorem le_modeEnergy (hq : 0 < q) (hβ : 0 < β) : β⁻¹ - q ≤ modeEnergy q β := by
  rw [modeEnergy_eq hq hβ, le_div_iff₀ (exp_sub_one_pos hq hβ)]
  have h1 := one_sub_le_exp_neg (β * q)
  have h2 : exp (β * q) * exp (-(β * q)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (β * q)).le
  rw [h2] at h3
  have h4 : (β⁻¹ - q) * (exp (β * q) - 1)
      = (exp (β * q) * (1 - β * q) - 1 + β * q) / β := by
    field_simp
    ring
  rw [h4, div_le_iff₀ hβ]
  linarith [mul_comm q β]

/-- **High temperature**: the mean energy of the mode divided by `T` tends to one, the classical
value. -/
theorem tendsto_modeEnergy_div_temperature (hq : 0 < q) :
    Tendsto (fun T => modeEnergy q T⁻¹ / T) atTop (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ => 1 - q / T) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := q)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have h := le_modeEnergy hq (inv_pos.mpr hT)
    rw [inv_inv] at h
    rw [le_div_iff₀ hT, sub_mul, one_mul, div_mul_cancel₀ _ hT.ne']
    exact h
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have h := modeEnergy_le hq (inv_pos.mpr hT)
    rw [inv_inv] at h
    exact (div_le_one hT).mpr h

/-- **Low temperature**: as `β → ∞`, `U exp (β ħω) → ħω`. The mode is exponentially frozen out. -/
theorem tendsto_modeEnergy_div_exp (hq : 0 < q) :
    Tendsto (fun β => modeEnergy q β * exp (β * q)) atTop (𝓝 q) := by
  have h1 : Tendsto (fun β : ℝ => exp (-(β * q))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hq)
  have h2 : Tendsto (fun β : ℝ => q / (1 - exp (-(β * q)))) atTop (𝓝 (q / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  have h3 := (exp_sub_one_pos hq hβ).ne'
  have h4 := (exp_pos (β * q)).ne'
  rw [modeEnergy_eq hq hβ, exp_neg]
  generalize exp (β * q) = y at h3 h4 ⊢
  field_simp

/-- As `β → ∞` the mean energy tends to zero. -/
theorem tendsto_modeEnergy_zero (hq : 0 < q) : Tendsto (modeEnergy q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => exp (-(β * q))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hq)
  have h := (tendsto_modeEnergy_div_exp hq).mul h1
  rw [mul_zero] at h
  refine h.congr fun β => ?_
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

end PhysicsMath.StatisticalMechanics.IdealGases
