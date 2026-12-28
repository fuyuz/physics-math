module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PhysicsMath.Mathematics.BoseIntegrals
public import PhysicsMath.StatisticalMechanics.IdealGases.ClassicalGas

/-!
# The bound on the density of excited particles: Bose–Einstein condensation

A gas of bosons of mass `M` without spin in a large three-dimensional volume, at inverse temperature
`β > 0` and chemical potential `μ ≤ 0`. In the limit of a large volume the number of one-particle
states per volume with energy between `ε` and `ε + dε` is `2π (2M)^{3/2} √ε/h³ dε`. Here this
**density of states is an input**. It gives weight zero to the ground state `ε = 0`, so the integral
of the Bose–Einstein occupation counts the particles in excited states only.

Their density is bounded by `ζ(3/2)/λ³`, where `λ = h/√(2πMT)`. If the density of particles is
larger, the excess cannot be in excited states. The limit of a large periodic box, which shows that
the integral is the right density of excited particles and that the excess occupies the ground
state, is in `IdealGases/BoseCondensation/`.

## Physical assumptions
- The Bose–Einstein distribution (derived in `Bosons.lean` for finitely many one-particle states,
  and in `BoseCondensation/CountableStates.lean` for countably many).
- The density of one-particle states (`BoseCondensation/ExcitedStates.lean` shows that a box gives
  the same density of excited particles).

## Main results
- `excitedDensity_zero`: at `μ = 0` the density of excited particles is `ζ(3/2)/λ³`
- `excitedDensity_le`: for `μ ≤ 0` it is at most `ζ(3/2)/λ³`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §62
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IdealGases

/-- The number of one-particle states per volume and per energy, `2π (2M)^{3/2} √ε/h³`, of a
particle of mass `M` without spin in a large box. -/
noncomputable def particleDensityOfStates (M h ε : ℝ) : ℝ :=
  2 * π * (2 * M * √(2 * M)) / h ^ 3 * √ε

/-- The number of particles in excited states per volume: the Bose–Einstein occupation integrated
against the density of states. -/
noncomputable def excitedDensity (M h β μ : ℝ) : ℝ :=
  ∫ ε in Ioi 0, particleDensityOfStates M h ε / (exp (β * (ε - μ)) - 1)

variable {M h β μ : ℝ}

private theorem integral_sqrt_div_exp_sub_one (hβ : 0 < β) :
    ∫ ε in Ioi (0 : ℝ), √ε / (exp (β * ε) - 1)
      = √π / 2 * (∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / (β * √β) := by
  have h := integral_rpow_div_exp_sub_one (s := 3 / 2) (by norm_num)
  have h1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  have hG : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  simp only [h1, hG, ← sqrt_eq_rpow] at h
  have h2 : ∀ ε : ℝ, √ε / (exp (β * ε) - 1)
      = (√β)⁻¹ * (√(β * ε) / (exp (β * ε) - 1)) := fun ε => by
    have := (sqrt_pos.mpr hβ).ne'
    rw [sqrt_mul hβ.le]
    field_simp
  simp only [h2]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun x => √x / (exp x - 1)) 0 hβ, mul_zero, h,
    smul_eq_mul]
  have := (sqrt_pos.mpr hβ).ne'
  have := hβ.ne'
  field_simp

/-- At `μ = 0` the density of excited particles is `ζ(3/2)/λ³`. -/
theorem excitedDensity_zero (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) :
    excitedDensity M h β 0
      = (∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / thermalWavelength M h β ^ 3 := by
  have h1 : ∀ ε : ℝ, particleDensityOfStates M h ε / (exp (β * (ε - 0)) - 1)
      = 2 * π * (2 * M * √(2 * M)) / h ^ 3 * (√ε / (exp (β * ε) - 1)) := fun ε => by
    rw [sub_zero, particleDensityOfStates, mul_div_assoc]
  simp only [excitedDensity, h1]
  rw [integral_const_mul, integral_sqrt_div_exp_sub_one hβ, thermalWavelength]
  have h2 : √(2 * π * M / β) = √π * √(2 * M) / √β := by
    rw [sqrt_div (by positivity), show 2 * π * M = π * (2 * M) by ring, sqrt_mul pi_pos.le]
  rw [h2]
  have hb := (sqrt_pos.mpr hβ).ne'
  have hm := (sqrt_pos.mpr (mul_pos two_pos hM)).ne'
  have hp := (sqrt_pos.mpr pi_pos).ne'
  have e1 : √β ^ 2 = β := sq_sqrt hβ.le
  have e2 : √(2 * M) ^ 2 = 2 * M := sq_sqrt (by positivity)
  have e3 : √π ^ 2 = π := sq_sqrt pi_pos.le
  generalize ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) = Z
  generalize √β = b at hb e1 ⊢
  generalize √(2 * M) = c at hm e2 ⊢
  generalize √π = d at hp e3 ⊢
  have := hh.ne'
  rw [← e1, ← e2, ← e3]
  field_simp

private theorem zeta_three_halves_pos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) :=
  (summable_one_div_nat_rpow.mpr (by norm_num)).tsum_pos (fun _ => by positivity) 1 (by simp)

/-- **The density of particles in excited states is bounded**: for `μ ≤ 0` it is at most
`ζ(3/2)/λ³`. -/
theorem excitedDensity_le (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hμ : μ ≤ 0) :
    excitedDensity M h β μ
      ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) / thermalWavelength M h β ^ 3 := by
  rw [← excitedDensity_zero hM hh hβ]
  have hint : IntegrableOn
      (fun ε => particleDensityOfStates M h ε / (exp (β * (ε - 0)) - 1)) (Ioi 0) := by
    by_contra hc
    have h1 := excitedDensity_zero hM hh hβ
    rw [excitedDensity, integral_undef hc] at h1
    exact (div_pos zeta_three_halves_pos (pow_pos (thermalWavelength_pos hM hh hβ) 3)).ne h1
  have hg : ∀ ε, 0 ≤ particleDensityOfStates M h ε := fun ε => by
    unfold particleDensityOfStates
    have := pi_pos
    positivity
  have hden : ∀ ε ∈ Ioi (0 : ℝ), 0 < exp (β * (ε - 0)) - 1 := fun ε hε => by
    rw [sub_zero]
    exact sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ hε))
  have hmono : ∀ ε : ℝ, exp (β * (ε - 0)) - 1 ≤ exp (β * (ε - μ)) - 1 := fun ε =>
    sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hβ.le)) 1
  refine integral_mono_of_nonneg ?_ hint ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    exact div_nonneg (hg ε) ((hden ε hε).le.trans (hmono ε))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    exact div_le_div_of_nonneg_left (hg ε) (hden ε hε) (hmono ε)

end PhysicsMath.StatisticalMechanics.IdealGases
