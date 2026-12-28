module

public import PhysicsMath.StatisticalMechanics.IdealGases.BoseCondensation.Condensation

/-!
# The critical temperature and the condensate fraction in three dimensions

At a given density `ρ` the critical density `ζ(3/2)/λ³` equals `ρ` at the temperature
`T_c = (h²/(2πM)) (ρ/ζ(3/2))^{2/3}`. In a large box the fraction of the particles in the ground
state is `1 - (T/T_c)^{3/2}` for `T ≤ T_c`, and zero for `T ≥ T_c`.

## Physical assumptions
Those of `Box.lean`.

## Main results
- `criticalDensity_three_inv`: `ρ_c(T) = ρ (T/T_c)^{3/2}`
- `tendsto_condensateFraction`: `ρ_0/ρ → max (1 - (T/T_c)^{3/2}) 0`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §62
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {M h ρ T : ℝ}

/-- The **critical temperature** `T_c = (h²/(2πM)) (ρ/ζ(3/2))^{2/3}` of the ideal Bose gas with
density `ρ` in three dimensions, in units with `k_B = 1`. -/
noncomputable def criticalTemperature (M h ρ : ℝ) : ℝ :=
  h ^ 2 / (2 * π * M) * (ρ / ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)

/-- At the temperature `T` the critical density is `ρ (T/T_c)^{3/2}`. -/
theorem criticalDensity_three_inv (hM : 0 < M) (hh : 0 < h) (hρ : 0 < ρ) (hT : 0 < T) :
    criticalDensity 3 M h T⁻¹ = ρ * (T / criticalTemperature M h ρ) ^ (3 / 2 : ℝ) := by
  have hπ := pi_pos
  set Z := ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) with hZ
  have hZ0 : 0 < Z :=
    (summable_one_div_nat_rpow.mpr (by norm_num)).tsum_pos (fun _ => by positivity) 1 (by simp)
  have hpow : ∀ x : ℝ, 0 ≤ x → x ^ (3 / 2 : ℝ) = √x ^ 3 := fun x hx => by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
    norm_num
  have hTc : (criticalTemperature M h ρ) ^ (3 / 2 : ℝ)
      = (h / √(2 * π * M)) ^ 3 * (ρ / Z) := by
    have h1 : h ^ 2 / (2 * π * M) = (h / √(2 * π * M)) ^ 2 := by
      rw [div_pow, sq_sqrt (by positivity)]
    have h2 : ((ρ / Z) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ρ / Z := by
      rw [← rpow_mul (div_nonneg hρ.le hZ0.le)]
      norm_num
    rw [criticalTemperature, ← hZ, mul_rpow (by positivity) (by positivity), h2, h1,
      hpow _ (sq_nonneg _), sqrt_sq (by positivity)]
  have hTc0 : 0 ≤ criticalTemperature M h ρ := by
    rw [criticalTemperature, ← hZ]
    positivity
  have hw : thermalWavelength M h T⁻¹ = h / √(2 * π * M) / √T := by
    rw [thermalWavelength, div_inv_eq_mul, sqrt_mul (by positivity), div_div]
  have hd : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
  rw [criticalDensity, hd, ← hZ, hw, div_rpow hT.le hTc0, hTc, hpow T hT.le]
  have h3 : √(2 * π * M) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have h4 : √T ≠ 0 := (sqrt_pos.mpr hT).ne'
  have := hh.ne'
  have := hρ.ne'
  have := hZ0.ne'
  field_simp

/-- **The condensate fraction** of the ideal Bose gas in three dimensions at temperature `T` tends
to `1 - (T/T_c)^{3/2}` below the critical temperature, and to zero above it. -/
theorem tendsto_condensateFraction {ι : Type*} {l : Filter ι} {Ls μs : ι → ℝ} (hM : 0 < M)
    (hh : 0 < h) (hρ : 0 < ρ) (hT : 0 < T) (hL : Tendsto Ls l atTop)
    (hμs : ∀ᶠ i in l, μs i < 0 ∧ boxDensity 3 M h T⁻¹ (μs i) (Ls i) = ρ) :
    Tendsto (fun i => boseOccupation (boxEnergy M h (Ls i)) T⁻¹ (μs i) (0 : Fin 3 → ℤ)
        / Ls i ^ 3 / ρ) l
      (𝓝 (max (1 - (T / criticalTemperature M h ρ) ^ (3 / 2 : ℝ)) 0)) := by
  have h1 := (tendsto_condensateDensity (d := 3) (by norm_num) hM hh (inv_pos.mpr hT) hρ hL
    hμs).div_const ρ
  rwa [criticalDensity_three_inv hM hh hρ hT, ← max_div_div_right hρ.le, zero_div, ← mul_one_sub,
    mul_div_cancel_left₀ _ hρ.ne'] at h1

end PhysicsMath.StatisticalMechanics.IdealGases
