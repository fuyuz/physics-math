module

public import PhysicsMath.Mathematics.LatticeGaussianIntegral
public import PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics.LongTimeTail

/-!
# The diffusion constant on a large two-dimensional torus

On a torus of side `L` the velocity correlation of `LongTimeTail.lean` decays exponentially and its
integral `D_L` over all times is finite. In two dimensions it grows like `log L`:
**`D_L / log L → T/(4πρa)`** with `a = ν + D`, for a particle of Gaussian shape. So a fluid in
two dimensions has no diffusion constant that is independent of its size.

## Physical assumptions
Those of `LongTimeTail.lean`.

## Main definitions
- `torusDiffusivity`: `D_L = ∫₀^∞ C_L(t) dt`

## Main results
- `torusCorrelation_gaussian_two`: `C_L` in terms of the sum of a Gaussian over `ℤ²`
- `torusDiffusivity_gaussian_two`: the formula for `D_L`
- `tendsto_torusDiffusivity_div_log`: **logarithmic growth with the size**

## References
- B. J. Alder, T. E. Wainwright, *Decay of the velocity autocorrelation function*,
  Phys. Rev. A **1**, 18 (1970)
-/

@[expose] public section

open Real MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {L ν D T ρ t ℓ : ℝ}

/-- The time integral of the velocity correlation on the torus, `D_L = ∫₀^∞ C_L(t) dt`. -/
noncomputable def torusDiffusivity {d : ℕ} (w : (Fin d → ℝ) → ℝ) (L ν D T ρ : ℝ) : ℝ :=
  ∫ t in Ioi 0, torusCorrelation w L ν D T ρ t

/-- `C_L(t) = (T/(2ρL²)) (θ(s)² - 1)` with `s = (2π/L)² (ℓ² + at)`. -/
theorem torusCorrelation_gaussian_two (hL : L ≠ 0) (h : 0 < ℓ ^ 2 + (ν + D) * t) :
    torusCorrelation (gaussianFormFactor ℓ : (Fin 2 → ℝ) → ℝ) L ν D T ρ t
      = T / (2 * ρ * L ^ 2)
        * (latticeTheta ((2 * π / L) ^ 2 * (ℓ ^ 2 + (ν + D) * t)) ^ 2 - 1) := by
  set s := (2 * π / L) ^ 2 * (ℓ ^ 2 + (ν + D) * t) with hs
  have hs0 : 0 < s := by
    have := pi_ne_zero
    have : 2 * π / L ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hL
    positivity
  have hsum := hasSum_latticeGaussian 2 hs0
  have hterm : ∀ n : Fin 2 → ℤ, (if n = 0 then (0 : ℝ) else
      gaussianFormFactor ℓ (torusWaveVector L n) ^ 2
        * exp (-((ν + D) * t) * ∑ j, torusWaveVector L n j ^ 2))
      = if n = 0 then 0 else exp (-s * ∑ i, (n i : ℝ) ^ 2) := by
    intro n
    split_ifs
    · rfl
    rw [gaussianFormFactor_sq_mul_exp]
    simp only [torusWaveVector, mul_pow (2 * π / L), ← Finset.mul_sum]
    rw [hs]
    ring_nf
  have hθ : (∑' n : Fin 2 → ℤ, if n = 0 then (0 : ℝ) else exp (-s * ∑ i, (n i : ℝ) ^ 2))
      = latticeTheta s ^ 2 - 1 := by
    rw [← hsum.tsum_eq, hsum.summable.tsum_eq_add_tsum_ite 0]
    simp
  rw [torusCorrelation_eq hL, tsum_congr hterm, hθ]
  push_cast
  ring

/-- `D_L = (T/(8π²ρa)) ∫_{(2πℓ/L)²}^∞ (θ² - 1)`. -/
theorem torusDiffusivity_gaussian_two (hL : L ≠ 0) (hℓ : ℓ ≠ 0) (ha : 0 < ν + D) :
    torusDiffusivity (gaussianFormFactor ℓ : (Fin 2 → ℝ) → ℝ) L ν D T ρ
      = T / (8 * π ^ 2 * ρ * (ν + D))
        * ∫ x in Ioi ((2 * π / L) ^ 2 * ℓ ^ 2), (latticeTheta x ^ 2 - 1) := by
  set c := (2 * π / L) ^ 2 with hc
  have hc0 : 0 < c := by
    have : 2 * π / L ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hL
    positivity
  have hca : 0 < c * (ν + D) := mul_pos hc0 ha
  set F := fun x => latticeTheta x ^ 2 - 1 with hF
  have hform : ∀ t ∈ Ioi (0 : ℝ),
      torusCorrelation (gaussianFormFactor ℓ : (Fin 2 → ℝ) → ℝ) L ν D T ρ t
        = T / (2 * ρ * L ^ 2) * F (c * (ν + D) * t + c * ℓ ^ 2) := by
    intro t (ht : 0 < t)
    have h : 0 < ℓ ^ 2 + (ν + D) * t := by positivity
    rw [torusCorrelation_gaussian_two hL h, hF, hc]
    ring_nf
  have hshift : ∫ y in Ioi 0, F (y + c * ℓ ^ 2) = ∫ x in Ioi (c * ℓ ^ 2), F x := by
    have h := (measurePreserving_add_right volume (c * ℓ ^ 2)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) F (Ioi (c * ℓ ^ 2))
    rwa [preimage_add_const_Ioi, sub_self] at h
  rw [torusDiffusivity, setIntegral_congr_fun measurableSet_Ioi hform,
    MeasureTheory.integral_const_mul,
    integral_comp_mul_left_Ioi (fun y => F (y + c * ℓ ^ 2)) 0 hca, mul_zero, hshift,
    smul_eq_mul, ← mul_assoc]
  congr 1
  have := pi_ne_zero
  have := ha.ne'
  rw [hc]
  field_simp
  ring

/-- **In two dimensions the diffusion constant grows like the logarithm of the size**:
`D_L / log L → T/(4πρ(ν+D))`. -/
theorem tendsto_torusDiffusivity_div_log (hℓ : ℓ ≠ 0) (ha : 0 < ν + D) :
    Tendsto (fun L => torusDiffusivity (gaussianFormFactor ℓ : (Fin 2 → ℝ) → ℝ) L ν D T ρ
      / log L) atTop (𝓝 (T / (4 * π * ρ * (ν + D)))) := by
  set s := fun L : ℝ => (2 * π / L) ^ 2 * ℓ ^ 2 with hs
  have hs0 : Tendsto s atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((tendsto_const_nhds (x := 2 * π)).div_atTop
        (tendsto_id (α := ℝ))).pow 2 |>.mul_const (ℓ ^ 2)
      rwa [zero_pow two_ne_zero, zero_mul] at h
    · filter_upwards [eventually_gt_atTop 0] with L hL
      have : 0 < 2 * π / L := div_pos two_pi_pos hL
      exact mul_pos (pow_pos this 2) (by positivity)
  -- `log (1/s) = 2 log L - const`
  have hlog : Tendsto (fun L => -log (s L) / log L) atTop (𝓝 2) := by
    have h : Tendsto (fun L => 2 - log ((2 * π) ^ 2 * ℓ ^ 2) / log L) atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL0 : L ≠ 0 := (one_pos.trans hL).ne'
    have hl := (log_pos hL).ne'
    have hc : (2 * π) ^ 2 * ℓ ^ 2 ≠ 0 := by
      have := pi_ne_zero
      positivity
    have he : s L = (2 * π) ^ 2 * ℓ ^ 2 / L ^ 2 := by
      rw [hs]
      ring
    rw [he, log_div hc (pow_ne_zero 2 hL0), log_pow L]
    push_cast
    field_simp
    ring
  have h := ((tendsto_integral_latticeTheta_sq_sub_one_div_log.comp hs0).mul hlog).const_mul
    (T / (8 * π ^ 2 * ρ * (ν + D)))
  have hlim : T / (8 * π ^ 2 * ρ * (ν + D)) * (π * 2) = T / (4 * π * ρ * (ν + D)) := by
    have := pi_ne_zero
    field_simp
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, (hs0.eventually (Ioo_mem_nhdsGT one_pos))] with L hL hsL
  have hne : -log (s L) ≠ 0 := neg_ne_zero.2 (log_neg hsL.1 hsL.2).ne
  rw [torusDiffusivity_gaussian_two hL.ne' hℓ ha, Function.comp_apply, div_mul_div_cancel₀ hne,
    mul_div_assoc]

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
