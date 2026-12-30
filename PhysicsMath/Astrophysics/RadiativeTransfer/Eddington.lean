module

public import PhysicsMath.Astrophysics.RadiativeTransfer.ConservativeLayer
public import PhysicsMath.Astrophysics.RadiativeTransfer.MilneAtmosphere

/-!
# Eddington's approximation

The moments of the equation of transfer give `H = const` and `K' = H`, but no third equation.
Eddington closes them with `K = J/3`, which holds for nearly isotropic radiation, and takes
`J(0) = 2H` at the surface. Then `J = 3H (τ + 2/3)`, and with `J = σT⁴/π`, `4πH = σT_e⁴`:
`T⁴ = ¾ T_e⁴ (τ + 2/3)`. The effective temperature is found at `τ = 2/3`, the surface has
`T(0)⁴ = ½ T_e⁴`, and the intensity that leaves is proportional to `2 + 3μ`.

Compared with the exact atmosphere (`MilneAtmosphere.lean`), where `T⁴ = ¾ T_e⁴ (τ + q(τ))` with
`1/2 ≤ q ≤ 1`, the error of `T⁴` is at most `¼ T_e⁴` at every depth.

## Physical assumptions
- The equation of transfer of a grey atmosphere in radiative equilibrium is an input that
  describes the system; `K = J/3` and `J(0) = 2H` are Eddington's approximation.

## Main results
- `eddington_meanLight`: `J = 3H (τ + 2/3)`
- `isConservativeLayer_diffusion`: `I = 3H (τ + μ + 2/3)` solves the equation of transfer with
  `K = J/3` and `J(0) = 2H`
- `eddington_temperature`, `eddington_outward_ratio`
- `IsGreyEquilibrium.abs_eddington_sub_le`: the error of Eddington's temperature

## References
- A. S. Eddington, *On the Radiative Equilibrium of the Stars*, Mon. Not. R. Astron. Soc. 77, 16
  (1916)
- E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, Mon. Not. R. Astron. Soc.
  81, 361 (1921)
-/

@[expose] public section

open Real MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {H σ Te τ μ : ℝ} {I : ℝ → ℝ → ℝ} {T TE : ℝ → ℝ}

/-- **Eddington's approximation**: if the radiation pressure is `K = J/3` and `J(0) = 2H`, then
`J = 3H (τ + 2/3)`. -/
theorem eddington_meanLight (h : ∀ t, IsConservativeLayer t I)
    (hK : ∀ τ, 0 ≤ τ → layerPressure I τ = meanLight I τ / 3)
    (h0 : meanLight I 0 = 2 * layerFlux I 0) (hτ : 0 ≤ τ) :
    meanLight I τ = 3 * layerFlux I 0 * (τ + 2 / 3) := by
  have h1 := (h τ).layerPressure_eq ⟨hτ, le_rfl⟩
  rw [hK τ hτ, hK 0 le_rfl, h0] at h1
  linear_combination 3 * h1

private theorem moments_diffusion (a b : ℝ) :
    ∫ μ in (-1 : ℝ)..1, (a + b * μ) = 2 * a ∧ ∫ μ in (-1 : ℝ)..1, μ * (a + b * μ) = 2 / 3 * b ∧
      ∫ μ in (-1 : ℝ)..1, μ ^ 2 * (a + b * μ) = 2 / 3 * a := by
  have i : ∀ (n : ℕ) (c : ℝ), IntervalIntegrable (fun μ : ℝ => c * μ ^ n) volume (-1) 1 :=
    fun n c => (by fun_prop : Continuous fun μ : ℝ => c * μ ^ n).intervalIntegrable _ _
  have key : ∀ n : ℕ, ∫ μ in (-1 : ℝ)..1, μ ^ n * (a + b * μ)
      = a * (∫ μ in (-1 : ℝ)..1, μ ^ n) + b * ∫ μ in (-1 : ℝ)..1, μ ^ (n + 1) := by
    intro n
    have e : ∀ μ : ℝ, μ ^ n * (a + b * μ) = a * μ ^ n + b * μ ^ (n + 1) := fun μ => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (i n a) (i (n + 1) b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [integral_pow, pow_zero, one_mul, pow_one] at k0 k1 k2
  refine ⟨?_, ?_, ?_⟩
  · rw [k0]
    norm_num
    ring
  · rw [k1]
    norm_num
    ring
  · rw [k2]
    norm_num
    ring

/-- The linear intensity `I = 3H (τ + μ + 2/3)` is a solution in every layer, with `K = J/3`,
`J(0) = 2H` and the flux `H`: Eddington's equations are consistent. (It does not satisfy the
boundary condition that no light falls on the surface.) -/
theorem isConservativeLayer_diffusion (H t : ℝ) :
    IsConservativeLayer t (fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ) ∧
      (∀ τ, meanLight (fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ) τ = 3 * H * (τ + 2 / 3)) ∧
      (∀ τ, layerFlux (fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ) τ = H) ∧
      ∀ τ, layerPressure (fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ) τ
        = meanLight (fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ) τ / 3 := by
  set I : ℝ → ℝ → ℝ := fun τ μ => 3 * H * (τ + 2 / 3) + 3 * H * μ with hI
  have hJ : ∀ τ, meanLight I τ = 3 * H * (τ + 2 / 3) := fun τ => by
    simp only [meanLight, hI, (moments_diffusion _ _).1]
    ring
  have hF : ∀ τ, layerFlux I τ = H := fun τ => by
    simp only [layerFlux, hI, (moments_diffusion _ _).2.1]
    ring
  have hP : ∀ τ, layerPressure I τ = meanLight I τ / 3 := fun τ => by
    rw [hJ, layerPressure]
    simp only [hI, (moments_diffusion _ _).2.2]
    ring
  refine ⟨⟨fun τ _ => ?_, ?_, fun τ _ μ _ => ?_⟩, hJ, hF, hP⟩
  · exact (by fun_prop : Continuous fun μ : ℝ => 3 * H * (τ + 2 / 3) + 3 * H * μ).intervalIntegrable
      _ _
  · have hc : Continuous fun p : ℝ × ℝ => I p.1 p.2 := by
      simp only [hI]
      fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc 0 t ×ˢ Icc (-1 : ℝ) 1) hc.continuousOn
    exact ⟨M, fun τ hτ μ hμ => hM (τ, μ) ⟨hτ, hμ⟩⟩
  · rw [hJ]
    refine ((((hasDerivAt_id τ).add_const (2 / 3)).const_mul (3 * H)).add_const
      (3 * H * μ) |>.const_mul μ).congr_deriv ?_
    simp only [hI]
    ring

/-! ### Temperatures and the light that leaves -/

/-- **The temperature in Eddington's approximation**: with `J = σT⁴/π` and `4πH = σT_e⁴`,
`T⁴ = ¾ T_e⁴ (τ + 2/3)`. So the effective temperature is found at `τ = 2/3`, and the surface has
`T(0)⁴ = ½ T_e⁴`. -/
theorem eddington_temperature (hσ : 0 < σ) (h : ∀ t, IsConservativeLayer t I)
    (hK : ∀ τ, 0 ≤ τ → layerPressure I τ = meanLight I τ / 3)
    (h0 : meanLight I 0 = 2 * layerFlux I 0) (hH : layerFlux I 0 = σ * Te ^ 4 / (4 * π))
    (hT : ∀ τ, 0 ≤ τ → σ * T τ ^ 4 / π = meanLight I τ) :
    (∀ τ, 0 ≤ τ → T τ ^ 4 = 3 / 4 * Te ^ 4 * (τ + 2 / 3)) ∧
      T 0 ^ 4 = Te ^ 4 / 2 ∧ T (2 / 3) ^ 4 = Te ^ 4 := by
  have key : ∀ τ, 0 ≤ τ → T τ ^ 4 = 3 / 4 * Te ^ 4 * (τ + 2 / 3) := fun τ hτ => by
    have hπ := pi_pos
    have h2 : σ / π ≠ 0 := by positivity
    refine mul_left_cancel₀ h2 ?_
    calc σ / π * T τ ^ 4 = σ * T τ ^ 4 / π := by ring
      _ = 3 * (σ * Te ^ 4 / (4 * π)) * (τ + 2 / 3) := by
        rw [hT τ hτ, eddington_meanLight h hK h0 hτ, hH]
      _ = σ / π * (3 / 4 * Te ^ 4 * (τ + 2 / 3)) := by field_simp
  refine ⟨key, ?_, ?_⟩
  · rw [key 0 le_rfl]
    ring
  · rw [key _ (by norm_num)]
    ring

/-- The intensity that leaves Eddington's atmosphere, `I(0, μ) = H (2 + 3μ)`. -/
theorem eddington_outward_zero (H μ : ℝ) :
    outward (fun t => 3 * H * (t + 2 / 3)) 0 μ = H * (2 + 3 * μ) := by
  rw [outward_const_mul]
  have h : SourceGrowth (fun t : ℝ => t + 2 / 3) (0 + |(2 / 3 : ℝ)|) (1 + 0) :=
    sourceGrowth_id.add (sourceGrowth_const _)
  have e : outward (fun t : ℝ => t + 2 / 3) 0 μ = μ + 2 / 3 := by
    have e1 : ∀ s : ℝ, (0 + μ * s + 2 / 3) * exp (-s) = (2 / 3 + μ * s) * exp (-s) :=
      fun s => by ring
    simp only [outward, e1, integral_majorant]
    ring
  rw [e]
  ring

/-- **Darkening towards the limb** in Eddington's approximation:
`I(0, μ)/I(0, 1) = (2 + 3μ)/5`. -/
theorem eddington_outward_ratio (hH : H ≠ 0) (μ : ℝ) :
    outward (fun t => 3 * H * (t + 2 / 3)) 0 μ / outward (fun t => 3 * H * (t + 2 / 3)) 0 1
      = (2 + 3 * μ) / 5 := by
  rw [eddington_outward_zero, eddington_outward_zero, mul_div_mul_left _ _ hH]
  norm_num

/-- **The error of Eddington's approximation**: his `T⁴` differs from that of the exact grey
atmosphere by at most `¼ T_e⁴`, at every depth. -/
theorem IsGreyEquilibrium.abs_eddington_sub_le (hσ : 0 < σ) (hTe : 0 < Te)
    (h : IsGreyEquilibrium (σ * Te ^ 4 / (4 * π)) (fun τ => σ * T τ ^ 4 / π))
    (hE : TE τ ^ 4 = 3 / 4 * Te ^ 4 * (τ + 2 / 3)) (hτ : 0 ≤ τ) :
    |TE τ ^ 4 - T τ ^ 4| ≤ Te ^ 4 / 4 := by
  obtain ⟨q, hq, -⟩ := exists_isHopfFunction
  have hm := hq.mem_Icc hτ
  have hTe4 : 0 < Te ^ 4 := pow_pos hTe 4
  have h1 : |2 / 3 - q τ| ≤ 1 / 3 := abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩
  rw [h.temperature_pow_four hσ hTe hq hτ, hE, ← mul_sub, add_sub_add_left_eq_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * Te ^ 4)]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  ring

end PhysicsMath.Astrophysics.RadiativeTransfer
