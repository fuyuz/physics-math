module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.CondensedMatter.Electrons.Paramagnetism

/-!
# The free electron gas in three dimensions

Electrons with the energy `ħ²|k|²/(2m)` in a volume `V`, two spin states for every wave vector,
and `V/(2π)³` wave vectors per unit volume of `k`-space. Then the density of states is

`g(ε) = V (√(2m)/ħ)³ √ε / (2π²)`,

and with `ε_F = ħ²k_F²/(2m)` one has at zero temperature `N = V k_F³/(3π²)`,
`U = (3/5) N ε_F`, `g(ε_F) = 3N/(2ε_F)`. Hence `C = (π²/2) N T/ε_F` and `χ = 3 N μ_B²/(2 ε_F)`.

## Physical assumptions
- Those of `ElectronGas.lean` and `Paramagnetism.lean`.
- The density `V/(2π)³` of the one-particle states in `k`-space (periodic boundary conditions in a
  large box, or Weyl's law), an input; the energy `ħ²|k|²/(2m)`.

## Main results
- `freeStates_eq_integral`: the density of states is that of `k`-space
- `statesBelow_fermiEnergy`: `N = V k_F³/(3π²)`
- `integral_mul_freeDensity`: `U = (3/5) N ε_F`
- `tendsto_freeHeatCapacity`: `C/(N T) → π²/(2 ε_F)`
- `tendsto_freeSusceptibility`

## References
- A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*, Z. Phys.
  **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 2
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Real MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Topology

/-- The density of states `V (√(2m)/ħ)³ √ε / (2π²)` of free electrons with spin. -/
noncomputable def freeDensity (V m ħ ε : ℝ) : ℝ :=
  V * (√(2 * m) / ħ) ^ 3 / (2 * π ^ 2) * √ε

/-- The number of one-particle states with energy at most `ε`: two spin states times `V/(2π)³`
times the volume of `k`-space with `ħ²|k|²/(2m) ≤ ε`. -/
noncomputable def freeStates (V m ħ ε : ℝ) : ℝ :=
  2 * (V / (2 * π) ^ 3)
    * volume.real {k : EuclideanSpace ℝ (Fin 3) | ħ ^ 2 * ‖k‖ ^ 2 / (2 * m) ≤ ε}

/-- The Fermi energy `ħ²k_F²/(2m)`. -/
noncomputable def fermiEnergy (m ħ kF : ℝ) : ℝ := ħ ^ 2 * kF ^ 2 / (2 * m)

variable {V m ħ kF : ℝ}

theorem isDensityOfStates_free (hV : 0 ≤ V) (hħ : 0 ≤ ħ) (m : ℝ) :
    IsDensityOfStates (freeDensity V m ħ) := by
  set c := V * (√(2 * m) / ħ) ^ 3 / (2 * π ^ 2) with hc
  have c0 : 0 ≤ c := by positivity
  have nonneg : ∀ ε, 0 ≤ freeDensity V m ħ ε := fun ε => by
    rw [freeDensity, ← hc]
    positivity
  refine ⟨⟨(continuous_const.mul continuous_sqrt).measurable, ⟨c, 1, fun ε => ?_⟩, 0,
    fun ε hε => ?_⟩, nonneg⟩
  · rw [abs_of_nonneg (nonneg ε), freeDensity, ← hc, pow_one]
    refine mul_le_mul_of_nonneg_left ((sqrt_le_iff).2 ⟨by positivity, ?_⟩) c0
    have h1 := le_abs_self ε
    have h2 := abs_nonneg ε
    nlinarith
  · rw [freeDensity, sqrt_eq_zero_of_nonpos hε.le, mul_zero]

private theorem integral_Iic_eq_interval {f : ℝ → ℝ} (h0 : ∀ ε ≤ 0, f ε = 0) {E : ℝ}
    (hE : 0 ≤ E) : ∫ ε in Iic E, f ε = ∫ ε in (0 : ℝ)..E, f ε := by
  rw [intervalIntegral.integral_of_le hE]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
    fun x hx => h0 x (le_of_not_gt fun h => hx.2 ⟨h, hx.1⟩)

private theorem sqrt_pow_succ_integral (n : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    ∫ ε in (0 : ℝ)..E, ε ^ n * √ε = E ^ (n + 1) * √E * (2 / (2 * n + 3)) := by
  have e : ∀ ε ∈ uIcc 0 E, ε ^ n * √ε = ε ^ ((n : ℝ) + 1 / 2) := by
    intro ε hε
    rw [uIcc_of_le hE] at hε
    rw [rpow_add_of_nonneg hε.1 (Nat.cast_nonneg n) (by norm_num), rpow_natCast, sqrt_eq_rpow]
  have h : (-1 : ℝ) < (n : ℝ) + 1 / 2 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have s : (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [intervalIntegral.integral_congr e, integral_rpow (Or.inl h), s,
    zero_rpow (by positivity), sub_zero,
    rpow_add_of_nonneg hE (Nat.cast_nonneg _) (by norm_num), rpow_natCast, ← sqrt_eq_rpow]
  push_cast
  field_simp
  ring

theorem statesBelow_free (V m ħ : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    statesBelow (freeDensity V m ħ) E = V * (√(2 * m) / ħ) ^ 3 / (3 * π ^ 2) * (E * √E) := by
  have h := sqrt_pow_succ_integral 0 hE
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero, mul_zero] at h
  unfold statesBelow
  rw [integral_Iic_eq_interval (f := freeDensity V m ħ)
    (fun ε hε => by rw [freeDensity, sqrt_eq_zero_of_nonpos hε, mul_zero]) hE]
  unfold freeDensity
  rw [intervalIntegral.integral_const_mul, h]
  field_simp

private theorem sqrt_fermiEnergy (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 ≤ kF) :
    √(2 * m) / ħ * √(fermiEnergy m ħ kF) = kF := by
  have h : fermiEnergy m ħ kF = (ħ * kF / √(2 * m)) ^ 2 := by
    rw [fermiEnergy, div_pow, sq_sqrt (by positivity), mul_pow]
  rw [h, sqrt_sq (by positivity)]
  have h0 : √(2 * m) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  field_simp

theorem fermiEnergy_pos (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < kF) : 0 < fermiEnergy m ħ kF := by
  unfold fermiEnergy
  positivity

/-- **The number of electrons** `N = V k_F³/(3π²)`. -/
theorem statesBelow_fermiEnergy (V : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 ≤ kF) :
    statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) = V * kF ^ 3 / (3 * π ^ 2) := by
  have hE : 0 ≤ fermiEnergy m ħ kF := by
    unfold fermiEnergy
    positivity
  have h := sqrt_fermiEnergy hm hħ hk
  have e : (√(2 * m) / ħ) ^ 3 * (fermiEnergy m ħ kF * √(fermiEnergy m ħ kF)) = kF ^ 3 := by
    conv_rhs => rw [← h]
    rw [mul_pow, pow_succ (√(fermiEnergy m ħ kF)), sq_sqrt hE]
  rw [statesBelow_free V m ħ hE, ← e]
  ring

/-- **The density of states is that of `k`-space**: `∫_{-∞}^ε g` counts the states with
`ħ²|k|²/(2m) ≤ ε`. -/
theorem freeStates_eq_integral (V : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 ≤ kF) :
    freeStates V m ħ (fermiEnergy m ħ kF)
      = statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) := by
  have ball : {k : EuclideanSpace ℝ (Fin 3) | ħ ^ 2 * ‖k‖ ^ 2 / (2 * m) ≤ fermiEnergy m ħ kF}
      = Metric.closedBall 0 kF := by
    ext k
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, fermiEnergy,
      div_le_div_iff_of_pos_right (by positivity),
      mul_le_mul_iff_of_pos_left (by positivity), sq_le_sq₀ (norm_nonneg k) hk]
  have vol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) kF)
      = π * 4 / 3 * kF ^ 3 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [freeStates, ball, vol, statesBelow_fermiEnergy V hm hħ hk]
  field_simp
  ring

/-- **The energy at zero temperature** is `(3/5) N ε_F`. -/
theorem integral_mul_freeDensity (V : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (kF : ℝ) :
    ∫ ε in Iic (fermiEnergy m ħ kF), ε * freeDensity V m ħ ε
      = 3 / 5 * statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) * fermiEnergy m ħ kF := by
  have hE : 0 ≤ fermiEnergy m ħ kF := by
    unfold fermiEnergy
    positivity
  have h := sqrt_pow_succ_integral 1 hE
  simp only [pow_one, Nat.cast_one, mul_one] at h
  have e : (fun ε => ε * freeDensity V m ħ ε)
      = fun ε => V * (√(2 * m) / ħ) ^ 3 / (2 * π ^ 2) * (ε * √ε) := by
    funext ε
    rw [freeDensity]
    ring
  rw [statesBelow_free V m ħ hE, integral_Iic_eq_interval
    (f := fun ε => ε * freeDensity V m ħ ε)
    (fun ε hε => by rw [freeDensity, sqrt_eq_zero_of_nonpos hε, mul_zero, mul_zero]) hE,
    e, intervalIntegral.integral_const_mul, h]
  field_simp
  ring

/-- `g(ε_F) = 3N/(2ε_F)`. -/
theorem freeDensity_fermiEnergy (V : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < kF) :
    freeDensity V m ħ (fermiEnergy m ħ kF)
      = 3 * statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF)
        / (2 * fermiEnergy m ħ kF) := by
  have hE := fermiEnergy_pos hm hħ hk
  have h0 := hE.ne'
  rw [statesBelow_free V m ħ hE.le, freeDensity]
  field_simp

/-- **The heat capacity of free electrons**: `C/(N T) → π²/(2 ε_F)`. -/
theorem tendsto_freeHeatCapacity (hV : 0 < V) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < kF)
    {μ : ℝ → ℝ} (level : ∀ᶠ T in 𝓝[>] 0, electronNumber (freeDensity V m ħ) (μ T) T
      = statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF)) :
    Tendsto (fun T => deriv (fun t => electronEnergy (freeDensity V m ħ) (μ t) t) T
        / (statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) * T))
      (𝓝[>] 0) (𝓝 (π ^ 2 / (2 * fermiEnergy m ħ kF))) := by
  have hE := fermiEnergy_pos hm hħ hk
  have hN : 0 < statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) := by
    rw [statesBelow_fermiEnergy V hm hħ hk.le]
    positivity
  have hg : 0 < freeDensity V m ħ (fermiEnergy m ħ kF) := by
    rw [freeDensity_fermiEnergy V hm hħ hk]
    positivity
  have h := (tendsto_heatCapacity_fixed_number (isDensityOfStates_free hV.le hħ.le m)
    (continuous_const.mul continuous_sqrt).continuousAt hg level).div_const
    (statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF))
  have e : π ^ 2 / 3 * freeDensity V m ħ (fermiEnergy m ħ kF)
        / statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF)
      = π ^ 2 / (2 * fermiEnergy m ħ kF) := by
    have h1 := hN.ne'
    have h2 := hE.ne'
    rw [freeDensity_fermiEnergy V hm hħ hk]
    field_simp
  rw [e] at h
  exact h.congr fun T => by rw [div_div, mul_comm]

/-- **The Pauli susceptibility of free electrons**: `χ = 3 N μ_B²/(2 ε_F)`. -/
theorem tendsto_freeSusceptibility (hV : 0 < V) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < kF) (μB : ℝ)
    {μ : ℝ → ℝ} (hμ : Tendsto μ (𝓝[≠] 0) (𝓝 (fermiEnergy m ħ kF))) :
    Tendsto (fun B => magnetization (freeDensity V m ħ) μB (μ B) B / B) (𝓝[≠] 0)
      (𝓝 (3 * statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) * μB ^ 2
        / (2 * fermiEnergy m ħ kF))) := by
  have h := tendsto_magnetization_div (isDensityOfStates_free hV.le hħ.le m).toIsCutoffGrowth
    (continuous_const.mul continuous_sqrt).continuousAt (μB := μB) hμ
  have e : μB ^ 2 * freeDensity V m ħ (fermiEnergy m ħ kF)
      = 3 * statesBelow (freeDensity V m ħ) (fermiEnergy m ħ kF) * μB ^ 2
        / (2 * fermiEnergy m ħ kF) := by
    rw [freeDensity_fermiEnergy V hm hħ hk]
    ring
  exact e ▸ h

end PhysicsMath.CondensedMatter.Electrons
