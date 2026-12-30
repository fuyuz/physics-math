module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.HalfLineLimits

/-!
# A layer that only scatters: the moments, and white clouds

In a plane layer `0 ≤ τ ≤ t` in radiative equilibrium, or that only scatters, the source function
is the mean intensity: `μ ∂I/∂τ = I - J`. Then the flux `H = ½∫μI dμ` does not depend on the depth,
and `K = ½∫μ²I dμ` has the derivative `H`.

If isotropic light of intensity `I₀` falls on one side (`τ = t`, towards `τ = 0`) and none on the
other, and `0 ≤ I ≤ I₀`, then **at most the fraction `4/(3t)` of the incident flux comes
through**, because `K` increases by `Ht` and lies between `0` and `I₀/3`. So thick clouds are white
from above: they reflect almost all light.

## Physical assumptions
- The equation of transfer `μ ∂I/∂τ = I - J` of a plane layer with isotropic scattering (no
  absorption) is an input that describes the system.

## Main definitions
- `IsConservativeLayer t I`, `meanLight` (`J`), `layerFlux` (`H`), `layerPressure` (`K`)

## Main results
- `IsConservativeLayer.layerFlux_eq`: `H` does not depend on the depth
- `IsConservativeLayer.layerPressure_eq`: `K(τ) = K(0) + H τ`
- `IsConservativeLayer.transmission_le`: the fraction transmitted is at most `4/(3t)`

## Not covered
The existence of a solution with these boundary values.

## References
- A. Schuster, *Radiation Through a Foggy Atmosphere*, Astrophys. J. 21, 1 (1905)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval

namespace PhysicsMath.Astrophysics.RadiativeTransfer

/-- The mean intensity `J = ½∫_{-1}^1 I dμ`. -/
noncomputable def meanLight (I : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ := (∫ μ in (-1 : ℝ)..1, I τ μ) / 2

/-- The flux `H = ½∫_{-1}^1 μ I dμ`. -/
noncomputable def layerFlux (I : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ := (∫ μ in (-1 : ℝ)..1, μ * I τ μ) / 2

/-- The radiation pressure `K = ½∫_{-1}^1 μ² I dμ`. -/
noncomputable def layerPressure (I : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, μ ^ 2 * I τ μ) / 2

/-- A bounded solution of the equation of transfer `μ ∂I/∂τ = I - J` in the layer `0 ≤ τ ≤ t`. -/
structure IsConservativeLayer (t : ℝ) (I : ℝ → ℝ → ℝ) : Prop where
  integrable : ∀ τ ∈ Icc 0 t, IntervalIntegrable (I τ) volume (-1) 1
  bounded : ∃ M : ℝ, ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1, |I τ μ| ≤ M
  transfer : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1,
    HasDerivAt (fun τ => μ * I τ μ) (I τ μ - meanLight I τ) τ

variable {t τ M I₀ : ℝ} {I : ℝ → ℝ → ℝ}

private theorem mem_of_mem_uIoc {μ : ℝ} (h : μ ∈ Ι (-1 : ℝ) 1) : μ ∈ Icc (-1 : ℝ) 1 := by
  rw [uIoc_of_le (by norm_num)] at h
  exact Ioc_subset_Icc_self h

namespace IsConservativeLayer

private theorem abs_meanLight_le (hM : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1, |I τ μ| ≤ M)
    (hτ : τ ∈ Icc 0 t) : |meanLight I τ| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1) (C := M)
    (f := I τ) fun μ hμ => hM τ hτ μ (mem_of_mem_uIoc hμ)
  rw [show |(1 : ℝ) - -1| = 2 by norm_num, Real.norm_eq_abs] at h
  rw [meanLight, abs_div, abs_two, div_le_iff₀ two_pos]
  exact h

/-- The moment `½∫ μ^{n+1} I` has the derivative `½∫ μⁿ (I - J)`, in the sense of a derivative at
the inner points and continuity up to the boundary. -/
private theorem moment (h : IsConservativeLayer t I) (n : ℕ) :
    ContinuousOn (fun τ => ∫ μ in (-1 : ℝ)..1, μ ^ (n + 1) * I τ μ) (Icc 0 t) ∧
      ∀ τ ∈ Ioo 0 t, HasDerivAt (fun τ => ∫ μ in (-1 : ℝ)..1, μ ^ (n + 1) * I τ μ)
        (∫ μ in (-1 : ℝ)..1, μ ^ n * (I τ μ - meanLight I τ)) τ := by
  obtain ⟨M, hM⟩ := h.bounded
  have hi : ∀ τ ∈ Icc 0 t, ∀ k : ℕ,
      IntervalIntegrable (fun μ => μ ^ k * I τ μ) volume (-1) 1 := fun τ hτ k =>
    (h.integrable τ hτ).continuousOn_mul (continuous_pow k).continuousOn
  have hd : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun τ => μ ^ (n + 1) * I τ μ) (μ ^ n * (I τ μ - meanLight I τ)) τ :=
    fun τ hτ μ hμ => by
      have := (h.transfer τ hτ μ hμ).const_mul (μ ^ n)
      simp only [← mul_assoc, ← pow_succ] at this
      exact this
  have hb : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1,
      ‖μ ^ n * (I τ μ - meanLight I τ)‖ ≤ M + M := fun τ hτ μ hμ => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_le.2 hμ))).trans ?_
    exact (abs_sub _ _).trans (add_le_add (hM τ hτ μ hμ) (abs_meanLight_le hM hτ))
  have hlip : ∀ μ ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t,
      ‖μ ^ (n + 1) * I y μ - μ ^ (n + 1) * I x μ‖ ≤ (M + M) * ‖y - x‖ := fun μ hμ x hx y hy =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 t)
      (fun τ hτ => (hd τ hτ μ hμ).hasDerivWithinAt) (fun τ hτ => hb τ hτ μ hμ)
      (convex_Icc _ _) hx hy
  refine ⟨?_, fun τ hτ => ?_⟩
  · intro x hx
    have h0 : Tendsto (fun y => (M + M) * ‖y - x‖ * 2) (𝓝[Icc 0 t] x) (𝓝 0) := by
      have hc : Continuous fun y : ℝ => (M + M) * ‖y - x‖ * 2 := by fun_prop
      have := (hc.tendsto x).mono_left (nhdsWithin_le_nhds (s := Icc 0 t))
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ => norm_nonneg _) (eventually_mem_nhdsWithin.mono fun y hy => ?_) h0)
    rw [← intervalIntegral.integral_sub (hi y hy _) (hi x hx _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (M + M) * ‖y - x‖)
      fun μ hμ => hlip μ (mem_of_mem_uIoc hμ) x hx y hy).trans_eq ?_
    norm_num
  · have hτ' := Ioo_subset_Icc_self hτ
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (-1 : ℝ)) (b := 1) (x₀ := τ) (s := Ioo 0 t)
      (F := fun τ μ => μ ^ (n + 1) * I τ μ) (F' := fun τ μ => μ ^ n * (I τ μ - meanLight I τ))
      (bound := fun _ => M + M) (Ioo_mem_nhds hτ.1 hτ.2) ?_ (hi τ hτ' _) ?_ ?_
      intervalIntegrable_const ?_).2
    · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with x hx
      exact (hi x (Ioo_subset_Icc_self hx) _).aestronglyMeasurable_restrict_uIoc
    · exact (((h.integrable τ hτ').sub intervalIntegrable_const).continuousOn_mul
        (continuous_pow n).continuousOn).aestronglyMeasurable_restrict_uIoc
    · exact ae_of_all _ fun μ hμ x hx => hb x (Ioo_subset_Icc_self hx) μ (mem_of_mem_uIoc hμ)
    · exact ae_of_all _ fun μ hμ x hx => hd x (Ioo_subset_Icc_self hx) μ (mem_of_mem_uIoc hμ)

private theorem integral_sub_mean (h : IsConservativeLayer t I) (hτ : τ ∈ Icc 0 t) :
    ∫ μ in (-1 : ℝ)..1, (I τ μ - meanLight I τ) = 0 := by
  rw [intervalIntegral.integral_sub (h.integrable τ hτ) intervalIntegrable_const,
    intervalIntegral.integral_const, meanLight, smul_eq_mul]
  ring

private theorem continuousOn_layerFlux (h : IsConservativeLayer t I) :
    ContinuousOn (layerFlux I) (Icc 0 t) := by
  have := (h.moment 0).1
  simp only [zero_add, pow_one] at this
  exact this.div_const 2

/-- **The flux does not depend on the depth.** -/
theorem layerFlux_eq (h : IsConservativeLayer t I) (hτ : τ ∈ Icc 0 t) :
    layerFlux I τ = layerFlux I 0 := by
  have hd : ∀ x ∈ Ioo 0 t, HasDerivAt (layerFlux I) 0 x := fun x hx => by
    have := (h.moment 0).2 x hx
    simp only [zero_add, pow_one, pow_zero, one_mul] at this
    rw [h.integral_sub_mean (Ioo_subset_Icc_self hx)] at this
    have e : layerFlux I = fun τ => (∫ μ in (-1 : ℝ)..1, μ * I τ μ) / 2 := rfl
    rw [e, ← zero_div (2 : ℝ)]
    exact this.div_const 2
  rcases hτ.1.eq_or_lt with h0 | h0
  · rw [← h0]
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (layerFlux I) (fun _ => 0) h0
    (h.continuousOn_layerFlux.mono (Icc_subset_Icc le_rfl hτ.2))
    (fun x hx => hd x ⟨hx.1, hx.2.trans_le hτ.2⟩)
  rw [eq_comm, div_eq_zero_iff, sub_eq_zero] at he
  exact he.resolve_right (by rw [sub_zero]; exact h0.ne')

/-- **`K' = H`**: `K(τ) = K(0) + H τ`. -/
theorem layerPressure_eq (h : IsConservativeLayer t I) (hτ : τ ∈ Icc 0 t) :
    layerPressure I τ = layerPressure I 0 + layerFlux I 0 * τ := by
  have hc : ContinuousOn (layerPressure I) (Icc 0 t) := (h.moment 1).1.div_const 2
  have hd : ∀ x ∈ Ioo 0 t, HasDerivAt (layerPressure I) (layerFlux I 0) x := fun x hx => by
    have hx' := Ioo_subset_Icc_self hx
    have := (h.moment 1).2 x hx
    have e : ∫ μ in (-1 : ℝ)..1, μ ^ 1 * (I x μ - meanLight I x)
        = ∫ μ in (-1 : ℝ)..1, μ * I x μ := by
      have i1 : IntervalIntegrable (fun μ => μ * I x μ) volume (-1) 1 :=
        (h.integrable x hx').continuousOn_mul continuousOn_id
      have i2 : IntervalIntegrable (fun μ : ℝ => μ * meanLight I x) volume (-1) 1 :=
        (by fun_prop : Continuous fun μ : ℝ => μ * meanLight I x).intervalIntegrable _ _
      simp only [pow_one, mul_sub]
      rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_mul_const, integral_id]
      norm_num
    rw [e] at this
    refine (this.div_const 2).congr_deriv ?_
    exact h.layerFlux_eq hx'
  rcases hτ.1.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, add_zero]
  obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope (layerPressure I) (fun _ => layerFlux I 0) h0
    (hc.mono (Icc_subset_Icc le_rfl hτ.2)) (fun x hx => hd x ⟨hx.1, hx.2.trans_le hτ.2⟩)
  rw [sub_zero, eq_div_iff h0.ne'] at he
  linarith

/-- **A thick layer lets little light through**: with isotropic light `I₀` from the side `τ = t`,
none from the side `τ = 0` and `0 ≤ I ≤ I₀`, the flux that leaves at `τ = 0` is at most the
fraction `4/(3t)` of the incident flux `∫₀¹ μ I₀ dμ`. -/
theorem transmission_le (h : IsConservativeLayer t I) (ht : 0 < t)
    (h0 : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ I τ μ)
    (h1 : ∀ τ ∈ Icc 0 t, ∀ μ ∈ Icc (-1 : ℝ) 1, I τ μ ≤ I₀)
    (hsurf : ∀ μ ∈ Ico (-1 : ℝ) 0, I 0 μ = 0) :
    ∫ μ in (0 : ℝ)..1, μ * I 0 μ ≤ 4 / (3 * t) * ∫ μ in (0 : ℝ)..1, μ * I₀ := by
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have htt : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have i2 : ∀ τ ∈ Icc 0 t, IntervalIntegrable (fun μ => μ ^ 2 * I τ μ) volume (-1) 1 :=
    fun τ hτ => (h.integrable τ hτ).continuousOn_mul (continuous_pow 2).continuousOn
  have hK0 : 0 ≤ layerPressure I 0 := by
    refine div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun μ hμ => ?_) zero_le_two
    exact mul_nonneg (sq_nonneg _) (h0 0 hz μ hμ)
  have hKt : layerPressure I t ≤ I₀ / 3 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (i2 t htt)
      ((by fun_prop : Continuous fun μ : ℝ => μ ^ 2 * I₀).intervalIntegrable _ _) fun μ hμ =>
      mul_le_mul_of_nonneg_left (h1 t htt μ hμ) (sq_nonneg _)
    rw [intervalIntegral.integral_mul_const, integral_pow] at hm
    rw [layerPressure, div_le_iff₀ two_pos]
    refine hm.trans_eq ?_
    norm_num
    ring
  have hHt : layerFlux I 0 * t ≤ I₀ / 3 := by
    linarith [h.layerPressure_eq htt]
  have hH : layerFlux I 0 = (∫ μ in (0 : ℝ)..1, μ * I 0 μ) / 2 := by
    have i : IntervalIntegrable (fun μ => μ * I 0 μ) volume (-1) 1 :=
      (h.integrable 0 hz).continuousOn_mul continuousOn_id
    have iA : IntervalIntegrable (fun μ => μ * I 0 μ) volume (-1) 0 :=
      i.mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc le_rfl zero_le_one)
    have iB : IntervalIntegrable (fun μ => μ * I 0 μ) volume 0 1 :=
      i.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
        exact Icc_subset_Icc (by norm_num) le_rfl)
    have e : ∫ μ in (-1 : ℝ)..0, μ * I 0 μ = 0 := by
      refine (intervalIntegral.integral_congr fun μ hμ => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by norm_num)] at hμ
      rcases hμ.2.eq_or_lt with h2 | h2
      · simp [h2]
      · rw [hsurf μ ⟨hμ.1, h2⟩, mul_zero]
    rw [layerFlux, ← intervalIntegral.integral_add_adjacent_intervals iA iB, e, zero_add]
  have e : ∫ μ in (0 : ℝ)..1, μ * I₀ = I₀ / 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [e, show 4 / (3 * t) * (I₀ / 2) = 2 * (I₀ / (3 * t)) by
    field_simp
    ring]
  have h3 : layerFlux I 0 ≤ I₀ / (3 * t) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * t)]
    linarith
  linarith

end IsConservativeLayer

end PhysicsMath.Astrophysics.RadiativeTransfer
