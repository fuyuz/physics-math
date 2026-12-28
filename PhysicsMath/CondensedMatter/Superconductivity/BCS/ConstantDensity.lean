module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.CriticalTemperature
public import PhysicsMath.Mathematics.RiemannSum
public import PhysicsMath.Mathematics.TanhIntegral

/-!
# Constant density of states and the universal ratio

Bardeen, Cooper and Schrieffer's model: the density `N₀` of the energies `ξ` is constant for
`|ξ| ≤ ω` and zero outside, and `λ = G N₀` is the dimensionless coupling. The sum
`(G/2) ∑ tanh (E_k/2T)/E_k` becomes `λ ∫₀^ω tanh (E/2T)/E dξ`, `E = √(ξ² + |Δ|²)`.

* At `T = 0` the gap equation `1/λ = ∫₀^ω dξ/E` gives `Δ₀ = ω / sinh (1/λ)`.
* The critical temperature solves `1/λ = ∫₀^{ω/2T_c} tanh x / x dx`. It exists for every `λ > 0`,
  however small, and it is proportional to the cutoff `ω`. If `ω` is the energy of a phonon, this
  is the **isotope effect**.
* At weak coupling, `λ → 0`: `T_c ≈ (2 e^γ/π) ω e^{-1/λ}` and `2Δ₀/T_c → 2π/e^γ`, with Euler's
  constant `γ`. The ratio does not depend on the material.

## Physical assumptions
Those of `GapEquation.lean`; `k_B = 1`. The constant density of states with a sharp cutoff is an
input that describes the system.

## What is not proved
The integral is shown to be the limit of the finite sums for equally spaced energies
(`tendsto_pairSum_equallySpaced`, `tendsto_gapSq_equallySpaced`). Nothing is said about other
densities of states, about the dependence of `ω` on the mass of the ions, or about strong coupling
(Eliashberg).

## Main results
- `integral_inv_sqrt_eq_iff`, `tendsto_dosIntegral_zero_temperature`
- `existsUnique_continuumCriticalTemperature`, `continuumCriticalTemperature_eq_mul`
- `tendsto_continuumCriticalTemperature`: `T_c / (ω e^{-1/λ}) → 2 e^γ/π`
- `tendsto_gap_div_criticalTemperature`: `2Δ₀/T_c → 2π/e^γ`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {ω coupling T x Δ : ℝ}

/-- `∫₀^ω tanh (E/2T)/E dξ` with `E = √(ξ² + x)`, where `x = |Δ|²`. -/
noncomputable def dosIntegral (ω T x : ℝ) : ℝ := ∫ ξ in (0 : ℝ)..ω, pairKernel T √(ξ ^ 2 + x)

private theorem continuous_integrand (T x : ℝ) :
    Continuous fun ξ : ℝ => pairKernel T √(ξ ^ 2 + x) :=
  (continuous_pairKernel T).comp ((continuous_pow 2).add continuous_const).sqrt

/-- At `Δ = 0` the integral is `∫₀^{ω/2T} tanh x / x dx`. -/
theorem dosIntegral_zero (hT : 0 < T) (ω : ℝ) :
    dosIntegral ω T 0 = tanhIntegral (ω / (2 * T)) := by
  have h : ∀ ξ : ℝ, pairKernel T √(ξ ^ 2 + 0) = (2 * T)⁻¹ * tanhc (ξ / (2 * T)) := fun ξ => by
    rw [add_zero, sqrt_sq_eq_abs, pairKernel_abs hT, pairKernel, inv_mul_eq_div]
  simp only [dosIntegral, h, tanhIntegral]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ (mul_ne_zero two_ne_zero hT.ne'), zero_div,
    smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hT.ne')]

/-! ### Zero temperature -/

/-- `∫₀^ω dξ/√(ξ² + Δ²) = arsinh (ω/Δ)`. -/
theorem integral_inv_sqrt (hΔ : 0 < Δ) (ω : ℝ) :
    ∫ ξ in (0 : ℝ)..ω, (√(ξ ^ 2 + Δ ^ 2))⁻¹ = arsinh (ω / Δ) := by
  have h : ∀ ξ : ℝ, HasDerivAt (fun ξ => arsinh (ξ / Δ)) (√(ξ ^ 2 + Δ ^ 2))⁻¹ ξ := by
    intro ξ
    refine (((hasDerivAt_id ξ).div_const Δ).arsinh).congr_deriv ?_
    have h1 : ξ ^ 2 + Δ ^ 2 = (1 + (ξ / Δ) ^ 2) * Δ ^ 2 := by
      field_simp
      ring
    rw [h1, sqrt_mul (by positivity), sqrt_sq hΔ.le, smul_eq_mul, id, mul_inv, one_div]
  have hc : Continuous fun ξ : ℝ => (√(ξ ^ 2 + Δ ^ 2))⁻¹ :=
    ((continuous_pow 2).add continuous_const).sqrt.inv₀ fun ξ =>
      (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg ξ) (pow_pos hΔ 2))).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun ξ _ => h ξ) (hc.intervalIntegrable _ _), zero_div,
    arsinh_zero, sub_zero]

/-- The **gap at zero temperature** `Δ₀ = ω / sinh (1/λ)`. -/
noncomputable def zeroTemperatureGap (ω coupling : ℝ) : ℝ := ω / sinh (1 / coupling)

theorem zeroTemperatureGap_pos (hω : 0 < ω) (h : 0 < coupling) :
    0 < zeroTemperatureGap ω coupling :=
  div_pos hω (sinh_pos_iff.2 (one_div_pos.2 h))

/-- **The gap equation at zero temperature** holds exactly for `Δ = ω / sinh (1/λ)`. -/
theorem integral_inv_sqrt_eq_iff (hc : 0 < coupling) (hΔ : 0 < Δ) :
    ∫ ξ in (0 : ℝ)..ω, (√(ξ ^ 2 + Δ ^ 2))⁻¹ = 1 / coupling
      ↔ Δ = zeroTemperatureGap ω coupling := by
  have hs : 0 < sinh (1 / coupling) := sinh_pos_iff.2 (one_div_pos.2 hc)
  rw [integral_inv_sqrt hΔ, zeroTemperatureGap, ← sinh_injective.eq_iff, sinh_arsinh,
    div_eq_iff hΔ.ne', eq_div_iff hs.ne', mul_comm Δ, eq_comm]

/-- The integral of the gap equation tends to the one of zero temperature as `T → 0`. -/
theorem tendsto_dosIntegral_zero_temperature (ω : ℝ) (hx : 0 < x) :
    Tendsto (fun T => dosIntegral ω T x) (𝓝[>] 0)
      (𝓝 (∫ ξ in (0 : ℝ)..ω, (√(ξ ^ 2 + x))⁻¹)) := by
  have hE : ∀ ξ : ℝ, 0 < √(ξ ^ 2 + x) := fun ξ => sqrt_pos.2 (by positivity)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (√x)⁻¹)
    (Eventually.of_forall fun T => (continuous_integrand T x).aestronglyMeasurable) ?_
    _root_.intervalIntegrable_const (Eventually.of_forall fun ξ _ => ?_)
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    refine Eventually.of_forall fun ξ _ => ?_
    rw [Real.norm_of_nonneg (pairKernel_pos hT _).le]
    refine (pairKernel_lt_inv T (hE ξ)).le.trans ?_
    rw [one_div]
    exact inv_anti₀ (sqrt_pos.2 hx) (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  · have h : Tendsto (fun T : ℝ => √(ξ ^ 2 + x) / 2 * T⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos (hE ξ))
    have h2 := (tendsto_tanh_atTop.comp h).div_const √(ξ ^ 2 + x)
    rw [one_div] at h2
    refine h2.congr fun T => ?_
    rw [pairKernel_of_ne_zero (hE ξ).ne', Function.comp_apply, ← div_eq_mul_inv, div_div]

/-! ### The critical temperature -/

/-- For every `λ > 0` there is exactly one `X > 0` with `∫₀^X tanh x / x dx = 1/λ`. -/
private theorem existsUnique_tanhIntegral_eq (hc : 0 < coupling) :
    ∃! X, 0 < X ∧ tanhIntegral X = 1 / coupling := by
  have hlim : Tendsto tanhIntegral atTop atTop := by
    have h := tendsto_tanhIntegral_sub_log.add_atTop tendsto_log_atTop
    exact h.congr fun X => sub_add_cancel _ _
  obtain ⟨X₁, h1, h2⟩ := ((hlim.eventually_ge_atTop (1 / coupling)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨X, hX, he⟩ := intermediate_value_Icc h2 continuous_tanhIntegral.continuousOn
    (show 1 / coupling ∈ Icc (tanhIntegral 0) (tanhIntegral X₁) from
      ⟨by rw [tanhIntegral_zero]; exact (one_div_pos.2 hc).le, h1⟩)
  have hX0 : 0 < X := by
    refine lt_of_le_of_ne hX.1 fun h => (one_div_pos.2 hc).ne ?_
    rw [← he, ← h, tanhIntegral_zero]
  exact ⟨X, ⟨hX0, he⟩, fun Y hY => strictMono_tanhIntegral.injective (hY.2.trans he.symm)⟩

/-- **A critical temperature exists for every coupling `λ > 0`**, however small. -/
theorem existsUnique_continuumCriticalTemperature (hω : 0 < ω) (hc : 0 < coupling) :
    ∃! Tc, 0 < Tc ∧ coupling * dosIntegral ω Tc 0 = 1 := by
  obtain ⟨X, ⟨hX, he⟩, huniq⟩ := existsUnique_tanhIntegral_eq hc
  have hkey : ∀ Tc, 0 < Tc →
      (coupling * dosIntegral ω Tc 0 = 1 ↔ tanhIntegral (ω / (2 * Tc)) = 1 / coupling) := by
    intro Tc hTc
    rw [dosIntegral_zero hTc, eq_div_iff hc.ne', mul_comm]
  have hback : ω / (2 * (ω / (2 * X))) = X := by
    field_simp
  have hpos : 0 < ω / (2 * X) := div_pos hω (mul_pos two_pos hX)
  refine ⟨ω / (2 * X), ⟨hpos, (hkey _ hpos).2 (by rw [hback, he])⟩, fun T hT => ?_⟩
  have h := huniq (ω / (2 * T)) ⟨div_pos hω (mul_pos two_pos hT.1), (hkey T hT.1).1 hT.2⟩
  have hT0 := hT.1.ne'
  rw [← h]
  field_simp

open Classical in
/-- The **critical temperature** of the model, the solution of `λ ∫₀^ω tanh (ξ/2T)/ξ dξ = 1`. -/
noncomputable def continuumCriticalTemperature (ω coupling : ℝ) : ℝ :=
  if h : ∃ Tc, 0 < Tc ∧ coupling * dosIntegral ω Tc 0 = 1 then h.choose else 0

theorem continuumCriticalTemperature_spec (hω : 0 < ω) (hc : 0 < coupling) :
    0 < continuumCriticalTemperature ω coupling
      ∧ coupling * dosIntegral ω (continuumCriticalTemperature ω coupling) 0 = 1 := by
  have h := (existsUnique_continuumCriticalTemperature hω hc).exists
  rw [continuumCriticalTemperature, dite_eq_left h]
  exact h.choose_spec

private theorem tanhIntegral_continuum (hω : 0 < ω) (hc : 0 < coupling) :
    tanhIntegral (ω / (2 * continuumCriticalTemperature ω coupling)) = 1 / coupling := by
  obtain ⟨hT, h⟩ := continuumCriticalTemperature_spec hω hc
  rw [dosIntegral_zero hT] at h
  rw [eq_div_iff hc.ne', mul_comm, h]

/-- **The isotope effect**: `T_c` is proportional to the cutoff `ω`. -/
theorem continuumCriticalTemperature_eq_mul (hω : 0 < ω) (hc : 0 < coupling) :
    continuumCriticalTemperature ω coupling = ω * continuumCriticalTemperature 1 coupling := by
  obtain ⟨h1, he1⟩ := continuumCriticalTemperature_spec one_pos hc
  refine (existsUnique_continuumCriticalTemperature hω hc).unique
    (continuumCriticalTemperature_spec hω hc) ⟨mul_pos hω h1, ?_⟩
  have h : ω / (2 * (ω * continuumCriticalTemperature 1 coupling))
      = 1 / (2 * continuumCriticalTemperature 1 coupling) := by
    have := h1.ne'
    field_simp
  rw [dosIntegral_zero (mul_pos hω h1), h, ← dosIntegral_zero h1, he1]

/-! ### Weak coupling -/

/-- `e^{1/λ} / X → 4 e^γ/π`, where `X = ω/2T_c`. -/
private theorem tendsto_exp_div (hω : 0 < ω) :
    Tendsto (fun coupling =>
        exp (1 / coupling) / (ω / (2 * continuumCriticalTemperature ω coupling)))
      (𝓝[>] 0) (𝓝 (4 * exp eulerMascheroniConstant / π)) := by
  set X : ℝ → ℝ := fun c => ω / (2 * continuumCriticalTemperature ω c) with hX
  have hXpos : ∀ c, 0 < c → 0 < X c := fun c hc =>
    div_pos hω (mul_pos two_pos (continuumCriticalTemperature_spec hω hc).1)
  have hXtop : Tendsto X (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have h : Tendsto (fun c : ℝ => 1 / c) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    filter_upwards [h.eventually_gt_atTop (tanhIntegral M), self_mem_nhdsWithin]
      with c h1 (hc : 0 < c)
    rw [← tanhIntegral_continuum hω hc] at h1
    exact (strictMono_tanhIntegral.lt_iff_lt.1 h1).le
  have h := (continuous_exp.tendsto _).comp (tendsto_tanhIntegral_sub_log.comp hXtop)
  rw [exp_log (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have h1 : tanhIntegral (X c) = 1 / c := tanhIntegral_continuum hω hc
  rw [Function.comp_apply, Function.comp_apply, h1, exp_sub, exp_log (hXpos c hc)]

/-- **The critical temperature at weak coupling**: `T_c / (ω e^{-1/λ}) → 2 e^γ/π`. -/
theorem tendsto_continuumCriticalTemperature (hω : 0 < ω) :
    Tendsto (fun coupling =>
        continuumCriticalTemperature ω coupling / (ω * exp (-(1 / coupling))))
      (𝓝[>] 0) (𝓝 (2 * exp eulerMascheroniConstant / π)) := by
  have h := (tendsto_exp_div hω).div_const 2
  have e : 4 * exp eulerMascheroniConstant / π / 2 = 2 * exp eulerMascheroniConstant / π := by
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hT := (continuumCriticalTemperature_spec hω hc).1.ne'
  have hω' := hω.ne'
  rw [exp_neg]
  field_simp

/-- **The universal ratio** of Bardeen, Cooper and Schrieffer: `2Δ₀/T_c → 2π/e^γ` at weak
coupling. -/
theorem tendsto_gap_div_criticalTemperature (hω : 0 < ω) :
    Tendsto (fun coupling =>
        2 * zeroTemperatureGap ω coupling / continuumCriticalTemperature ω coupling)
      (𝓝[>] 0) (𝓝 (2 * π / exp eulerMascheroniConstant)) := by
  have h0 : Tendsto (fun c : ℝ => exp (-(1 / c)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun c : ℝ => 1 / c) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).pow 2
  have h := (tendsto_const_nhds (x := (8 : ℝ))).div
    ((tendsto_exp_div hω).mul (h0.const_sub 1))
    (by rw [sub_zero, mul_one]; positivity)
  have e : 8 / (4 * exp eulerMascheroniConstant / π * (1 - 0))
      = 2 * π / exp eulerMascheroniConstant := by
    have := pi_ne_zero
    field_simp
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have hT := (continuumCriticalTemperature_spec hω hc).1.ne'
  have hω' := hω.ne'
  have hs : 0 < sinh (1 / c) := sinh_pos_iff.2 (one_div_pos.2 hc)
  have he : exp (1 / c) * (1 - exp (-(1 / c)) ^ 2) = 2 * sinh (1 / c) := by
    rw [sinh_eq, exp_neg]
    field_simp
  rw [Pi.div_apply, zeroTemperatureGap, div_mul_eq_mul_div, he]
  field_simp
  ring

/-! ### Equally spaced energies -/

/-- The energies `ξ_j = -ω + (j + 1/2) 2ω/n`, `j < n`: the density of states `n/2ω` for
`|ξ| < ω`. -/
noncomputable def equallySpaced (ω : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun j => -ω + 2 * ω * ((j : ℝ) + 1 / 2) / n

/-- The midpoint Riemann sums of a continuous function on `[-ω, ω]`. -/
private theorem tendsto_midpoint_sum {f : ℝ → ℝ} (hf : Continuous f) (hω : 0 < ω) :
    Tendsto (fun n : ℕ => (∑ j, f (equallySpaced ω n j)) / n) atTop
      (𝓝 ((∫ ξ in -ω..ω, f ξ) / (2 * ω))) := by
  set Φ : ℝ × (Fin 1 → ℝ) → ℝ := fun p => f (-ω + 2 * ω * (p.2 0 + p.1 / 2)) with hΦ
  have hc : Continuous Φ := hf.comp (by fun_prop)
  have h := tendsto_cubeRiemannSum_family hc
  have hint : ∫ y in Icc (0 : Fin 1 → ℝ) 1, Φ (0, y) = (∫ ξ in -ω..ω, f ξ) / (2 * ω) := by
    have h1 : ∫ y in Icc (0 : Fin 1 → ℝ) 1, Φ (0, y)
        = ∫ t in Icc (0 : ℝ) 1, f (-ω + 2 * ω * t) := by
      have hmp := volume_preserving_funUnique (Fin 1) ℝ
      have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc (0 : ℝ) 1
          = Icc (0 : Fin 1 → ℝ) 1 := by
        ext y
        simp [Pi.le_def, Fin.forall_fin_one]
      rw [← hpre]
      simp only [hΦ, zero_div, add_zero]
      exact hmp.setIntegral_preimage_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
        (fun t => f (-ω + 2 * ω * t)) (Icc 0 1)
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_mul _ (mul_ne_zero two_ne_zero hω.ne'), smul_eq_mul,
      inv_mul_eq_div]
    congr 2 <;> ring
  rw [hint] at h
  refine h.congr fun n => ?_
  rw [pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun x => ?_
  simp only [hΦ, Equiv.funUnique_apply, equallySpaced, Fin.default_eq_zero]
  congr 1
  ring

/-- **The finite sums converge to the integral**: with `n` equally spaced energies and the
coupling `G = 2ωλ/n`, `(G/2) ∑ tanh (E_j/2T)/E_j → λ ∫₀^ω tanh (E/2T)/E dξ`. -/
theorem tendsto_pairSum_equallySpaced (hω : 0 < ω) (coupling T x : ℝ) :
    Tendsto (fun n : ℕ => 2 * ω * coupling / n / 2 * pairSum (equallySpaced ω n) T x) atTop
      (𝓝 (coupling * dosIntegral ω T x)) := by
  have h := (tendsto_midpoint_sum (continuous_integrand T x) hω).const_mul (ω * coupling)
  have heven : ∫ ξ in -ω..ω, pairKernel T √(ξ ^ 2 + x) = 2 * dosIntegral ω T x := by
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun ξ => pairKernel T √(ξ ^ 2 + x)) volume a b :=
      fun a b => (continuous_integrand T x).intervalIntegrable a b
    have hneg : ∫ ξ in -ω..0, pairKernel T √(ξ ^ 2 + x) = dosIntegral ω T x := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := ω)
        (fun ξ => pairKernel T √(ξ ^ 2 + x))
      simp only [neg_sq, neg_zero] at h
      rw [dosIntegral, h]
    rw [← integral_add_adjacent_intervals (hi _ 0) (hi 0 _), hneg, two_mul, dosIntegral]
  have e : ω * coupling * ((∫ ξ in -ω..ω, pairKernel T √(ξ ^ 2 + x)) / (2 * ω))
      = coupling * dosIntegral ω T x := by
    rw [heven]
    have := hω.ne'
    field_simp
  rw [e] at h
  refine h.congr fun n => ?_
  rw [pairSum]
  ring

/-- **The gap of the finite system tends to the gap of the integral equation**: if `x > 0` solves
`λ ∫₀^ω tanh (E/2T)/E dξ = 1`, then `gapSq` of `n` equally spaced energies tends to `x`. -/
theorem tendsto_gapSq_equallySpaced (hω : 0 < ω) (hc : 0 < coupling) (hT : 0 < T) (hx : 0 < x)
    (h : coupling * dosIntegral ω T x = 1) :
    Tendsto (fun n : ℕ => gapSq (equallySpaced ω n) (2 * ω * coupling / n) T) atTop (𝓝 x) := by
  -- the integral decreases strictly with `x`
  have hanti : ∀ a b : ℝ, 0 ≤ a → a < b → dosIntegral ω T b < dosIntegral ω T a := by
    intro a b ha hab
    have hlt : ∀ ξ : ℝ, pairKernel T √(ξ ^ 2 + b) < pairKernel T √(ξ ^ 2 + a) := fun ξ =>
      strictAntiOn_pairKernel hT (sqrt_nonneg _) (sqrt_nonneg _)
        (sqrt_lt_sqrt (add_nonneg (sq_nonneg _) ha) (by linarith))
    exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt hω
      (continuous_integrand T b).continuousOn (continuous_integrand T a).continuousOn
      (fun ξ _ => (hlt ξ).le) ⟨0, left_mem_Icc.2 hω.le, hlt 0⟩
  have hG : ∀ᶠ n : ℕ in atTop, 0 < 2 * ω * coupling / n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos (mul_pos (mul_pos two_pos hω) hc) (Nat.cast_pos.2 hn)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun n => h0.trans_le (gapSq_nonneg _ _ _)
    have h1 : 1 < coupling * dosIntegral ω T a :=
      h ▸ mul_lt_mul_of_pos_left (hanti a x h0 ha) hc
    filter_upwards [(tendsto_pairSum_equallySpaced hω coupling T a).eventually_const_lt h1, hG]
      with n hn hGn
    exact (lt_gapSq_iff hT hGn h0).2 hn
  · have h1 : coupling * dosIntegral ω T b < 1 :=
      h ▸ mul_lt_mul_of_pos_left (hanti x b hx.le hb) hc
    filter_upwards [(tendsto_pairSum_equallySpaced hω coupling T b).eventually_lt_const h1, hG]
      with n hn hGn
    exact (gapSq_lt_iff hT hGn (hx.trans hb)).2 hn

end PhysicsMath.CondensedMatter.Superconductivity.BCS
