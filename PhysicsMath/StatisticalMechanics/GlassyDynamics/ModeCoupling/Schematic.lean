module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.ModeCoupling.NonergodicityParameter

/-!
# Schematic mode-coupling models: the two kinds of glass transition

The kernel `F(x) = v₁ x + v₂ x²`, with coupling constants `v₁, v₂ ≥ 0`. The nonergodicity parameter
`f`, to which the correlation tends, is

* for `F = v x²` (Leutheusser; Bengtzelius, Götze and Sjölander): `0` for `v < 4` and
  `(1 + √(1 - 4/v))/2 ≥ ½` for `v ≥ 4`. At `v = 4` it **jumps** from `0` to `½` and has a
  square root singularity above the jump.
* for `F = v x`: `0` for `v ≤ 1` and `1 - 1/v` for `v ≥ 1`: it is **continuous**.
* for `F = v₁ x + v₂ x²`: the transition is continuous on the line `v₁ = 1`, `v₂ ≤ 1`, and
  discontinuous on the line `v₁ = 2√v₂ - v₂`, `v₂ > 1`, with the jump `1 - 1/√v₂`. The two lines
  meet at `v₁ = v₂ = 1`.

These are models with a few constants in place of the structure of a liquid.

## Physical assumptions (inputs that describe the system)
The mode-coupling equation (`Solution.lean`) with these kernels.

## Main definitions
- `schematicKernel v₁ v₂`, `schematicParameter v₁ v₂`

## Main results
- `isNonergodicityParameter_schematic_zero`, `isNonergodicityParameter_schematic`
- `isNonergodicityParameter_quadratic`, `isNonergodicityParameter_linear`
- `tendsto_quadratic_liquid`, `tendsto_quadratic_glass`
- `tendsto_quadraticParameter_sqrt`: the square root singularity

## References
- E. Leutheusser, *Dynamical model of the liquid-glass transition*, Phys. Rev. A **29**, 2765 (1984)
- U. Bengtzelius, W. Götze, A. Sjölander, *Dynamics of supercooled liquids and the glass
  transition*, J. Phys. C **17**, 5915 (1984)
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {v v₁ v₂ : ℝ} {φ φ' : ℝ → ℝ}

/-- The kernel `F(x) = v₁ x + v₂ x²` of the schematic models. -/
def schematicKernel (v₁ v₂ x : ℝ) : ℝ := v₁ * x + v₂ * x ^ 2

theorem isMemoryKernel_schematic (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂) :
    IsMemoryKernel (schematicKernel v₁ v₂) where
  contDiff := by
    unfold schematicKernel
    fun_prop
  monotoneOn x hx y _ hxy := add_le_add (mul_le_mul_of_nonneg_left hxy h₁)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy 2) h₂)
  nonneg_zero := by simp [schematicKernel]

/-- The largest root `(v₂ - v₁ + √((v₁ + v₂)² - 4 v₂)) / (2 v₂)` of `(1 - f)(v₁ + v₂ f) = 1`. -/
noncomputable def schematicParameter (v₁ v₂ : ℝ) : ℝ :=
  (v₂ - v₁ + √((v₁ + v₂) ^ 2 - 4 * v₂)) / (2 * v₂)

/-- **The liquid side**: below the two transition lines the correlation is forgotten
completely. -/
theorem isNonergodicityParameter_schematic_zero (h₁ : 0 ≤ v₁) (h₂ : 0 ≤ v₂)
    (h : v₁ ≤ 1 ∧ v₂ ≤ 1 ∨ 1 ≤ v₂ ∧ v₁ + v₂ < 2 * √v₂) :
    IsNonergodicityParameter (schematicKernel v₁ v₂) 0 := by
  refine ⟨⟨left_mem_Icc.2 zero_le_one, by simp [schematicKernel]⟩, fun x ⟨hx, hfix⟩ => ?_⟩
  by_contra hx0
  rw [not_le] at hx0
  have hroot : (1 - x) * (v₁ + v₂ * x) = 1 := by
    refine mul_right_cancel₀ hx0.ne' ?_
    rw [schematicKernel] at hfix
    linear_combination -1 * hfix
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 : v₁ + v₂ * x ≤ 1 + x := add_le_add h1 (mul_le_of_le_one_left hx0.le h2)
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hx.2)
    nlinarith [mul_pos hx0 hx0]
  · have hs : √v₂ ^ 2 = v₂ := Real.sq_sqrt h₂
    have hdisc : (v₁ + v₂) ^ 2 < 4 * v₂ := by
      have := pow_lt_pow_left₀ h2 (add_nonneg h₁ h₂) two_ne_zero
      nlinarith
    nlinarith [sq_nonneg (2 * v₂ * x - (v₂ - v₁))]

/-- **The glass side**: on and beyond the transition lines the nonergodicity parameter is the
largest root of `(1 - f)(v₁ + v₂ f) = 1`. -/
theorem isNonergodicityParameter_schematic (h₁ : 0 ≤ v₁) (h₂ : 0 < v₂)
    (h : 1 ≤ v₁ ∨ 1 ≤ v₂ ∧ 2 * √v₂ ≤ v₁ + v₂) :
    IsNonergodicityParameter (schematicKernel v₁ v₂) (schematicParameter v₁ v₂) := by
  set d := (v₁ + v₂) ^ 2 - 4 * v₂ with hd
  have hd0 : 0 ≤ d := by
    rcases h with h | ⟨_, h⟩
    · nlinarith [sq_nonneg (v₁ - v₂), mul_le_mul_of_nonneg_left h h₂.le]
    · have hs : √v₂ ^ 2 = v₂ := Real.sq_sqrt h₂.le
      have := pow_le_pow_left₀ (by positivity) h 2
      nlinarith
  have hsd : √d ^ 2 = d := Real.sq_sqrt hd0
  set f := schematicParameter v₁ v₂ with hf
  have hfv : 2 * v₂ * f = v₂ - v₁ + √d := by
    rw [hf, schematicParameter, ← hd]
    field_simp
  have hroot : (1 - f) * (v₁ + v₂ * f) = 1 := by
    refine mul_left_cancel₀ (show 4 * v₂ ≠ 0 by positivity) ?_
    linear_combination (-(2 * v₂ * f - (v₂ - v₁) + √d)) * hfv + (-1) * hsd + (-1) * hd
  have hf0 : 0 ≤ f := by
    have h0 : 0 ≤ v₂ - v₁ + √d := by
      rcases le_or_gt v₁ v₂ with h' | h'
      · linarith [Real.sqrt_nonneg d]
      · have h1 : 1 ≤ v₁ := by
          rcases h with h | ⟨h, _⟩
          exacts [h, h.trans h'.le]
        have : v₁ - v₂ ≤ √d := by
          refine Real.le_sqrt_of_sq_le ?_
          nlinarith [mul_le_mul_of_nonneg_left h1 h₂.le]
        linarith
    rw [← hfv] at h0
    exact nonneg_of_mul_nonneg_right h0 (by positivity)
  have hf1 : f ≤ 1 := by
    by_contra hc
    rw [not_le] at hc
    have : (1 - f) * (v₁ + v₂ * f) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (add_nonneg h₁ (mul_nonneg h₂.le hf0))
    linarith
  refine ⟨⟨⟨hf0, hf1⟩, ?_⟩, fun x ⟨hx, hfix⟩ => ?_⟩
  · rw [schematicKernel]
    linear_combination (-f) * hroot
  rcases hx.1.eq_or_lt with h0 | h0
  · exact h0 ▸ hf0
  have hx' : (1 - x) * (v₁ + v₂ * x) = 1 := by
    refine mul_right_cancel₀ h0.ne' ?_
    rw [schematicKernel] at hfix
    linear_combination -1 * hfix
  have hsq : (2 * v₂ * x - (v₂ - v₁)) ^ 2 = √d ^ 2 := by
    rw [hsd, hd]
    linear_combination (-4 * v₂) * hx'
  have h3 := (abs_le_of_sq_le_sq' hsq.le (Real.sqrt_nonneg _)).2
  exact le_of_mul_le_mul_left (show 2 * v₂ * x ≤ 2 * v₂ * f by linarith) (by positivity)

/-- On the discontinuous line `v₁ = 2√v₂ - v₂` the parameter is `1 - 1/√v₂`: for `v₂ > 1` it jumps
from `0` to this value, and the jump vanishes at `v₂ = 1`. -/
theorem schematicParameter_line (h₂ : 0 < v₂) :
    schematicParameter (2 * √v₂ - v₂) v₂ = 1 - (√v₂)⁻¹ := by
  have hs : √v₂ ^ 2 = v₂ := Real.sq_sqrt h₂.le
  have hs0 : 0 < √v₂ := Real.sqrt_pos.2 h₂
  have hd : (2 * √v₂ - v₂ + v₂) ^ 2 - 4 * v₂ = 0 := by
    rw [sub_add_cancel, mul_pow, hs]
    ring
  rw [schematicParameter, hd, Real.sqrt_zero, add_zero]
  generalize hw : √v₂ = w at *
  subst hs
  field_simp
  ring

/-- **The nonergodicity parameter of the model `F = v x²`**: `0` below `v = 4`, at least `½` from
there on. -/
noncomputable def quadraticParameter (v : ℝ) : ℝ := if v < 4 then 0 else (1 + √(1 - 4 / v)) / 2

theorem isNonergodicityParameter_quadratic (hv : 0 ≤ v) :
    IsNonergodicityParameter (schematicKernel 0 v) (quadraticParameter v) := by
  have hs : √v ^ 2 = v := Real.sq_sqrt hv
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  unfold quadraticParameter
  split_ifs with h
  · refine isNonergodicityParameter_schematic_zero le_rfl hv ?_
    rcases le_or_gt v 1 with h1 | h1
    · exact .inl ⟨zero_le_one, h1⟩
    · refine .inr ⟨h1.le, ?_⟩
      have h2 : √v < 2 := h4 ▸ Real.sqrt_lt_sqrt hv h
      nlinarith [Real.sqrt_pos.2 (zero_lt_one.trans h1)]
  · rw [not_lt] at h
    have hv0 : 0 < v := by linarith
    have h2 : 2 ≤ √v := h4 ▸ Real.sqrt_le_sqrt h
    have e : (1 + √(1 - 4 / v)) / 2 = schematicParameter 0 v := by
      have e1 : (0 + v) ^ 2 - 4 * v = v ^ 2 * (1 - 4 / v) := by
        field_simp
        ring
      rw [schematicParameter, e1, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]
      field_simp
      ring
    rw [e]
    exact isNonergodicityParameter_schematic le_rfl hv0 (.inr ⟨by linarith, by nlinarith⟩)

/-- **The linear model `F = v x`** has a continuous transition at `v = 1`. -/
theorem isNonergodicityParameter_linear (hv : 0 ≤ v) :
    IsNonergodicityParameter (schematicKernel v 0) (if v ≤ 1 then 0 else 1 - 1 / v) := by
  split_ifs with h
  · exact isNonergodicityParameter_schematic_zero hv le_rfl (.inl ⟨h, zero_le_one⟩)
  rw [not_le] at h
  have hv0 : 0 < v := zero_lt_one.trans h
  have h1 : 1 / v ≤ 1 := (div_le_one hv0).2 h.le
  have h2 : 0 ≤ 1 / v := by positivity
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, fun x ⟨hx, hfix⟩ => ?_⟩
  · rw [schematicKernel]
    field_simp
    ring
  rcases hx.1.eq_or_lt with h0 | h0
  · linarith
  have hx' : (1 - x) * v = 1 := by
    refine mul_right_cancel₀ h0.ne' ?_
    rw [schematicKernel] at hfix
    linear_combination -1 * hfix
  refine le_of_eq ?_
  field_simp
  linear_combination -1 * hx'

/-- **The liquid**: for `v < 4` the correlation of the model `F = v x²` tends to `0`. -/
theorem tendsto_quadratic_liquid (h : IsModeCouplingSolution (schematicKernel 0 v) φ φ')
    (hv : 0 ≤ v) (hv4 : v < 4) : Tendsto φ atTop (𝓝 0) := by
  have h' := isNonergodicityParameter_quadratic hv
  rw [quadraticParameter, ite_eq_left hv4] at h'
  exact h.tendsto_nonergodicityParameter (isMemoryKernel_schematic le_rfl hv) h'

/-- **The glass**: for `v ≥ 4` the correlation of the model `F = v x²` stays above
`(1 + √(1 - 4/v))/2 ≥ ½` for ever and tends to it. -/
theorem tendsto_quadratic_glass (h : IsModeCouplingSolution (schematicKernel 0 v) φ φ')
    (hv : 4 ≤ v) : Tendsto φ atTop (𝓝 ((1 + √(1 - 4 / v)) / 2))
      ∧ ∀ t, 0 ≤ t → (1 + √(1 - 4 / v)) / 2 < φ t := by
  have hv0 : 0 ≤ v := by linarith
  have h' := isNonergodicityParameter_quadratic hv0
  rw [quadraticParameter, ite_eq_right (not_lt.2 hv)] at h'
  have hF := isMemoryKernel_schematic (le_refl (0 : ℝ)) hv0
  exact ⟨h.tendsto_nonergodicityParameter hF h',
    fun t ht => h.gt_of_fixedPoint hF h'.1.1 h'.1.2 ht⟩

/-- **The square root singularity**: above the jump, `f - ½ ≈ √(v - 4) / 4`. -/
theorem tendsto_quadraticParameter_sqrt :
    Tendsto (fun v => (quadraticParameter v - 1 / 2) / √(v - 4)) (𝓝[>] 4) (𝓝 (1 / 4)) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h : Tendsto (fun v : ℝ => (2 * √v)⁻¹) (𝓝[>] 4) (𝓝 (1 / 4)) := by
    have hc : ContinuousAt (fun v : ℝ => (2 * √v)⁻¹) 4 := by
      refine ContinuousAt.inv₀ (by fun_prop) ?_
      rw [h4]
      norm_num
    have e : (2 * √(4 : ℝ))⁻¹ = 1 / 4 := by
      rw [h4]
      norm_num
    exact e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv4 : (4 : ℝ) < v := hv
  have h1 : √(v - 4) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hv4)).ne'
  have h2 : √(1 - 4 / v) = √(v - 4) / √v := by
    rw [← Real.sqrt_div (sub_nonneg.2 hv4.le), sub_div, div_self (by linarith : v ≠ 0)]
  have h3 : √v ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  rw [quadraticParameter, ite_eq_right (not_lt.2 hv4.le), h2]
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.GlassyDynamics
