module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.CondensedMatter.ElectronEmission.Thermionic
public import PhysicsMath.Mathematics.TriangularBarrierIntegral

/-!
# Field emission: Fowler and Nordheim

A strong field `F` at the surface of a metal turns the step into a triangular barrier: an electron
whose energy of the motion across the surface is `ε` below the chemical potential meets the barrier
`H - eFx` with `H = W + ε`, which ends at `x₁ = H/(eF)`. The semiclassical exponent is

`(2/ħ) ∫₀^{x₁} √(2m(H - eFx)) dx = 4√(2m) H^{3/2}/(3ħeF)`.

At `T = 0` the electrons below the chemical potential supply `(em/(2π²ħ³)) ε dε`, so with the
transmission `e^{-exponent}` the current is `j(F) = (em/(2π²ħ³)) ∫₀^∞ ε D(ε) dε`, and for weak
fields

`j(F) / [(e³F²/(16π²ħW)) exp(-4√(2m) W^{3/2}/(3ħeF))] → 1`.

The ratio never exceeds one. So `ln(j/F²)` against `1/F` is a straight line whose slope gives `W`.
`W^{3/2}` is written `W √W`.

## Physical assumptions
- Free electrons at `T = 0`, as in `Thermionic.lean`.
- The transmission is the exponential of the semiclassical exponent, without a prefactor, for every
  energy, and without the image force: inputs that describe the model.
- The integral runs over all `ε > 0`, also below the bottom of the band; these electrons do not
  matter for weak fields.

## Main definitions
- `triangularExponent`, `fieldCurrent`, `fowlerNordheim`

## Main results
- `triangularExponent_eq`
- `tendsto_supply_zero_temperature`: `T ln(1 + e^{-x/T}) → max(-x, 0)`
- `fieldCurrent_le`, `tendsto_fieldCurrent_div`: **the law of Fowler and Nordheim**
- `tendsto_log_fieldCurrent`: the plot of `ln(j/F²)` against `1/F`

## Not covered
The image force (Nordheim's functions), the prefactor of the transmission, the transition to
thermal emission (`TransitionRegion.lean`).

## References
- R. H. Fowler, L. Nordheim, *Electron emission in intense electric fields*, Proc. R. Soc. Lond. A
  **119**, 173 (1928), doi 10.1098/rspa.1928.0091
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

variable {e m ħ W F : ℝ}

/-- The semiclassical exponent `(2/ħ) ∫₀^{H/(eF)} √(2m(H - eFx)) dx` of the triangular barrier of
the height `H` in the field `F`. -/
noncomputable def triangularExponent (m ħ e F H : ℝ) : ℝ :=
  2 / ħ * ∫ x in (0 : ℝ)..H / (e * F), √(2 * m * (H - e * F * x))

/-- **The exponent is `4√(2m) H^{3/2}/(3ħeF)`.** -/
theorem triangularExponent_eq (hm : 0 ≤ m) (he : 0 < e) (hF : 0 < F) {H : ℝ} (hH : 0 ≤ H) :
    triangularExponent m ħ e F H = 4 * √(2 * m) * (H * √H) / (3 * ħ * e * F) := by
  have eF : 0 < e * F := mul_pos he hF
  set x1 := H / (e * F) with hx1
  have x10 : 0 ≤ x1 := div_nonneg hH eF.le
  have inner : ∀ x, √(2 * m * (H - e * F * x)) = √(2 * m * (e * F)) * √(x1 - x) := fun x => by
    rw [← sqrt_mul (by positivity)]
    congr 1
    rw [hx1]
    field_simp
  have power : ∫ x in (0 : ℝ)..x1, √x = 2 / 3 * (x1 * √x1) := by
    simp only [sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), zero_rpow (by norm_num),
      show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by norm_num, rpow_add_of_nonneg x10 zero_le_one
        (by norm_num), rpow_one]
    ring
  have value : ∫ x in (0 : ℝ)..x1, √(x1 - x) = 2 / 3 * (x1 * √x1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => √x), sub_self, sub_zero, power]
  have root : √(2 * m * (e * F)) * √x1 = √(2 * m) * √H := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
    congr 1
    rw [hx1]
    field_simp
  unfold triangularExponent
  simp only [inner]
  rw [intervalIntegral.integral_const_mul, value, show √(2 * m * (e * F)) * (2 / 3 * (x1 * √x1))
      = 2 / 3 * x1 * (√(2 * m * (e * F)) * √x1) by ring, root, hx1]
  field_simp
  ring

/-- **The supply of electrons at `T = 0`**: `T ln(1 + e^{-x/T}) → max(-x, 0)`, so the electrons
with the energy `ε = -x > 0` below the chemical potential supply `ε dε`. -/
theorem tendsto_supply_zero_temperature (x : ℝ) :
    Tendsto (fun T => T * fermiLog (x / T)) (𝓝[>] 0) (𝓝 (max (-x) 0)) := by
  have bound : ∀ T, 0 < T → |T * fermiLog (x / T) - max (-x) 0| ≤ T * log 2 := by
    intro T hT
    have key : ∀ y : ℝ, |fermiLog y - max (-y) 0| ≤ log 2 := by
      have pos : ∀ y : ℝ, 0 ≤ y → fermiLog y ≤ log 2 := fun y hy => by
        refine log_le_log (add_pos one_pos (exp_pos _)) ?_
        linarith [exp_le_one_iff.2 (neg_nonpos.2 hy)]
      have flip : ∀ y : ℝ, fermiLog y = fermiLog (-y) - y := fun y => by
        have h : 1 + exp (-y) = exp (-y) * (1 + exp y) := by
          rw [mul_add, ← exp_add, neg_add_cancel, exp_zero, mul_one, add_comm]
        rw [fermiLog, fermiLog, neg_neg, h,
          log_mul (exp_pos _).ne' (add_pos one_pos (exp_pos _)).ne', log_exp]
        ring
      intro y
      rcases le_total 0 y with hy | hy
      · rw [max_eq_right (neg_nonpos.2 hy), sub_zero, abs_of_pos (fermiLog_pos y)]
        exact pos y hy
      · rw [max_eq_left (neg_nonneg.2 hy), flip, sub_neg_eq_add, sub_add_cancel,
          abs_of_pos (fermiLog_pos _)]
        exact pos _ (neg_nonneg.2 hy)
    have scale : max (-x) 0 = T * max (-(x / T)) 0 := by
      rw [mul_max_of_nonneg _ _ hT.le, mul_zero, mul_neg, mul_div_cancel₀ _ hT.ne']
    rw [scale, ← mul_sub, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left (key _) hT.le
  have zero : Tendsto (fun T : ℝ => T * log 2) (𝓝[>] 0) (𝓝 0) := by
    have := (continuous_id.mul (continuous_const (y := log 2))).tendsto (0 : ℝ)
    simp only [Pi.mul_apply, id_eq, zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ zero)
  exact eventually_mem_nhdsWithin.mono fun T hT => bound T hT

/-- **The current at `T = 0`** through the triangular barrier. -/
noncomputable def fieldCurrent (e m ħ W F : ℝ) : ℝ :=
  e * m / (2 * π ^ 2 * ħ ^ 3) *
    ∫ ε in Ioi 0, ε * exp (-triangularExponent m ħ e F (W + ε))

/-- **The formula of Fowler and Nordheim** `(e³F²/(16π²ħW)) exp(-4√(2m) W^{3/2}/(3ħeF))`. -/
noncomputable def fowlerNordheim (e m ħ W F : ℝ) : ℝ :=
  e ^ 3 * F ^ 2 / (16 * π ^ 2 * ħ * W) * exp (-(4 * √(2 * m) * (W * √W) / (3 * ħ * e * F)))

private theorem fieldCurrent_eq (e ħ : ℝ) (he : 0 < e) (hm : 0 ≤ m) (hF : 0 < F) (hW : 0 ≤ W) :
    fieldCurrent e m ħ W F = e * m / (2 * π ^ 2 * ħ ^ 3) *
      (exp (-(4 * √(2 * m) * (W * √W) / (3 * ħ * e * F))) *
        ∫ ε in Ioi 0, ε * exp (-(4 * √(2 * m) / (3 * ħ * e * F) * threeHalvesExcess W ε))) := by
  rw [fieldCurrent, ← integral_const_mul (exp _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ε (hε : 0 < ε) => ?_
  have split : -triangularExponent m ħ e F (W + ε)
      = -(4 * √(2 * m) * (W * √W) / (3 * ħ * e * F))
        + -(4 * √(2 * m) / (3 * ħ * e * F) * threeHalvesExcess W ε) := by
    rw [triangularExponent_eq hm he hF (add_nonneg hW hε.le), threeHalvesExcess]
    ring
  rw [split, exp_add]
  ring

/-- The formula is the current with the exponent replaced by its tangent at `ε = 0`. -/
private theorem fowlerNordheim_eq (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hF : 0 < F)
    (hW : 0 < W) :
    fowlerNordheim e m ħ W F = e * m / (2 * π ^ 2 * ħ ^ 3) *
      (exp (-(4 * √(2 * m) * (W * √W) / (3 * ħ * e * F))) *
        ((3 / 2 * √W * (4 * √(2 * m) / (3 * ħ * e * F))) ^ 2)⁻¹) := by
  have h : (3 / 2 * √W * (4 * √(2 * m) / (3 * ħ * e * F))) ^ 2
      = 8 * m * W / (ħ * e * F) ^ 2 := by
    have s1 := sq_sqrt hW.le
    have s2 := sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
    rw [show (3 / 2 * √W * (4 * √(2 * m) / (3 * ħ * e * F))) ^ 2
        = 4 * √W ^ 2 * √(2 * m) ^ 2 / (ħ * e * F) ^ 2 by
      field_simp
      ring, s1, s2]
    ring
  rw [h, fowlerNordheim]
  field_simp
  ring

/-- **The current never exceeds the formula of Fowler and Nordheim.** -/
theorem fieldCurrent_le (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hF : 0 < F) (hW : 0 < W) :
    fieldCurrent e m ħ W F ≤ fowlerNordheim e m ħ W F := by
  have l : 0 < 4 * √(2 * m) / (3 * ħ * e * F) := by
    have : 0 < √(2 * m) := sqrt_pos.2 (by positivity)
    positivity
  rw [fieldCurrent_eq e ħ he hm.le hF hW.le, fowlerNordheim_eq he hm hħ hF hW]
  gcongr
  exact integral_mul_exp_threeHalves_le hW l

/-- **The law of Fowler and Nordheim**: for weak fields the ratio of the current to the formula
tends to one. -/
theorem tendsto_fieldCurrent_div (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hW : 0 < W) :
    Tendsto (fun F => fieldCurrent e m ħ W F / fowlerNordheim e m ħ W F) (𝓝[>] 0) (𝓝 1) := by
  have large : Tendsto (fun F : ℝ => 4 * √(2 * m) / (3 * ħ * e * F)) (𝓝[>] 0) atTop := by
    have c : 0 < 4 * √(2 * m) / (3 * ħ * e) := by
      have : 0 < √(2 * m) := sqrt_pos.2 (by positivity)
      positivity
    refine (tendsto_inv_nhdsGT_zero.const_mul_atTop c).congr fun F => ?_
    rw [← div_eq_mul_inv, div_div]
  refine ((tendsto_integral_mul_exp_threeHalves hW).comp large).congr'
    (eventually_mem_nhdsWithin.mono fun F (hF : 0 < F) => ?_)
  have A : e * m / (2 * π ^ 2 * ħ ^ 3) ≠ 0 := by
    have := pi_pos
    positivity
  dsimp only [Function.comp_apply]
  rw [fieldCurrent_eq e ħ he hm.le hF hW.le,
    fowlerNordheim_eq he hm hħ hF hW, mul_div_mul_left _ _ A,
    mul_div_mul_left _ _ (exp_pos _).ne', div_inv_eq_mul, mul_comm]

/-- **The plot of Fowler and Nordheim**: `ln(j/F²) + 4√(2m) W^{3/2}/(3ħeF)` tends to
`ln(e³/(16π²ħW))`. -/
theorem tendsto_log_fieldCurrent (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hW : 0 < W) :
    Tendsto (fun F => log (fieldCurrent e m ħ W F / F ^ 2)
        + 4 * √(2 * m) * (W * √W) / (3 * ħ * e * F)) (𝓝[>] 0)
      (𝓝 (log (e ^ 3 / (16 * π ^ 2 * ħ * W)))) := by
  have h := tendsto_fieldCurrent_div he hm hħ hW
  have l := (h.log one_ne_zero).add_const (log (e ^ 3 / (16 * π ^ 2 * ħ * W)))
  rw [log_one, zero_add] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_gt_nhds one_pos)]
    with F (hF : 0 < F) ratio
  have pre : 0 < e ^ 3 / (16 * π ^ 2 * ħ * W) := by
    have := pi_pos
    positivity
  have fn : fowlerNordheim e m ħ W F = e ^ 3 / (16 * π ^ 2 * ħ * W) * F ^ 2 *
      exp (-(4 * √(2 * m) * (W * √W) / (3 * ħ * e * F))) := by
    rw [fowlerNordheim]
    ring
  have fn0 : 0 < fowlerNordheim e m ħ W F := by
    rw [fn]
    positivity
  have j : 0 < fieldCurrent e m ħ W F := (div_pos_iff_of_pos_right fn0).1 ratio
  rw [log_div j.ne' fn0.ne', log_div j.ne' (pow_ne_zero 2 hF.ne'), fn,
    log_mul (mul_pos pre (pow_pos hF 2)).ne' (exp_pos _).ne',
    log_mul pre.ne' (pow_ne_zero 2 hF.ne'), log_exp]
  ring

end PhysicsMath.CondensedMatter.ElectronEmission
