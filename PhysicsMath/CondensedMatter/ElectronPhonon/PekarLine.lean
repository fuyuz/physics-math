module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import PhysicsMath.Mathematics.SechIntegrals

/-!
# Strong coupling in one dimension, exactly

If the lattice follows the electron, the energy of the electron is a nonlinear functional of its
own wave function. In one dimension, for a coupling of zero range, it is

`E(φ) = ½ ∫ φ'² - (g/2) ∫ φ⁴`, `∫ φ² = 1`.

For all normalized `C¹` functions with square integrable derivative (they then tend to zero at
infinity), and `g > 0`:
`E(φ) ≥ -g²/24`, with equality exactly for the translates of `±(√g/2)/cosh(g x/2)`.

The proof: with `F(x) = ∫_{-∞}^x φ²`, `0 ≤ ∫ (φ' + (g/2)(2F - 1) φ)²`.

## Physical input
The functional is that of an electron on a line whose lattice follows it (an approximation, valid
for strong coupling and a lattice that is described by a continuum). It is an input; no new
postulate. `ħ = m = 1`.

## Main definitions
- `IsLineState φ`: the functions that are compared
- `lineEnergy g φ`, `lineSoliton g`

## Main results
- `le_lineEnergy`: **`E(φ) ≥ -g²/24`**
- `isLineState_lineSoliton`, `lineEnergy_lineSoliton`: the bound is attained
- `lineEnergy_eq_iff`: **equality holds exactly for the translates of `±` the soliton**

## Not covered
Why the lattice follows the electron for strong coupling (Pekar's approximation is not derived
here), the higher stationary states.

## References
- E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear
  Equation*, Stud. Appl. Math. 57, 93 (1977) (three dimensions, not covered)
-/

@[expose] public section

open MeasureTheory Filter Set Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.ElectronPhonon

/-- A normalized `C¹` function on the line with square integrable derivative. -/
structure IsLineState (φ : ℝ → ℝ) : Prop where
  /-- `φ` is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 φ
  /-- `φ²` is integrable. -/
  integrable_sq : Integrable fun x => φ x ^ 2
  /-- `φ` is normalized. -/
  normalized : ∫ x, φ x ^ 2 = 1
  /-- `φ'²` is integrable. -/
  integrable_deriv_sq : Integrable fun x => deriv φ x ^ 2

/-- The energy `½ ∫ φ'² - (g/2) ∫ φ⁴`. -/
noncomputable def lineEnergy (g : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (∫ x, deriv φ x ^ 2) / 2 - g / 2 * ∫ x, φ x ^ 4

/-- The **soliton** `(√g/2)/cosh(g x/2)`. -/
noncomputable def lineSoliton (g : ℝ) (x : ℝ) : ℝ := √g / 2 / cosh (g * x / 2)

/-- The part `F(x) = ∫_{-∞}^x φ²` of the probability to the left of `x`. -/
private noncomputable def cumulative (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, φ t ^ 2

namespace IsLineState

variable {φ : ℝ → ℝ} (h : IsLineState φ)

include h

private theorem continuous : Continuous φ := h.contDiff.continuous

private theorem hasDerivAt (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
  (h.contDiff.differentiable one_ne_zero x).hasDerivAt

private theorem continuous_deriv : Continuous (deriv φ) := h.contDiff.continuous_deriv le_rfl

private theorem integrable_deriv_of_sq : Integrable fun x => 2 * φ x * deriv φ x := by
  refine (h.integrable_sq.add h.integrable_deriv_sq).mono'
    ((continuous_const.mul h.continuous).mul h.continuous_deriv).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have h1 := two_mul_le_add_sq |φ x| |deriv φ x|
  rwa [sq_abs, sq_abs] at h1

private theorem hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y => φ y ^ 2) (2 * φ x * deriv φ x) x := by
  have h2 := (h.hasDerivAt x).pow 2
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one] at h2
  exact h2

omit h in
private theorem tendsto_of_tendsto_sq {l : Filter ℝ} (hl : Tendsto (fun x => φ x ^ 2) l (𝓝 0)) :
    Tendsto φ l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa [Function.comp_def, sqrt_sq_eq_abs] using hl.sqrt

/-- A state vanishes at `-∞`. -/
theorem tendsto_atBot : Tendsto φ atBot (𝓝 0) :=
  tendsto_of_tendsto_sq <| tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ => h.hasDerivAt_sq x) h.integrable_deriv_of_sq.integrableOn
    h.integrable_sq.integrableOn

/-- A state vanishes at `+∞`. -/
theorem tendsto_atTop : Tendsto φ atTop (𝓝 0) :=
  tendsto_of_tendsto_sq <| tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ => h.hasDerivAt_sq x) h.integrable_deriv_of_sq.integrableOn
    h.integrable_sq.integrableOn

private theorem exists_bound : ∃ B, ∀ x, |φ x| ≤ B := by
  have h0 : Tendsto φ (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    exact h.tendsto_atBot.sup h.tendsto_atTop
  let F : ZeroAtInftyContinuousMap ℝ ℝ := ⟨⟨φ, h.continuous⟩, h0⟩
  exact ⟨‖F.toBCF‖, fun x => F.toBCF.norm_coe_le_norm x⟩

private theorem integrable_pow_four : Integrable fun x => φ x ^ 4 := by
  obtain ⟨B, hB⟩ := h.exists_bound
  have e : (fun x => φ x ^ 4) = fun x => φ x ^ 2 * φ x ^ 2 := by
    funext x
    ring
  rw [e]
  refine h.integrable_sq.bdd_mul (c := B ^ 2) (h.continuous.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (φ x)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2

private theorem cumulative_eq (x : ℝ) :
    cumulative φ x = cumulative φ 0 + ∫ t in (0 : ℝ)..x, φ t ^ 2 := by
  rw [cumulative, cumulative, ← intervalIntegral.integral_Iic_sub_Iic h.integrable_sq.integrableOn
    h.integrable_sq.integrableOn]
  ring

private theorem hasDerivAt_cumulative (x : ℝ) : HasDerivAt (cumulative φ) (φ x ^ 2) x := by
  have e : cumulative φ = fun y => cumulative φ 0 + ∫ t in (0 : ℝ)..y, φ t ^ 2 :=
    funext h.cumulative_eq
  rw [e]
  exact ((h.continuous.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

private theorem tendsto_cumulative_atTop : Tendsto (cumulative φ) atTop (𝓝 1) := by
  have e : cumulative φ = fun y => cumulative φ 0 + ∫ t in (0 : ℝ)..y, φ t ^ 2 :=
    funext h.cumulative_eq
  have h1 := (intervalIntegral_tendsto_integral_Ioi 0 h.integrable_sq.integrableOn
    tendsto_id).const_add (cumulative φ 0)
  have h2 : cumulative φ 0 + ∫ t in Ioi (0 : ℝ), φ t ^ 2 = 1 := by
    rw [cumulative, intervalIntegral.integral_Iic_add_Ioi h.integrable_sq.integrableOn
      h.integrable_sq.integrableOn, h.normalized]
  rw [h2] at h1
  rw [e]
  exact h1

private theorem tendsto_cumulative_atBot : Tendsto (cumulative φ) atBot (𝓝 0) := by
  have e : cumulative φ = fun y => cumulative φ 0 - ∫ t in y..(0 : ℝ), φ t ^ 2 := by
    funext y
    rw [h.cumulative_eq, intervalIntegral.integral_symm, sub_eq_add_neg]
  have h1 := (intervalIntegral_tendsto_integral_Iic 0 h.integrable_sq.integrableOn
    tendsto_id).const_sub (cumulative φ 0)
  rw [e]
  have h2 : cumulative φ 0 - ∫ t in Iic (0 : ℝ), φ t ^ 2 = 0 := sub_self _
  rw [h2] at h1
  exact h1

omit h in
private theorem cumulative_nonneg (x : ℝ) : 0 ≤ cumulative φ x :=
  setIntegral_nonneg measurableSet_Iic fun _ _ => sq_nonneg _

private theorem cumulative_le_one (x : ℝ) : cumulative φ x ≤ 1 :=
  h.normalized ▸ setIntegral_le_integral h.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)

private theorem abs_two_mul_cumulative_sub_one_le (x : ℝ) : |2 * cumulative φ x - 1| ≤ 1 := by
  have h1 := cumulative_nonneg (φ := φ) x
  have h2 := h.cumulative_le_one x
  rw [abs_le]
  constructor <;> linarith

private theorem continuous_cumulative : Continuous (cumulative φ) :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt_cumulative x).continuousAt

private theorem continuous_two_mul_cumulative_sub_one :
    Continuous fun x => 2 * cumulative φ x - 1 :=
  (continuous_const.mul h.continuous_cumulative).sub continuous_const

private theorem integrable_cumulative_mul_deriv :
    Integrable fun x => (2 * cumulative φ x - 1) * (2 * φ x * deriv φ x) :=
  h.integrable_deriv_of_sq.bdd_mul h.continuous_two_mul_cumulative_sub_one.aestronglyMeasurable
    (ae_of_all _ h.abs_two_mul_cumulative_sub_one_le)

private theorem integrable_sq_cumulative_mul_sq :
    Integrable fun x => (2 * cumulative φ x - 1) ^ 2 * φ x ^ 2 := by
  refine h.integrable_sq.bdd_mul (c := 1)
    (h.continuous_two_mul_cumulative_sub_one.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (h.abs_two_mul_cumulative_sub_one_le x)

/-- The cross term, by parts: `∫ (2F - 1) (φ²)' = -2 ∫ φ⁴`. -/
private theorem integral_cumulative_mul_deriv :
    ∫ x, (2 * cumulative φ x - 1) * (2 * φ x * deriv φ x) = -(2 * ∫ x, φ x ^ 4) := by
  have d : ∀ x, HasDerivAt (fun y => (2 * cumulative φ y - 1) * φ y ^ 2)
      (2 * φ x ^ 4 + (2 * cumulative φ x - 1) * (2 * φ x * deriv φ x)) x := by
    intro x
    refine ((((h.hasDerivAt_cumulative x).const_mul 2).sub_const 1).mul
      ((h.hasDerivAt x).pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hb : ∀ l : Filter ℝ, Tendsto φ l (𝓝 0) →
      Tendsto (fun y => (2 * cumulative φ y - 1) * φ y ^ 2) l (𝓝 0) := by
    intro l hl
    refine bdd_le_mul_tendsto_zero' 1
      (Eventually.of_forall h.abs_two_mul_cumulative_sub_one_le) ?_
    simpa using hl.pow 2
  have h4 := h.integrable_pow_four.const_mul 2
  have h1 := integral_of_hasDerivAt_of_tendsto d (h4.add h.integrable_cumulative_mul_deriv)
    (hb _ h.tendsto_atBot) (hb _ h.tendsto_atTop)
  rw [integral_add h4 h.integrable_cumulative_mul_deriv, integral_const_mul, sub_zero] at h1
  linarith

/-- `∫ (2F - 1)² F' = 1/3`. -/
private theorem integral_sq_cumulative_mul_sq :
    ∫ x, (2 * cumulative φ x - 1) ^ 2 * φ x ^ 2 = 1 / 3 := by
  have d : ∀ x, HasDerivAt (fun y => (2 * cumulative φ y - 1) ^ 3 / 6)
      ((2 * cumulative φ x - 1) ^ 2 * φ x ^ 2) x := by
    intro x
    refine (((((h.hasDerivAt_cumulative x).const_mul 2).sub_const 1).pow 3).div_const
      6).congr_deriv ?_
    push_cast
    ring
  have hb : ∀ (l : Filter ℝ) (c : ℝ), Tendsto (cumulative φ) l (𝓝 c) →
      Tendsto (fun y => (2 * cumulative φ y - 1) ^ 3 / 6) l (𝓝 ((2 * c - 1) ^ 3 / 6)) :=
    fun l c hl => (((hl.const_mul 2).sub_const 1).pow 3).div_const 6
  rw [integral_of_hasDerivAt_of_tendsto d h.integrable_sq_cumulative_mul_sq
    (hb _ _ h.tendsto_cumulative_atBot) (hb _ _ h.tendsto_cumulative_atTop)]
  norm_num

/-- `∫ (φ' + (g/2)(2F - 1)φ)² = ∫ φ'² - g ∫ φ⁴ + g²/12`. -/
private theorem integral_square (g : ℝ) :
    Integrable (fun x => (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2) ∧
      ∫ x, (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2
        = (∫ x, deriv φ x ^ 2) - g * (∫ x, φ x ^ 4) + g ^ 2 / 12 := by
  have e : (fun x => (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2)
      = fun x => deriv φ x ^ 2
        + g / 2 * ((2 * cumulative φ x - 1) * (2 * φ x * deriv φ x))
        + g ^ 2 / 4 * ((2 * cumulative φ x - 1) ^ 2 * φ x ^ 2) := by
    funext x
    ring
  have h1 := h.integrable_cumulative_mul_deriv.const_mul (g / 2)
  have h2 := h.integrable_sq_cumulative_mul_sq.const_mul (g ^ 2 / 4)
  have h12 : Integrable fun x => deriv φ x ^ 2
      + g / 2 * ((2 * cumulative φ x - 1) * (2 * φ x * deriv φ x)) :=
    h.integrable_deriv_sq.add h1
  rw [e]
  refine ⟨h12.add h2, ?_⟩
  rw [integral_add h12 h2, integral_add h.integrable_deriv_sq h1, integral_const_mul,
    integral_const_mul, h.integral_cumulative_mul_deriv, h.integral_sq_cumulative_mul_sq]
  ring

end IsLineState

/-- **The energy is at least `-g²/24`.** -/
theorem le_lineEnergy {φ : ℝ → ℝ} (h : IsLineState φ) (g : ℝ) : -g ^ 2 / 24 ≤ lineEnergy g φ := by
  have h1 := (h.integral_square g).2
  have h2 : 0 ≤ ∫ x, (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [lineEnergy]
  linarith

/-- Equality holds exactly if `φ' = -(g/2)(2F - 1) φ`. -/
private theorem lineEnergy_eq_iff_ode {φ : ℝ → ℝ} (h : IsLineState φ) (g : ℝ) :
    lineEnergy g φ = -g ^ 2 / 24
      ↔ ∀ x, deriv φ x = -(g / 2 * (2 * cumulative φ x - 1) * φ x) := by
  have h1 := h.integral_square g
  have h2 : lineEnergy g φ = -g ^ 2 / 24
      ↔ ∫ x, (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2 = 0 := by
    rw [h1.2, lineEnergy]
    constructor <;> intro h3 <;> linarith
  have hc : Continuous fun x => (deriv φ x + g / 2 * (2 * cumulative φ x - 1) * φ x) ^ 2 :=
    (h.continuous_deriv.add ((continuous_const.mul
      ((continuous_const.mul h.continuous_cumulative).sub continuous_const)).mul
        h.continuous)).pow 2
  rw [h2, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h1.1,
    hc.ae_eq_iff_eq volume continuous_zero, funext_iff]
  exact forall_congr' fun x => by rw [Pi.zero_apply, sq_eq_zero_iff, add_eq_zero_iff_eq_neg]

private theorem hasDerivAt_lineSoliton (g x : ℝ) :
    HasDerivAt (lineSoliton g) (-(g / 2 * tanh (g * x / 2) * lineSoliton g x)) x := by
  have hc : cosh (g * x / 2) ≠ 0 := (cosh_pos _).ne'
  have h : HasDerivAt (fun y => g * y / 2) (g / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul g).div_const 2
  refine ((hasDerivAt_const x (√g / 2)).div h.cosh hc).congr_deriv ?_
  rw [lineSoliton, tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- `F = (1 + tanh)/2` for the soliton. -/
private theorem lineSoliton_sq {g : ℝ} (hg : 0 ≤ g) (x : ℝ) :
    lineSoliton g x ^ 2 = g / 4 * (cosh ((x - 0) / (2 / g)) ^ 2)⁻¹ := by
  have e : (x - 0) / (2 / g) = g * x / 2 := by
    rw [sub_zero, div_div_eq_mul_div, mul_comm]
  rw [lineSoliton, div_pow, div_pow, sq_sqrt hg, e, div_eq_mul_inv]
  ring

/-- **The soliton is a normalized state.** -/
theorem isLineState_lineSoliton {g : ℝ} (hg : 0 < g) : IsLineState (lineSoliton g) := by
  have hsq : Integrable fun x => lineSoliton g x ^ 2 := by
    simp only [lineSoliton_sq hg.le]
    exact (integrable_inv_cosh_sq (div_pos two_pos hg) 0).const_mul _
  have hd : ContDiff ℝ 1 (lineSoliton g) := by
    refine contDiff_const.div ?_ fun x => (cosh_pos _).ne'
    exact contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)
  have hderiv : deriv (lineSoliton g)
      = fun x => -(g / 2 * tanh (g * x / 2) * lineSoliton g x) :=
    funext fun x => (hasDerivAt_lineSoliton g x).deriv
  refine ⟨hd, hsq, ?_, ?_⟩
  · simp only [lineSoliton_sq hg.le]
    rw [integral_const_mul, integral_inv_cosh_sq (div_pos two_pos hg)]
    have := hg.ne'
    field_simp
    ring
  · refine (hsq.const_mul (g ^ 2 / 4)).mono'
      (((hd.continuous_deriv le_rfl).pow 2).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hderiv]
    have h1 : tanh (g * x / 2) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact (abs_tanh_lt_one _).le
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (sq_nonneg (g / 2)) (sq_nonneg (lineSoliton g x)))
    refine le_of_eq_of_le (by ring) (h2.trans_eq (by ring))

private theorem cumulative_lineSoliton {g : ℝ} (hg : 0 < g) (x : ℝ) :
    cumulative (lineSoliton g) x = (1 + tanh (g * x / 2)) / 2 := by
  have h := isLineState_lineSoliton hg
  have hd : ∀ y, HasDerivAt (fun z => (1 + tanh (g * z / 2)) / 2) (lineSoliton g y ^ 2) y := by
    intro y
    have hc : cosh (g * y / 2) ≠ 0 := (cosh_pos _).ne'
    have h1 : HasDerivAt (fun z => g * z / 2) (g / 2) y := by
      simpa using ((hasDerivAt_id y).const_mul g).div_const 2
    have h2 := ((h1.sinh.div h1.cosh hc).const_add 1).div_const 2
    have e : (fun z => (1 + tanh (g * z / 2)) / 2)
        = fun z => (1 + sinh (g * z / 2) / cosh (g * z / 2)) / 2 := by
      funext z
      rw [tanh_eq_sinh_div_cosh]
    rw [e]
    refine h2.congr_deriv ?_
    have e1 : cosh (g * y / 2) * (g / 2) * cosh (g * y / 2)
        - sinh (g * y / 2) * (sinh (g * y / 2) * (g / 2)) = g / 2 := by
      linear_combination (g / 2) * cosh_sq_sub_sinh_sq (g * y / 2)
    rw [e1, lineSoliton, div_pow, div_pow, sq_sqrt hg.le]
    ring
  have h0 : Tendsto (fun z => (1 + tanh (g * z / 2)) / 2) atBot (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => g * z / 2) atBot atBot :=
      (tendsto_id.const_mul_atBot hg).atBot_div_const two_pos
    have h2 := ((tendsto_tanh_atBot.comp h1).const_add 1).div_const 2
    simpa using h2
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto' (a := x) (fun y _ => hd y)
    h.integrable_sq.integrableOn h0
  rw [cumulative, h1, sub_zero]

/-- **The bound is attained** by the soliton. -/
theorem lineEnergy_lineSoliton {g : ℝ} (hg : 0 < g) :
    lineEnergy g (lineSoliton g) = -g ^ 2 / 24 := by
  rw [lineEnergy_eq_iff_ode (isLineState_lineSoliton hg)]
  intro x
  rw [(hasDerivAt_lineSoliton g x).deriv, cumulative_lineSoliton hg]
  ring

private theorem lineEnergy_of_eq_translate {φ : ℝ → ℝ} {g x₀ σ : ℝ} (hg : 0 < g)
    (hσ : σ = 1 ∨ σ = -1) (he : ∀ x, φ x = σ * lineSoliton g (x - x₀)) :
    lineEnergy g φ = -g ^ 2 / 24 := by
  have hs : σ ^ 2 = 1 := sq_eq_one_iff.2 hσ
  have hd : ∀ x, deriv φ x = σ * deriv (lineSoliton g) (x - x₀) := by
    intro x
    have e : φ = fun y => σ * lineSoliton g (y - x₀) := funext he
    rw [e, deriv_const_mul_field, deriv_comp_sub_const]
  have h1 : ∫ x, deriv φ x ^ 2 = ∫ x, deriv (lineSoliton g) x ^ 2 := by
    simp only [hd, mul_pow, hs, one_mul]
    exact integral_sub_right_eq_self (fun x => deriv (lineSoliton g) x ^ 2) x₀
  have h2 : ∫ x, φ x ^ 4 = ∫ x, lineSoliton g x ^ 4 := by
    have e : σ ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs, one_pow]
    simp only [he, mul_pow, e, one_mul]
    exact integral_sub_right_eq_self (fun x => lineSoliton g x ^ 4) x₀
  rw [lineEnergy, h1, h2]
  exact lineEnergy_lineSoliton hg

/-- The first integral of the equation: `φ² = g F (1 - F)` for the cumulative `F`. -/
private theorem IsLineState.sq_eq_mul_cumulative {φ : ℝ → ℝ} (h : IsLineState φ) {g : ℝ}
    (hode : ∀ x, deriv φ x = -(g / 2 * (2 * cumulative φ x - 1) * φ x)) (x : ℝ) :
    φ x ^ 2 = g * cumulative φ x * (1 - cumulative φ x) := by
  set F := cumulative φ with hF
  have hFd : ∀ x, HasDerivAt F (φ x ^ 2) x := h.hasDerivAt_cumulative
  revert x
  have hd : ∀ x, HasDerivAt (fun y => φ y ^ 2 - g * F y * (1 - F y)) 0 x := by
    intro x
    refine (((h.hasDerivAt x).pow 2).sub (((hFd x).const_mul g).mul
      ((hFd x).const_sub 1))).congr_deriv ?_
    rw [hode x]
    push_cast
    ring
  intro x
  have hconst : ∀ y, φ y ^ 2 - g * F y * (1 - F y) = φ x ^ 2 - g * F x * (1 - F x) := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
  have hlim : Tendsto (fun y => φ y ^ 2 - g * F y * (1 - F y)) atBot (𝓝 0) := by
    have h1 := h.tendsto_cumulative_atBot
    have h2 := (h.tendsto_atBot.pow 2).sub ((h1.const_mul g).mul (h1.const_sub 1))
    simpa using h2
  have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (hconst y).symm) hlim
  linarith

/-- A solution of the equation has no zero. -/
private theorem IsLineState.ne_zero_of_ode {φ : ℝ → ℝ} (h : IsLineState φ) {g : ℝ}
    (hode : ∀ x, deriv φ x = -(g / 2 * (2 * cumulative φ x - 1) * φ x)) (x : ℝ) : φ x ≠ 0 := by
  set F := cumulative φ with hF
  revert x
  have hWc : Continuous fun x => -(g / 2 * (2 * F x - 1)) :=
    (continuous_const.mul ((continuous_const.mul h.continuous_cumulative).sub
      continuous_const)).neg
  set C : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, -(g / 2 * (2 * F t - 1)) with hC
  have hCd : ∀ x, HasDerivAt C (-(g / 2 * (2 * F x - 1))) x := fun x =>
    (hWc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd : ∀ x, HasDerivAt (fun y => φ y * exp (-C y)) 0 x := by
    intro x
    refine ((h.hasDerivAt x).mul (hCd x).neg.exp).congr_deriv ?_
    rw [hode x]
    ring
  intro x hx
  have h0 : ∀ y, φ y = 0 := by
    intro y
    have h1 : φ y * exp (-C y) = φ x * exp (-C x) :=
      is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
    rw [hx, zero_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (exp_ne_zero _)
  have h2 := h.normalized
  simp [h0] at h2

private theorem IsLineState.cumulative_mem_Ioo {φ : ℝ → ℝ} (h : IsLineState φ) {g : ℝ}
    (hode : ∀ x, deriv φ x = -(g / 2 * (2 * cumulative φ x - 1) * φ x)) (x : ℝ) :
    0 < cumulative φ x ∧ 0 < 1 - cumulative φ x := by
  have h1 : 0 < g * cumulative φ x * (1 - cumulative φ x) := h.sq_eq_mul_cumulative hode x ▸ by
    have := h.ne_zero_of_ode hode x
    positivity
  have h2 : 0 ≤ cumulative φ x := IsLineState.cumulative_nonneg x
  have h3 : cumulative φ x ≤ 1 := h.cumulative_le_one x
  refine ⟨h2.lt_of_ne fun h4 => ?_, (sub_nonneg.2 h3).lt_of_ne fun h4 => ?_⟩
  · rw [← h4, mul_zero, zero_mul] at h1
    exact lt_irrefl _ h1
  · rw [← h4, mul_zero] at h1
    exact lt_irrefl _ h1

/-- The square of a solution is that of a translate of the soliton: the logit of the cumulative
grows linearly. -/
private theorem IsLineState.exists_sq_eq_sq_lineSoliton {φ : ℝ → ℝ} (h : IsLineState φ) {g : ℝ}
    (hg : 0 < g) (hode : ∀ x, deriv φ x = -(g / 2 * (2 * cumulative φ x - 1) * φ x)) :
    ∃ x₀ : ℝ, ∀ x, φ x ^ 2 = lineSoliton g (x - x₀) ^ 2 := by
  set F := cumulative φ with hF
  have hFd : ∀ x, HasDerivAt F (φ x ^ 2) x := h.hasDerivAt_cumulative
  have hfirst : ∀ x, φ x ^ 2 = g * F x * (1 - F x) := h.sq_eq_mul_cumulative hode
  have hF01 : ∀ x, 0 < F x ∧ 0 < 1 - F x := h.cumulative_mem_Ioo hode
  -- the logit of `F` grows linearly
  set L : ℝ → ℝ := fun x => log (F x) - log (1 - F x) with hL
  have hLd : ∀ x, HasDerivAt (fun y => L y - g * y) 0 x := by
    intro x
    obtain ⟨h1, h2⟩ := hF01 x
    refine ((((hFd x).log h1.ne').sub (((hFd x).const_sub 1).log h2.ne')).sub
      ((hasDerivAt_id x).const_mul g)).congr_deriv ?_
    rw [hfirst x]
    have := h1.ne'
    have := h2.ne'
    field_simp
    ring
  set x₀ : ℝ := -L 0 / g with hx0
  have hLx : ∀ x, L x = g * (x - x₀) := by
    intro x
    have h1 : L x - g * x = L 0 - g * 0 :=
      is_const_of_deriv_eq_zero (fun z => (hLd z).differentiableAt) (fun z => (hLd z).deriv) x 0
    have h2 : g * x₀ = -L 0 := by
      rw [hx0, mul_div_cancel₀ _ hg.ne']
    rw [mul_sub, h2]
    linarith
  refine ⟨x₀, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := hF01 x
  set y := g * (x - x₀) / 2 with hy
  have hr : F x = exp (2 * y) * (1 - F x) := by
    have h3 : exp (L x) = F x / (1 - F x) := by
      simp only [hL]
      rw [exp_sub, exp_log h1, exp_log h2]
    rw [hLx, show g * (x - x₀) = 2 * y by rw [hy]; ring] at h3
    rw [h3, div_mul_cancel₀ _ h2.ne']
  have hc : 4 * cosh y ^ 2 * (F x * (1 - F x)) = 1 := by
    have h3 : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h4 : exp (2 * y) = exp y ^ 2 := by rw [sq, ← exp_add, two_mul]
    have h5 : F x * exp (-y) = exp y * (1 - F x) := by
      rw [h4] at hr
      linear_combination exp (-y) * hr + exp y * (1 - F x) * h3
    have h6 : (2 * cosh y) * F x = exp y := by
      rw [cosh_eq]
      linear_combination h5
    have h7 : (2 * cosh y) * (1 - F x) = exp (-y) := by
      rw [cosh_eq]
      linear_combination -h5
    linear_combination (2 * cosh y * (1 - F x)) * h6 + exp y * h7 + h3
  have hc0 : cosh y ≠ 0 := (cosh_pos _).ne'
  rw [hfirst x, lineSoliton, ← hy, div_pow, div_pow, sq_sqrt hg.le]
  field_simp
  linear_combination hc

/-- **Equality holds exactly for the translates of `±` the soliton.** -/
theorem lineEnergy_eq_iff {φ : ℝ → ℝ} (h : IsLineState φ) {g : ℝ} (hg : 0 < g) :
    lineEnergy g φ = -g ^ 2 / 24
      ↔ ∃ x₀ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x, φ x = σ * lineSoliton g (x - x₀) := by
  constructor
  swap
  · rintro ⟨x₀, σ, hσ, he⟩
    exact lineEnergy_of_eq_translate hg hσ he
  intro heq
  have hode := (lineEnergy_eq_iff_ode h g).1 heq
  obtain ⟨x₀, hsq⟩ := h.exists_sq_eq_sq_lineSoliton hg hode
  have hne := h.ne_zero_of_ode hode
  have hpos : ∀ x, 0 < lineSoliton g x := fun x =>
    div_pos (div_pos (sqrt_pos.2 hg) two_pos) (cosh_pos _)
  set σ : ℝ := φ 0 / lineSoliton g (0 - x₀) with hσ
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ, div_pow, hsq, div_self (pow_ne_zero 2 (hpos _).ne')]
  refine ⟨x₀, σ, sq_eq_one_iff.1 hσ2, fun x => ?_⟩
  have hq : Continuous fun x => φ x / lineSoliton g (x - x₀) :=
    h.continuous.div ((isLineState_lineSoliton hg).contDiff.continuous.comp
      (continuous_sub_right x₀)) fun x => (hpos _).ne'
  have hq2 : ∀ x, (φ x / lineSoliton g (x - x₀)) ^ 2 = 1 := fun x => by
    rw [div_pow, hsq, div_self (pow_ne_zero 2 (hpos _).ne')]
  have hconst : φ x / lineSoliton g (x - x₀) = σ := by
    refine isPreconnected_univ.eq_of_sq_eq (g := fun _ => σ) hq.continuousOn
      continuousOn_const (fun y _ => ?_) (fun {y} _ => ?_) (mem_univ 0) rfl (mem_univ x)
    · change (φ y / lineSoliton g (y - x₀)) ^ 2 = σ ^ 2
      rw [hq2, hσ2]
    · intro h0
      rw [h0] at hσ2
      norm_num at hσ2
  rw [← hconst, div_mul_cancel₀ _ (hpos _).ne']

end PhysicsMath.CondensedMatter.ElectronPhonon
