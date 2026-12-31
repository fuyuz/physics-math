module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Thermodynamics.Mixtures.DuhemMargules

/-!
# Konovalov's rules and the azeotrope

For a binary solution with an ideal vapour whose partial pressures obey the equation of Duhem and
Margules, the total pressure has `dp/dx = p (d ln p₁/dx) (y - x)/(1 - x)`, with the mole fraction
`y` of the vapour. So the pressure is stationary where the vapour has the composition of the liquid
(an azeotrope), and if `d ln p₁/dx > 0` the vapour is richer than the liquid in the substance whose
addition raises the pressure. The regular solution with `χ ≠ 0` has an azeotrope exactly if
`|ln (p₂*/p₁*)| < |χ|`, and for `χ < 2` no sequence of equilibrium stages passes it.

## Physical assumptions
- **Ideal vapour**: the partial pressures add up to the total pressure.
- The equation of Duhem and Margules (`DuhemMargules.lean`).
- For the regular solution the partial pressures `p₁* x e^{χ (1-x)²}` and
  `p₂* (1-x) e^{χ x²}`: an input that describes the system and a mean-field approximation.
- `d ln p₁/dx > 0` expresses the stability of the liquid.

## Main results
- `konovalov`, `konovalov_stationary_iff`, `konovalov_pos_iff`
- `isDuhemMargulesAt_regular`
- `regularVapour_eq_self_iff`, `exists_azeotrope_iff`
- `deriv_regularPressure_eq_zero_iff`: for `χ < 2` the azeotrope is the stationary point
- `iterate_regularVapour_lt`, `lt_iterate_regularVapour`: **no distillation passes it**

## Not covered
Azeotropes of liquids that separate, `χ ≥ 2`, and distillation with three substances.

## References
- D. Konowalow, *Ueber die Dampfspannungen der Flüssigkeitsgemische*, Ann. Phys. **250**, 34
  (1881)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Thermodynamics.Mixtures

section Konovalov

variable {p₁ p₂ : ℝ → ℝ} {x l₁ l₂ : ℝ}

/-- **Konovalov's relation** `dp/dx = p (d ln p₁/dx) (y - x)/(1 - x)`, with `p = p₁ + p₂` and
`y = p₁/p`. The hypotheses give `l₁ = d ln p₁/dx`, `l₂ = d ln p₂/dx` and Duhem and Margules. -/
theorem konovalov (hp : p₁ x + p₂ x ≠ 0) (hx : x ≠ 1) (h₁ : HasDerivAt p₁ (p₁ x * l₁) x)
    (h₂ : HasDerivAt p₂ (p₂ x * l₂) x) (hdm : x * l₁ + (1 - x) * l₂ = 0) :
    HasDerivAt (fun y => p₁ y + p₂ y)
      ((p₁ x + p₂ x) * l₁ * (p₁ x / (p₁ x + p₂ x) - x) / (1 - x)) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  have hl₂ : l₂ = -(x * l₁) / (1 - x) := by
    rw [eq_div_iff h1x]
    linear_combination hdm
  refine (h₁.add h₂).congr_deriv ?_
  rw [hl₂]
  field_simp
  ring

/-- **The pressure is stationary exactly where the vapour has the composition of the liquid**, if
`d ln p₁/dx ≠ 0`. -/
theorem konovalov_stationary_iff (hp : p₁ x + p₂ x ≠ 0) (hx : x ≠ 1) (hl : l₁ ≠ 0) :
    (p₁ x + p₂ x) * l₁ * (p₁ x / (p₁ x + p₂ x) - x) / (1 - x) = 0
      ↔ p₁ x / (p₁ x + p₂ x) = x := by
  rw [div_eq_zero_iff, or_iff_left (sub_ne_zero.2 hx.symm), mul_eq_zero,
    or_iff_right (mul_ne_zero hp hl), sub_eq_zero]

/-- **Konovalov's rule**: if `d ln p₁/dx > 0`, the pressure rises with `x` exactly if the vapour is
richer than the liquid in the first substance. -/
theorem konovalov_pos_iff (hp : 0 < p₁ x + p₂ x) (hx : x < 1) (hl : 0 < l₁) :
    0 < (p₁ x + p₂ x) * l₁ * (p₁ x / (p₁ x + p₂ x) - x) / (1 - x)
      ↔ x < p₁ x / (p₁ x + p₂ x) := by
  rw [div_pos_iff_of_pos_right (sub_pos.2 hx), mul_pos_iff_of_pos_left (mul_pos hp hl), sub_pos]

end Konovalov

/-! ### The regular solution -/

/-- The partial pressure `q x e^{χ (1-x)²}` of the first substance of a regular solution, with the
vapour pressure `q` of the pure substance. -/
noncomputable def regularPartialPressure (q χ x : ℝ) : ℝ := q * x * exp (χ * (1 - x) ^ 2)

/-- The total pressure above a regular solution. The second substance has the mole fraction
`1 - x`. -/
noncomputable def regularPressure (p₁ p₂ χ x : ℝ) : ℝ :=
  regularPartialPressure p₁ χ x + regularPartialPressure p₂ χ (1 - x)

/-- The mole fraction of the first substance in the vapour of a regular solution. -/
noncomputable def regularVapour (p₁ p₂ χ x : ℝ) : ℝ :=
  regularPartialPressure p₁ χ x / regularPressure p₁ p₂ χ x

variable {p₁ p₂ q χ x z : ℝ}

theorem regularPartialPressure_pos (hq : 0 < q) (hx : 0 < x) :
    0 < regularPartialPressure q χ x :=
  mul_pos (mul_pos hq hx) (exp_pos _)

theorem hasDerivAt_regularPartialPressure (q χ : ℝ) (hx : x ≠ 0) :
    HasDerivAt (regularPartialPressure q χ)
      (regularPartialPressure q χ x * (x⁻¹ - 2 * χ * (1 - x))) x := by
  have h := ((hasDerivAt_id' x).const_mul q).mul
    (((((hasDerivAt_id' x).const_sub 1).pow 2).const_mul χ).exp)
  refine h.congr_deriv ?_
  rw [regularPartialPressure, Pi.pow_apply]
  field_simp
  ring

private theorem hasDerivAt_regularPartialPressure_reflected (q χ : ℝ) (hx : x ≠ 1) :
    HasDerivAt (fun y => regularPartialPressure q χ (1 - y))
      (regularPartialPressure q χ (1 - x) * (2 * χ * x - (1 - x)⁻¹)) x := by
  have h := (hasDerivAt_regularPartialPressure q χ (sub_ne_zero.2 hx.symm)).comp x
    ((hasDerivAt_id' x).const_sub 1)
  refine h.congr_deriv ?_
  rw [sub_sub_cancel]
  ring

private theorem regular_duhemMargules (hx : x ≠ 0) (hx1 : x ≠ 1) :
    x * (x⁻¹ - 2 * χ * (1 - x)) + (1 - x) * (2 * χ * x - (1 - x)⁻¹) = 0 := by
  have h : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  field_simp
  ring

/-- The partial pressures of the regular solution obey **Duhem and Margules**. -/
theorem isDuhemMargulesAt_regular (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    IsDuhemMargulesAt (regularPartialPressure p₁ χ)
      (fun y => regularPartialPressure p₂ χ (1 - y)) x := by
  have ha := (regularPartialPressure_pos (χ := χ) hp₁ hx.1).ne'
  have hb := (regularPartialPressure_pos (χ := χ) hp₂ (sub_pos.2 hx.2)).ne'
  refine ⟨_, _, (hasDerivAt_regularPartialPressure p₁ χ hx.1.ne').log ha,
    (hasDerivAt_regularPartialPressure_reflected p₂ χ hx.2.ne).log hb, ?_⟩
  rw [mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb]
  exact regular_duhemMargules hx.1.ne' hx.2.ne

theorem regularPressure_pos (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < regularPressure p₁ p₂ χ x :=
  add_pos (regularPartialPressure_pos hp₁ hx.1)
    (regularPartialPressure_pos hp₂ (sub_pos.2 hx.2))

/-- The ratio of the two substances in the vapour. -/
private theorem regular_ratio (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    log (regularPartialPressure p₁ χ x / regularPartialPressure p₂ χ (1 - x))
      = log x - log (1 - x) + χ * (1 - 2 * x) - log (p₂ / p₁) := by
  have h1 : (0 : ℝ) < 1 - x := sub_pos.2 hx.2
  rw [log_div (regularPartialPressure_pos hp₁ hx.1).ne' (regularPartialPressure_pos hp₂ h1).ne',
    regularPartialPressure, regularPartialPressure, log_mul (mul_pos hp₁ hx.1).ne' (exp_pos _).ne',
    log_mul (mul_pos hp₂ h1).ne' (exp_pos _).ne', log_mul hp₁.ne' hx.1.ne',
    log_mul hp₂.ne' h1.ne', log_exp, log_exp, log_div hp₂.ne' hp₁.ne', sub_sub_cancel]
  ring

/-- **The azeotrope of a regular solution**: vapour and liquid have the same composition exactly if
`χ (1 - 2x) = ln (p₂/p₁)`. -/
theorem regularVapour_eq_self_iff (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    regularVapour p₁ p₂ χ x = x ↔ χ * (1 - 2 * x) = log (p₂ / p₁) := by
  set a := regularPartialPressure p₁ χ x with ha
  set b := regularPartialPressure p₂ χ (1 - x) with hb
  have ha0 : 0 < a := regularPartialPressure_pos hp₁ hx.1
  have hb0 : 0 < b := regularPartialPressure_pos hp₂ (sub_pos.2 hx.2)
  have h1 : (0 : ℝ) < 1 - x := sub_pos.2 hx.2
  have h : regularVapour p₁ p₂ χ x = x ↔ a / b = x / (1 - x) := by
    rw [regularVapour, regularPressure, ← ha, ← hb, div_eq_iff (add_pos ha0 hb0).ne',
      div_eq_div_iff hb0.ne' h1.ne']
    constructor <;> intro h <;> linear_combination h
  rw [h, ← log_injOn_pos.eq_iff (div_pos ha0 hb0) (div_pos hx.1 h1), ha, hb,
    regular_ratio hp₁ hp₂ hx, log_div hx.1.ne' h1.ne']
  constructor <;> intro h <;> linear_combination h

/-- **There is an azeotrope exactly if `|ln (p₂/p₁)| < |χ|`**, for `χ ≠ 0`; it is at
`1 - 2x = ln (p₂/p₁)/χ`. -/
theorem exists_azeotrope_iff (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hχ : χ ≠ 0) :
    (∃ x ∈ Ioo (0 : ℝ) 1, regularVapour p₁ p₂ χ x = x) ↔ |log (p₂ / p₁)| < |χ| := by
  set c := log (p₂ / p₁) with hc
  have habs : |c| < |χ| ↔ |c / χ| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.2 hχ)]
  rw [habs, abs_lt]
  constructor
  · rintro ⟨x, hx, h⟩
    have h' := (regularVapour_eq_self_iff hp₁ hp₂ hx).1 h
    rw [← hc] at h'
    have e : c / χ = 1 - 2 * x := by rw [← h', mul_div_cancel_left₀ _ hχ]
    rw [e]
    constructor <;> linarith [hx.1, hx.2]
  · rintro ⟨h1, h2⟩
    have hx : (1 - c / χ) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨_, hx, (regularVapour_eq_self_iff hp₁ hp₂ hx).2 ?_⟩
    have e : 1 - 2 * ((1 - c / χ) / 2) = c / χ := by ring
    rw [e, mul_div_cancel₀ _ hχ]

/-- For a homogeneous liquid, `χ < 2`, the pressure is stationary exactly at the azeotrope. -/
theorem deriv_regularPressure_eq_zero_iff (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hχ : χ < 2)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (regularPressure p₁ p₂ χ) x = 0 ↔ regularVapour p₁ p₂ χ x = x := by
  set l := x⁻¹ - 2 * χ * (1 - x) with hl
  have h1 := hasDerivAt_regularPartialPressure p₁ χ hx.1.ne'
  have h2 := hasDerivAt_regularPartialPressure_reflected p₂ χ hx.2.ne
  have hl0 : 0 < l := by
    have h3 : 0 < 1 - 2 * χ * x * (1 - x) := by
      have h4 : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
      have h5 : χ * (x * (1 - x)) < 2 * (x * (1 - x)) := mul_lt_mul_of_pos_right hχ h4
      linarith [sq_nonneg (2 * x - 1)]
    have e : l = (1 - 2 * χ * x * (1 - x)) / x := by
      have := hx.1.ne'
      rw [hl]
      field_simp
    rw [e]
    exact div_pos h3 hx.1
  have hp := regularPressure_pos (χ := χ) hp₁ hp₂ hx
  have h := konovalov (p₁ := regularPartialPressure p₁ χ)
    (p₂ := fun y => regularPartialPressure p₂ χ (1 - y)) hp.ne' hx.2.ne h1 h2
    (regular_duhemMargules hx.1.ne' hx.2.ne)
  have e : regularPressure p₁ p₂ χ
      = fun y => regularPartialPressure p₁ χ y + regularPartialPressure p₂ χ (1 - y) :=
    funext fun _ => by rw [regularPressure]
  rw [e, h.deriv]
  exact konovalov_stationary_iff (p₁ := regularPartialPressure p₁ χ)
    (p₂ := fun y => regularPartialPressure p₂ χ (1 - y)) hp.ne' hx.2.ne hl0.ne'

theorem regularVapour_mem_Ioo (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hx : x ∈ Ioo (0 : ℝ) 1) :
    regularVapour p₁ p₂ χ x ∈ Ioo (0 : ℝ) 1 := by
  have h := regularPressure_pos (χ := χ) hp₁ hp₂ hx
  have ha := regularPartialPressure_pos (χ := χ) hp₁ hx.1
  refine ⟨div_pos ha h, (div_lt_one h).2 ?_⟩
  exact lt_add_of_pos_right _ (regularPartialPressure_pos hp₂ (sub_pos.2 hx.2))

/-- For `χ < 2` a liquid with more of the first substance gives off a vapour with more of it. -/
theorem strictMonoOn_regularVapour (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hχ : χ < 2) :
    StrictMonoOn (regularVapour p₁ p₂ χ) (Ioo 0 1) := by
  set g := fun x => log x - log (1 - x) + χ * (1 - 2 * x) - log (p₂ / p₁) with hg
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (x⁻¹ + (1 - x)⁻¹ - 2 * χ) x := by
    intro x hx
    have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have h := (((hasDerivAt_log hx.1.ne').sub (((hasDerivAt_id' x).const_sub 1).log h1)).add
      ((((hasDerivAt_id' x).const_mul 2).const_sub 1).const_mul χ)).sub_const (log (p₂ / p₁))
    refine h.congr_deriv ?_
    ring
  have hmono : StrictMonoOn g (Ioo 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (f' := fun x => x⁻¹ + (1 - x)⁻¹ - 2 * χ) (fun x hx => ?_) (fun x hx => ?_)
    all_goals rw [interior_Ioo] at hx
    · exact (hd x hx).hasDerivWithinAt
    have h1 : 0 < 1 - x := sub_pos.2 hx.2
    have h2 : 4 ≤ x⁻¹ + (1 - x)⁻¹ := by
      have h3 := hx.1.ne'
      have h4 := h1.ne'
      have e : x⁻¹ + (1 - x)⁻¹ = (x * (1 - x))⁻¹ := by
        field_simp
        ring
      rw [e, le_inv_comm₀ (by norm_num) (mul_pos hx.1 h1)]
      linarith [sq_nonneg (2 * x - 1)]
    linarith
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  have ha := regularPartialPressure_pos (χ := χ) hp₁ hx.1
  have hb := regularPartialPressure_pos (χ := χ) hp₂ (sub_pos.2 hx.2)
  have ha' := regularPartialPressure_pos (χ := χ) hp₁ hy.1
  have hb' := regularPartialPressure_pos (χ := χ) hp₂ (sub_pos.2 hy.2)
  simp only [hg, ← regular_ratio hp₁ hp₂ hx, ← regular_ratio hp₁ hp₂ hy] at h
  rw [log_lt_log_iff (div_pos ha hb) (div_pos ha' hb'), div_lt_div_iff₀ hb hb'] at h
  rw [regularVapour, regularVapour, regularPressure, regularPressure,
    div_lt_div_iff₀ (add_pos ha hb) (add_pos ha' hb')]
  linear_combination h

private theorem iterate_regularVapour_mem (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hx : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) : (regularVapour p₁ p₂ χ)^[n] x ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact regularVapour_mem_Ioo hp₁ hp₂ ih

/-- **No distillation passes an azeotrope**: starting below it, every number of equilibrium stages
stays below. -/
theorem iterate_regularVapour_lt (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hχ : χ < 2)
    (hz : z ∈ Ioo (0 : ℝ) 1) (haz : regularVapour p₁ p₂ χ z = z) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : x < z) (n : ℕ) : (regularVapour p₁ p₂ χ)^[n] x < z := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := strictMonoOn_regularVapour hp₁ hp₂ hχ (iterate_regularVapour_mem hp₁ hp₂ hx n) hz ih
    rwa [haz] at this

/-- Starting above the azeotrope, every number of equilibrium stages stays above. -/
theorem lt_iterate_regularVapour (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hχ : χ < 2)
    (hz : z ∈ Ioo (0 : ℝ) 1) (haz : regularVapour p₁ p₂ χ z = z) (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : z < x) (n : ℕ) : z < (regularVapour p₁ p₂ χ)^[n] x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := strictMonoOn_regularVapour hp₁ hp₂ hχ hz (iterate_regularVapour_mem hp₁ hp₂ hx n) ih
    rwa [haz] at this

end PhysicsMath.Thermodynamics.Mixtures
