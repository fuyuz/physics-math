module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.QuantumMechanics.MagneticResonance.Bloch

/-!
# The stationary state and the resonance curve

For positive relaxation times Bloch's equations have exactly one stationary solution, and every
solution tends to it: the square of the distance of two solutions decreases at least like
`e^{-2 t min(1/T₁, 1/T₂)}`. With `N = 1 + Δ²T₂² + ω₁²T₁T₂` it is

`u = w₀ Δ ω₁ T₂²/N`, `v = -w₀ ω₁ T₂/N`, `w = w₀ (1 + Δ²T₂²)/N`.

The absorption `|ω₁ v| = |w₀ - w|/T₁`, the heat that goes to the surroundings in units of the
quantum, is a Lorentzian in the detuning `Δ` with the half width `√(1 + ω₁²T₁T₂)/T₂`: the line is
broadened by saturation. It never exceeds `|w₀|/T₁`, the limit of a strong field. Integrated over
`Δ` it is `π ω₁² |w₀| / √(1 + ω₁²T₁T₂)`, for a weak field `π ω₁² |w₀|`, whatever `T₂` is.

## Physical assumptions
Lindblad's equation, through `Bloch.lean`.

## Inputs
Bloch's equations with constant `Δ`, `ω₁`, `T₁`, `T₂`, `w₀`.

## Main results
- `solvesBloch_const_iff`: **exactly one stationary solution**
- `SolvesBloch.sqDist_le`, `SolvesBloch.tendsto_stationaryBloch`: every solution tends to it
- `absorption_eq_lorentzian`, `absorption_le`, `tendsto_absorption`: **the resonance curve** and
  saturation
- `integral_absorption`, `tendsto_integral_absorption_div_sq`: the area of the line

## References
- F. Bloch, *Nuclear Induction*, Phys. Rev. **70**, 460 (1946)
- N. Bloembergen, E. M. Purcell, R. V. Pound, *Relaxation Effects in Nuclear Magnetic Resonance
  Absorption*, Phys. Rev. **73**, 679 (1948)
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.QuantumMechanics.MagneticResonance

variable {Δ ω₁ T₁ T₂ w₀ : ℝ}

/-- The denominator `1 + Δ²T₂² + ω₁²T₁T₂` of the stationary state. -/
noncomputable def saturationDenominator (Δ ω₁ T₁ T₂ : ℝ) : ℝ :=
  1 + Δ ^ 2 * T₂ ^ 2 + ω₁ ^ 2 * T₁ * T₂

theorem saturationDenominator_pos (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    0 < saturationDenominator Δ ω₁ T₁ T₂ := by
  unfold saturationDenominator
  positivity

/-- **The stationary magnetization**. -/
noncomputable def stationaryBloch (Δ ω₁ T₁ T₂ w₀ : ℝ) : Magnetization :=
  ⟨w₀ * Δ * ω₁ * T₂ ^ 2 / saturationDenominator Δ ω₁ T₁ T₂,
    -(w₀ * ω₁ * T₂) / saturationDenominator Δ ω₁ T₁ T₂,
    w₀ * (1 + Δ ^ 2 * T₂ ^ 2) / saturationDenominator Δ ω₁ T₁ T₂⟩

theorem blochRHS_stationaryBloch (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    blochRHS Δ ω₁ T₁ T₂ w₀ (stationaryBloch Δ ω₁ T₁ T₂ w₀) = ⟨0, 0, 0⟩ := by
  have hN := (saturationDenominator_pos (Δ := Δ) (ω₁ := ω₁) h₁ h₂).ne'
  have h1 := h₁.ne'
  have h2 := h₂.ne'
  ext <;> simp only [blochRHS, stationaryBloch] <;> field_simp
  · ring
  · unfold saturationDenominator
    ring
  · unfold saturationDenominator
    ring

theorem solvesBloch_stationaryBloch (h₁ : 0 < T₁) (h₂ : 0 < T₂) (s : Set ℝ) :
    SolvesBloch Δ ω₁ T₁ T₂ w₀ (fun _ => stationaryBloch Δ ω₁ T₁ T₂ w₀) s := by
  have h := blochRHS_stationaryBloch (Δ := Δ) (ω₁ := ω₁) (w₀ := w₀) h₁ h₂
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩ <;> rw [h] <;>
    exact hasDerivWithinAt_const _ _ _

/-! ### Convergence -/

/-- The square of the distance of two magnetizations. -/
def Magnetization.sqDist (m m' : Magnetization) : ℝ :=
  (m.u - m'.u) ^ 2 + (m.v - m'.v) ^ 2 + (m.w - m'.w) ^ 2

theorem Magnetization.sqDist_nonneg (m m' : Magnetization) : 0 ≤ m.sqDist m' := by
  unfold Magnetization.sqDist
  positivity

/-- **Two solutions approach each other**: the square of their distance decreases at least like
`e^{-2 t min(1/T₁, 1/T₂)}`. -/
theorem SolvesBloch.sqDist_le {m m' : ℝ → Magnetization}
    (h : SolvesBloch Δ ω₁ T₁ T₂ w₀ m (Ici 0)) (h' : SolvesBloch Δ ω₁ T₁ T₂ w₀ m' (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (m t).sqDist (m' t) ≤ (m 0).sqDist (m' 0) * exp (-(2 * min T₁⁻¹ T₂⁻¹) * t) := by
  set κ := min T₁⁻¹ T₂⁻¹ with hκ
  set g : ℝ → ℝ := fun s => (m s).sqDist (m' s) * exp (2 * κ * s) with hg
  have hd : ∀ s ∈ Ici (0 : ℝ), ∃ g' ≤ 0, HasDerivWithinAt g g' (Ici 0) s := fun s hs => by
    have hu := ((h.u s hs).sub (h'.u s hs)).fun_pow 2
    have hv := ((h.v s hs).sub (h'.v s hs)).fun_pow 2
    have hw := ((h.w s hs).sub (h'.w s hs)).fun_pow 2
    have he : HasDerivWithinAt (fun s => exp (2 * κ * s)) (exp (2 * κ * s) * (2 * κ))
        (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * κ)).exp.hasDerivWithinAt
    refine ⟨_, ?_, ((hu.add hv).add hw).mul he⟩
    have hk1 : κ ≤ T₁⁻¹ := min_le_left _ _
    have hk2 : κ ≤ T₂⁻¹ := min_le_right _ _
    set x := (m s).u - (m' s).u with hx
    set y := (m s).v - (m' s).v with hy
    set z := (m s).w - (m' s).w with hz
    have key : ((2 : ℕ) : ℝ) * x ^ (2 - 1)
          * ((blochRHS Δ ω₁ T₁ T₂ w₀ (m s)).u - (blochRHS Δ ω₁ T₁ T₂ w₀ (m' s)).u)
        + ((2 : ℕ) : ℝ) * y ^ (2 - 1)
          * ((blochRHS Δ ω₁ T₁ T₂ w₀ (m s)).v - (blochRHS Δ ω₁ T₁ T₂ w₀ (m' s)).v)
        + ((2 : ℕ) : ℝ) * z ^ (2 - 1)
          * ((blochRHS Δ ω₁ T₁ T₂ w₀ (m s)).w - (blochRHS Δ ω₁ T₁ T₂ w₀ (m' s)).w)
        = -2 * (T₂⁻¹ * (x ^ 2 + y ^ 2) + T₁⁻¹ * z ^ 2) := by
      simp only [blochRHS, hx, hy, hz]
      push_cast
      ring
    simp only [Pi.add_apply, Pi.sub_apply, ← hx, ← hy, ← hz]
    rw [key]
    have h3 : κ * (x ^ 2 + y ^ 2 + z ^ 2) ≤ T₂⁻¹ * (x ^ 2 + y ^ 2) + T₁⁻¹ * z ^ 2 := by
      have a := mul_le_mul_of_nonneg_right hk2 (add_nonneg (sq_nonneg x) (sq_nonneg y))
      have c := mul_le_mul_of_nonneg_right hk1 (sq_nonneg z)
      linarith
    have h4 := mul_nonneg (exp_pos (2 * κ * s)).le (sub_nonneg.2 h3)
    nlinarith
  have hanti : AntitoneOn g (Ici 0) := by
    choose! g' hle hg' using hd
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici 0)
      (fun s hs => (hg' s hs).continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · exact (hg' s (interior_subset hs)).mono interior_subset
    · exact hle s (interior_subset hs)
  have h5 := hanti self_mem_Ici ht ht
  simp only [hg, mul_zero, exp_zero, mul_one] at h5
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h5

/-- A solution of Bloch's equations is determined by its initial value. -/
theorem SolvesBloch.eq_of_eq_zero {m m' : ℝ → Magnetization}
    (h : SolvesBloch Δ ω₁ T₁ T₂ w₀ m (Ici 0)) (h' : SolvesBloch Δ ω₁ T₁ T₂ w₀ m' (Ici 0))
    (h0 : m 0 = m' 0) {t : ℝ} (ht : 0 ≤ t) : m t = m' t := by
  have h1 := h.sqDist_le h' ht
  have h2 : (m 0).sqDist (m' 0) = 0 := by simp [Magnetization.sqDist, h0]
  rw [h2, zero_mul, Magnetization.sqDist] at h1
  have a := sq_nonneg ((m t).u - (m' t).u)
  have b := sq_nonneg ((m t).v - (m' t).v)
  have c := sq_nonneg ((m t).w - (m' t).w)
  have hz : ∀ x : ℝ, x ^ 2 ≤ 0 → x = 0 := fun x hx => by
    exact sq_eq_zero_iff.1 (le_antisymm hx (sq_nonneg x))
  ext
  · exact sub_eq_zero.1 (hz _ (by linarith))
  · exact sub_eq_zero.1 (hz _ (by linarith))
  · exact sub_eq_zero.1 (hz _ (by linarith))

/-- **Every solution tends to the stationary magnetization.** -/
theorem SolvesBloch.tendsto_stationaryBloch {m : ℝ → Magnetization}
    (h : SolvesBloch Δ ω₁ T₁ T₂ w₀ m (Ici 0)) (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    Tendsto (fun t => (m t).u) atTop (𝓝 (stationaryBloch Δ ω₁ T₁ T₂ w₀).u)
      ∧ Tendsto (fun t => (m t).v) atTop (𝓝 (stationaryBloch Δ ω₁ T₁ T₂ w₀).v)
      ∧ Tendsto (fun t => (m t).w) atTop (𝓝 (stationaryBloch Δ ω₁ T₁ T₂ w₀).w) := by
  set S := stationaryBloch Δ ω₁ T₁ T₂ w₀ with hS
  have h0 : Tendsto (fun t => (m t).sqDist S) atTop (𝓝 0) := by
    have hk : 0 < 2 * min T₁⁻¹ T₂⁻¹ :=
      mul_pos two_pos (lt_min (inv_pos.2 h₁) (inv_pos.2 h₂))
    have hlim : Tendsto (fun t => (m 0).sqDist S * exp (-(2 * min T₁⁻¹ T₂⁻¹) * t)) atTop
        (𝓝 0) := by
      have h := (tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hk))).const_mul ((m 0).sqDist S)
      rwa [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun t => Magnetization.sqDist_nonneg _ _) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.sqDist_le (solvesBloch_stationaryBloch h₁ h₂ _) ht
  have hc : ∀ f : ℝ → ℝ, ∀ a : ℝ, (∀ t, (f t - a) ^ 2 ≤ (m t).sqDist S)
      → Tendsto f atTop (𝓝 a) := by
    intro f a hf
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := h0.sqrt
    rw [Real.sqrt_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h1
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hf t)
  refine ⟨hc _ _ fun t => ?_, hc _ _ fun t => ?_, hc _ _ fun t => ?_⟩ <;>
    · unfold Magnetization.sqDist
      nlinarith [sq_nonneg ((m t).u - S.u), sq_nonneg ((m t).v - S.v), sq_nonneg ((m t).w - S.w)]

/-- **Exactly one stationary solution.** -/
theorem solvesBloch_const_iff (h₁ : 0 < T₁) (h₂ : 0 < T₂) (m : Magnetization) :
    SolvesBloch Δ ω₁ T₁ T₂ w₀ (fun _ => m) (Ici 0) ↔ m = stationaryBloch Δ ω₁ T₁ T₂ w₀ := by
  refine ⟨fun h => ?_, fun h => h ▸ solvesBloch_stationaryBloch h₁ h₂ _⟩
  obtain ⟨a, b, c⟩ := h.tendsto_stationaryBloch h₁ h₂
  ext
  · exact tendsto_nhds_unique tendsto_const_nhds a
  · exact tendsto_nhds_unique tendsto_const_nhds b
  · exact tendsto_nhds_unique tendsto_const_nhds c

/-! ### The resonance curve -/

/-- **The absorption** `|ω₁ v|` in the stationary state. -/
noncomputable def absorption (Δ ω₁ T₁ T₂ w₀ : ℝ) : ℝ :=
  |ω₁ * (stationaryBloch Δ ω₁ T₁ T₂ w₀).v|

theorem absorption_eq (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    absorption Δ ω₁ T₁ T₂ w₀ = |w₀| * ω₁ ^ 2 * T₂ / saturationDenominator Δ ω₁ T₁ T₂ := by
  have hN := saturationDenominator_pos (Δ := Δ) (ω₁ := ω₁) h₁ h₂
  have h : ω₁ * (-(w₀ * ω₁ * T₂) / saturationDenominator Δ ω₁ T₁ T₂)
      = -(w₀ * (ω₁ ^ 2 * T₂ / saturationDenominator Δ ω₁ T₁ T₂)) := by ring
  rw [absorption, stationaryBloch, h, abs_neg, abs_mul,
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) h₂.le) hN.le)]
  ring

/-- The absorption is the heat that goes to the surroundings, `|w₀ - w|/T₁`. -/
theorem absorption_eq_relaxation (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    absorption Δ ω₁ T₁ T₂ w₀ = |w₀ - (stationaryBloch Δ ω₁ T₁ T₂ w₀).w| / T₁ := by
  have h := congrArg Magnetization.w
    (blochRHS_stationaryBloch (Δ := Δ) (ω₁ := ω₁) (w₀ := w₀) h₁ h₂)
  simp only [blochRHS] at h
  rw [absorption, sub_eq_zero.1 h, abs_div, abs_of_pos h₁, abs_sub_comm]

/-- The half width `√(1 + ω₁²T₁T₂)/T₂` of the line. -/
noncomputable def lineHalfWidth (ω₁ T₁ T₂ : ℝ) : ℝ := √(1 + ω₁ ^ 2 * T₁ * T₂) / T₂

/-- **The resonance curve is a Lorentzian** with the half width `√(1 + ω₁²T₁T₂)/T₂`. -/
theorem absorption_eq_lorentzian (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    absorption Δ ω₁ T₁ T₂ w₀
      = absorption 0 ω₁ T₁ T₂ w₀ / (1 + (Δ / lineHalfWidth ω₁ T₁ T₂) ^ 2) := by
  have ha : 0 < 1 + ω₁ ^ 2 * T₁ * T₂ := by positivity
  have hN := (saturationDenominator_pos (Δ := Δ) (ω₁ := ω₁) h₁ h₂).ne'
  have h : 1 + (Δ / lineHalfWidth ω₁ T₁ T₂) ^ 2
      = saturationDenominator Δ ω₁ T₁ T₂ / (1 + ω₁ ^ 2 * T₁ * T₂) := by
    rw [lineHalfWidth, div_pow, div_pow, sq_sqrt ha.le, saturationDenominator]
    have := h₂.ne'
    have := ha.ne'
    field_simp
    ring
  have h0 : saturationDenominator 0 ω₁ T₁ T₂ = 1 + ω₁ ^ 2 * T₁ * T₂ := by
    unfold saturationDenominator
    ring
  have := ha.ne'
  rw [absorption_eq h₁ h₂, absorption_eq h₁ h₂, h, h0]
  field_simp

/-- **Saturation**: the absorption never exceeds `|w₀|/T₁`. -/
theorem absorption_le (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    absorption Δ ω₁ T₁ T₂ w₀ ≤ |w₀| / T₁ := by
  rw [absorption_eq h₁ h₂,
    div_le_div_iff₀ (saturationDenominator_pos h₁ h₂) h₁, saturationDenominator]
  have h := mul_nonneg (abs_nonneg w₀) (by positivity : (0 : ℝ) ≤ 1 + Δ ^ 2 * T₂ ^ 2)
  nlinarith

/-- The absorption of a strong field tends to `|w₀|/T₁`. -/
theorem tendsto_absorption (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    Tendsto (fun ω₁ => absorption Δ ω₁ T₁ T₂ w₀) atTop (𝓝 (|w₀| / T₁)) := by
  have h1 : Tendsto (fun ω₁ : ℝ => (1 + Δ ^ 2 * T₂ ^ 2) * (ω₁ ^ 2)⁻¹ + T₁ * T₂) atTop
      (𝓝 (T₁ * T₂)) := by
    have h := ((tendsto_pow_atTop (α := ℝ) two_ne_zero).inv_tendsto_atTop.const_mul
      (1 + Δ ^ 2 * T₂ ^ 2)).add_const (T₁ * T₂)
    rwa [mul_zero, zero_add] at h
  have h2 := h1.inv₀ (mul_pos h₁ h₂).ne' |>.const_mul (|w₀| * T₂)
  have h3 : |w₀| * T₂ * (T₁ * T₂)⁻¹ = |w₀| / T₁ := by
    have := h₁.ne'
    have := h₂.ne'
    field_simp
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω₁ hω
  have hN := (saturationDenominator_pos (Δ := Δ) (ω₁ := ω₁) h₁ h₂).ne'
  have := hω.ne'
  have h4 : (1 + Δ ^ 2 * T₂ ^ 2) * (ω₁ ^ 2)⁻¹ + T₁ * T₂
      = saturationDenominator Δ ω₁ T₁ T₂ / ω₁ ^ 2 := by
    rw [saturationDenominator]
    field_simp
  rw [absorption_eq h₁ h₂, h4, inv_div]
  ring

/-- **The area of the line**, `π ω₁² |w₀| / √(1 + ω₁²T₁T₂)`. -/
theorem integral_absorption (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    ∫ Δ, absorption Δ ω₁ T₁ T₂ w₀ = π * ω₁ ^ 2 * |w₀| / √(1 + ω₁ ^ 2 * T₁ * T₂) := by
  have ha : 0 < 1 + ω₁ ^ 2 * T₁ * T₂ := by positivity
  have hΓ : 0 < lineHalfWidth ω₁ T₁ T₂ := div_pos (sqrt_pos.2 ha) h₂
  have h0 : saturationDenominator 0 ω₁ T₁ T₂ = 1 + ω₁ ^ 2 * T₁ * T₂ := by
    unfold saturationDenominator
    ring
  have hl : (fun Δ => absorption Δ ω₁ T₁ T₂ w₀) = fun Δ =>
      absorption 0 ω₁ T₁ T₂ w₀ * (1 + (Δ / lineHalfWidth ω₁ T₁ T₂) ^ 2)⁻¹ :=
    funext fun Δ => by rw [absorption_eq_lorentzian h₁ h₂, div_eq_mul_inv]
  rw [hl, integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, abs_of_pos hΓ, smul_eq_mul, absorption_eq h₁ h₂, h0,
    lineHalfWidth]
  have := (sqrt_pos.2 ha).ne'
  have := h₂.ne'
  have := ha.ne'
  field_simp
  rw [sq_sqrt (by positivity)]

/-- **The area of the line of a weak field** is `π ω₁² |w₀|`; it does not depend on `T₂`. -/
theorem tendsto_integral_absorption_div_sq (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    Tendsto (fun ω₁ => (∫ Δ, absorption Δ ω₁ T₁ T₂ w₀) / ω₁ ^ 2) (𝓝[≠] 0) (𝓝 (π * |w₀|)) := by
  have h1 : Tendsto (fun ω₁ : ℝ => π * |w₀| / √(1 + ω₁ ^ 2 * T₁ * T₂)) (𝓝 0)
      (𝓝 (π * |w₀|)) := by
    have hc : ContinuousAt (fun ω₁ : ℝ => π * |w₀| / √(1 + ω₁ ^ 2 * T₁ * T₂)) 0 :=
      continuousAt_const.div (by fun_prop) (by simp)
    simpa using hc.tendsto
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω₁ hω
  have : ω₁ ≠ 0 := hω
  have := (sqrt_pos.2 (by positivity : 0 < 1 + ω₁ ^ 2 * T₁ * T₂)).ne'
  rw [integral_absorption h₁ h₂]
  field_simp

end PhysicsMath.QuantumMechanics.MagneticResonance
