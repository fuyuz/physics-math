module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Mathematics.LaplaceMethod

/-!
# Thermonuclear reactions: the Gamow peak

Two nuclei react only if they tunnel through their Coulomb barrier, with a probability like
`e^(-b/√E)` at the energy `E` of their relative motion, and in a gas of temperature `T` (in units
of energy) the energies are distributed like `e^(-E/T)`. So the reactions come from the integral

`∫₀^∞ e^(-E/T - b/√E) dE`.

The integrand is largest at the **Gamow energy** `E₀ = (bT/2)^(2/3)`, with the value
`e^(-3E₀/T)`, and for a high barrier the integral is `√(4πE₀T/3) e^(-3E₀/T)` to leading order.
With the factor `T^(-3/2)` of the Maxwell distribution the rate then grows like
**`T^((τ - 2)/3)`** around the temperature `T`, with `τ = 3E₀/T`: the reactions of the stars depend
steeply on the temperature.

A plasma burns if the reactions heat it faster than it loses energy, which is a condition on the
product of density and confinement time (Lawson).

## Physical assumptions
- **Input**: the cross section `σ(E) = (S/E) e^(-b/√E)` with a constant `S` (no resonance), and the
  Maxwell distribution of the relative energies, which give the integral above times `T^(-3/2)`.
- **Input, for Lawson's condition**: equal parts of two kinds of ions of total density `n`, so that
  there are `n² ⟨σv⟩/4` reactions per volume and time, each of which leaves the energy `Q` in the
  plasma; electrons and ions with the thermal energy `3nT` per volume, lost in the time `τ`.

## Main definitions
- `fusionIntegral T b`, `gamowEnergy b T`, `leadingRate b T`

## Main results
- `gamow_exponent_le`, `gamow_exponent_gamowEnergy`: the peak
- `tendsto_fusionIntegral_div`: Laplace's method for a high barrier
- `hasDerivAt_log_leadingRate`: the temperature dependence of the leading term
- `lawson_criterion`

## Not covered
Resonances, the screening of the Coulomb field in a plasma, the errors of the leading term,
radiation losses of the plasma.

## References
- R. d'E. Atkinson, F. G. Houtermans, *Zur Frage der Aufbaumöglichkeit der Elemente in Sternen*,
  Z. Phys. **54**, 656 (1929), doi 10.1007/BF01341595
- G. Gamow, E. Teller, *The Rate of Selective Thermonuclear Reactions*, Phys. Rev. **53**, 608
  (1938), doi 10.1103/PhysRev.53.608
- J. D. Lawson, *Some Criteria for a Power Producing Thermonuclear Reactor*, Proc. Phys. Soc. B
  **70**, 6 (1957), doi 10.1088/0370-1301/70/1/303
-/

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace PhysicsMath.NuclearPhysics

variable {b T E : ℝ}

/-- The integral `∫₀^∞ e^(-E/T - b/√E) dE`. -/
noncomputable def fusionIntegral (T b : ℝ) : ℝ := ∫ E in Ioi 0, Real.exp (-E / T - b / √E)

/-- The **Gamow energy** `(bT/2)^(2/3)`. -/
noncomputable def gamowEnergy (b T : ℝ) : ℝ := (b * T / 2) ^ (2 / 3 : ℝ)

/-- The integral exists. -/
theorem integrableOn_fusionIntegrand (hb : 0 ≤ b) (hT : 0 < T) :
    IntegrableOn (fun E => Real.exp (-E / T - b / √E)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 (inv_pos.2 hT)).mono' ?_ (ae_of_all _ fun E => ?_)
  · exact (Measurable.exp ((measurable_id.neg.div_const T).sub
      (measurable_const.div (Real.continuous_sqrt.measurable)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, neg_div, div_eq_inv_mul, neg_mul]
    exact sub_le_self _ (div_nonneg hb (Real.sqrt_nonneg _))

private theorem gamowEnergy_pos (hb : 0 < b) (hT : 0 < T) : 0 < gamowEnergy b T :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `b = 2 E₀ √E₀ / T`. -/
private theorem eq_two_mul_gamowEnergy (hb : 0 < b) (hT : 0 < T) :
    b = 2 * gamowEnergy b T * √(gamowEnergy b T) / T := by
  have h0 : 0 ≤ b * T / 2 := by positivity
  have h : gamowEnergy b T * √(gamowEnergy b T) = b * T / 2 := by
    rw [gamowEnergy, Real.sqrt_eq_rpow, ← Real.rpow_mul h0, ← Real.rpow_add (by positivity),
      show (2 / 3 : ℝ) + 2 / 3 * (1 / 2) = 1 by norm_num, Real.rpow_one]
  rw [mul_assoc, h]
  field_simp

/-- The exponent in units of the Gamow energy: `-(E₀/T)(x + 2/√x)` with `x = E/E₀`. -/
private theorem exponent_scaled (hb : 0 < b) (hT : 0 < T) {x : ℝ} :
    -(gamowEnergy b T * x) / T - b / √(gamowEnergy b T * x)
      = -(x + 2 / √x) / (T / gamowEnergy b T) := by
  have h0 := gamowEnergy_pos hb hT
  have hs : √(gamowEnergy b T) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have e : b / √(gamowEnergy b T * x) = 2 * gamowEnergy b T / T / √x := by
    rw [Real.sqrt_mul h0.le]
    conv_lhs => arg 1; rw [eq_two_mul_gamowEnergy hb hT]
    field_simp
  rw [e]
  field_simp
  ring

/-- `x + 2/√x ≥ 3`, with equality only at `x = 1`. -/
private theorem three_lt_add_two_div_sqrt {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) :
    3 < x + 2 / √x := by
  set s := √x with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hx2 : x = s ^ 2 := (Real.sq_sqrt hx.le).symm
  have hs1 : s - 1 ≠ 0 := fun h => h1 (by rw [hx2, sub_eq_zero.1 h, one_pow])
  have key : x + 2 / s - 3 = (s - 1) ^ 2 * (s + 2) / s := by
    rw [hx2]
    field_simp
    ring
  have : 0 < (s - 1) ^ 2 * (s + 2) / s :=
    div_pos (mul_pos (pow_two_pos_of_ne_zero hs1) (by linarith)) hs0
  linarith

/-- The value of the exponent at the Gamow energy. -/
theorem gamow_exponent_gamowEnergy (hb : 0 < b) (hT : 0 < T) :
    -gamowEnergy b T / T - b / √(gamowEnergy b T) = -(3 * gamowEnergy b T / T) := by
  have h := exponent_scaled hb hT (x := 1)
  rw [mul_one, Real.sqrt_one, div_one] at h
  rw [h]
  have := (gamowEnergy_pos hb hT).ne'
  field_simp
  ring

/-- **The Gamow peak**: the integrand is largest at the Gamow energy. -/
theorem gamow_exponent_le (hb : 0 < b) (hT : 0 < T) (hE : 0 < E) :
    -E / T - b / √E ≤ -(3 * gamowEnergy b T / T) := by
  have h0 := gamowEnergy_pos hb hT
  set x := E / gamowEnergy b T with hx
  have hx0 : 0 < x := div_pos hE h0
  have hEx : E = gamowEnergy b T * x := (mul_div_cancel₀ E h0.ne').symm
  have h3 : 3 ≤ x + 2 / √x := by
    rcases eq_or_ne x 1 with h | h
    · rw [h, Real.sqrt_one]
      norm_num
    · exact (three_lt_add_two_div_sqrt hx0 h).le
  rw [hEx, exponent_scaled hb hT, div_div_eq_mul_div, neg_mul, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h0.le) hT.le

/-! ### A high barrier -/

/-- The integral over `x = E/E₀`. -/
private noncomputable def scaledIntegrand (S x : ℝ) : ℝ := Real.exp (-(x + 2 / √x) / S)

private theorem fusionIntegral_eq_scaled (hb : 0 < b) (hT : 0 < T) :
    fusionIntegral T b
      = gamowEnergy b T * ∫ x in Ioi 0, scaledIntegrand (T / gamowEnergy b T) x := by
  have h0 := gamowEnergy_pos hb hT
  have h := integral_comp_mul_left_Ioi (fun E => Real.exp (-E / T - b / √E)) 0 h0
  rw [mul_zero, smul_eq_mul] at h
  have e : ∀ x, Real.exp (-(gamowEnergy b T * x) / T - b / √(gamowEnergy b T * x))
      = scaledIntegrand (T / gamowEnergy b T) x := fun x => by
    rw [scaledIntegrand, exponent_scaled hb hT]
  simp only [e] at h
  rw [fusionIntegral, h, mul_inv_cancel_left₀ h0.ne']

/-- The parts of the integral away from the peak. -/
private theorem abs_tail_le {S : ℝ} (hS : 0 < S) :
    |(∫ x in Ioi 0, scaledIntegrand S x) - ∫ x in (1 / 4 : ℝ)..4, scaledIntegrand S x|
      ≤ (1 / 4 + S) * Real.exp (-4 / S) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x / S)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (inv_pos.2 hS)).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    ring_nf
  have hle : ∀ x, scaledIntegrand S x ≤ Real.exp (-x / S) := by
    intro x
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) hS.le)
    exact le_add_of_nonneg_right (div_nonneg zero_le_two (Real.sqrt_nonneg _))
  have hi : IntegrableOn (scaledIntegrand S) (Ioi 0) := by
    refine hexp.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (Measurable.exp ((measurable_id.add (measurable_const.div
        Real.continuous_sqrt.measurable)).neg.div_const S)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, scaledIntegrand, Real.abs_exp]
      exact hle x
  have hsub : Ioc (0 : ℝ) (1 / 4) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have h4 : Ioi (4 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have split : ∫ x in Ioi 0, scaledIntegrand S x
      = (∫ x in Ioc 0 (1 / 4), scaledIntegrand S x)
        + (∫ x in (1 / 4 : ℝ)..4, scaledIntegrand S x) + ∫ x in Ioi 4, scaledIntegrand S x := by
    have i1 : IntervalIntegrable (scaledIntegrand S) volume 0 (1 / 4) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 (hi.mono_set hsub)
    have i2 : IntervalIntegrable (scaledIntegrand S) volume (1 / 4) 4 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
        (hi.mono_set fun x hx => show (0 : ℝ) < x by linarith [hx.1])
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set h4)]
  -- below `1/4` the exponent is at most `-4/S`
  have t1 : ∫ x in Ioc 0 (1 / 4), scaledIntegrand S x ≤ 1 / 4 * Real.exp (-4 / S) := by
    have h : ∀ x ∈ Ioc (0 : ℝ) (1 / 4), scaledIntegrand S x ≤ Real.exp (-4 / S) := by
      intro x hx
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) hS.le)
      have h1 : √x ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hx.2])
      have h2 : 4 ≤ 2 / √x := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 hx.1)]
        linarith
      linarith [hx.1]
    refine (setIntegral_mono_on (hi.mono_set hsub) (integrableOn_const (by simp))
      measurableSet_Ioc h).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, smul_eq_mul]
  have t2 : ∫ x in Ioi 4, scaledIntegrand S x ≤ S * Real.exp (-4 / S) := by
    refine (setIntegral_mono_on (hi.mono_set h4) (hexp.mono_set h4) measurableSet_Ioi
      fun x _ => hle x).trans_eq ?_
    have e : ∀ x : ℝ, -x / S = -S⁻¹ * x := fun x => by ring
    simp only [e]
    rw [integral_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hS)), neg_div_neg_eq, div_inv_eq_mul,
      mul_comm, show -S⁻¹ * 4 = -4 / S by ring]
  have n1 : 0 ≤ ∫ x in Ioc 0 (1 / 4), scaledIntegrand S x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => (Real.exp_pos _).le
  have n2 : 0 ≤ ∫ x in Ioi 4, scaledIntegrand S x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le
  rw [split, abs_of_nonneg (by linarith)]
  linarith

/-- Laplace's method around the peak. -/
private theorem isEquivalent_peak :
    (fun S => ∫ x in (1 / 4 : ℝ)..4, scaledIntegrand S x)
      ~[𝓝[>] 0] fun S => √(4 * Real.pi * S / 3) * Real.exp (-3 / S) := by
  set g : ℝ → ℝ := fun x => -(x + 2 / √x) with hg
  -- near `1` the function is `-(x + 2 x^(-1/2))`
  have hgx : ∀ x, 0 < x → g x = -(x + 2 * x ^ (-(1 / 2) : ℝ)) := fun x hx => by
    rw [hg]
    simp only
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt g (-1 + x ^ (-(3 / 2) : ℝ)) x := by
    intro x hx
    have h := ((hasDerivAt_id x).add ((Real.hasDerivAt_rpow_const (p := -(1 / 2))
      (Or.inl hx.ne')).const_mul 2)).neg
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact (eventually_gt_nhds hx).mono fun y hy => hgx y hy
    · rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
      ring
  have hd2 : deriv (deriv g) 1 = -(3 / 2) := by
    have e : deriv g =ᶠ[𝓝 1] fun x => -1 + x ^ (-(3 / 2) : ℝ) :=
      (eventually_gt_nhds one_pos).mono fun x hx => (hd1 x hx).deriv
    rw [e.deriv_eq]
    have h := (Real.hasDerivAt_rpow_const (p := -(3 / 2)) (x := 1) (Or.inl one_ne_zero)).const_add
      (-1)
    rw [h.deriv, Real.one_rpow, mul_one]
  have hcont : ContinuousOn g (Icc (1 / 4) 4) := fun x hx =>
    (hd1 x (lt_of_lt_of_le (by norm_num) hx.1)).continuousAt.continuousWithinAt
  have hC2 : ContDiffAt ℝ 2 g 1 := by
    have h : ContDiffAt ℝ 2 (fun x : ℝ => -(x + 2 * x ^ (-(1 / 2) : ℝ))) 1 :=
      (contDiffAt_id.add (contDiffAt_const.mul
        (Real.contDiffAt_rpow_const_of_ne one_ne_zero))).neg
    exact h.congr_of_eventuallyEq ((eventually_gt_nhds one_pos).mono fun y hy => hgx y hy)
  have hg1 : g 1 = -3 := by
    rw [hg]
    norm_num
  have h := Mathematics.isEquivalent_integral_exp_div (a := 1 / 4) (b := 4) (c := 1) hcont
    ⟨by norm_num, by norm_num⟩ (fun x hx hx1 => by
      rw [hg1]
      exact neg_lt_neg (three_lt_add_two_div_sqrt (lt_of_lt_of_le (by norm_num) hx.1) hx1))
    hC2 (by rw [hd2]; norm_num)
  have e : (fun S : ℝ => √(2 * Real.pi * S / |deriv (deriv g) 1|) * Real.exp (g 1 / S))
      = fun S => √(4 * Real.pi * S / 3) * Real.exp (-3 / S) := by
    funext S
    rw [hd2, hg1, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    congr 2
    ring
  rw [e] at h
  have e' : ∀ x S : ℝ, Real.exp (g x / S) = scaledIntegrand S x := fun x S => by
    simp only [hg, scaledIntegrand]
  simpa only [e'] using h

/-- Laplace's method for the scaled integral. -/
private theorem tendsto_scaled :
    Tendsto (fun S => (∫ x in Ioi 0, scaledIntegrand S x)
      / (√(4 * Real.pi * S / 3) * Real.exp (-3 / S))) (𝓝[>] 0) (𝓝 1) := by
  have hmain := (isEquivalent_iff_tendsto_one (by
    filter_upwards [self_mem_nhdsWithin] with S hS
    have : (0 : ℝ) < S := hS
    positivity)).1 isEquivalent_peak
  -- the tails are smaller by the factor `e^(-1/S)`
  have htail : Tendsto (fun S => ((∫ x in Ioi 0, scaledIntegrand S x)
        - ∫ x in (1 / 4 : ℝ)..4, scaledIntegrand S x)
      / (√(4 * Real.pi * S / 3) * Real.exp (-3 / S))) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun S : ℝ => (1 / 4 + S) * (√(4 * Real.pi / 3))⁻¹
        * ((S⁻¹) ^ (1 / 2 : ℝ) * Real.exp (-1 * S⁻¹))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 1 one_pos).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      have h2 : Tendsto (fun S : ℝ => (1 / 4 + S) * (√(4 * Real.pi / 3))⁻¹) (𝓝[>] 0)
          (𝓝 ((1 / 4 + 0) * (√(4 * Real.pi / 3))⁻¹)) :=
        ((continuous_const.add continuous_id).mul continuous_const).continuousWithinAt
      simpa using h2.mul h1
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with S hS
    have hS0 : (0 : ℝ) < S := hS
    have hD : 0 < √(4 * Real.pi * S / 3) * Real.exp (-3 / S) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    refine (abs_tail_le hS0).trans_eq ?_
    have e1 : √(4 * Real.pi * S / 3) = √(4 * Real.pi / 3) * √S := by
      rw [← Real.sqrt_mul (by positivity)]
      ring_nf
    have e2 : (S⁻¹) ^ (1 / 2 : ℝ) = (√S)⁻¹ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
    have e3 : Real.exp (-4 / S) = Real.exp (-1 * S⁻¹) * Real.exp (-3 / S) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : √S ≠ 0 := (Real.sqrt_pos.2 hS0).ne'
    have h2 : √(4 * Real.pi / 3) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [e1, e2, e3]
    field_simp
  have := htail.add hmain
  rw [zero_add] at this
  refine this.congr fun S => ?_
  rw [Pi.div_apply, ← add_div, sub_add_cancel]

/-- **The integral for a high barrier**: `∫₀^∞ e^(-E/T - b/√E) dE` is asymptotically
`√(4πE₀T/3) e^(-3E₀/T)` for `b → ∞`. -/
theorem tendsto_fusionIntegral_div (hT : 0 < T) :
    Tendsto (fun b => fusionIntegral T b
      / (√(4 * Real.pi * gamowEnergy b T * T / 3) * Real.exp (-(3 * gamowEnergy b T / T))))
      atTop (𝓝 1) := by
  have hE : Tendsto (fun b => gamowEnergy b T) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      ((tendsto_id.atTop_mul_const hT).atTop_div_const two_pos)
  have hS : Tendsto (fun b => T / gamowEnergy b T) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop hE, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact div_pos hT (gamowEnergy_pos hb hT)
  refine (tendsto_scaled.comp hS).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h0 := gamowEnergy_pos hb hT
  set E0 := gamowEnergy b T with hE0
  have e1 : √(4 * Real.pi * E0 * T / 3) = E0 * √(4 * Real.pi * (T / E0) / 3) := by
    conv_rhs => arg 1; rw [← Real.sqrt_sq h0.le]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  have e2 : -3 / (T / E0) = -(3 * E0 / T) := by
    field_simp
  rw [Function.comp_apply, fusionIntegral_eq_scaled hb hT, ← hE0, e1, e2, mul_assoc E0,
    mul_div_mul_left _ _ h0.ne']

/-! ### The temperature dependence -/

/-- The leading term of the rate with the Maxwell factor `T^(-3/2)`. -/
noncomputable def leadingRate (b T : ℝ) : ℝ :=
  T ^ (-(3 / 2) : ℝ)
    * (√(4 * Real.pi * gamowEnergy b T * T / 3) * Real.exp (-(3 * gamowEnergy b T / T)))

/-- **The rate grows like `T^((τ - 2)/3)`** with `τ = 3E₀/T`: the derivative of its logarithm with
respect to `log T`. -/
theorem hasDerivAt_log_leadingRate (hb : 0 < b) (hT : 0 < T) :
    HasDerivAt (fun T => Real.log (leadingRate b T))
      ((3 * gamowEnergy b T / T - 2) / 3 / T) T := by
  -- the logarithm is a constant, `-(2/3) log T` and `-τ`
  have hE : ∀ t, 0 < t → gamowEnergy b t = (b / 2) ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := by
    intro t ht
    rw [gamowEnergy, ← Real.mul_rpow (by positivity) ht.le]
    congr 1
    ring
  set K := (b / 2) ^ (2 / 3 : ℝ) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hlog : ∀ t, 0 < t → Real.log (leadingRate b t)
      = Real.log (4 * Real.pi * K / 3) / 2 - 2 / 3 * Real.log t
        - 3 * K * t ^ (-(1 / 3) : ℝ) := by
    intro t ht
    have h23 : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
    have e1 : 4 * Real.pi * gamowEnergy b t * t / 3
        = 4 * Real.pi * K / 3 * (t ^ (2 / 3 : ℝ) * t) := by
      rw [hE t ht]
      ring
    have e2 : 3 * gamowEnergy b t / t = 3 * K * t ^ (-(1 / 3) : ℝ) := by
      rw [hE t ht, show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one ht.ne']
      ring
    have hA : 0 < 4 * Real.pi * K / 3 := by positivity
    rw [leadingRate, e1, e2, Real.log_mul (Real.rpow_pos_of_pos ht _).ne'
      (mul_pos (Real.sqrt_pos.2 (mul_pos hA (mul_pos h23 ht))) (Real.exp_pos _)).ne',
      Real.log_mul (Real.sqrt_pos.2 (mul_pos hA (mul_pos h23 ht))).ne' (Real.exp_pos _).ne',
      Real.log_sqrt (mul_pos hA (mul_pos h23 ht)).le, Real.log_mul hA.ne' (mul_pos h23 ht).ne',
      Real.log_mul h23.ne' ht.ne', Real.log_rpow ht, Real.log_rpow ht, Real.log_exp]
    ring
  have h := (((Real.hasDerivAt_log hT.ne').const_mul (2 / 3)).const_sub
    (Real.log (4 * Real.pi * K / 3) / 2)).sub
    ((Real.hasDerivAt_rpow_const (p := -(1 / 3)) (Or.inl hT.ne')).const_mul (3 * K))
  refine (h.congr_of_eventuallyEq ((eventually_gt_nhds hT).mono hlog)).congr_deriv ?_
  have e : 3 * gamowEnergy b T / T = 3 * K * T ^ (-(1 / 3) : ℝ) := by
    rw [hE T hT, show (-(1 / 3) : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hT.ne']
    ring
  rw [e, Real.rpow_sub_one hT.ne']
  ring

/-! ### Lawson's condition -/

/-- **Lawson's condition**: the heating `n² R Q/4` of a plasma with the reaction rate `R = ⟨σv⟩`
makes up for the loss `3nT/τ` exactly if `n τ ≥ 12 T/(R Q)`. -/
theorem lawson_criterion {n τ R Q : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hR : 0 < R) (hQ : 0 < Q) :
    3 * n * T / τ ≤ n ^ 2 * R / 4 * Q ↔ 12 * T / (R * Q) ≤ n * τ := by
  rw [div_le_iff₀ hτ, div_le_iff₀ (mul_pos hR hQ)]
  have e1 : n ^ 2 * R / 4 * Q * τ = n / 4 * (n * τ * (R * Q)) := by ring
  have e2 : 3 * n * T = n / 4 * (12 * T) := by ring
  rw [e1, e2, mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n / 4)]

end PhysicsMath.NuclearPhysics
