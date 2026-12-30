module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The photons that a body emits above its gap

A body at the temperature `T` whose electrons and holes have the difference `μ` of chemical
potentials absorbs every photon above the gap `E_g` and none below. By Planck's law with the
chemical potential `μ` (`Laser.lean`) it emits, per area and time and into the half space,

`Φ(T, μ)/(4π² ħ³ c²)`, `Φ(T, μ) = ∫_{E_g}^∞ E²/(e^{(E - μ)/T} - 1) dE`, `μ < E_g`.

The prefactor comes from the density `E²/(π² ħ³ c³)` of the modes of both polarizations per energy
and volume, times the factor `c/4` for the flux out of a surface (`c cos θ` averaged over the
directions of the outer half space); it is an input here and does not enter the statements.

## Physical assumptions
- The body absorbs every photon above `E_g` and none below (a step-shaped absorptance), and emits
  what detailed balance requires (Kirchhoff's law, generalized by Würfel): inputs.

## Main definitions
- `bose`, `photonIntegral`

## Main results
- `integrableOn_pow_mul_bose`
- `strictMonoOn_photonIntegral`, `continuousOn_photonIntegral`
- `tendsto_photonIntegral_atTop`: **`Φ → ∞` for `μ → E_g`**

## References
- P. Würfel, *The chemical potential of radiation*, J. Phys. C **15**, 3967 (1982)
- W. Shockley, H. J. Queisser, *Detailed Balance Limit of Efficiency of p-n Junction Solar Cells*,
  J. Appl. Phys. **32**, 510 (1961)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter
open scoped Topology

/-- The mean number of photons `1/(e^x - 1)` of a mode, with `x = (E - μ)/T`. -/
noncomputable def bose (x : ℝ) : ℝ := (exp x - 1)⁻¹

theorem bose_pos {x : ℝ} (hx : 0 < x) : 0 < bose x :=
  inv_pos.2 (sub_pos.2 (one_lt_exp_iff.2 hx))

theorem strictAntiOn_bose : StrictAntiOn bose (Ioi 0) := fun _ hx _ _ h =>
  inv_strictAnti₀ (sub_pos.2 (one_lt_exp_iff.2 hx)) (sub_lt_sub_right (exp_lt_exp.2 h) 1)

/-- `1/(e^x - 1) ≤ e^{-x}/(1 - e^{-x₀})` for `x ≥ x₀ > 0`. -/
theorem bose_le {x x₀ : ℝ} (h₀ : 0 < x₀) (h : x₀ ≤ x) :
    bose x ≤ exp (-x) / (1 - exp (-x₀)) := by
  have hx : 0 < x := h₀.trans_le h
  have a : 0 < 1 - exp (-x₀) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos h₀))
  have b : 1 - exp (-x₀) ≤ 1 - exp (-x) :=
    sub_le_sub_left (exp_le_exp.2 (neg_le_neg h)) 1
  have e : bose x = exp (-x) / (1 - exp (-x)) := by
    have h1 : exp x - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 hx)).ne'
    have h2 := (exp_pos x).ne'
    rw [bose, exp_neg]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (exp_pos _).le a b

theorem measurable_bose : Measurable bose := (measurable_exp.sub_const 1).inv

/-- `Φ(T, μ) = ∫_{E_g}^∞ E²/(e^{(E - μ)/T} - 1) dE`, the number of emitted photons up to the
factor `1/(4π² ħ³ c²)`. -/
noncomputable def photonIntegral (Eg T μ : ℝ) : ℝ :=
  ∫ E in Ioi Eg, E ^ 2 * bose ((E - μ) / T)

variable {Eg T μ : ℝ}

/-- The photons above the gap have finite numbers, energies and all moments. -/
theorem integrableOn_pow_mul_bose (k : ℕ) (hEg : 0 ≤ Eg) (hT : 0 < T) (hμ : μ < Eg) :
    IntegrableOn (fun E => E ^ k * bose ((E - μ) / T)) (Ioi Eg) := by
  have x0 : 0 < (Eg - μ) / T := div_pos (sub_pos.2 hμ) hT
  have base : IntegrableOn (fun E : ℝ => E ^ (k : ℝ) * exp (-T⁻¹ * E ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith) one_pos (inv_pos.2 hT)
  refine ((base.mono_set (Ioi_subset_Ioi hEg)).const_mul
    (exp (μ / T) / (1 - exp (-((Eg - μ) / T))))).mono' ?_ ?_
  · have m := measurable_bose
    exact (by fun_prop : Measurable fun E => E ^ k * bose ((E - μ) / T)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun E (hE : Eg < E) => ?_)
    have E0 : 0 ≤ E := hEg.trans hE.le
    have le : (Eg - μ) / T ≤ (E - μ) / T :=
      div_le_div_of_nonneg_right (sub_le_sub_right hE.le μ) hT.le
    rw [norm_of_nonneg (mul_nonneg (pow_nonneg E0 k) (bose_pos (x0.trans_le le)).le)]
    refine (mul_le_mul_of_nonneg_left (bose_le x0 le) (pow_nonneg E0 k)).trans_eq ?_
    have e : exp (-((E - μ) / T)) = exp (μ / T) * exp (-T⁻¹ * E) := by
      rw [← exp_add]
      ring_nf
    rw [e, rpow_natCast, rpow_one]
    ring

private theorem pos_arg (hT : 0 < T) (hμ : μ < Eg) {E : ℝ} (hE : E ∈ Ioi Eg) :
    0 < (E - μ) / T :=
  div_pos (sub_pos.2 (hμ.trans hE)) hT

/-- The integrals of two Bose distributions compare if the arguments do. -/
theorem setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi Eg))
    (h : ∀ E ∈ Ioi Eg, 0 < f E) : 0 < ∫ E in Ioi Eg, f E := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun E hE => (h E hE).le)) hf).2 ?_
  have : Function.support f ∩ Ioi Eg = Ioi Eg :=
    inter_eq_right.2 fun E hE => (h E hE).ne'
  rw [this]
  simp

/-- **The emission grows with the chemical potential.** -/
theorem strictMonoOn_photonIntegral (hEg : 0 < Eg) (hT : 0 < T) :
    StrictMonoOn (photonIntegral Eg T) (Iio Eg) := by
  intro μ hμ ν hν h
  have i1 := integrableOn_pow_mul_bose 2 hEg.le hT hμ
  have i2 := integrableOn_pow_mul_bose 2 hEg.le hT hν
  have := setIntegral_Ioi_pos_of_pos (Eg := Eg) (i2.sub i1) fun E hE => by
    have E0 : 0 < E := hEg.trans hE
    have lt : (E - ν) / T < (E - μ) / T :=
      div_lt_div_of_pos_right (sub_lt_sub_left h E) hT
    simp only [Pi.sub_apply, ← mul_sub]
    exact mul_pos (pow_pos E0 2)
      (sub_pos.2 (strictAntiOn_bose (pos_arg hT hν hE) (pos_arg hT hμ hE) lt))
  simp only [Pi.sub_apply] at this
  rw [integral_sub i2 i1] at this
  exact sub_pos.1 this

theorem continuousOn_photonIntegral (hEg : 0 < Eg) (hT : 0 < T) :
    ContinuousOn (photonIntegral Eg T) (Iio Eg) := by
  intro μ₀ (hμ₀ : μ₀ < Eg)
  refine ContinuousAt.continuousWithinAt ?_
  set μ₁ := (μ₀ + Eg) / 2 with hμ₁
  have h1 : μ₁ < Eg := by linarith
  have h0 : μ₀ < μ₁ := by linarith
  refine continuousAt_of_dominated (bound := fun E => E ^ 2 * bose ((E - μ₁) / T))
    (Eventually.of_forall fun μ => ?_) ?_ (integrableOn_pow_mul_bose 2 hEg.le hT h1) ?_
  · have m := measurable_bose
    exact (by fun_prop : Measurable fun E => E ^ 2 * bose ((E - μ) / T)).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds h0] with μ (hμ : μ < μ₁)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun E (hE : Eg < E) => ?_)
    have le : (E - μ₁) / T ≤ (E - μ) / T :=
      div_le_div_of_nonneg_right (sub_le_sub_left hμ.le E) hT.le
    have p := pos_arg hT h1 hE
    rw [norm_of_nonneg (mul_nonneg (sq_nonneg E) (bose_pos (p.trans_le le)).le)]
    exact mul_le_mul_of_nonneg_left (strictAntiOn_bose.antitoneOn p (p.trans_le le) le)
      (sq_nonneg E)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun E (hE : Eg < E) => ?_)
    have p := pos_arg hT (hμ₀.trans_le le_rfl) hE
    refine continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) ?_)
    exact (sub_pos.2 (one_lt_exp_iff.2 p)).ne'

/-- **For `μ → E_g` the emission grows beyond all bounds.** -/
theorem tendsto_photonIntegral_atTop (hEg : 0 < Eg) (hT : 0 < T) :
    Tendsto (photonIntegral Eg T) (𝓝[<] Eg) atTop := by
  set c := Eg ^ 2 * T * exp (-(2 / T)) with hc
  have c0 : 0 < c := by positivity
  have lim : Tendsto (fun μ => c * log ((Eg + 1 - μ) / (Eg - μ))) (𝓝[<] Eg) atTop := by
    refine (tendsto_log_atTop.comp ?_).const_mul_atTop c0
    have num : Tendsto (fun μ => Eg + 1 - μ) (𝓝[<] Eg) (𝓝 1) := by
      have : Tendsto (fun μ => Eg + 1 - μ) (𝓝 Eg) (𝓝 (Eg + 1 - Eg)) := tendsto_id.const_sub _
      rw [add_sub_cancel_left] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have den : Tendsto (fun μ => Eg - μ) (𝓝[<] Eg) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun μ (h : μ < Eg) =>
        sub_pos.2 h⟩
      have : Tendsto (fun μ => Eg - μ) (𝓝 Eg) (𝓝 (Eg - Eg)) := tendsto_id.const_sub _
      rw [sub_self] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    exact (num.pos_mul_atTop one_pos den.inv_tendsto_nhdsGT_zero).congr fun μ => by
      rw [Pi.inv_apply, div_eq_mul_inv]
  refine tendsto_atTop_mono' _ ?_ lim
  filter_upwards [Ioo_mem_nhdsLT (show Eg - 1 < Eg by linarith)] with μ hμ
  have hμE : μ < Eg := hμ.2
  have int := integrableOn_pow_mul_bose 2 hEg.le hT hμE
  have inv : IntervalIntegrable (fun E => c * (E - μ)⁻¹) volume Eg (Eg + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun E hE => (sub_pos.2 (hμE.trans_le hE.1)).ne')
  have value : ∫ E in Eg..(Eg + 1), c * (E - μ)⁻¹ = c * log ((Eg + 1 - μ) / (Eg - μ)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun E => E⁻¹), integral_inv_of_pos (sub_pos.2 hμE) (by linarith)]
  have sub : IntervalIntegrable (fun E => E ^ 2 * bose ((E - μ) / T)) volume Eg (Eg + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      (int.mono_set Ioc_subset_Ioi_self)
  have le : c * log ((Eg + 1 - μ) / (Eg - μ))
      ≤ ∫ E in Eg..(Eg + 1), E ^ 2 * bose ((E - μ) / T) := by
    rw [← value]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) inv sub fun E hE => ?_
    have d : 0 < E - μ := sub_pos.2 (hμE.trans hE.1)
    have y0 : 0 < (E - μ) / T := div_pos d hT
    have y2 : (E - μ) / T ≤ 2 / T :=
      div_le_div_of_nonneg_right (by linarith [hE.2, hμ.1]) hT.le
    -- `e^y - 1 ≤ y e^y`
    have bound : exp ((E - μ) / T) - 1 ≤ (E - μ) / T * exp (2 / T) := by
      set y := (E - μ) / T with hy
      have h1 := add_one_le_exp (-y)
      have h2 : exp y - 1 ≤ y * exp y := by
        have := mul_le_mul_of_nonneg_right h1 (exp_pos y).le
        rw [← exp_add, neg_add_cancel, exp_zero] at this
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 y2) y0.le)
    have low : T * exp (-(2 / T)) * (E - μ)⁻¹ ≤ bose ((E - μ) / T) := by
      have e : T * exp (-(2 / T)) * (E - μ)⁻¹ = ((E - μ) / T * exp (2 / T))⁻¹ := by
        rw [exp_neg]
        field_simp
      rw [e]
      exact inv_anti₀ (sub_pos.2 (one_lt_exp_iff.2 y0)) bound
    have E2 : Eg ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hEg.le hE.1.le 2
    calc c * (E - μ)⁻¹ = Eg ^ 2 * (T * exp (-(2 / T)) * (E - μ)⁻¹) := by
          rw [hc]
          ring
      _ ≤ E ^ 2 * bose ((E - μ) / T) :=
          mul_le_mul E2 low (mul_nonneg (by positivity) (inv_nonneg.2 d.le)) (sq_nonneg _)
  refine le.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith : Eg ≤ Eg + 1), photonIntegral]
  refine setIntegral_mono_set int ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun E (hE : Eg < E) => ?_)) (ae_of_all _ Ioc_subset_Ioi_self)
  exact mul_nonneg (sq_nonneg E) (bose_pos (pos_arg hT hμE hE)).le

end PhysicsMath.CondensedMatter.Semiconductors
