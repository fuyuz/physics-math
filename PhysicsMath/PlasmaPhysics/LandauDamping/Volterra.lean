module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.PlasmaPhysics.LandauDamping.Basic

/-!
# Volterra's equation for the density

By Duhamel's formula and an integration by parts, the density `N` of a mode of the linearized
Vlasov equation obeys
`N(t) = S(t) - ω_p² ∫₀ᵗ (t - s) f̂₀(k (t - s)) N(s) ds`,
where `S(t) = ∫ e^{-ikvt} f(0, v) dv` is the density of free streaming and
`f̂₀(u) = ∫ e^{-iuv} f₀(v) dv`. Conversely a continuous solution of this equation gives a solution
of the Vlasov equation.

## Physical assumptions
- `SolvesLinearVlasov` (`Basic.lean`); `f₀` and `f₀'` are integrable.

## Main results
- `SolvesLinearVlasov.eq_duhamelMode`: Duhamel's formula
- `SolvesLinearVlasov.volterra`: **Volterra's equation**
- `solvesLinearVlasov_duhamelMode`: a solution of Volterra's equation gives a solution of the
  Vlasov equation

## References
- L. D. Landau, *On the vibrations of the electronic plasma*, J. Phys. USSR **10**, 25 (1946)
-/

@[expose] public section

open MeasureTheory Filter Complex intervalIntegral
open scoped Topology Interval

namespace PhysicsMath.PlasmaPhysics

/-- The density `S(t) = ∫ e^{-ikvt} g(v) dv` of a free-streaming mode with the initial values
`g`. -/
noncomputable def freeDensity (k : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ v : ℝ, cexp (-(I * k * v * t)) * g v

/-- The Fourier transform `f̂₀(u) = ∫ e^{-iuv} f₀(v) dv` of a velocity distribution. -/
noncomputable def velocityFourier (f₀ : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∫ v : ℝ, cexp (-(I * u * v)) * f₀ v

/-- Duhamel's formula for a mode with the initial values `g` and the density `N`:
`e^{-ikvt} g(v) + i (ω_p²/k) f₀'(v) ∫₀ᵗ e^{-ikv(t - s)} N(s) ds`. -/
noncomputable def duhamelMode (ωp k : ℝ) (f₀' : ℝ → ℝ) (g : ℝ → ℂ) (N : ℝ → ℂ)
    (t v : ℝ) : ℂ :=
  cexp (-(I * k * v * t)) * g v
    + I * (ωp ^ 2 / k) * f₀' v * ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s

variable {k ωp : ℝ} {f₀ f₀' : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {g N : ℝ → ℂ}

private theorem norm_exp_neg_I_mul (a b c : ℝ) : ‖cexp (-(I * a * b * c))‖ = 1 := by
  rw [show -(I * a * b * c) = ((-(a * b * c) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

private theorem integrable_exp_mul (k t : ℝ) {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable fun v : ℝ => cexp (-(I * k * v * t)) * g v :=
  hg.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun v => (norm_exp_neg_I_mul _ _ _).le)

/-- The derivative of the integral in Duhamel's formula, `N(t) - ikv ∫₀ᵗ`. -/
private theorem hasDerivAt_duhamelIntegral (hN : Continuous N) (k v t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s)
      (N t - I * k * v * ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s) t := by
  have hc : Continuous fun s : ℝ => cexp (I * k * v * s) * N s := by fun_prop
  have h : (fun t : ℝ => ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s)
      = fun t : ℝ => cexp (-(I * k * v * t)) * ∫ s in (0)..t, cexp (I * k * v * s) * N s := by
    funext t
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  have he : HasDerivAt (fun t : ℝ => cexp (-(I * k * v * t)))
      (cexp (-(I * k * v * t)) * -(I * k * v)) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(I * k * v * t)) (-(I * k * v)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * k * v)).fun_neg
    exact h1.cexp
  rw [congrFun h t, h]
  refine (he.mul (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
  have h1 : cexp (-(I * k * v * t)) * cexp (I * k * v * t) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination N t * h1

/-- The integrand of Duhamel's formula is integrable in `(s, v)`. -/
private theorem integrable_duhamel (hf' : Integrable f₀') (hN : Continuous N) (k t : ℝ) :
    Integrable (Function.uncurry fun (s v : ℝ) =>
        cexp (-(I * k * v * (t - s))) * N s * f₀' v)
      ((volume.restrict (Ι 0 t)).prod volume) := by
  have hNi : Integrable N (volume.restrict (Ι 0 t)) :=
    (intervalIntegrable_iff.1 (hN.intervalIntegrable 0 t)).integrable
  have hE : Continuous fun p : ℝ × ℝ => cexp (-(I * k * p.2 * (t - p.1))) := by fun_prop
  have hfc : Integrable fun v => (f₀' v : ℂ) := hf'.ofReal
  have h := (hNi.mul_prod hfc).bdd_mul (c := 1) hE.aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [show ((t : ℂ) - p.1) = ((t - p.1 : ℝ) : ℂ) by push_cast; ring, norm_exp_neg_I_mul])
  refine h.congr (ae_of_all _ fun p => ?_)
  simp only [Function.uncurry, mul_assoc]

/-- Integration by parts: `∫ e^{-iuv} f₀'(v) dv = iu f̂₀(u)`. -/
theorem integral_exp_mul_deriv (hf : Integrable f₀) (hf' : Integrable f₀')
    (hd : ∀ v, HasDerivAt f₀ (f₀' v) v) (u : ℝ) :
    ∫ v : ℝ, cexp (-(I * u * v)) * f₀' v = I * u * velocityFourier f₀ u := by
  have he : ∀ v : ℝ, HasDerivAt (fun v : ℝ => cexp (-(I * u * v)))
      (cexp (-(I * u * v)) * -(I * u)) v := fun v => by
    have h1 : HasDerivAt (fun v : ℝ => -(I * u * v)) (-(I * u)) v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.const_mul (I * (u : ℂ))).fun_neg
    exact h1.cexp
  have hb : ∀ v : ℝ, ‖cexp (-(I * u * v))‖ ≤ 1 := fun v => by
    rw [show -(I * u * v) = ((-(u * v) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hm : AEStronglyMeasurable (fun v : ℝ => cexp (-(I * u * v))) := by fun_prop
  have hfc : Integrable fun v => (f₀ v : ℂ) := hf.ofReal
  have hfc' : Integrable fun v => (f₀' v : ℂ) := hf'.ofReal
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (A := ℂ)
    (u := fun v : ℝ => cexp (-(I * u * v))) (u' := fun v : ℝ => cexp (-(I * u * v)) * -(I * u))
    (v := fun v => (f₀ v : ℂ)) (v' := fun v => (f₀' v : ℂ)) (fun v _ => he v)
    (fun v _ => (hd v).ofReal_comp) (hfc'.bdd_mul hm (ae_of_all _ hb)) ?_
    (hfc.bdd_mul hm (ae_of_all _ hb))
  · rw [h, velocityFourier, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  · refine ((hfc.bdd_mul hm (ae_of_all _ hb)).mul_const (-(I * u))).congr
      (ae_of_all _ fun v => ?_)
    simp only [Pi.mul_apply]
    ring

theorem integrable_duhamelMode (hf' : Integrable f₀') (hg : Integrable g) (hN : Continuous N)
    (t : ℝ) : Integrable (duhamelMode ωp k f₀' g N t) := by
  have hF : Continuous fun v : ℝ => ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s :=
    continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 t
  have h : Integrable fun v : ℝ => (f₀' v : ℂ)
      * ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s := by
    have hfc : Integrable fun v => (f₀' v : ℂ) := hf'.ofReal
    refine hfc.mul_bdd (c := ∫ s in Ι 0 t, ‖N s‖) hF.aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    refine norm_integral_le_integral_norm_uIoc.trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [norm_mul]
    rw [show ((t : ℂ) - s) = ((t - s : ℝ) : ℂ) by push_cast; ring, norm_exp_neg_I_mul, one_mul]
  refine (integrable_exp_mul k t hg).add ((h.const_mul (I * (ωp ^ 2 / k))).congr
    (ae_of_all _ fun v => ?_))
  simp only [mul_assoc]

/-- The density of Duhamel's formula: `S(t) - ω_p² ∫₀ᵗ (t - s) f̂₀(k (t - s)) N(s) ds`. -/
theorem densityMode_duhamelMode (hk : k ≠ 0) (hf : Integrable f₀) (hf' : Integrable f₀')
    (hd : ∀ v, HasDerivAt f₀ (f₀' v) v) (hg : Integrable g) (hN : Continuous N) (t : ℝ) :
    densityMode (duhamelMode ωp k f₀' g N) t = freeDensity k g t
      - ωp ^ 2 * ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * velocityFourier f₀ (k * (t - s)) * N s := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have h1 := integrable_exp_mul k t hg
  have h2 : Integrable fun v : ℝ => I * (ωp ^ 2 / k) * f₀' v
      * ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s :=
    ((integrable_duhamelMode (ωp := ωp) (k := k) hf' hg hN t).sub h1).congr
      (ae_of_all _ fun v => by simp [duhamelMode])
  -- exchange the integrals over `v` and over `s`
  have hswap : ∫ v : ℝ, I * (ωp ^ 2 / k) * f₀' v
        * ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s
      = I * (ωp ^ 2 / k)
        * ∫ s in (0)..t, ∫ v : ℝ, cexp (-(I * k * v * (t - s))) * N s * f₀' v := by
    rw [intervalIntegral_integral_swap (integrable_duhamel hf' hN k t),
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [intervalIntegral.integral_mul_const]
    ring
  have hinner : ∀ s : ℝ, ∫ v : ℝ, cexp (-(I * k * v * (t - s))) * N s * f₀' v
      = I * k * (((t - s : ℝ) : ℂ) * velocityFourier f₀ (k * (t - s)) * N s) := by
    intro s
    have h : ∫ v : ℝ, cexp (-(I * k * v * (t - s))) * N s * f₀' v
        = (∫ v : ℝ, cexp (-(I * (k * (t - s) : ℝ) * v)) * f₀' v) * N s := by
      rw [← MeasureTheory.integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only
      rw [show -(I * ((k * (t - s) : ℝ) : ℂ) * v) = -(I * k * v * (t - s)) by push_cast; ring]
      ring
    rw [h, integral_exp_mul_deriv hf hf' hd]
    push_cast
    ring
  simp only [densityMode, duhamelMode]
  rw [MeasureTheory.integral_add h1 h2, hswap, freeDensity]
  simp only [hinner, intervalIntegral.integral_const_mul]
  have h : I * (ωp ^ 2 / k) * (I * k) = -(ωp : ℂ) ^ 2 := by
    field_simp
    rw [I_sq]
    ring
  rw [← mul_assoc, h]
  ring

/-- **Duhamel's formula** for a solution of the linearized Vlasov equation. -/
theorem SolvesLinearVlasov.eq_duhamelMode (h : SolvesLinearVlasov ωp k f₀' f) :
    f = duhamelMode ωp k f₀' (f 0) (densityMode f) := by
  funext t v
  have hN := h.continuous_density
  set N := densityMode f with hNdef
  have hc : Continuous fun s : ℝ => I * (ωp ^ 2 / k) * f₀' v * (cexp (I * k * v * s) * N s) := by
    fun_prop
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (I * k * v * s) * f s v)
      (I * (ωp ^ 2 / k) * f₀' v * (cexp (I * k * v * s) * N s)) s := by
    intro s
    have he : HasDerivAt (fun s : ℝ => cexp (I * k * v * s))
        (cexp (I * k * v * s) * (I * k * v)) s := by
      have h1 : HasDerivAt (fun s : ℝ => I * k * v * s) (I * k * v) s := by
        simpa using (hasDerivAt_id s).ofReal_comp.const_mul (I * k * v)
      exact h1.cexp
    refine (he.mul (h.eq s v)).congr_deriv ?_
    ring
  have hftc := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hftc
  have h1 : cexp (-(I * k * v * t)) * cexp (I * k * v * t) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h2 : ∫ s in (0)..t, cexp (-(I * k * v * (t - s))) * N s
      = cexp (-(I * k * v * t)) * ∫ s in (0)..t, cexp (I * k * v * s) * N s := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [duhamelMode, h2]
  linear_combination (-(cexp (-(I * k * v * t)))) * hftc - (f t v) * h1

/-- **Volterra's equation** for the density of a mode:
`N(t) = S(t) - ω_p² ∫₀ᵗ (t - s) f̂₀(k (t - s)) N(s) ds`. -/
theorem SolvesLinearVlasov.volterra (h : SolvesLinearVlasov ωp k f₀' f) (hk : k ≠ 0)
    (hf : Integrable f₀) (hf' : Integrable f₀') (hd : ∀ v, HasDerivAt f₀ (f₀' v) v) (t : ℝ) :
    densityMode f t = freeDensity k (f 0) t - ωp ^ 2 *
      ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * velocityFourier f₀ (k * (t - s)) * densityMode f s := by
  conv_lhs => rw [h.eq_duhamelMode]
  exact densityMode_duhamelMode hk hf hf' hd (h.integrable 0) h.continuous_density t

/-- **A solution of Volterra's equation gives a solution of the Vlasov equation**: if `N` is
continuous and solves it, then `duhamelMode` solves the linearized Vlasov equation, with the initial
values `g` and the density `N`. -/
theorem solvesLinearVlasov_duhamelMode (hk : k ≠ 0) (hf : Integrable f₀) (hf' : Integrable f₀')
    (hd : ∀ v, HasDerivAt f₀ (f₀' v) v) (hg : Integrable g) (hN : Continuous N)
    (hV : ∀ t, N t = freeDensity k g t - ωp ^ 2 *
      ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * velocityFourier f₀ (k * (t - s)) * N s) :
    SolvesLinearVlasov ωp k f₀' (duhamelMode ωp k f₀' g N) ∧
      densityMode (duhamelMode ωp k f₀' g N) = N ∧ duhamelMode ωp k f₀' g N 0 = g := by
  have hden : densityMode (duhamelMode ωp k f₀' g N) = N := funext fun t => by
    rw [densityMode_duhamelMode hk hf hf' hd hg hN, ← hV]
  have h0 : duhamelMode ωp k f₀' g N 0 = g := funext fun v => by
    simp [duhamelMode]
  refine ⟨⟨integrable_duhamelMode hf' hg hN, by rw [hden]; exact hN, fun t v => ?_⟩, hden, h0⟩
  have he : HasDerivAt (fun s : ℝ => cexp (-(I * k * v * s)) * g v)
      (cexp (-(I * k * v * t)) * -(I * k * v) * g v) t := by
    have h1 : HasDerivAt (fun s : ℝ => -(I * k * v * s)) (-(I * k * v)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * k * v)).fun_neg
    exact h1.cexp.mul_const _
  refine (he.add ((hasDerivAt_duhamelIntegral hN k v t).const_mul
    (I * (ωp ^ 2 / k) * f₀' v))).congr_deriv ?_
  rw [hden, duhamelMode]
  ring

end PhysicsMath.PlasmaPhysics
