module

public import PhysicsMath.Mathematics.PotentialWave

/-!
# Bounds from the energy for the wave equation with a potential

Solutions of `∂_t² u - ∂_x² u + V(x) u = 0` with `V ≥ 0` and compactly supported data stay bounded
for all times. Pure analysis; no physical assumption is used.

## Main results
- `IsPotentialWave.sq_le_energy`: if `V ≥ v₀ > 0` on `[0, 1]`, then
  `u(t, x)² ≤ (4/v₀ + 4) (1 + |x|) E`
- `IsPotentialWave.sq_timeDeriv_le_energy`: `(∂_t w)² ≤ 2 (E[w] + E[∂_t w])`, uniformly in `t`
  and `x`
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {u w : ℝ × ℝ → ℝ} {V : ℝ → ℝ} {R v₀ : ℝ}

private theorem sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    (∫ y in a..b, f y) ^ 2 ≤ |b - a| * |∫ y in a..b, f y ^ 2| := by
  wlog hab : a ≤ b generalizing a b
  · have h := this b a (le_of_not_ge hab)
    rw [integral_symm, neg_sq, integral_symm (a := b), abs_neg, abs_sub_comm]
    exact h
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set I := ∫ y in a..b, f y with hI
  set m := I / (b - a) with hm
  have hd : 0 < b - a := sub_pos.2 hlt
  have i1 : IntervalIntegrable (fun y => f y ^ 2) volume a b := (hf.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun y => 2 * m * f y) volume a b :=
    (hf.const_mul _).intervalIntegrable _ _
  have h : 0 ≤ ∫ y in a..b, (f y - m) ^ 2 :=
    integral_nonneg hab fun _ _ => sq_nonneg _
  have e : ∫ y in a..b, (f y - m) ^ 2 = (∫ y in a..b, f y ^ 2) - 2 * m * I + (b - a) * m ^ 2 := by
    have : ∀ y, (f y - m) ^ 2 = f y ^ 2 - 2 * m * f y + m ^ 2 := fun y => by ring
    simp only [this]
    rw [integral_add (i1.sub i2) intervalIntegrable_const, integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hI' : I = m * (b - a) := by
    rw [hm]
    field_simp
  rw [abs_of_pos hd, abs_of_nonneg (integral_nonneg hab fun y _ => sq_nonneg (f y))]
  have : (b - a) * (∫ y in a..b, f y ^ 2) - I ^ 2 = (b - a) * ∫ y in a..b, (f y - m) ^ 2 := by
    rw [e, hI']
    ring
  have := mul_nonneg hd.le h
  linarith

private theorem intervalIntegral_le_integral {f g : ℝ → ℝ} (hf : Continuous f) (hg : Integrable g)
    (hf0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) (a b : ℝ) :
    |∫ y in a..b, f y| ≤ ∫ y, g y := by
  rw [abs_integral_eq_abs_integral_uIoc, abs_of_nonneg (integral_nonneg_of_ae
    (ae_of_all _ hf0))]
  exact (setIntegral_mono hf.integrableOn_uIoc hg.integrableOn h).trans
    (setIntegral_le_integral hg (ae_of_all _ fun x => (hf0 x).trans (h x)))

/-- **Boundedness for all times**: if `V ≥ v₀ > 0` on `[0, 1]`, a solution is bounded by its
energy, uniformly in `t`, with a factor that grows only like `1 + |x|`. -/
theorem IsPotentialWave.sq_le_energy (hu : IsPotentialWave V u) (hV : Continuous V)
    (hV0 : ∀ x, 0 ≤ V x) (hv : 0 < v₀) (hVv : ∀ x ∈ Icc (0 : ℝ) 1, v₀ ≤ V x)
    (hR : HasCompactData u R) (t x : ℝ) :
    u (t, x) ^ 2 ≤ (4 / v₀ + 4) * (1 + |x|) * waveEnergy V u 0 := by
  rw [← hu.waveEnergy_eq hV hV0 hR t]
  set En := waveEnergy V u t with hEn
  have hi := hu.integrable_waveDensity hV hV0 hR t
  have hE0 : 0 ≤ En := integral_nonneg fun y => waveDensity_nonneg hV0 _
  have hcu : Continuous fun y => u (t, y) := hu.contDiff.continuous.comp (Continuous.prodMk_right t)
  have hcx : Continuous fun y => sndDeriv u (t, y) :=
    (contDiff_sndDeriv (n := 1) hu.contDiff).continuous.comp (Continuous.prodMk_right t)
  have hx2 : ∀ a b, |∫ y in a..b, sndDeriv u (t, y) ^ 2| ≤ 2 * En := by
    intro a b
    rw [hEn, waveEnergy, ← MeasureTheory.integral_const_mul]
    refine intervalIntegral_le_integral (hcx.pow 2) (hi.const_mul 2) (fun _ => sq_nonneg _)
      (fun y => ?_) a b
    have h := mul_nonneg (hV0 y) (sq_nonneg (u (t, y)))
    simp only [Pi.pow_apply, waveDensity]
    linarith [sq_nonneg (fstDeriv u (t, y))]
  -- the values on `[0, 1]`
  have hmean : ∫ y in (0 : ℝ)..1, u (t, y) ^ 2 ≤ 2 / v₀ * En := by
    have h1 : |∫ y in (0 : ℝ)..1, v₀ * u (t, y) ^ 2| ≤ ∫ y, 2 * waveDensity V u (t, y) := by
      rw [abs_integral_eq_abs_integral_uIoc, uIoc_of_le zero_le_one,
        abs_of_nonneg (integral_nonneg_of_ae (ae_of_all _ fun y => mul_nonneg hv.le (sq_nonneg _)))]
      refine (setIntegral_mono_on ((hcu.pow 2).const_mul v₀).integrableOn_Ioc
        (hi.const_mul 2).integrableOn measurableSet_Ioc fun y hy => ?_).trans
        (setIntegral_le_integral (hi.const_mul 2) (ae_of_all _ fun y =>
          mul_nonneg zero_le_two (waveDensity_nonneg hV0 _)))
      have h := mul_le_mul_of_nonneg_right (hVv y (Ioc_subset_Icc_self hy)) (sq_nonneg (u (t, y)))
      simp only [Pi.pow_apply, waveDensity]
      linarith [sq_nonneg (fstDeriv u (t, y)), sq_nonneg (sndDeriv u (t, y))]
    rw [intervalIntegral.integral_const_mul, MeasureTheory.integral_const_mul, ← waveEnergy,
      ← hEn] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm]
    exact (le_abs_self _).trans h1
  -- compare `u(x)` with the values on `[0, 1]`
  have pt : ∀ y ∈ Icc (0 : ℝ) 1, u (t, x) ^ 2 ≤ 2 * u (t, y) ^ 2 + 4 * (1 + |x|) * En := by
    intro y hy
    have ftc : ∫ z in y..x, sndDeriv u (t, z) = u (t, x) - u (t, y) :=
      integral_eq_sub_of_hasDerivAt (f := fun z => u (t, z)) (fun z _ => hasDerivAt_sndDeriv
        (p := (t, z))
        ((hu.contDiff.differentiable two_ne_zero) (t, z))) (hcx.intervalIntegrable _ _)
    have hd : |x - y| ≤ 1 + |x| := by
      have := abs_sub x y
      rw [abs_of_nonneg hy.1] at this
      linarith [hy.2]
    have h := (sq_integral_le hcx y x).trans
      (mul_le_mul hd (hx2 y x) (abs_nonneg _) (by positivity))
    rw [ftc] at h
    linear_combination 2 * h + sq_nonneg (u (t, x) - 2 * u (t, y))
  have hint := integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (μ := volume) (f := fun _ => u (t, x) ^ 2)
    (g := fun y => 2 * u (t, y) ^ 2 + 4 * (1 + |x|) * En) intervalIntegrable_const
    ((((hcu.pow 2).const_mul 2).add continuous_const).intervalIntegrable _ _) pt
  have i1 : IntervalIntegrable (fun y => 2 * u (t, y) ^ 2) volume 0 1 :=
    ((hcu.pow 2).const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const, sub_zero, one_smul, one_smul] at hint
  have h4 : 2 * (2 / v₀ * En) ≤ 4 / v₀ * (1 + |x|) * En := by
    have e : 2 * (2 / v₀ * En) = 4 / v₀ * 1 * En := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg x)) (by positivity)) hE0
  linear_combination hint + 2 * hmean + h4

/-- **A uniform bound from two energies**: for `V ≥ 0`, the time derivative of a `C³` solution
`w` satisfies `(∂_t w)² ≤ 2 (E[w] + E[∂_t w])` everywhere. -/
theorem IsPotentialWave.sq_timeDeriv_le_energy (hw : IsPotentialWave V w) (h3 : ContDiff ℝ 3 w)
    (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData w R) (t x : ℝ) :
    fstDeriv w (t, x) ^ 2 ≤ 2 * (waveEnergy V w 0 + waveEnergy V (fstDeriv w) 0) := by
  have hu := hw.timeDeriv h3
  have hRu : HasCompactData (fstDeriv w) (R + 1) := by
    intro y hy
    have v : ∀ s z : ℝ, R + |s| < |z| → fstDeriv w (s, z) = 0 := by
      intro s z hz
      have h : w =ᶠ[𝓝 (s, z)] fun _ => 0 := by
        have o : IsOpen {p : ℝ × ℝ | R + |p.1| < |p.2|} :=
          isOpen_lt (continuous_const.add (continuous_abs.comp continuous_fst))
            (continuous_abs.comp continuous_snd)
        filter_upwards [o.mem_nhds hz] with p hp
        exact hw.eq_zero_of_compactData hV hV0 hR hp
      rw [fstDeriv, h.fderiv_eq, fderiv_fun_const]
      simp
    refine ⟨v 0 y (by rw [abs_zero]; linarith), ?_⟩
    have h1 := hasDerivAt_fstDeriv (p := (0, y)) ((hu.contDiff.differentiable two_ne_zero) _)
    have h2 : (fun s => fstDeriv w (s, y)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
      exact v s y (by linarith)
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  rw [← hw.waveEnergy_eq hV hV0 hR t, ← hu.waveEnergy_eq hV hV0 hRu t]
  have hi := hw.integrable_waveDensity hV hV0 hR t
  have hiu := hu.integrable_waveDensity hV hV0 hRu t
  have hcu : Continuous fun y => fstDeriv w (t, y) :=
    hu.contDiff.continuous.comp (Continuous.prodMk_right t)
  have hcx : Continuous fun y => sndDeriv (fstDeriv w) (t, y) :=
    (contDiff_sndDeriv (n := 1) hu.contDiff).continuous.comp (Continuous.prodMk_right t)
  set a := -(|x| + |R + 1| + |t| + 1) with ha
  have hza : fstDeriv w (t, a) = 0 := by
    have hax : R + 1 + |t| < |a| := by
      rw [ha, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + |R + 1| + |t| + 1)]
      linarith [le_abs_self (R + 1), abs_nonneg x]
    exact hu.eq_zero_of_compactData hV hV0 hRu hax
  have i2 : Continuous fun z => 2 * fstDeriv w (t, z) * sndDeriv (fstDeriv w) (t, z) :=
    (continuous_const.mul hcu).mul hcx
  have ftc : ∫ z in a..x, 2 * fstDeriv w (t, z) * sndDeriv (fstDeriv w) (t, z)
      = fstDeriv w (t, x) ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun z => fstDeriv w (t, z) ^ 2) (fun z _ => ?_)
      (i2.intervalIntegrable _ _), hza]
    · ring
    have := (hasDerivAt_sndDeriv (p := (t, z))
      ((hu.contDiff.differentiable two_ne_zero) _)).fun_pow 2
    exact this.congr_deriv (by push_cast; ring)
  have hax : a ≤ x := by
    have := neg_abs_le x
    linarith [abs_nonneg (R + 1), abs_nonneg t]
  have hle : ∫ z in a..x, 2 * fstDeriv w (t, z) * sndDeriv (fstDeriv w) (t, z)
      ≤ ∫ z, (2 * waveDensity V w (t, z) + 2 * waveDensity V (fstDeriv w) (t, z)) := by
    have hg := (hi.const_mul 2).add (hiu.const_mul 2)
    rw [integral_of_le hax]
    refine (setIntegral_mono i2.integrableOn_Ioc hg.integrableOn
      fun z => ?_).trans (setIntegral_le_integral hg (ae_of_all _ fun z => ?_))
    · have h1 := mul_nonneg (hV0 z) (sq_nonneg (w (t, z)))
      have h2 := mul_nonneg (hV0 z) (sq_nonneg (fstDeriv w (t, z)))
      simp only [Pi.add_apply, waveDensity]
      linarith [sq_nonneg (fstDeriv w (t, z) - sndDeriv (fstDeriv w) (t, z)),
        sq_nonneg (sndDeriv w (t, z)), sq_nonneg (fstDeriv (fstDeriv w) (t, z))]
    · exact add_nonneg (mul_nonneg zero_le_two (waveDensity_nonneg hV0 _))
        (mul_nonneg zero_le_two (waveDensity_nonneg hV0 _))
  rw [ftc, integral_add (hi.const_mul 2) (hiu.const_mul 2), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, ← waveEnergy, ← waveEnergy] at hle
  linarith

end PhysicsMath.Mathematics
