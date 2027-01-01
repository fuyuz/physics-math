module

public import PhysicsMath.Mathematics.LayerInequalities
public import PhysicsMath.Mathematics.PotentialWave

/-!
# Bounds from the energy for the wave equation with a potential

Solutions of `∂_t² u - ∂_x² u + V(x) u = 0` with `V ≥ 0` and compactly supported data stay bounded
for all times. Pure analysis; no physical assumption is used.

## Main results
- `IsPotentialWave.sq_le_energy`: if `V ≥ v₀ > 0` on `[0, 1]`, then
  `u(t, x)² ≤ (4/v₀ + 4) (1 + |x|) E`
- `HasCompactData.timeDeriv`: `∂_t w` has data with the same support as `w`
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
  rw [abs_of_nonneg (sub_nonneg.2 hab),
    abs_of_nonneg (integral_nonneg hab fun y _ => sq_nonneg (f y))]
  exact sq_intervalIntegral_le hf hab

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

/-- A function on the line that vanishes somewhere to the left of `x` satisfies
`f(x)² ≤ ∫ (f² + f'²)`. -/
private theorem sq_le_integral_of_deriv {f f' g : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : Continuous f') (hg : Integrable g) (h : ∀ z, f z ^ 2 + f' z ^ 2 ≤ g z) {a x : ℝ}
    (hax : a ≤ x) (ha : f a = 0) : f x ^ 2 ≤ ∫ z, g z := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf z).continuousAt
  have i2 : Continuous fun z => 2 * f z * f' z := (continuous_const.mul hc).mul hf'
  have ftc : ∫ z in a..x, 2 * f z * f' z = f x ^ 2 := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun z => f z ^ 2)
      (fun z _ => ((hf z).fun_pow 2).congr_deriv (by push_cast; ring))
      (i2.intervalIntegrable _ _), ha]
    ring
  rw [← ftc, integral_of_le hax]
  refine (setIntegral_mono i2.integrableOn_Ioc hg.integrableOn fun z => ?_).trans
    (setIntegral_le_integral hg (ae_of_all _ fun z =>
      (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (h z)))
  exact (two_mul_le_add_sq _ _).trans (h z)

/-- The time derivative of a solution has data with the same support. -/
theorem HasCompactData.timeDeriv (hR : HasCompactData w R) (hw : IsPotentialWave V w) :
    HasCompactData (fstDeriv w) R := by
  intro y hy
  refine ⟨(hR y hy).2, ?_⟩
  have out : ∀ᶠ z in 𝓝 y, R < |z| := (isOpen_lt continuous_const continuous_abs).mem_nhds hy
  have dx : ∀ᶠ z in 𝓝 y, sndDeriv w (0, z) = 0 := by
    filter_upwards [out.eventually_nhds] with z hz
    have h0 : (fun r => w (0, r)) =ᶠ[𝓝 z] fun _ => 0 := hz.mono fun r hr => (hR r hr).1
    exact (hasDerivAt_sndDeriv (p := (0, z)) (hw.contDiff.differentiable two_ne_zero _)).unique
      ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq h0)
  have dxx : sndDeriv (sndDeriv w) (0, y) = 0 :=
    (hasDerivAt_sndDeriv (p := (0, y))
      ((contDiff_sndDeriv (n := 1) hw.contDiff).differentiable one_ne_zero _)).unique
      ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq dx)
  have e := hw.equation (0, y)
  rwa [dxx, (hR y hy).1, sub_zero, smul_zero, add_zero] at e

/-- **A uniform bound from two energies**: for `V ≥ 0`, the time derivative of a `C³` solution
`w` satisfies `(∂_t w)² ≤ 2 (E[w] + E[∂_t w])` everywhere. -/
theorem IsPotentialWave.sq_timeDeriv_le_energy (hw : IsPotentialWave V w) (h3 : ContDiff ℝ 3 w)
    (hV : Continuous V) (hV0 : ∀ x, 0 ≤ V x) (hR : HasCompactData w R) (t x : ℝ) :
    fstDeriv w (t, x) ^ 2 ≤ 2 * (waveEnergy V w 0 + waveEnergy V (fstDeriv w) 0) := by
  have hu := hw.timeDeriv h3
  have hRu := hR.timeDeriv hw
  rw [← hw.waveEnergy_eq hV hV0 hR t, ← hu.waveEnergy_eq hV hV0 hRu t]
  have hi := (hw.integrable_waveDensity hV hV0 hR t).const_mul 2
  have hiu := (hu.integrable_waveDensity hV hV0 hRu t).const_mul 2
  have hcx : Continuous fun y => sndDeriv (fstDeriv w) (t, y) :=
    (contDiff_sndDeriv (n := 1) hu.contDiff).continuous.comp (Continuous.prodMk_right t)
  set a := -(|x| + |R| + |t| + 1) with ha
  have hax : a ≤ x := by
    have := neg_abs_le x
    linarith [abs_nonneg R, abs_nonneg t]
  have hza : fstDeriv w (t, a) = 0 := by
    refine hu.eq_zero_of_compactData hV hV0 hRu ?_
    rw [ha, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + |R| + |t| + 1)]
    linarith [le_abs_self R, abs_nonneg x]
  refine (sq_le_integral_of_deriv (f := fun y => fstDeriv w (t, y)) (fun z =>
    hasDerivAt_sndDeriv (p := (t, z)) (hu.contDiff.differentiable two_ne_zero _)) hcx
    (hi.add hiu) (fun z => ?_) hax hza).trans_eq ?_
  · have h1 := mul_nonneg (hV0 z) (sq_nonneg (w (t, z)))
    have h2 := mul_nonneg (hV0 z) (sq_nonneg (fstDeriv w (t, z)))
    simp only [Pi.add_apply, waveDensity]
    linarith [sq_nonneg (sndDeriv w (t, z)), sq_nonneg (fstDeriv (fstDeriv w) (t, z))]
  · simp only [Pi.add_apply]
    rw [integral_add hi hiu, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← waveEnergy, ← waveEnergy]
    ring

end PhysicsMath.Mathematics
