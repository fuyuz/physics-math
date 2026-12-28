module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LinearODEUnique

/-!
# A Volterra equation with a linear kernel

For continuous `H`, the only continuous solution of `G t = H t - ω² ∫₀ᵗ (t - s) G s ds` is
`G t = H t - ω ∫₀ᵗ sin(ω (t - s)) H s ds`. Pure analysis; no physical assumption is used.

## Main results
- `volterra_linearKernel_iff`
-/

@[expose] public section

open intervalIntegral
open scoped Interval

namespace PhysicsMath.Mathematics

variable {ω : ℝ} {G H : ℝ → ℂ}

/-- A solution of `D'' = -c D` with `D 0 = D' 0 = 0` vanishes. -/
private theorem eq_zero_of_oscillator {D E : ℝ → ℂ} {c : ℝ} (hD : ∀ t, HasDerivAt D (E t) t)
    (hE : ∀ t, HasDerivAt E (-(c : ℂ) * D t) t) (hD0 : D 0 = 0) (hE0 : E 0 = 0) :
    D = 0 := by
  set A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).prod
    ((-c) • ContinuousLinearMap.fst ℝ ℂ ℂ) with hA
  have h := eq_of_hasDerivAt_linear (A := fun _ => A) continuous_const
    (f := fun t => (D t, E t)) (g := fun _ => 0) (fun t => ?_) (fun t => ?_) (by simp [hD0, hE0])
  · funext t
    exact congrArg Prod.fst (congrFun h t)
  · refine ((hD t).prodMk (hE t)).congr_deriv ?_
    simp [hA]
  · rw [map_zero]
    exact hasDerivAt_const t 0

/-- The sine convolution `∫₀ᵗ sin(ω (t - s)) H s ds` and its derivative `ω ∫₀ᵗ cos(ω (t - s)) H s
ds`, whose derivative is `ω (H - ω ∫₀ᵗ sin(ω (t - s)) H s ds)`. -/
private theorem exists_cosine_convolution (ω : ℝ) (hH : Continuous H) :
    ∃ K : ℝ → ℂ, K 0 = 0 ∧
      (∀ t, HasDerivAt (fun t => ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s)
        (ω * K t) t) ∧
      ∀ t, HasDerivAt K (H t - ω * ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s) t := by
  have hc : Continuous fun s => (Real.cos (ω * s) : ℂ) * H s := by fun_prop
  have hs : Continuous fun s => (Real.sin (ω * s) : ℂ) * H s := by fun_prop
  set C : ℝ → ℂ := fun t => ∫ s in (0)..t, (Real.cos (ω * s) : ℂ) * H s with hC
  set S : ℝ → ℂ := fun t => ∫ s in (0)..t, (Real.sin (ω * s) : ℂ) * H s with hS
  have hsin : (fun t => ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s)
      = fun t => (Real.sin (ω * t) : ℂ) * C t - (Real.cos (ω * t) : ℂ) * S t := by
    funext t
    rw [hC, hS]
    simp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
      ((hc.intervalIntegrable 0 t).const_mul _) ((hs.intervalIntegrable 0 t).const_mul _)]
    refine integral_congr fun s _ => ?_
    simp only [mul_sub, Real.sin_sub]
    push_cast
    ring
  have dC : ∀ t, HasDerivAt C ((Real.cos (ω * t) : ℂ) * H t) t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dS : ∀ t, HasDerivAt S ((Real.sin (ω * t) : ℂ) * H t) t := fun t =>
    (hs.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dc : ∀ t, HasDerivAt (fun t => (Real.cos (ω * t) : ℂ))
      (-(Real.sin (ω * t) : ℂ) * ω) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul ω).cos).ofReal_comp
  have ds : ∀ t, HasDerivAt (fun t => (Real.sin (ω * t) : ℂ))
      ((Real.cos (ω * t) : ℂ) * ω) t := fun t => by
    simpa using (((hasDerivAt_id t).const_mul ω).sin).ofReal_comp
  have h1 : ∀ t, (Real.cos (ω * t) : ℂ) ^ 2 + (Real.sin (ω * t) : ℂ) ^ 2 = 1 := fun t => by
    exact_mod_cast Real.cos_sq_add_sin_sq (ω * t)
  refine ⟨fun t => (Real.cos (ω * t) : ℂ) * C t + (Real.sin (ω * t) : ℂ) * S t,
    by simp [hC, hS], fun t => ?_, fun t => ?_⟩
  · rw [hsin]
    refine (((ds t).mul (dC t)).sub ((dc t).mul (dS t))).congr_deriv ?_
    ring
  · rw [congrFun hsin t]
    refine (((dc t).mul (dC t)).add ((ds t).mul (dS t))).congr_deriv ?_
    linear_combination H t * h1 t

/-- `Y t = ∫₀ᵗ (t - s) G s ds` satisfies `Y' = ∫₀ᵗ G`. -/
private theorem hasDerivAt_linear_convolution (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * G s) (∫ s in (0)..t, G s) t := by
  have hsG : Continuous fun s : ℝ => (s : ℂ) * G s := by fun_prop
  have h : (fun t => ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * G s)
      = fun t : ℝ => (t : ℂ) * (∫ s in (0)..t, G s) - ∫ s in (0)..t, (s : ℂ) * G s := by
    funext t
    rw [← integral_const_mul, ← integral_sub ((hG.intervalIntegrable 0 t).const_mul _)
      (hsG.intervalIntegrable 0 t)]
    refine integral_congr fun s _ => ?_
    push_cast
    ring
  rw [h]
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine ((h1.mul (hG.integral_hasStrictDerivAt 0 t).hasDerivAt).sub
    (hsG.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
  ring

/-- **The solution of a Volterra equation with a linear kernel**: for continuous `G` and `H`,
`G = H - ω² ∫₀ᵗ (t - s) G` iff `G = H - ω ∫₀ᵗ sin(ω (t - s)) H`. -/
theorem volterra_linearKernel_iff (hG : Continuous G) (hH : Continuous H) :
    (∀ t, G t = H t - (ω : ℂ) ^ 2 * ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * G s) ↔
      ∀ t, G t = H t - ω * ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s := by
  obtain ⟨K, hK0, hS, hK⟩ := exists_cosine_convolution ω hH
  set S : ℝ → ℂ := fun t => ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s with hSdef
  set Y : ℝ → ℂ := fun t => ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * G s with hYdef
  set I : ℝ → ℂ := fun t => ∫ s in (0)..t, G s with hIdef
  have hY : ∀ t, HasDerivAt Y (I t) t := hasDerivAt_linear_convolution hG
  have hI : ∀ t, HasDerivAt I (G t) t := fun t => (hG.integral_hasStrictDerivAt 0 t).hasDerivAt
  -- `D = S - ω Y`
  have hD : ∀ t, HasDerivAt (fun t => S t - ω * Y t) (ω * (K t - I t)) t := fun t =>
    ((hS t).sub ((hY t).const_mul _)).congr_deriv (by ring)
  have hE : ∀ t, HasDerivAt (fun t => (ω : ℂ) * (K t - I t)) (ω * (H t - ω * S t - G t)) t :=
    fun t => ((hK t).sub (hI t)).const_mul _
  have hD0 : S 0 - ω * Y 0 = 0 := by simp [hSdef, hYdef]
  have hE0 : (ω : ℂ) * (K 0 - I 0) = 0 := by simp [hK0, hIdef]
  have eY : ∀ t, ∫ s in (0)..t, ((t - s : ℝ) : ℂ) * G s = Y t := fun t => by rw [hYdef]
  have eS : ∀ t, ∫ s in (0)..t, (Real.sin (ω * (t - s)) : ℂ) * H s = S t := fun t => by rw [hSdef]
  simp only [eY, eS]
  constructor
  · intro h t
    have h0 := eq_zero_of_oscillator (c := ω ^ 2) hD (fun s => (hE s).congr_deriv (by
      rw [h s]
      push_cast
      ring)) hD0 hE0
    have h1 := congrFun h0 t
    rw [Pi.zero_apply, sub_eq_zero] at h1
    rw [h t, h1]
    ring
  · intro h t
    have h0 := eq_zero_of_oscillator (c := 0) hD (fun s => (hE s).congr_deriv (by
      rw [h s]
      push_cast
      ring)) hD0 hE0
    have h1 := congrFun h0 t
    rw [Pi.zero_apply, sub_eq_zero] at h1
    rw [h t, h1]
    ring

end PhysicsMath.Mathematics
