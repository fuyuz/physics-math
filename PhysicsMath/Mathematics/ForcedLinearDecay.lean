module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.DampedModes

/-!
# Stable linear equations with a forcing that tends to zero

If `w' = z w + f` with `Re z < 0` and `f → 0`, then `w → 0`; the same holds for
`u'' + p u' + q u = f` if both roots of `λ² + pλ + q` have a negative real part. Pure analysis; no
physical assumption is used.

## Main results
- `tendsto_zero_of_forced`, `tendsto_zero_of_forced_second_order`
- `tendsto_zero_of_forced_second_order_real`
-/

@[expose] public section

open Complex Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **A stable first order equation forgets a forcing that dies out.** -/
theorem tendsto_zero_of_forced {z : ℂ} (hz : z.re < 0) {w f : ℝ → ℂ}
    (hw : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (z * w t + f t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto w atTop (𝓝 0) := by
  set μ : ℝ := -z.re with hμ
  have hμ0 : 0 < μ := by linarith
  set e : ℝ → ℂ := fun t => Complex.exp (-(t * z)) with he
  have hed : ∀ t : ℝ, HasDerivAt e (e t * -z) t := fun t => by
    have h := ((hasDerivAt_id (t : ℂ)).mul_const z).neg.cexp.comp_ofReal
    simpa [he] using h
  have hen : ∀ t : ℝ, ‖e t‖ = Real.exp (μ * t) := fun t => by
    simp only [he, Complex.norm_exp, neg_re, re_ofReal_mul]
    rw [hμ, neg_mul, mul_comm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := μ * ε / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.1 hf η hη0
  set T := max T₀ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  -- the size of `e^{-tz} w(t)` from the time `T` on
  have hbound : ∀ t, T ≤ t →
      ‖e t * w t‖ ≤ ‖e T * w T‖ + ε / 2 * (Real.exp (μ * t) - Real.exp (μ * T)) := by
    intro t ht
    have hd : ∀ s ∈ Ici T, HasDerivWithinAt (fun s => e s * w s) (e s * f s) (Ici T) s := by
      intro s hs
      have hsub : Ici T ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 hT0
      refine ((hed s).hasDerivWithinAt.mul ((hw s (hsub hs)).mono hsub)).congr_deriv ?_
      ring
    have hB : ∀ s : ℝ, HasDerivAt
        (fun s => ‖e T * w T‖ + ε / 2 * (Real.exp (μ * s) - Real.exp (μ * T)))
        (η * Real.exp (μ * s)) s := fun s => by
      have h1 : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * s) * μ) s := by
        simpa using ((hasDerivAt_id s).const_mul μ).exp
      refine (((h1.sub_const _).const_mul (ε / 2)).const_add _).congr_deriv ?_
      rw [hη]
      ring
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := T) (b := t)
      (f' := fun s => e s * f s)
      (B := fun s => ‖e T * w T‖ + ε / 2 * (Real.exp (μ * s) - Real.exp (μ * T)))
      (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1))
      (by rw [sub_self, mul_zero, add_zero]) hB (fun s hs => ?_) (right_mem_Icc.2 ht)
    have hfs : ‖f s‖ ≤ η := by
      have := hT₀ s (le_trans (le_max_left _ _) hs.1)
      rw [dist_zero_right] at this
      exact this.le
    rw [norm_mul, hen, mul_comm η]
    exact mul_le_mul_of_nonneg_left hfs (Real.exp_pos _).le
  have hdecay : Tendsto (fun t => Real.exp (-(μ * t)) * ‖e T * w T‖) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ0)
    simpa [Function.comp_def] using h.mul_const ‖e T * w T‖
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.1 hdecay (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht => ?_⟩
  have h1 := hbound t (le_trans (le_max_left _ _) ht)
  have h2 := hT₁ t (le_trans (le_max_right _ _) ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h2
  rw [dist_zero_right]
  have hexp : Real.exp (-(μ * t)) * Real.exp (μ * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : ‖w t‖ = Real.exp (-(μ * t)) * ‖e t * w t‖ := by
    rw [norm_mul, hen, ← mul_assoc, hexp, one_mul]
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(μ * t))).le
  have h5 : Real.exp (-(μ * t)) * (‖e T * w T‖ + ε / 2 * (Real.exp (μ * t) - Real.exp (μ * T)))
      = Real.exp (-(μ * t)) * ‖e T * w T‖ + ε / 2
        - ε / 2 * (Real.exp (-(μ * t)) * Real.exp (μ * T)) := by
    linear_combination (ε / 2) * hexp
  have h6 : 0 ≤ ε / 2 * (Real.exp (-(μ * t)) * Real.exp (μ * T)) := by positivity
  linarith

/-- **A stable second order equation forgets a forcing that dies out.** -/
theorem tendsto_zero_of_forced_second_order {p q : ℝ}
    (hroots : ∀ z : ℂ, z ^ 2 + p * z + q = 0 → z.re < 0) {u u' f : ℝ → ℂ}
    (h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (h2 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u' (f t - p * u' t - q * u t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) ∧ Tendsto u' atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := exists_root_of_damped p q
  have hr' : (-p - r) ^ 2 + p * (-p - r) + q = 0 := by linear_combination hr
  have hw : Tendsto (fun t => u' t - r * u t) atTop (𝓝 0) := by
    refine tendsto_zero_of_forced (hroots _ hr') (f := f) (fun t ht => ?_) hf
    refine ((h2 t ht).sub ((h1 t ht).const_mul r)).congr_deriv ?_
    linear_combination (-(u t)) * hr
  have hu : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_forced (hroots r hr) (f := fun t => u' t - r * u t)
      (fun t ht => (h1 t ht).congr_deriv (by ring)) hw
  refine ⟨hu, ?_⟩
  have := hw.add (hu.const_mul r)
  rw [mul_zero, add_zero] at this
  exact this.congr fun t => by ring

/-- `tendsto_zero_of_forced_second_order` for real solutions. -/
theorem tendsto_zero_of_forced_second_order_real {p q : ℝ}
    (hroots : ∀ z : ℂ, z ^ 2 + p * z + q = 0 → z.re < 0) {u u' f : ℝ → ℝ}
    (h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' t) (Ici 0) t)
    (h2 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u' (f t - p * u' t - q * u t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) ∧ Tendsto u' atTop (𝓝 0) := by
  have hf' : Tendsto (fun t => (f t : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' _ _ Complex.ofReal_zero).comp hf
  have h := tendsto_zero_of_forced_second_order hroots (u := fun t => (u t : ℂ))
    (u' := fun t => (u' t : ℂ)) (f := fun t => (f t : ℂ)) (fun t ht => (h1 t ht).ofReal_comp)
    (fun t ht => (h2 t ht).ofReal_comp.congr_deriv (by push_cast; ring)) hf'
  have back : ∀ {g : ℝ → ℝ}, Tendsto (fun t => (g t : ℂ)) atTop (𝓝 0) →
      Tendsto g atTop (𝓝 0) := fun hg =>
    ((Complex.continuous_re.tendsto' _ _ Complex.zero_re).comp hg).congr fun _ =>
      Complex.ofReal_re _
  exact ⟨back h.1, back h.2⟩

end PhysicsMath.Mathematics
