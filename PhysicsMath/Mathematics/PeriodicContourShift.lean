module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.PiCoordinate

/-!
# Shifting the contour of periodic entire functions

The integral over a period of an entire function of period `2π` does not change when the line of
integration is moved off the real axis. The same holds for functions of finitely many variables
that are entire and periodic in each of them. Pure mathematics; no physical assumption is used.

## Main definitions
- `periodVolume`: Lebesgue measure on the period `(0, 2π]`, of mass `2π`

## Main results
- `integral_periodic_shift`: one variable
- `integral_pi_periodic_shift`: finitely many variables
- `integrable_pi_periodVolume`: continuous functions are integrable over the periods
-/

@[expose] public section

open MeasureTheory Complex Set
open scoped Real

namespace PhysicsMath.Mathematics

/-- Lebesgue measure on the period `(0, 2π]`. -/
noncomputable def periodVolume : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

instance : IsFiniteMeasure periodVolume :=
  ⟨by rw [periodVolume, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

/-- The mass of the period is `2π`. -/
theorem periodVolume_real_univ : periodVolume.real univ = 2 * π := by
  rw [periodVolume, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]

instance : NeZero periodVolume :=
  ⟨fun h => Real.two_pi_pos.ne (by rw [← periodVolume_real_univ, h, measureReal_zero_apply])⟩

/-- Almost every point of `ℝ^n` with respect to the periods has all coordinates in `[0, 2π]`. -/
theorem ae_pi_periodVolume_mem_Icc {V : Type*} [Fintype V] :
    ∀ᵐ θ ∂Measure.pi (fun _ : V => periodVolume), ∀ v, θ v ∈ Icc 0 (2 * π) :=
  ae_all_iff.2 fun v => (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : V => periodVolume) v).ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)

/-- A continuous function on `ℝ^n` is integrable over the periods. -/
theorem integrable_pi_periodVolume {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    {f : (V → ℝ) → E} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : V => periodVolume) := by
  have hK : IsCompact (univ.pi fun _ : V => Icc 0 (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine .of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_pi_periodVolume_mem_Icc] with θ hθ
  exact hC θ fun v _ => hθ v

/-- The integral over the periods of a jointly continuous function depends continuously on the
parameter. -/
theorem continuous_integral_pi_periodVolume {V X E : Type*} [Fintype V] [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → (V → ℝ) → E} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ θ, f x θ ∂Measure.pi (fun _ : V => periodVolume) := by
  have hK : (Measure.pi fun _ : V => periodVolume).restrict
      (univ.pi fun _ : V => Icc 0 (2 * π)) = Measure.pi fun _ : V => periodVolume :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_pi_periodVolume_mem_Icc.mono fun _ hθ v _ => hθ v)
  have h := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : V => periodVolume) hf
    (isCompact_univ_pi fun _ : V => isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
  rwa [hK] at h

/-- **The line of integration of a periodic entire function can be moved.** -/
theorem integral_periodic_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : Function.Periodic f (2 * π)) (α : ℝ) :
    ∫ x, f (x + α * I) ∂periodVolume = ∫ x : ℝ, f x ∂periodVolume := by
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f 0 ((2 * π : ℝ) + α * I)
    hf.differentiableOn
  have hside : ∀ y : ℝ, f ((2 * π : ℝ) + y * I) = f (y * I) := fun y => by
    rw [add_comm, ofReal_mul, ofReal_ofNat]
    exact hp _
  simp only [zero_re, zero_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, ofReal_zero, hside] at h
  rw [add_sub_cancel_right, sub_eq_zero] at h
  rw [periodVolume, ← intervalIntegral.integral_of_le h2,
    ← intervalIntegral.integral_of_le h2]
  exact h.symm

/-- **The contour can be moved in every variable**: for a function that is entire and periodic in
each variable. -/
theorem integral_pi_periodic_shift {V : Type*} [Fintype V] [DecidableEq V] {F : (V → ℂ) → ℂ}
    (hF : Continuous F) (hd : ∀ v z, Differentiable ℂ fun w => F (Function.update z v w))
    (hp : ∀ v z, Function.Periodic (fun w => F (Function.update z v w)) (2 * π)) (a : V → ℝ) :
    ∫ θ, F (fun v => θ v + a v * I) ∂Measure.pi (fun _ => periodVolume)
      = ∫ θ, F (fun v => θ v) ∂Measure.pi (fun _ => periodVolume) := by
  -- the variables are shifted one after the other
  suffices h : ∀ s : Finset V,
      ∫ θ, F (fun v => θ v + (if v ∈ s then a v else 0 : ℝ) * I)
          ∂Measure.pi (fun _ => periodVolume)
        = ∫ θ, F (fun v => θ v) ∂Measure.pi (fun _ => periodVolume) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert v s hv ih =>
    rw [← ih]
    set b : V → ℝ := fun u => if u ∈ s then a u else 0 with hb
    set b' : V → ℝ := fun u => if u ∈ insert v s then a u else 0 with hb'
    have hint : ∀ c : V → ℝ, Integrable (fun θ : V → ℝ => F fun u => θ u + c u * I)
        (Measure.pi fun _ => periodVolume) := fun c =>
      integrable_pi_periodVolume (hF.comp (by fun_prop))
    -- with the other variables fixed, only the variable `v` moves
    have hupd : ∀ (c : V → ℝ), (∀ u ≠ v, c u = b u) → ∀ (θ : V → ℝ) (x : ℝ),
        (fun u => (Function.update θ v x u : ℂ) + c u * I)
          = Function.update (fun u => (θ u : ℂ) + b u * I) v (x + c v * I) := by
      intro c hc θ x
      funext u
      rcases eq_or_ne u v with rfl | hu
      · simp
      · simp [hu, hc u hu]
    have hline : ∀ θ : V → ℝ,
        ∫ x, F (fun u => (Function.update θ v x u : ℂ) + b' u * I) ∂periodVolume
          = ∫ x, F (fun u => (Function.update θ v x u : ℂ) + b u * I) ∂periodVolume := by
      intro θ
      have h1 : b' v = a v := by simp [hb']
      have h0 : b v = 0 := by simp [hb, hv]
      simp only [hupd b' (fun u hu => by simp [hb, hb', hu]), hupd b (fun _ _ => rfl), h1, h0,
        ofReal_zero, zero_mul, add_zero]
      exact integral_periodic_shift (hd v _) (hp v _) (a v)
    have h := integral_integral_pi_update (μ := fun _ : V => periodVolume) v (hint b')
    simp only [hline] at h
    rw [integral_integral_pi_update (μ := fun _ : V => periodVolume) v (hint b),
      periodVolume_real_univ] at h
    exact (smul_right_injective ℂ Real.two_pi_pos.ne' h).symm

end PhysicsMath.Mathematics
