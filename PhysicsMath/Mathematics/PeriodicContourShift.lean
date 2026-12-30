module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shifting the contour of periodic entire functions

The integral over a period of an entire function of period `2π` does not change when the line of
integration is moved off the real axis. The same holds for functions of finitely many variables
that are entire and periodic in each of them. Pure mathematics; no physical assumption is used.

## Main definitions
- `periodVolume`: Lebesgue measure on the period `(0, 2π]`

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

/-- A continuous function on `ℝ^n` is integrable over the periods. -/
theorem integrable_pi_periodVolume {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    {f : (V → ℝ) → E} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : V => periodVolume) := by
  have hK : IsCompact (univ.pi fun _ : V => Icc 0 (2 * π)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine .of_bound hf.aestronglyMeasurable C ?_
  have h : ∀ᵐ θ ∂Measure.pi (fun _ : V => periodVolume), ∀ v, θ v ∈ Icc 0 (2 * π) :=
    ae_all_iff.2 fun v => (Measure.quasiMeasurePreserving_eval
      (μ := fun _ : V => periodVolume) v).ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ => fun hx => Ioc_subset_Icc_self hx)
  filter_upwards [h] with θ hθ
  exact hC θ fun v _ => hθ v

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

private theorem integral_fin_periodic_shift {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (hd : ∀ v z, Differentiable ℂ fun w => F (Function.update z v w))
    (hp : ∀ v z, Function.Periodic (fun w => F (Function.update z v w)) (2 * π)) (a : Fin n → ℝ) :
    ∫ θ, F (fun v => θ v + a v * I) ∂Measure.pi (fun _ => periodVolume)
      = ∫ θ, F (fun v => θ v) ∂Measure.pi (fun _ => periodVolume) := by
  induction n with
  | zero => exact integral_congr_ae (.of_forall fun θ => congrArg F (Subsingleton.elim _ _))
  | succ n ih =>
    have hcons : ∀ G : (Fin (n + 1) → ℝ) → ℂ, Continuous G →
        ∫ θ, G θ ∂Measure.pi (fun _ => periodVolume)
          = ∫ p : ℝ × (Fin n → ℝ), G (Fin.cons p.1 p.2)
              ∂periodVolume.prod (Measure.pi fun _ => periodVolume) := by
      intro G _
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => periodVolume) 0).symm
      rw [← h.integral_comp' G]
      refine integral_congr_ae (.of_forall fun p => congrArg G ?_)
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hcont : ∀ b : Fin (n + 1) → ℝ, Continuous fun p : ℝ × (Fin n → ℝ) =>
        F (fun v => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) v + b v * I) := fun b => by
      refine hF.comp (continuous_pi fun v => ?_)
      refine Fin.cases ?_ (fun v => ?_) v
      · simp only [Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ]
        fun_prop
    have hint : ∀ b : Fin (n + 1) → ℝ, Integrable (fun p : ℝ × (Fin n → ℝ) =>
        F (fun v => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) v + b v * I))
        (periodVolume.prod (Measure.pi fun _ => periodVolume)) := fun b => by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => periodVolume) 0).symm
      have h1 : Integrable (fun θ : Fin (n + 1) → ℝ => F (fun v => θ v + b v * I))
          (Measure.pi fun _ => periodVolume) :=
        integrable_pi_periodVolume (hF.comp (by fun_prop))
      refine (h.integrable_comp_of_integrable h1).congr (.of_forall fun p => ?_)
      refine congrArg F (funext fun v => ?_)
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']
    have hbase : ∀ b : Fin (n + 1) → ℝ,
        ∫ θ, F (fun v => θ v + b v * I) ∂Measure.pi (fun _ => periodVolume)
          = ∫ p : ℝ × (Fin n → ℝ),
              F (fun v => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) v + b v * I)
              ∂periodVolume.prod (Measure.pi fun _ => periodVolume) := fun b =>
      hcons _ (hF.comp (by fun_prop))
    -- the two forms of a point with the first coordinate apart
    have hform : ∀ (b : Fin (n + 1) → ℝ) (x : ℝ) (θ : Fin n → ℝ),
        (fun v => ((Fin.cons x θ : Fin (n + 1) → ℝ) v : ℂ) + b v * I)
          = Fin.cons ((x : ℂ) + b 0 * I) fun v => (θ v : ℂ) + b v.succ * I := by
      intro b x θ
      funext v
      refine Fin.cases ?_ (fun v => ?_) v <;> simp
    have h0 : (fun θ : Fin (n + 1) → ℝ => F (fun v => θ v))
        = fun θ => F (fun v => θ v + ((0 : ℝ) : ℂ) * I) :=
      funext fun θ => congrArg F (funext fun v => by rw [ofReal_zero, zero_mul, add_zero])
    rw [h0, hbase a, hbase fun _ => 0, integral_prod _ (hint a),
      integral_prod _ (hint fun _ => 0)]
    -- first shift the other variables
    have h1 : ∀ x : ℝ, ∫ θ, F (fun v => (Fin.cons x θ : Fin (n + 1) → ℝ) v + a v * I)
          ∂Measure.pi (fun _ => periodVolume)
        = ∫ θ, F (Fin.cons ((x : ℂ) + a 0 * I) fun v => (θ v : ℂ))
          ∂Measure.pi (fun _ => periodVolume) := by
      intro x
      simp only [hform]
      refine ih (F := fun z => F (Fin.cons ((x : ℂ) + a 0 * I) z)) (hF.comp (by fun_prop))
        (fun v z => ?_) (fun v z => ?_) fun v => a v.succ
      · simpa only [Fin.cons_update] using hd v.succ (Fin.cons ((x : ℂ) + a 0 * I) z)
      · simpa only [Fin.cons_update] using hp v.succ (Fin.cons ((x : ℂ) + a 0 * I) z)
    have h2 : ∀ x : ℝ, ∫ θ, F (fun v => (Fin.cons x θ : Fin (n + 1) → ℝ) v + ((0 : ℝ) : ℂ) * I)
          ∂Measure.pi (fun _ => periodVolume)
        = ∫ θ, F (Fin.cons (x : ℂ) fun v => (θ v : ℂ)) ∂Measure.pi (fun _ => periodVolume) := by
      intro x
      refine integral_congr_ae (.of_forall fun θ => congrArg F ?_)
      have := hform (fun _ => 0) x θ
      simpa using this
    simp only [h1, h2]
    -- then the first one
    have hswap : ∀ α : ℝ, Integrable (Function.uncurry fun (x : ℝ) (θ : Fin n → ℝ) =>
        F (Fin.cons ((x : ℂ) + α * I) fun v => (θ v : ℂ)))
        (periodVolume.prod (Measure.pi fun _ => periodVolume)) := fun α => by
      refine (hint (Fin.cons α fun _ => 0)).congr (.of_forall fun p => ?_)
      simp only [Function.uncurry, hform, Fin.cons_zero, Fin.cons_succ, ofReal_zero, zero_mul,
        add_zero]
    have h3 := integral_integral_swap (hswap (a 0))
    have h4 := integral_integral_swap (hswap 0)
    simp only [ofReal_zero, zero_mul, add_zero] at h4
    rw [h3, h4]
    refine integral_congr_ae (.of_forall fun θ => ?_)
    have h := integral_periodic_shift (hd 0 (Fin.cons 0 fun v => (θ v : ℂ)))
      (hp 0 (Fin.cons 0 fun v => (θ v : ℂ))) (a 0)
    simpa only [Fin.update_cons_zero] using h

/-- **The contour can be moved in every variable**: for a function that is entire and periodic in
each variable. -/
theorem integral_pi_periodic_shift {V : Type*} [Fintype V] [DecidableEq V] {F : (V → ℂ) → ℂ}
    (hF : Continuous F) (hd : ∀ v z, Differentiable ℂ fun w => F (Function.update z v w))
    (hp : ∀ v z, Function.Periodic (fun w => F (Function.update z v w)) (2 * π)) (a : V → ℝ) :
    ∫ θ, F (fun v => θ v + a v * I) ∂Measure.pi (fun _ => periodVolume)
      = ∫ θ, F (fun v => θ v) ∂Measure.pi (fun _ => periodVolume) := by
  set e := Fintype.equivFin V with he
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card V) => periodVolume) e
  have happ : ∀ (θ : V → ℝ) (v : V),
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) θ (e v) = θ v := fun θ v =>
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e θ v
  have hupd : ∀ (v : Fin (Fintype.card V)) (z : Fin (Fintype.card V) → ℂ) (w : ℂ),
      (fun u => Function.update z v w (e u))
        = Function.update (fun u => z (e u)) (e.symm v) w := by
    intro v z w
    funext u
    exact congrFun (Function.update_comp_equiv z e v w) u
  have h := integral_fin_periodic_shift (F := fun z => F fun u => z (e u))
    (hF.comp (by fun_prop)) (fun v z => by simpa only [hupd] using hd (e.symm v) _)
    (fun v z => by simpa only [hupd] using hp (e.symm v) _) fun v => a (e.symm v)
  rw [← hmp.integral_comp', ← hmp.integral_comp'] at h
  simpa only [happ, e.symm_apply_apply] using h

end PhysicsMath.Mathematics
