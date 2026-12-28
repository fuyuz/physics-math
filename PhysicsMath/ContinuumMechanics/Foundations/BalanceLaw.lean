module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.ContinuumMechanics.Foundations.Postulates
public import PhysicsMath.Mathematics.BoxIntegral

/-!
# Integral and differential form of a balance law

No physical assumption is used: this is the divergence theorem in the four coordinates
`(t, x₁, x₂, x₃)`, applied to `(ρ, q₁, q₂, q₃)`.

## Main results
- `integral_balance`: change of the amount in a box plus outflow is the integral of
  `∂_t ρ + ∂_j q_j` over the box and the time interval
- `isBalanced_iff`: for smooth fields, `IsBalanced ρ q s` if and only if `∂_t ρ + ∂_j q_j = s`

## References
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics

variable {ρ s : ScalarField} {q : VectorField}

/-- Every event is given by its time and its position. -/
theorem event_eta (x : Event) : event (x 0) (fun i => x i.succ) = x :=
  Fin.cons_self_tail x

/-- A box in spacetime is a time interval times a box in space. -/
theorem event_le_event {t₀ t₁ : ℝ} {a b : Fin 3 → ℝ} (ht : t₀ ≤ t₁) (hab : a ≤ b) :
    event t₀ a ≤ event t₁ b :=
  Fin.cases ht hab

/-- The change of the amount in the box plus what flows out of it is the integral of
`∂_t ρ + ∂_j q_j` over the box and the time interval. -/
theorem integral_balance (hρ : ContDiff ℝ 1 ρ) (hq : ContDiff ℝ 1 q) {t₀ t₁ : ℝ}
    {a b : Fin 3 → ℝ} (ht : t₀ ≤ t₁) (hab : a ≤ b) :
    (∫ x in Icc a b, ρ (event t₁ x)) - (∫ x in Icc a b, ρ (event t₀ x)) + outflow q t₀ t₁ a b
      = ∫ y in Icc (event t₀ a) (event t₁ b), (partialDeriv 0 ρ y + spatialDiv q y) := by
  -- the density and the flux as one vector field on spacetime
  let f : Event → Fin 4 → ℝ := fun y => Fin.cons (ρ y) (q y)
  let φ : Fin 4 → ScalarField := Fin.cons ρ fun j y => q y j
  have hf_eq : f = fun y k => φ k y := by
    funext y k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  have hφ : ∀ k, ContDiff ℝ 1 (φ k) := fun k =>
    Fin.cases (motive := fun k => ContDiff ℝ 1 (φ k)) hρ (fun j => contDiff_pi.1 hq j) k
  have hf : ContDiff ℝ 1 f := hf_eq ▸ contDiff_pi.2 hφ
  have hdiv : ∀ y, ∑ k, fderiv ℝ f y (Pi.single k 1) k = partialDeriv 0 ρ y + spatialDiv q y := by
    intro y
    have h : fderiv ℝ f y = ContinuousLinearMap.pi fun k => fderiv ℝ (φ k) y := by
      rw [hf_eq]
      exact fderiv_pi fun k => (hφ k).differentiable one_ne_zero y
    rw [h, Fin.sum_univ_succ]
    rfl
  have hcont : Continuous fun y => ∑ k, fderiv ℝ f y (Pi.single k 1) k :=
    continuous_finsetSum _ fun k _ =>
      (continuous_apply k).comp ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have key := integral_divergence_of_hasFDerivAt_off_countable (event t₀ a) (event t₁ b)
    (event_le_event ht hab) f (fderiv ℝ f) ∅ countable_empty hf.continuous.continuousOn
    (fun y _ => (hf.differentiable one_ne_zero y).hasFDerivAt) hcont.continuousOn.integrableOn_Icc
  simp only [hdiv] at key
  rw [key, Fin.sum_univ_succ]
  simp only [Fin.insertNth_zero']
  rfl

/-- **Integral and differential form** of a balance law: for continuously differentiable `ρ` and `q`
and continuous `s`, the amount in every box is balanced if and only if `∂_t ρ + ∂_j q_j = s` at
every event. -/
theorem isBalanced_iff (hρ : ContDiff ℝ 1 ρ) (hq : ContDiff ℝ 1 q) (hs : Continuous s) :
    IsBalanced ρ q s ↔ ∀ x, partialDeriv 0 ρ x + spatialDiv q x = s x := by
  have hcont : Continuous fun y => partialDeriv 0 ρ y + spatialDiv q y :=
    (continuous_partialDeriv hρ).add
      (continuous_finsetSum _ fun j _ => continuous_partialDeriv (contDiff_pi.1 hq j))
  constructor
  · intro h x
    refine sub_eq_zero.1 (eq_zero_of_setIntegral_Icc_eq_zero (hcont.sub hs) (fun a b hab => ?_) x)
    have hbox := integral_balance hρ hq (hab 0) (a := fun i => a i.succ) (b := fun i => b i.succ)
      fun i => hab i.succ
    have hbal := h (a 0) (b 0) (fun i => a i.succ) (fun i => b i.succ) (hab 0) fun i => hab i.succ
    rw [event_eta, event_eta] at hbox hbal
    simp only [Pi.sub_apply]
    rw [integral_sub hcont.continuousOn.integrableOn_Icc hs.continuousOn.integrableOn_Icc]
    linarith
  · intro h t₀ t₁ a b ht hab
    have hbox := integral_balance hρ hq ht hab
    simp only [h] at hbox
    linarith

end PhysicsMath.ContinuumMechanics
