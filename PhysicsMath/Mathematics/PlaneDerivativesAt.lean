module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives of a function of time and space at a point

For a function `h(t, x)` of two real variables that is differentiable at a point, the derivatives
of its slices, the derivative along a curve and the exchange of the two derivatives. The
derivatives are written with `deriv`, and the hypotheses are local. Pure analysis; no physical
assumption is used.

## Main results
- `hasDerivAt_slice_time`, `hasDerivAt_slice_space`: the derivatives of the slices
- `hasDerivAt_along_curve`: `d/dt h(t, γ(t)) = ∂ₜh + γ' ∂ₓh`
- `hasDerivAt_time_deriv_space`: `∂ₜ∂ₓh = ∂ₓ∂ₜh` for a `C²` function
- `contDiffAt_deriv`: the derivative of a `Cⁿ⁺¹` function is `Cⁿ`
-/

@[expose] public section

open Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {h : ℝ → ℝ → ℝ} {t x : ℝ} {n : ℕ∞ω}

/-- The derivative of `s ↦ h(s, x)` is the derivative of `h` in the direction `(1, 0)`. -/
theorem hasDerivAt_slice_time (hd : DifferentiableAt ℝ ↿h (t, x)) :
    HasDerivAt (fun s => h s x) (fderiv ℝ ↿h (t, x) (1, 0)) t :=
  hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The derivative of `y ↦ h(t, y)` is the derivative of `h` in the direction `(0, 1)`. -/
theorem hasDerivAt_slice_space (hd : DifferentiableAt ℝ ↿h (t, x)) :
    HasDerivAt (h t) (fderiv ℝ ↿h (t, x) (0, 1)) x :=
  hd.hasFDerivAt.comp_hasDerivAt (f := fun y => (t, y)) x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

theorem differentiableAt_time (hd : DifferentiableAt ℝ ↿h (t, x)) :
    DifferentiableAt ℝ (fun s => h s x) t :=
  (hasDerivAt_slice_time hd).differentiableAt

theorem differentiableAt_space (hd : DifferentiableAt ℝ ↿h (t, x)) :
    DifferentiableAt ℝ (h t) x :=
  (hasDerivAt_slice_space hd).differentiableAt

theorem contDiffAt_space (hc : ContDiffAt ℝ n ↿h (t, x)) : ContDiffAt ℝ n (h t) x :=
  hc.comp (f := fun y => (t, y)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative along a curve `x = γ(t)` is `∂ₜh + γ' ∂ₓh`. -/
theorem hasDerivAt_along_curve {γ : ℝ → ℝ} {γ' : ℝ} (hd : DifferentiableAt ℝ ↿h (t, γ t))
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => h s (γ s))
      (deriv (fun s => h s (γ t)) t + γ' * deriv (h t) (γ t)) t := by
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, γ s)) t
    ((hasDerivAt_id t).prodMk hγ)
  refine h1.congr_deriv ?_
  have hsplit : ((1 : ℝ), γ') = (1, 0) + γ' • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hsplit, map_add, map_smul, (hasDerivAt_slice_time hd).deriv,
    (hasDerivAt_slice_space hd).deriv, smul_eq_mul]

private theorem eventually_differentiableAt (hc : ContDiffAt ℝ 2 ↿h (t, x)) :
    ∀ᶠ p in 𝓝 (t, x), DifferentiableAt ℝ ↿h p :=
  (hc.eventually (by simp)).mono fun _ hp => hp.differentiableAt two_ne_zero

private theorem differentiableAt_fderiv_apply (hc : ContDiffAt ℝ 2 ↿h (t, x)) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun p => fderiv ℝ ↿h p v) (t, x) :=
  ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private theorem deriv_space_eventuallyEq (hc : ContDiffAt ℝ 2 ↿h (t, x)) :
    ∀ᶠ p in 𝓝 (t, x), deriv (h p.1) p.2 = fderiv ℝ ↿h p (0, 1) :=
  (eventually_differentiableAt hc).mono fun _ hp => (hasDerivAt_slice_space hp).deriv

private theorem deriv_time_eventuallyEq (hc : ContDiffAt ℝ 2 ↿h (t, x)) :
    ∀ᶠ p in 𝓝 (t, x), deriv (fun s => h s p.2) p.1 = fderiv ℝ ↿h p (1, 0) :=
  (eventually_differentiableAt hc).mono fun _ hp => (hasDerivAt_slice_time hp).deriv

/-- **The derivatives with respect to time and space commute** for a `C²` function. -/
theorem hasDerivAt_time_deriv_space (hc : ContDiffAt ℝ 2 ↿h (t, x)) :
    HasDerivAt (fun s => deriv (h s) x) (deriv (fun y => deriv (fun s => h s y) t) x) t := by
  have h1 : HasDerivAt (fun s => fderiv ℝ ↿h (s, x) (0, 1))
      (fderiv ℝ (fun p => fderiv ℝ ↿h p (0, 1)) (t, x) (1, 0)) t :=
    hasDerivAt_slice_time (h := fun s y => fderiv ℝ ↿h (s, y) (0, 1))
      (differentiableAt_fderiv_apply hc _)
  have h2 : HasDerivAt (fun y => fderiv ℝ ↿h (t, y) (1, 0))
      (fderiv ℝ (fun p => fderiv ℝ ↿h p (1, 0)) (t, x) (0, 1)) x :=
    hasDerivAt_slice_space (h := fun s y => fderiv ℝ ↿h (s, y) (1, 0))
      (differentiableAt_fderiv_apply hc _)
  have hsym : fderiv ℝ (fun p => fderiv ℝ ↿h p (0, 1)) (t, x) (1, 0)
      = fderiv ℝ (fun p => fderiv ℝ ↿h p (1, 0)) (t, x) (0, 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ ↿h) (t, x) :=
      (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have key : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ ↿h p v) (t, x) w
        = fderiv ℝ (fderiv ℝ ↿h) (t, x) w v := fun v w => by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [key, key]
    exact (hc.isSymmSndFDerivAt (by simp)).eq _ _
  have e1 : (fun s => deriv (h s) x) =ᶠ[𝓝 t] fun s => fderiv ℝ ↿h (s, x) (0, 1) :=
    (Continuous.prodMk_left x).continuousAt.eventually (deriv_space_eventuallyEq hc)
  have e2 : (fun y => deriv (fun s => h s y) t) =ᶠ[𝓝 x] fun y => fderiv ℝ ↿h (t, y) (1, 0) :=
    (Continuous.prodMk_right t).continuousAt.eventually (deriv_time_eventuallyEq hc)
  rw [e2.deriv_eq, h2.deriv, ← hsym]
  exact h1.congr_of_eventuallyEq e1

/-- `∂ₜh` is differentiable in space for a `C²` function. -/
theorem differentiableAt_space_deriv_time (hc : ContDiffAt ℝ 2 ↿h (t, x)) :
    DifferentiableAt ℝ (fun y => deriv (fun s => h s y) t) x := by
  have h2 := hasDerivAt_slice_space (h := fun s y => fderiv ℝ ↿h (s, y) (1, 0))
    (differentiableAt_fderiv_apply hc _)
  exact h2.differentiableAt.congr_of_eventuallyEq
    ((Continuous.prodMk_right t).continuousAt.eventually (deriv_time_eventuallyEq hc))

/-- The derivative of a `Cⁿ⁺¹` function of one variable is `Cⁿ`. -/
theorem contDiffAt_deriv {g : ℝ → ℝ} {m : ℕ} (hg : ContDiffAt ℝ (m + 1) g x) :
    ContDiffAt ℝ m (deriv g) x := by
  have h1 := (hg.fderiv_right (m := m) le_rfl).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => fderiv_apply_one_eq_deriv.symm)

end PhysicsMath.Mathematics
