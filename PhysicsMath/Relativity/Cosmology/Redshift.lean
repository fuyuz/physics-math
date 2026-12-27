module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import PhysicsMath.Relativity.Cosmology.FLRW
public import PhysicsMath.Relativity.General.LocalGeodesic

/-!
# The cosmological redshift

Comoving observers, at rest in the coordinates of `flrwMetric`, are in free fall. Along a null
geodesic `a(x⁰) dx⁰/dλ` is constant, so the frequency that comoving observers measure is
proportional to `1/a`: `ν_e/ν_o = a_o/a_e`. No field equation is used, and the null geodesic need
not be radial.

## Physical assumptions
- Free fall is motion of stationary action, `IsFreeFallOn` (`General/Postulates.lean`); on an open
  set of parameter values this is the geodesic equation (`isFreeFallOn_iff_isGeodesicOn`). Light
  moves on null geodesics, and an observer measures the frequency `measuredFrequency`.

## Main results
- `isGeodesicOn_comoving`
- `mul_deriv_time_eq_of_null`: `a u⁰` is constant along light
- `frequency_ratio`: `ν_e/ν_o = a_o/a_e`

## References
- R. M. Wald, *General Relativity*, §5.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k : ℝ} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {y : Fin 4 → ℝ}

/-- The worldline of a **comoving observer** at the fixed spatial position of `y`, with `x⁰` as
parameter. -/
def comovingWorldline (y : Fin 4 → ℝ) (l : ℝ) : Fin 4 → ℝ := Function.update y 0 l

theorem hasDerivAt_comovingWorldline (y : Fin 4 → ℝ) (l : ℝ) :
    HasDerivAt (comovingWorldline y) (Pi.single 0 1) l :=
  hasDerivAt_update y 0 l

/-- **Comoving observers are in free fall.** -/
theorem isGeodesicOn_comoving (hy : y ∈ flrwDomain a k) :
    IsGeodesicOn (flrwMetric a k) (comovingWorldline y) a.times := by
  have hmem : ∀ l ∈ a.times, comovingWorldline y l ∈ flrwDomain a k := fun l hl =>
    ⟨by simpa [comovingWorldline] using hl,
      by simpa [comovingWorldline, flrwDomain, Function.update] using hy.2⟩
  have hd : deriv (comovingWorldline y) = fun _ => Pi.single 0 1 :=
    funext fun l => (hasDerivAt_comovingWorldline y l).deriv
  refine ⟨hmem, fun l _ => (hasDerivAt_comovingWorldline y l).differentiableAt, fun l hl => ?_⟩
  have h0 : geodesicTerm (flrwMetric a k) (comovingWorldline y l) (Pi.single 0 1) = 0 := by
    rw [geodesicTerm_flrwMetric (hmem l hl)]
    ext i
    fin_cases i <;> simp
  rw [hd, h0, neg_zero]
  exact hasDerivAt_const l _

/-- A comoving observer's velocity is normalized. -/
theorem metric_comoving_velocity (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) :
    (Pi.single 0 1 : Fin 4 → ℝ) ⬝ᵥ ((flrwMetric a k).toFun y *ᵥ Pi.single 0 1) = 1 := by
  have hg : (flrwMetric a k).toFun y = Matrix.diagonal fun i => flrwDiagonal a k i y := rfl
  rw [hg, single_dotProduct, Matrix.mulVec_diagonal]
  simp [flrwDiagonal]

/-- A comoving observer measures the frequency `u⁰`. -/
theorem measuredFrequency_comoving (a : ScaleFactor) (k : ℝ) (y v : Fin 4 → ℝ) :
    measuredFrequency (flrwMetric a k) y (Pi.single 0 1) v = v 0 := by
  have hg : (flrwMetric a k).toFun y = Matrix.diagonal fun i => flrwDiagonal a k i y := rfl
  rw [measuredFrequency, hg, single_dotProduct, Matrix.mulVec_diagonal]
  simp [flrwDiagonal]

/-- **Along a null geodesic `a(x⁰) u⁰` is constant.** It is enough that the velocity is null at one
point. -/
theorem mul_deriv_time_eq_of_null (hx : IsGeodesicOn (flrwMetric a k) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) {l₀ l₁ l₂ : ℝ} (h₀ : l₀ ∈ s)
    (hnull : deriv x l₀ ⬝ᵥ ((flrwMetric a k).toFun (x l₀) *ᵥ deriv x l₀) = 0)
    (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    a.toFun (x l₁ 0) * deriv x l₁ 0 = a.toFun (x l₂ 0) * deriv x l₂ 0 := by
  have hd : ∀ l ∈ s, HasDerivAt (fun l => a.toFun (x l 0) * deriv x l 0) 0 l := fun l hl => by
    have hmem : x l ∈ flrwDomain a k := hx.mem_domain l hl
    have ha := a.ne_zero hmem.1
    have hw : 1 - k * x l 1 ^ 2 ≠ 0 := hmem.2.2.1.ne'
    have hx0 : HasDerivAt (fun l => x l 0) (deriv x l 0) l :=
      hasDerivAt_pi.1 (hx.differentiableAt l hl).hasDerivAt 0
    have hv0 := hasDerivAt_pi.1 (hx.equation l hl) 0
    have hn := (hx.metric_velocity_eq hs hs' hl h₀).trans hnull
    have hg : (flrwMetric a k).toFun (x l)
        = Matrix.diagonal fun i => flrwDiagonal a k i (x l) := rfl
    rw [hg] at hn
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, flrwDiagonal,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hn
    rw [geodesicTerm_flrwMetric hmem] at hv0
    simp only [Pi.neg_apply, Matrix.cons_val_zero] at hv0
    refine (((a.hasDerivAt hmem.1).comp l hx0).mul hv0).congr_deriv ?_
    rw [Function.comp_apply, div_eq_mul_inv]
    linear_combination (deriv a.toFun (x l 0)) * hn
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun l hl => (hd l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (hd l hl).deriv) h₁ h₂

/-- **The cosmological redshift** `ν_e/ν_o = a_o/a_e`: for light on a null geodesic, emitted at the
parameter `e` and observed at `o`, both times by comoving observers. -/
theorem frequency_ratio (hx : IsGeodesicOn (flrwMetric a k) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) {e o : ℝ} (he : e ∈ s) (ho : o ∈ s)
    (hnull : deriv x e ⬝ᵥ ((flrwMetric a k).toFun (x e) *ᵥ deriv x e) = 0)
    (hν : measuredFrequency (flrwMetric a k) (x o) (Pi.single 0 1) (deriv x o) ≠ 0) :
    measuredFrequency (flrwMetric a k) (x e) (Pi.single 0 1) (deriv x e)
        / measuredFrequency (flrwMetric a k) (x o) (Pi.single 0 1) (deriv x o)
      = a.toFun (x o 0) / a.toFun (x e 0) := by
  rw [measuredFrequency_comoving] at hν
  rw [measuredFrequency_comoving, measuredFrequency_comoving]
  have h := mul_deriv_time_eq_of_null hx hs hs' he hnull he ho
  have hmem : x e ∈ flrwDomain a k := hx.mem_domain e he
  rw [div_eq_div_iff hν (a.ne_zero hmem.1)]
  linear_combination h

end PhysicsMath.Relativity.Cosmology
