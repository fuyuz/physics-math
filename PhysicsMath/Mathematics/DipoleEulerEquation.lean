module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Euler's equation `r² f'' + 2 r f' - 2 f = 0`

The radial equation of a harmonic function of degree one in three dimensions. Its solutions on
`r > 0` are `a r + b / r²`. Pure analysis; no physical assumption is used.

## Main results
- `dipole_euler_equation_iff`
-/

@[expose] public section

open Set
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

private theorem hasDerivAt_dipole (a b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => a * r + b / r ^ 2) (a - 2 * b / r ^ 3) r
      ∧ HasDerivAt (fun r => a - 2 * b / r ^ 3) (6 * b / r ^ 4) r := by
  constructor
  · have h := ((hasDerivAt_id' r).const_mul a).add
      ((hasDerivAt_const r b).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr))
    refine h.congr_deriv ?_
    push_cast
    field_simp
    ring
  · have h := (hasDerivAt_const r a).sub
      ((hasDerivAt_const r (2 * b)).fun_div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr))
    refine h.congr_deriv ?_
    push_cast
    field_simp
    ring

/-- **The solutions of `r² f'' + 2 r f' - 2 f = 0`** on `r > 0` are `a r + b / r²`. -/
theorem dipole_euler_equation_iff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    (∀ r, 0 < r → r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r - 2 * f r = 0)
      ↔ ∃ a b : ℝ, EqOn f (fun r => a * r + b / r ^ 2) (Ioi 0) := by
  have h1 : ∀ r, 0 < r → HasDerivAt f (deriv f r) r := fun r hr =>
    ((hf.contDiffAt (Ioi_mem_nhds hr)).differentiableAt two_ne_zero).hasDerivAt
  have hf' : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h2 : ∀ r, 0 < r → HasDerivAt (deriv f) (deriv (deriv f) r) r := fun r hr =>
    ((hf'.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
  have hconst : ∀ g : ℝ → ℝ, (∀ r, 0 < r → HasDerivAt g 0 r) → ∃ c, ∀ r, 0 < r → g r = c := by
    intro g hg
    obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt) fun r hr => (hg r hr).deriv
    exact ⟨c, hc⟩
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hconst (fun r => (r * deriv f r + 2 * f r) / r) fun r hr => by
      have hu := ((hasDerivAt_id' r).mul (h2 r hr)).add ((h1 r hr).const_mul 2)
      refine (hu.fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
      rw [div_eq_zero_iff]
      left
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination h r hr
    obtain ⟨b, hb⟩ := hconst (fun r => r ^ 2 * f r - c / 3 * r ^ 3) fun r hr => by
      have hg := ((hasDerivAt_pow 2 r).mul (h1 r hr)).sub ((hasDerivAt_pow 3 r).const_mul (c / 3))
      refine hg.congr_deriv ?_
      have := hc r hr
      rw [div_eq_iff hr.ne'] at this
      push_cast
      linear_combination r * this
    refine ⟨c / 3, b, fun r (hr : 0 < r) => ?_⟩
    have := hb r hr
    field_simp
    field_simp at this
    linear_combination this
  · rintro ⟨a, b, h⟩ r hr
    have hd : EqOn (deriv f) (fun r => a - 2 * b / r ^ 3) (Ioi 0) := fun s (hs : 0 < s) =>
      ((hasDerivAt_dipole a b hs.ne').1.congr_of_eventuallyEq
        (h.eventuallyEq_of_mem (Ioi_mem_nhds hs))).deriv
    rw [((hasDerivAt_dipole a b hr.ne').2.congr_of_eventuallyEq
      (hd.eventuallyEq_of_mem (Ioi_mem_nhds hr))).deriv, hd hr, h hr]
    have := hr.ne'
    simp only
    field_simp
    ring

end PhysicsMath.Mathematics
