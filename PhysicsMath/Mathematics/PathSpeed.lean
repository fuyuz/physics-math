module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.Radius

/-!
# Paths in `Fin d → ℝ` measured with the Euclidean length

The Cauchy–Schwarz inequality for `radius`, the mean value inequality for a path whose velocity has
bounded Euclidean length, and derivatives of `radius` and of scalar products along paths. Pure
analysis; no physical assumption is used.

## Main results
- `abs_dotProduct_le_radius_mul`: `|u · v| ≤ |u| |v|`
- `radius_sub_le_of_radius_deriv_le`: `|r(b) - r(a)| ≤ β |b - a|` if `|r'| ≤ β`
- `HasDerivAt.radius`, `HasDerivAt.dotProduct_fin`
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The Cauchy–Schwarz inequality for the Euclidean length. -/
theorem abs_dotProduct_le_radius_mul (u v : Fin d → ℝ) : |u ⬝ᵥ v| ≤ radius u * radius v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h
  rwa [radius_eq_norm, radius_eq_norm]

theorem dotProduct_le_radius_mul (u v : Fin d → ℝ) : u ⬝ᵥ v ≤ radius u * radius v :=
  (le_abs_self _).trans (abs_dotProduct_le_radius_mul u v)

/-- The mean value inequality in the Euclidean length. -/
theorem radius_sub_le_of_radius_deriv_le {r : ℝ → Fin d → ℝ} {β : ℝ} (hr : Differentiable ℝ r)
    (h : ∀ t, radius (deriv r t) ≤ β) (a b : ℝ) : radius (r b - r a) ≤ β * |b - a| := by
  set L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap with hL
  have hd : ∀ t, HasDerivAt (fun t => L (r t)) (L (deriv r t)) t := fun t =>
    L.hasFDerivAt.comp_hasDerivAt t (hr t).hasDerivAt
  have hb : ∀ t, ‖L (deriv r t)‖ ≤ β := fun t => by
    have := h t
    rwa [radius_eq_norm] at this
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => L (r t)) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t)
    (Set.mem_univ a) (Set.mem_univ b)
  rw [radius_eq_norm, WithLp.toLp_sub]
  rwa [Real.norm_eq_abs] at this

/-- The derivative of a scalar product along a path. -/
theorem _root_.HasDerivAt.dotProduct_fin {f g : ℝ → Fin d → ℝ} {f' g' : Fin d → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    (hasDerivAt_pi.1 hf i).fun_mul (hasDerivAt_pi.1 hg i)
  rw [Finset.sum_add_distrib] at h
  exact h

/-- The derivative of the Euclidean length along a path that does not pass through zero. -/
theorem _root_.HasDerivAt.radius {f : ℝ → Fin d → ℝ} {f' : Fin d → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (h0 : f s ≠ 0) :
    HasDerivAt (fun s => radius (f s)) ((f s ⬝ᵥ f') / radius (f s)) s := by
  have h := (hf.dotProduct_fin hf).sqrt (by
    rw [← radiusSq_eq_dotProduct]
    exact (radiusSq_pos h0).ne')
  have e : (fun s => PhysicsMath.Mathematics.radius (f s)) = fun s => √(f s ⬝ᵥ f s) :=
    funext fun s => by rw [PhysicsMath.Mathematics.radius, radiusSq_eq_dotProduct]
  rw [e]
  refine h.congr_deriv ?_
  rw [dotProduct_comm f', ← radiusSq_eq_dotProduct, ← PhysicsMath.Mathematics.radius]
  ring

/-- The Euclidean length is smooth away from zero. -/
theorem contDiffAt_radius {x : Fin d → ℝ} (hx : x ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (radius (d := d)) x :=
  contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hx).ne'

end PhysicsMath.Mathematics
