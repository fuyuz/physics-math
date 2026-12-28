module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.Mathematics.RetardedPotential

/-!
# Outgoing spherical waves

The function `f(t - |y|)/|y|` on `ℝ × ℝ³` and its partial derivatives up to second order away from
the axis `y = 0`. It solves the wave equation there. Pure analysis; no physical assumption is used.

## Main definitions
- `sphericalWave f`

## Main results
- `partialDeriv_zero_sphericalWave`, `partialDeriv_succ_sphericalWave` and the second derivatives
- `wave_sphericalWave`: `(∂_0² - Δ) w = 0` for `y ≠ 0`

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4
-/

@[expose] public section

open Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {f : ℝ → ℝ} {x : Fin 4 → ℝ}

/-- The outgoing spherical wave `f(t - |y|)/|y|` at the event `(t, y)`. -/
noncomputable def sphericalWave (f : ℝ → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  f (x 0 - radius (Fin.tail x)) / radius (Fin.tail x)

/-- The events off the axis `y = 0` form an open set. -/
theorem eventually_tail_ne_zero (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    ∀ᶠ y in 𝓝 x, (Fin.tail y : Fin 3 → ℝ) ≠ 0 :=
  (continuous_tail.tendsto x).eventually_ne hx

theorem contDiffAt_radius_tail (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ => radius (Fin.tail y : Fin 3 → ℝ)) x := by
  have h : ContDiff ℝ n fun y : Fin 4 → ℝ => (Fin.tail y : Fin 3 → ℝ) :=
    contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ
  exact (contDiff_radiusSq.comp h).contDiffAt.sqrt (radiusSq_pos hx).ne'

theorem contDiffAt_sphericalWave {n : ℕ∞ω} (hf : ContDiff ℝ n f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) : ContDiffAt ℝ n (sphericalWave f) x :=
  (hf.contDiffAt.comp x ((contDiff_pi.1 contDiff_id 0).contDiffAt.sub
    (contDiffAt_radius_tail hx))).div (contDiffAt_radius_tail hx) (radius_pos hx).ne'

/-! ### Derivatives along the coordinate lines -/

theorem line_zero_apply_zero (x : Fin 4 → ℝ) (s : ℝ) :
    (x + s • (Pi.single 0 1 : Fin 4 → ℝ)) 0 = x 0 + s := by
  simp

theorem tail_line_zero (x : Fin 4 → ℝ) (s : ℝ) :
    (Fin.tail (x + s • Pi.single 0 1) : Fin 3 → ℝ) = Fin.tail x := by
  funext i
  simp [Fin.tail, Fin.succ_ne_zero]

theorem line_succ_apply_zero (x : Fin 4 → ℝ) (j : Fin 3) (s : ℝ) :
    (x + s • (Pi.single j.succ 1 : Fin 4 → ℝ)) 0 = x 0 := by
  simp [(Fin.succ_ne_zero j).symm]

theorem tail_line_succ (x : Fin 4 → ℝ) (j : Fin 3) (s : ℝ) :
    (Fin.tail (x + s • Pi.single j.succ 1) : Fin 3 → ℝ) = Fin.tail x + s • Pi.single j 1 := by
  funext i
  simp [Fin.tail, Pi.single_apply, Fin.succ_inj]

/-- The partial derivative is determined by the derivative along the coordinate line. -/
theorem partialDeriv_eq_of_hasDerivAt {g : (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {D : ℝ}
    (hg : DifferentiableAt ℝ g x) (h : HasDerivAt (fun s : ℝ => g (x + s • Pi.single μ 1)) D 0) :
    partialDeriv μ g x = D := by
  have h0 : x + (0 : ℝ) • (Pi.single μ 1 : Fin 4 → ℝ) = x := by simp
  have h1 := hasDerivAt_line_partialDeriv (f := g) (x := x) (i := μ) (t := 0) (by rwa [h0])
  rw [h0] at h1
  exact h1.unique h

theorem hasDerivAt_radius_tail_line (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => radius ((Fin.tail x : Fin 3 → ℝ) + s • Pi.single j 1))
      (x j.succ / radius (Fin.tail x : Fin 3 → ℝ)) 0 := by
  have h := (hasDerivAt_radiusSq_line (Fin.tail x : Fin 3 → ℝ) j 0).sqrt
    (by simpa using (radiusSq_pos hx).ne')
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, radius, Fin.tail]
  ring

/-- `∂_0 w = f'(t - r)/r`. -/
theorem partialDeriv_zero_sphericalWave (hf : ContDiff ℝ 1 f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    partialDeriv 0 (sphericalWave f) x = sphericalWave (deriv f) x := by
  refine partialDeriv_eq_of_hasDerivAt
    ((contDiffAt_sphericalWave hf hx).differentiableAt one_ne_zero) ?_
  simp only [sphericalWave, line_zero_apply_zero, tail_line_zero]
  have h : HasDerivAt f (deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
      (x 0 + 0 - radius (Fin.tail x : Fin 3 → ℝ)) := by
    rw [add_zero]
    exact (hf.differentiable one_ne_zero _).hasDerivAt
  have h1 := (h.comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).const_add (x 0)).sub_const
    (radius (Fin.tail x : Fin 3 → ℝ)))).div_const (radius (Fin.tail x : Fin 3 → ℝ))
  refine h1.congr_deriv ?_
  rw [mul_one]

/-- `∂_j w = -y_j (f'(t - r)/r² + f(t - r)/r³)`. -/
theorem partialDeriv_succ_sphericalWave (hf : ContDiff ℝ 1 f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (j : Fin 3) :
    partialDeriv j.succ (sphericalWave f) x
      = -(x j.succ * (deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 2
          + f (x 0 - radius (Fin.tail x : Fin 3 → ℝ)) / radius (Fin.tail x : Fin 3 → ℝ) ^ 3)) := by
  refine partialDeriv_eq_of_hasDerivAt
    ((contDiffAt_sphericalWave hf hx).differentiableAt one_ne_zero) ?_
  simp only [sphericalWave, line_succ_apply_zero, tail_line_succ]
  have hr := hasDerivAt_radius_tail_line hx j
  have h0 : radius ((Fin.tail x : Fin 3 → ℝ) + (0 : ℝ) • Pi.single j 1)
      = radius (Fin.tail x : Fin 3 → ℝ) := by simp
  have h : HasDerivAt f (deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
      (x 0 - radius ((Fin.tail x : Fin 3 → ℝ) + (0 : ℝ) • Pi.single j 1)) := by
    rw [h0]
    exact (hf.differentiable one_ne_zero _).hasDerivAt
  have hr0 : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have h1 := (h.comp (0 : ℝ) (hr.const_sub (x 0))).div hr (by rwa [h0])
  refine h1.congr_deriv ?_
  simp only [Function.comp_apply, h0]
  field_simp
  ring

theorem partialDeriv_zero_partialDeriv_zero_sphericalWave (hf : ContDiff ℝ 2 f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    partialDeriv 0 (partialDeriv 0 (sphericalWave f)) x = sphericalWave (deriv (deriv f)) x := by
  have h : partialDeriv 0 (sphericalWave f) =ᶠ[𝓝 x] sphericalWave (deriv f) := by
    filter_upwards [eventually_tail_ne_zero hx] with y hy
    exact partialDeriv_zero_sphericalWave (hf.of_le one_le_two) hy
  rw [partialDeriv_congr_of_eventuallyEq h]
  exact partialDeriv_zero_sphericalWave hf.deriv' hx

/-- `∂_j ∂_0 w = -y_j (f''/r² + f'/r³)`. -/
theorem partialDeriv_succ_partialDeriv_zero_sphericalWave (hf : ContDiff ℝ 2 f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (j : Fin 3) :
    partialDeriv j.succ (partialDeriv 0 (sphericalWave f)) x
      = -(x j.succ * (deriv (deriv f) (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 2
          + deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
            / radius (Fin.tail x : Fin 3 → ℝ) ^ 3)) := by
  have h : partialDeriv 0 (sphericalWave f) =ᶠ[𝓝 x] sphericalWave (deriv f) := by
    filter_upwards [eventually_tail_ne_zero hx] with y hy
    exact partialDeriv_zero_sphericalWave (hf.of_le one_le_two) hy
  rw [partialDeriv_congr_of_eventuallyEq h]
  exact partialDeriv_succ_sphericalWave hf.deriv' hx j

/-- `∂_j ∂_k w = -δ_jk (f'/r² + f/r³) + y_j y_k (f''/r³ + 3 f'/r⁴ + 3 f/r⁵)`. -/
theorem partialDeriv_succ_partialDeriv_succ_sphericalWave (hf : ContDiff ℝ 2 f)
    (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) (j k : Fin 3) :
    partialDeriv j.succ (partialDeriv k.succ (sphericalWave f)) x
      = -((if j = k then 1 else 0)
          * (deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
              / radius (Fin.tail x : Fin 3 → ℝ) ^ 2
            + f (x 0 - radius (Fin.tail x : Fin 3 → ℝ)) / radius (Fin.tail x : Fin 3 → ℝ) ^ 3))
        + x j.succ * x k.succ
          * (deriv (deriv f) (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
              / radius (Fin.tail x : Fin 3 → ℝ) ^ 3
            + 3 * deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
              / radius (Fin.tail x : Fin 3 → ℝ) ^ 4
            + 3 * f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
              / radius (Fin.tail x : Fin 3 → ℝ) ^ 5) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  refine partialDeriv_eq_of_hasDerivAt
    (((contDiffAt_sphericalWave hf hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.clm_apply (differentiableAt_const _)) ?_
  have hev : ∀ᶠ s : ℝ in 𝓝 0, (Fin.tail (x + s • Pi.single j.succ 1) : Fin 3 → ℝ) ≠ 0 := by
    have hc : Continuous fun s : ℝ => x + s • (Pi.single j.succ 1 : Fin 4 → ℝ) := by fun_prop
    exact (hc.tendsto' 0 x (by simp)).eventually (eventually_tail_ne_zero hx)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hev.mono fun s hs =>
    partialDeriv_succ_sphericalWave hf1 hs k)
  have hz : ∀ s : ℝ, (x + s • (Pi.single j.succ 1 : Fin 4 → ℝ)) 0 = x 0 :=
    fun s => line_succ_apply_zero x j s
  simp only [tail_line_succ, hz]
  have hr := hasDerivAt_radius_tail_line hx j
  have h0 : radius ((Fin.tail x : Fin 3 → ℝ) + (0 : ℝ) • Pi.single j 1)
      = radius (Fin.tail x : Fin 3 → ℝ) := by simp
  have hr0 : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have h : ∀ g : ℝ → ℝ, Differentiable ℝ g →
      HasDerivAt (fun s : ℝ => g (x 0 - radius ((Fin.tail x : Fin 3 → ℝ) + s • Pi.single j 1)))
        (deriv g (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
          * -(x j.succ / radius (Fin.tail x : Fin 3 → ℝ))) 0 := by
    intro g hg
    have h1 : HasDerivAt g (deriv g (x 0 - radius (Fin.tail x : Fin 3 → ℝ)))
        (x 0 - radius ((Fin.tail x : Fin 3 → ℝ) + (0 : ℝ) • Pi.single j 1)) := by
      rw [h0]
      exact (hg _).hasDerivAt
    have h2 := h1.comp (0 : ℝ) (hr.const_sub (x 0))
    exact h2
  have hcoord : HasDerivAt (fun s : ℝ => (x + s • (Pi.single j.succ 1 : Fin 4 → ℝ)) k.succ)
      (if j = k then (1 : ℝ) else 0) 0 := by
    by_cases hjk : j = k
    · subst hjk
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x j.succ)
    · simpa [hjk, Ne.symm hjk, Fin.succ_inj] using hasDerivAt_const (0 : ℝ) (x k.succ)
  have h2 := (h (deriv f) (hf.deriv'.differentiable one_ne_zero)).div (hr.fun_pow 2)
    (by rw [h0]; exact pow_ne_zero 2 hr0)
  have h3 := (h f (hf1.differentiable one_ne_zero)).div (hr.fun_pow 3)
    (by rw [h0]; exact pow_ne_zero 3 hr0)
  refine (hcoord.mul (h2.add h3)).neg.congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply, Pi.zero_apply, zero_smul, add_zero, Nat.cast_ofNat]
  field_simp
  ring

/-- **A spherical wave solves the wave equation** away from its centre. -/
theorem wave_sphericalWave (hf : ContDiff ℝ 2 f) (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    partialDeriv 0 (partialDeriv 0 (sphericalWave f)) x
      - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (sphericalWave f)) x = 0 := by
  have hr : radius (Fin.tail x : Fin 3 → ℝ) ≠ 0 := (radius_pos hx).ne'
  have hsq : radius (Fin.tail x : Fin 3 → ℝ) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
    rfl
  have s1 : (1 : Fin 3).succ = 2 := rfl
  have s2 : (2 : Fin 3).succ = 3 := rfl
  simp only [partialDeriv_zero_partialDeriv_zero_sphericalWave hf hx,
    partialDeriv_succ_partialDeriv_succ_sphericalWave hf hx, ite_true, one_mul, sphericalWave]
  simp only [Fin.sum_univ_three, Fin.succ_zero_eq_one, s1, s2]
  field_simp
  linear_combination (3 * radius (Fin.tail x : Fin 3 → ℝ)
      * deriv f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
    + 3 * f (x 0 - radius (Fin.tail x : Fin 3 → ℝ))
    + radius (Fin.tail x : Fin 3 → ℝ) ^ 2
      * deriv (deriv f) (x 0 - radius (Fin.tail x : Fin 3 → ℝ))) * hsq

end PhysicsMath.Mathematics
