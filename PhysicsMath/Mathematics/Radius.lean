module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# The Euclidean length on `Fin d → ℝ`

The norm that Lean puts on `Fin d → ℝ` is the maximum norm. This file defines the Euclidean length
`radius x = √(∑ x_i²)` and differentiates powers of `|x|² + c`. Pure analysis; no physical
assumption is used.

## Main results
- `partialDeriv_radiusSq_add_rpow`: `∂_i (|x|² + c)^p = 2 p x_i (|x|² + c)^(p-1)`, and
  `partialDeriv_radiusSq_rpow` for `c = 0`
- `radius_add_le`: the triangle inequality
-/

@[expose] public section

open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {x y : Fin d → ℝ}

/-- The square `∑ x_i²` of the Euclidean length. -/
def radiusSq (x : Fin d → ℝ) : ℝ :=
  ∑ i, x i ^ 2

/-- The Euclidean length `√(∑ x_i²)`. -/
noncomputable def radius (x : Fin d → ℝ) : ℝ :=
  √(radiusSq x)

theorem radiusSq_nonneg (x : Fin d → ℝ) : 0 ≤ radiusSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_nonneg (x : Fin d → ℝ) : 0 ≤ radius x :=
  Real.sqrt_nonneg _

theorem radiusSq_eq_dotProduct (v : Fin d → ℝ) : radiusSq v = v ⬝ᵥ v := by
  simp [radiusSq, dotProduct, sq]

theorem radius_sq (x : Fin d → ℝ) : radius x ^ 2 = radiusSq x :=
  Real.sq_sqrt (radiusSq_nonneg x)

/-- `radius` is the norm of `EuclideanSpace`. -/
theorem radius_eq_norm (x : Fin d → ℝ) : radius x = ‖WithLp.toLp 2 x‖ := by
  simp [EuclideanSpace.norm_eq, radius, radiusSq]

@[simp]
theorem radius_zero : radius (0 : Fin d → ℝ) = 0 := by
  simp [radius, radiusSq]

theorem radius_eq_zero : radius x = 0 ↔ x = 0 := by
  rw [radius_eq_norm, norm_eq_zero, WithLp.toLp_eq_zero]

theorem radius_pos (hx : x ≠ 0) : 0 < radius x :=
  (radius_nonneg x).lt_of_ne fun h => hx (radius_eq_zero.1 h.symm)

theorem radiusSq_pos (hx : x ≠ 0) : 0 < radiusSq x := by
  rw [← radius_sq]
  exact pow_pos (radius_pos hx) 2

theorem radius_neg (x : Fin d → ℝ) : radius (-x) = radius x := by
  simp [radius, radiusSq]

theorem radius_sub_comm (x y : Fin d → ℝ) : radius (x - y) = radius (y - x) := by
  rw [← radius_neg, neg_sub]

theorem radius_add_le (x y : Fin d → ℝ) : radius (x + y) ≤ radius x + radius y := by
  simp only [radius_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

theorem radius_sub_le_radius_sub (x y : Fin d → ℝ) : radius x - radius y ≤ radius (x - y) := by
  have h := radius_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith

theorem radius_smul (c : ℝ) (x : Fin d → ℝ) : radius (c • x) = |c| * radius x := by
  simp only [radius_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_apply_le_radius (x : Fin d → ℝ) (i : Fin d) : |x i| ≤ radius x := by
  rw [radius, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))

theorem norm_le_radius (x : Fin d → ℝ) : ‖x‖ ≤ radius x :=
  (pi_norm_le_iff_of_nonneg (radius_nonneg x)).2 fun i => abs_apply_le_radius x i

theorem radius_le_mul_norm (x : Fin d → ℝ) : radius x ≤ √d * ‖x‖ := by
  rw [radius, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖x‖ ^ 2) fun i _ => ?_).trans (by simp)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2

theorem contDiff_radiusSq {n : ℕ∞ω} : ContDiff ℝ n (radiusSq (d := d)) :=
  ContDiff.sum fun i _ => (contDiff_pi.1 contDiff_id i).pow 2

@[fun_prop]
theorem continuous_radiusSq : Continuous (radiusSq (d := d)) :=
  contDiff_radiusSq.continuous (n := 0)

@[fun_prop]
theorem continuous_radius : Continuous (radius (d := d)) :=
  continuous_radiusSq.sqrt

/-- The radius grows without bound at infinity. -/
theorem tendsto_radius_cocompact :
    Filter.Tendsto (radius (d := d)) (Filter.cocompact (Fin d → ℝ)) Filter.atTop :=
  Filter.tendsto_atTop_mono norm_le_radius tendsto_norm_cocompact_atTop

/-- The derivative of `|x|²` along the `i`-th coordinate line. -/
theorem hasDerivAt_radiusSq_line (x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => radiusSq (x + s • Pi.single i 1)) (2 * (x i + t)) t := by
  have h : ∀ j ∈ Finset.univ, HasDerivAt (fun s : ℝ => (x + s • (Pi.single i 1 : Fin d → ℝ)) j ^ 2)
      (if j = i then 2 * (x i + t) else 0) t := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using ((hasDerivAt_id t).const_add (x j)).fun_pow 2
    · simpa [hj] using hasDerivAt_const t (x j ^ 2)
  simpa [radiusSq] using HasDerivAt.fun_sum h

/-- The partial derivative is the derivative along the coordinate line. -/
theorem hasDerivAt_line_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} {i : Fin d} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • Pi.single i 1)) :
    HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1))
      (partialDeriv i f (x + t • Pi.single i 1)) t := by
  have h : HasDerivAt (fun s : ℝ => x + s • (Pi.single i 1 : Fin d → ℝ)) (Pi.single i 1) t := by
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i 1 : Fin d → ℝ)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t h

/-- At the point itself: the partial derivative is the derivative along the coordinate line. -/
theorem hasDerivAt_line_partialDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    HasDerivAt (fun s : ℝ => f (x + s • Pi.single i 1)) (partialDeriv i f x) 0 := by
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin d → ℝ) = x := by simp
  have h := hasDerivAt_line_partialDeriv (f := f) (x := x) (i := i) (t := 0) (by rwa [h0])
  rwa [h0] at h

theorem contDiffAt_radiusSq_add_rpow {c p : ℝ} {n : ℕ∞ω} (h : radiusSq x + c ≠ 0) :
    ContDiffAt ℝ n (fun y : Fin d → ℝ => (radiusSq y + c) ^ p) x :=
  (contDiff_radiusSq.contDiffAt.add contDiffAt_const).rpow_const_of_ne h

/-- `∂_i (|x|² + c)^p = 2 p x_i (|x|² + c)^(p-1)`. -/
theorem partialDeriv_radiusSq_add_rpow {c p : ℝ} (i : Fin d) (h : radiusSq x + c ≠ 0) :
    partialDeriv i (fun y => (radiusSq y + c) ^ p) x
      = 2 * p * x i * (radiusSq x + c) ^ (p - 1) := by
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin d → ℝ) = x := by simp
  have h1 := hasDerivAt_line_partialDeriv (f := fun y : Fin d → ℝ => (radiusSq y + c) ^ p)
    (x := x) (i := i) (t := 0)
    (by rw [h0]; exact (contDiffAt_radiusSq_add_rpow h).differentiableAt one_ne_zero)
  have h2 := ((hasDerivAt_radiusSq_line x i 0).add_const c).rpow_const (p := p)
    (Or.inl (by rwa [h0]))
  rw [h0] at h1 h2
  rw [h1.unique h2]
  ring

/-- `∂_i |x|² = 2 x_i`. -/
theorem partialDeriv_radiusSq (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i radiusSq x = 2 * x i := by
  have h := partialDeriv_radiusSq_add_rpow (x := x) (c := 1) (p := 1) i
    (by have := radiusSq_nonneg x; positivity)
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at h
  have e : partialDeriv i (fun y : Fin d → ℝ => radiusSq y + 1) x = partialDeriv i radiusSq x := by
    simp only [partialDeriv, fderiv_add_const]
  rw [← e, h]

/-- The squared distance from a fixed point is continuous. -/
theorem continuous_radiusSq_sub (u : Fin d → ℝ) : Continuous fun v => radiusSq (v - u) :=
  continuous_radiusSq.comp (continuous_sub_right u)

theorem contDiffAt_radiusSq_rpow (hx : x ≠ 0) (p : ℝ) {n : ℕ∞ω} :
    ContDiffAt ℝ n (fun y : Fin d → ℝ => radiusSq y ^ p) x :=
  contDiff_radiusSq.contDiffAt.rpow_const_of_ne (radiusSq_pos hx).ne'

/-- `∂_i |x|^(2p) = 2 p x_i |x|^(2p-2)` away from the origin. -/
theorem partialDeriv_radiusSq_rpow (hx : x ≠ 0) (p : ℝ) (i : Fin d) :
    partialDeriv i (fun y => radiusSq y ^ p) x = 2 * p * x i * radiusSq x ^ (p - 1) := by
  simpa using partialDeriv_radiusSq_add_rpow (x := x) (c := 0) (p := p) i
    (by simpa using (radiusSq_pos hx).ne')

end PhysicsMath.Mathematics
