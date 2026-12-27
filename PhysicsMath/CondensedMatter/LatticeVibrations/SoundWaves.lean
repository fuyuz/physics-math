module

public import PhysicsMath.CondensedMatter.LatticeVibrations.Crystal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Low frequencies are sound waves

For wave vectors `2πθ` near zero the dispersion relation of the harmonic crystal is linear,
`ω ≈ c |2πθ|`, with the same speed `c = √(K/m)` (lattice spacing one) in every direction.

## Physical assumptions
The model of `Crystal.lean`.

## Main results
- `tendsto_dispersion_div_radius`: `ω(θ) / (2π |θ|) → c` as `θ → 0`
- `tendsto_dispersion_smul_div`: the same along a ray
- `mul_radius_le_dispersion`: `ω(θ) ≥ 4c |θ|` in the first Brillouin zone `|θᵢ| ≤ 1/2`
- `dispersion_le`: `ω(θ) ≤ 2πc |θ|`
- `dispersion_centeredRep`: `ω` is periodic

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 22
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d : ℕ}

/-- The Euclidean length `|θ| = √(∑ᵢ θᵢ²)`. -/
noncomputable def radius (θ : Fin d → ℝ) : ℝ := √(∑ i, θ i ^ 2)

theorem continuous_radius : Continuous (radius : (Fin d → ℝ) → ℝ) := by
  unfold radius
  fun_prop

theorem radius_nonneg (θ : Fin d → ℝ) : 0 ≤ radius θ := Real.sqrt_nonneg _

theorem radius_eq_norm (θ : Fin d → ℝ) :
    radius θ = ‖(WithLp.toLp 2 θ : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq, radius]
  simp

theorem radius_eq_zero {θ : Fin d → ℝ} : radius θ = 0 ↔ θ = 0 := by
  rw [radius_eq_norm, norm_eq_zero, WithLp.toLp_eq_zero]

theorem radius_pos {θ : Fin d → ℝ} (h : θ ≠ 0) : 0 < radius θ :=
  (radius_nonneg θ).lt_of_ne fun e => h (radius_eq_zero.1 e.symm)

theorem abs_le_radius (θ : Fin d → ℝ) (i : Fin d) : |θ i| ≤ radius θ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => θ i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem radius_smul {t : ℝ} (ht : 0 ≤ t) (θ : Fin d → ℝ) : radius (t • θ) = t * radius θ := by
  simp only [radius_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg ht]

private theorem sqrt_sum_sq_mul (a : ℝ) (ha : 0 ≤ a) (f : Fin d → ℝ) :
    √(∑ i, (a * f i) ^ 2) = a * radius f := by
  simp only [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha, radius]

/-- `ω(θ) = 2πc √(∑ᵢ (sinc (πθᵢ) θᵢ)²)`. -/
theorem dispersion_eq_sinc (c : ℝ) (θ : Fin d → ℝ) :
    dispersion c θ = 2 * π * c * radius fun i => sinc (π * θ i) * θ i := by
  have h : ∀ i, Real.sin (π * θ i) ^ 2 = (π * (sinc (π * θ i) * θ i)) ^ 2 := fun i => by
    rcases eq_or_ne (π * θ i) 0 with h | h
    · have h0 : θ i = 0 := (mul_eq_zero.1 h).resolve_left pi_ne_zero
      simp [h0]
    · have h0 : θ i ≠ 0 := right_ne_zero_of_mul h
      rw [sinc_of_ne_zero h]
      field_simp
  simp only [dispersion, h]
  rw [sqrt_sum_sq_mul π pi_pos.le]
  ring

/-- `ω(θ) ≤ 2πc |θ|`. -/
theorem dispersion_le {c : ℝ} (hc : 0 ≤ c) (θ : Fin d → ℝ) :
    dispersion c θ ≤ 2 * π * c * radius θ := by
  rw [dispersion_eq_sinc]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_))
    (by have := pi_pos; positivity)
  rw [mul_pow]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  rw [sq_le_one_iff_abs_le_one]
  exact abs_sinc_le_one _

/-- In the first Brillouin zone, `ω(θ) ≥ 4c |θ|`. -/
theorem mul_radius_le_dispersion {c : ℝ} (hc : 0 ≤ c) {θ : Fin d → ℝ} (h : ∀ i, |θ i| ≤ 1 / 2) :
    4 * c * radius θ ≤ dispersion c θ := by
  have h1 : 2 * radius θ ≤ √(∑ i, Real.sin (π * θ i) ^ 2) := by
    rw [← sqrt_sum_sq_mul 2 two_pos.le]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)
    have hx : |π * θ i| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos pi_pos]
      have := mul_le_mul_of_nonneg_left (h i) pi_pos.le
      linarith
    have := Real.mul_abs_le_abs_sin hx
    rw [abs_mul π, abs_of_pos pi_pos] at this
    rw [abs_mul, abs_two]
    have e : 2 / π * (π * |θ i|) = 2 * |θ i| := by
      have := pi_ne_zero
      field_simp
    linarith
  rw [dispersion]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * c)]

/-- Along a ray, `ω(tθ)/t → 2πc |θ|`. -/
theorem tendsto_dispersion_smul_div (c : ℝ) (θ : Fin d → ℝ) :
    Tendsto (fun t => dispersion c (t • θ) / t) (𝓝[>] 0) (𝓝 (2 * π * c * radius θ)) := by
  have h : Continuous fun t : ℝ => 2 * π * c * radius fun i => sinc (π * (t * θ i)) * θ i := by
    refine continuous_const.mul (continuous_radius.comp (continuous_pi fun i => ?_))
    exact (continuous_sinc.comp (by fun_prop)).mul continuous_const
  have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [zero_mul, mul_zero, sinc_zero, one_mul] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have e : (radius fun i => sinc (π * (t • θ) i) * (t • θ) i)
      = t * radius fun i => sinc (π * (t * θ i)) * θ i := by
    rw [← radius_smul ht.le]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [dispersion_eq_sinc, e]
  have := ht.ne'
  field_simp

/-- **Sound waves**: as the wave vector tends to zero, `ω(θ)/(2π|θ|)` tends to `c`. -/
theorem tendsto_dispersion_div_radius [NeZero d] (c : ℝ) :
    Tendsto (fun θ : Fin d → ℝ => dispersion c θ / (2 * π * radius θ)) (𝓝[≠] 0) (𝓝 c) := by
  set g : (Fin d → ℝ) → ℝ := fun θ => radius fun i => sinc (π * θ i) * θ i with hg
  have key : Tendsto (fun θ => g θ / radius θ) (𝓝[≠] 0) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hs : ∀ᶠ θ : Fin d → ℝ in 𝓝 0, ∀ i, dist (sinc (π * θ i)) 1 < ε / 2 := by
      refine eventually_all.2 fun i => ?_
      have hc : Continuous fun θ : Fin d → ℝ => sinc (π * θ i) :=
        continuous_sinc.comp (by fun_prop)
      have := Metric.tendsto_nhds.1 (hc.tendsto 0) (ε / 2) (half_pos hε)
      simpa using this
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ h hθ
    have hr := radius_pos (show θ ≠ 0 from hθ)
    have hdiff : |g θ - radius θ| ≤ ε / 2 * radius θ := by
      rw [hg]
      simp only [radius_eq_norm]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← WithLp.toLp_sub, ← radius_eq_norm, ← radius_eq_norm,
        ← sqrt_sum_sq_mul (ε / 2) (half_pos hε).le]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)
      rw [Pi.sub_apply, ← sub_one_mul, abs_mul, abs_mul, abs_of_pos (half_pos hε)]
      exact mul_le_mul_of_nonneg_right (h i).le (abs_nonneg _)
    rw [Real.dist_eq, div_sub_one hr.ne', abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    exact hdiff.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) hr)
  have h := key.const_mul c
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hr := (radius_pos (show θ ≠ 0 from hθ)).ne'
  have := pi_ne_zero
  rw [dispersion_eq_sinc, hg]
  field_simp

theorem sin_sq_pi_mul_centeredRep (t : ℝ) :
    Real.sin (π * centeredRep t) ^ 2 = Real.sin (π * t) ^ 2 := by
  unfold centeredRep
  split_ifs
  · rfl
  · rw [mul_sub, mul_one, Real.sin_sub_pi, neg_sq]

/-- The frequency depends on `θ` only modulo the reciprocal lattice. -/
theorem dispersion_centeredRep (c : ℝ) (θ : Fin d → ℝ) :
    dispersion c (fun i => centeredRep (θ i)) = dispersion c θ := by
  simp only [dispersion, sin_sq_pi_mul_centeredRep]

end PhysicsMath.CondensedMatter.LatticeVibrations
