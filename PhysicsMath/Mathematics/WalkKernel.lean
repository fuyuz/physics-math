module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.MidpointSum

/-!
# The kernel of the symmetric walk on the integers, and midpoint sums of cosines

The integrals `q_τ(k) = π⁻¹ ∫_0^π cos(kθ) e^{-τ(1 - cos θ)} dθ`, the trigonometric polynomial
`cot(θ/2) sin(nθ)`, and sums over the angles `π(2m+1)/N`. Pure analysis; no physical assumption is
used.

## Main definitions
- `walkKernel τ k`, `wallKernel n θ`, `oddAngle N m`

## Main results
- `sum_cos_oddAngle`
- `cot_mul_sin_eq_wallKernel`
- `tendsto_sum_oddAngle`: the mean of an even `2π`-periodic function over the angles
-/

@[expose] public section

open Finset Real Filter MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- `π⁻¹ ∫_0^π cos(kθ) e^{-τ(1 - cos θ)} dθ`, the probability that a symmetric walk in continuous
time with jump rate `1` has moved by `k` after the time `τ`. -/
noncomputable def walkKernel (τ : ℝ) (k : ℤ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, cos (k * θ) * exp (-τ * (1 - cos θ))

/-- The trigonometric polynomial `∑_{j<n} (cos jθ + cos (j+1)θ)`, which is `cot(θ/2) sin(nθ)`. -/
noncomputable def wallKernel (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ range n, (cos (j * θ) + cos ((j + 1 : ℕ) * θ))

@[fun_prop]
theorem continuous_wallKernel (n : ℕ) : Continuous (wallKernel n) := by
  unfold wallKernel
  fun_prop

theorem cos_half_mul_sin_eq (n : ℕ) (θ : ℝ) :
    cos (θ / 2) * sin (n * θ) = sin (θ / 2) * wallKernel n θ := by
  induction n with
  | zero => simp [wallKernel]
  | succ n ih =>
    have e1 : sin ((n + 1 : ℕ) * θ)
        = sin (n * θ) + 2 * sin (θ / 2) * cos (n * θ + θ / 2) := by
      have h := sin_sub_sin ((n + 1 : ℕ) * θ) (n * θ)
      have a : (((n + 1 : ℕ) : ℝ) * θ - n * θ) / 2 = θ / 2 := by push_cast; ring
      have b : (((n + 1 : ℕ) : ℝ) * θ + n * θ) / 2 = n * θ + θ / 2 := by push_cast; ring
      rw [a, b] at h
      linear_combination h
    have e2 : 2 * cos (θ / 2) * cos (n * θ + θ / 2)
        = cos (n * θ) + cos ((n + 1 : ℕ) * θ) := by
      have h := cos_add_cos (n * θ) ((n + 1 : ℕ) * θ)
      have a : (n * θ + ((n + 1 : ℕ) : ℝ) * θ) / 2 = n * θ + θ / 2 := by push_cast; ring
      have b : (n * θ - ((n + 1 : ℕ) : ℝ) * θ) / 2 = -(θ / 2) := by push_cast; ring
      rw [a, b, cos_neg] at h
      linear_combination -h
    rw [wallKernel, sum_range_succ, ← wallKernel, e1]
    linear_combination ih + sin (θ / 2) * e2

/-- `cot(θ/2) sin(nθ)` is a trigonometric polynomial. -/
theorem cot_mul_sin_eq_wallKernel (n : ℕ) {θ : ℝ} (h : sin (θ / 2) ≠ 0) :
    cot (θ / 2) * sin (n * θ) = wallKernel n θ := by
  rw [cot_eq_cos_div_sin, div_mul_eq_mul_div, cos_half_mul_sin_eq, mul_div_cancel_left₀ _ h]

/-- The angle `π (2m+1) / N`. -/
noncomputable def oddAngle (N m : ℕ) : ℝ := π * (2 * m + 1) / N

/-- The cosines `cos(j θ_m)`, `θ_m = π(2m+1)/N`, add up to zero over `m < N` if `0 < j < N`. -/
theorem sum_cos_oddAngle {N j : ℕ} (hj : j < N) :
    ∑ m ∈ range N, cos (j * oddAngle N m) = if j = 0 then (N : ℝ) else 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  split_ifs with h
  · simp [h]
  set a := π * j / N with ha
  have hsin : sin a ≠ 0 := by
    have h0 : 0 < a := by
      have : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.pos_of_ne_zero h)
      have : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN.symm
      positivity
    have h1 : a < π := by
      have : (0 : ℝ) < N := lt_of_le_of_ne (Nat.cast_nonneg _) hN.symm
      rw [ha, div_lt_iff₀ this]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 hj) pi_pos
    exact (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  have htel : ∀ m : ℕ, 2 * sin a * cos (j * oddAngle N m)
      = sin (2 * a * (m + 1 : ℕ)) - sin (2 * a * m) := fun m => by
    have hs := sin_sub_sin (2 * a * (m + 1 : ℕ)) (2 * a * m)
    have e1 : (2 * a * ((m + 1 : ℕ) : ℝ) - 2 * a * m) / 2 = a := by push_cast; ring
    have e2 : (2 * a * ((m + 1 : ℕ) : ℝ) + 2 * a * m) / 2 = j * oddAngle N m := by
      rw [ha, oddAngle]; push_cast; ring
    rw [e1, e2] at hs
    exact hs.symm
  have hsum : 2 * sin a * ∑ m ∈ range N, cos (j * oddAngle N m) = 0 := by
    rw [mul_sum]
    simp only [htel]
    rw [sum_range_sub fun m => sin (2 * a * m)]
    have e : 2 * a * N = (2 * j : ℕ) * π := by
      rw [ha]; push_cast; field_simp
    rw [e, sin_nat_mul_pi, Nat.cast_zero, mul_zero, sin_zero, sub_zero]
  exact (mul_eq_zero.1 hsum).resolve_left (mul_ne_zero two_ne_zero hsin)

/-- The mean of `wallKernel n` over the angles is `1` if `0 < n < N`. -/
theorem sum_wallKernel_oddAngle {N n : ℕ} (h0 : n ≠ 0) (h : n < N) :
    ∑ m ∈ range N, wallKernel n (oddAngle N m) = N := by
  unfold wallKernel
  rw [sum_comm]
  have hterm : ∀ j ∈ range n, ∑ m ∈ range N,
      (cos (j * oddAngle N m) + cos ((j + 1 : ℕ) * oddAngle N m))
        = if j = 0 then (N : ℝ) else 0 := fun j hj => by
    rw [mem_range] at hj
    rw [sum_add_distrib, sum_cos_oddAngle (by omega : j < N),
      sum_cos_oddAngle (by omega : j + 1 < N), ite_eq_right (Nat.succ_ne_zero j), add_zero]
  rw [sum_congr rfl hterm, sum_ite_eq' (range n) 0, ite_eq_left]
  exact mem_range.2 (Nat.pos_of_ne_zero h0)

/-- For a function with `f (2π - θ) = f θ` the mean over `[0, 2π]` is the mean over `[0, π]`. -/
theorem integral_comp_two_pi_mul {f : ℝ → ℝ} (hf : Continuous f)
    (hsym : ∀ θ, f (2 * π - θ) = f θ) :
    ∫ x in (0 : ℝ)..1, f (2 * π * x) = π⁻¹ * ∫ θ in (0 : ℝ)..π, f θ := by
  rw [integral_comp_mul_left _ (by positivity : (2 * π : ℝ) ≠ 0), mul_zero, mul_one,
    ← integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
      (hf.intervalIntegrable π (2 * π))]
  have h2 : ∫ θ in π..(2 * π), f θ = ∫ θ in (0 : ℝ)..π, f θ := by
    have h3 := integral_comp_sub_left f (2 * π) (a := 0) (b := π)
    have e1 : (2 : ℝ) * π - π = π := by ring
    rw [e1, sub_zero] at h3
    rw [← h3]
    exact integral_congr fun θ _ => hsym θ
  rw [h2, smul_eq_mul, mul_inv]
  ring

/-- The mean of a continuous, even, `2π`-periodic function over the angles `π(2m+1)/N` tends to
its mean over `[0, π]`. -/
theorem tendsto_sum_oddAngle {f : ℝ → ℝ} (hf : Continuous f) (hsym : ∀ θ, f (2 * π - θ) = f θ) :
    Tendsto (fun N : ℕ => (∑ m ∈ range N, f (oddAngle N m)) / N) atTop
      (𝓝 (π⁻¹ * ∫ θ in (0 : ℝ)..π, f θ)) := by
  have h := tendsto_equidistantSum (f := fun x => f (2 * π * x)) (by fun_prop) (1 / 2)
  rw [integral_comp_two_pi_mul hf hsym] at h
  refine h.congr fun N => ?_
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [oddAngle]
  congr 1
  ring

theorem wallKernel_one (θ : ℝ) : wallKernel 1 θ = 1 + cos θ := by
  simp [wallKernel]

/-- `|wallKernel n y| ≤ 2n`. -/
theorem abs_wallKernel_le (n : ℕ) (y : ℝ) : |wallKernel n y| ≤ 2 * n := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => (abs_add_le _ _).trans
    (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end PhysicsMath.Mathematics
