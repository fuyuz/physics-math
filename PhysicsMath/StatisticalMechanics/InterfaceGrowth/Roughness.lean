module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.ZetaValues
public import PhysicsMath.Mathematics.DampedSquareSeries
public import PhysicsMath.StatisticalMechanics.InterfaceGrowth.EdwardsWilkinson

/-!
# Roughening of the surface of Edwards and Wilkinson

The mean square of the width of the surface of `EdwardsWilkinson.lean`, summed over all modes,
`W²(L, t) = (2/L) ∑_{n ≥ 1} Δ/(νk²) (1 - e^{-2νk²t})`, `k = 2πn/L`. On a ring of length `L` it
saturates at `ΔL/(12ν)`. On a long ring at a fixed time it has grown to `Δ √(2t/(πν))`: the width
grows like `t^{1/4}` and saturates at a value that grows like `L^{1/2}`. It has the scaling form
`W²(L, t) = L f(t/L²)` of Family and Vicsek, with the roughness exponent `α = 1/2` and the dynamic
exponent `z = 2`.

## Physical assumptions
Those of `EdwardsWilkinson.lean`.

## Main definitions
- `meanWidthSq`: `W²(L, t)`

## Main results
- `tendsto_integral_widthSq_surface`: the mean square of the width with `N` modes tends to it
- `tendsto_meanWidthSq_time`: **saturation at `ΔL/(12ν)`**
- `tendsto_meanWidthSq_length`: **growth `Δ √(2t/(πν))` on a long ring**
- `meanWidthSq_scaling`: **the scaling form of Family and Vicsek**

## Not covered
The exponents of the equation of Kardar, Parisi and Zhang (`z = 3/2` in one dimension), and more
than one dimension.

## References
- S. F. Edwards, D. R. Wilkinson, *The surface statistics of a granular aggregate*, Proc. R. Soc.
  Lond. A **381**, 17 (1982)
- F. Family, T. Vicsek, *Scaling of the active zone in the Eden process on percolation networks and
  the ballistic deposition model*, J. Phys. A **18**, L75 (1985)
-/

@[expose] public section

open Real MeasureTheory Filter PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.InterfaceGrowth

variable {ν Δ L t : ℝ}

/-- The contribution of the mode number `n + 1` to `W²`, without the factor `2/L`. -/
private noncomputable def widthTerm (ν Δ L t : ℝ) (n : ℕ) : ℝ :=
  Δ / (ν * waveNumber L n ^ 2) * (1 - exp (-(2 * (ν * waveNumber L n ^ 2)) * t))

/-- **The mean square of the width** of the surface of Edwards and Wilkinson,
`(2/L) ∑_{n ≥ 1} Δ/(νk²) (1 - e^{-2νk²t})`. -/
noncomputable def meanWidthSq (ν Δ L t : ℝ) : ℝ :=
  2 / L * ∑' n : ℕ, Δ / (ν * waveNumber L n ^ 2)
    * (1 - exp (-(2 * (ν * waveNumber L n ^ 2)) * t))

private theorem meanWidthSq_eq : meanWidthSq ν Δ L t = 2 / L * ∑' n, widthTerm ν Δ L t n := by
  simp only [meanWidthSq, widthTerm]

/-- The sum of `1/(νk²)` over the modes is `L²/(24ν)`. -/
private theorem hasSum_saturation (hν : ν ≠ 0) (hL : L ≠ 0) :
    HasSum (fun n => Δ / (ν * waveNumber L n ^ 2)) (Δ * L ^ 2 / (24 * ν)) := by
  have h : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have h2 := h.mul_left (Δ * L ^ 2 / (4 * π ^ 2 * ν))
  have hval : Δ * L ^ 2 / (4 * π ^ 2 * ν) * (π ^ 2 / 6) = Δ * L ^ 2 / (24 * ν) := by
    have := pi_ne_zero
    field_simp
    ring
  rw [hval] at h2
  refine h2.congr_fun fun n => ?_
  have := pi_ne_zero
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [waveNumber]
  field_simp
  ring

private theorem abs_widthTerm_le (hν : 0 < ν) (ht : 0 ≤ t) (n : ℕ) :
    ‖widthTerm ν Δ L t n‖ ≤ |Δ| / (ν * waveNumber L n ^ 2) := by
  have hk : 0 ≤ ν * waveNumber L n ^ 2 := mul_nonneg hν.le (sq_nonneg _)
  have h1 : exp (-(2 * (ν * waveNumber L n ^ 2)) * t) ≤ 1 := by
    rw [exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  have h2 := (exp_pos (-(2 * (ν * waveNumber L n ^ 2)) * t)).le
  rw [widthTerm, norm_mul, norm_div, Real.norm_of_nonneg hk, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hk) ?_
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

private theorem summable_widthTerm (hν : 0 < ν) (hL : L ≠ 0) (ht : 0 ≤ t) :
    Summable (widthTerm ν Δ L t) :=
  Summable.of_norm_bounded (hasSum_saturation (Δ := |Δ|) hν.ne' hL).summable
    (abs_widthTerm_le hν ht)

/-- The mean square of the width with the modes `n = 1, …, N` tends to `W²(L, t)`. -/
theorem tendsto_integral_widthSq_surface {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℕ × Bool → ℝ≥0 → Ω → ℝ} (hW : ∀ i, IsRandomForce (W i) P) (hν : 0 < ν) (hΔ : 0 ≤ Δ)
    (hL : 0 < L) (ht : 0 ≤ t) :
    Tendsto (fun N => ∫ ω, widthSq L (surface ν Δ L N (fun i => path (W i) ω) t) ∂P) atTop
      (𝓝 (meanWidthSq ν Δ L t)) := by
  simp only [integral_widthSq_surface hW hν hΔ hL _ ht, meanWidthSq_eq]
  exact (summable_widthTerm hν hL.ne' ht).hasSum.tendsto_sum_nat.const_mul _

/-- **Saturation**: on a ring of length `L` the mean square of the width tends to `ΔL/(12ν)`. -/
theorem tendsto_meanWidthSq_time (hν : 0 < ν) (hL : 0 < L) :
    Tendsto (meanWidthSq ν Δ L) atTop (𝓝 (Δ * L / (12 * ν))) := by
  have hterm : ∀ n, Tendsto (fun t => widthTerm ν Δ L t n) atTop
      (𝓝 (Δ / (ν * waveNumber L n ^ 2))) := by
    intro n
    have hk : 0 < 2 * (ν * waveNumber L n ^ 2) :=
      mul_pos two_pos (mul_pos hν (pow_pos (waveNumber_pos hL n) 2))
    have h : Tendsto (fun t => exp (-(2 * (ν * waveNumber L n ^ 2)) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
    have h2 := (h.const_sub 1).const_mul (Δ / (ν * waveNumber L n ^ 2))
    rw [sub_zero, mul_one] at h2
    exact h2
  have h := tendsto_tsum_of_dominated_convergence
    (hasSum_saturation (Δ := |Δ|) hν.ne' hL.ne').summable hterm
    ((eventually_ge_atTop 0).mono fun t ht n => abs_widthTerm_le hν ht n)
  rw [(hasSum_saturation hν.ne' hL.ne').tsum_eq] at h
  have h2 := h.const_mul (2 / L)
  have hval : 2 / L * (Δ * L ^ 2 / (24 * ν)) = Δ * L / (12 * ν) := by
    have := hL.ne'
    have := hν.ne'
    field_simp
    ring
  rwa [hval] at h2

/-- **Growth**: on a long ring the mean square of the width at the time `t` is
`Δ √(2t/(πν))`. -/
theorem tendsto_meanWidthSq_length (hν : 0 < ν) (ht : 0 < t) :
    Tendsto (fun L => meanWidthSq ν Δ L t) atTop (𝓝 (Δ * √(2 * t / (π * ν)))) := by
  set c : ℝ := 2 * π * √(2 * ν * t) with hc
  have hc0 : 0 < c := by
    have : 0 < √(2 * ν * t) := sqrt_pos.2 (by positivity)
    positivity
  have hstep : Tendsto (fun L => c / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact div_pos hc0 hL
  have h := (tendsto_mul_tsum_one_sub_exp_neg_sq_div_sq.comp hstep).const_mul
    (Δ * (4 * t) / c)
  have hval : Δ * (4 * t) / c * √π = Δ * √(2 * t / (π * ν)) := by
    have h1 : √(2 * t / (π * ν)) = √2 * √t / (√π * √ν) := by
      rw [sqrt_div (by positivity), sqrt_mul zero_le_two, sqrt_mul pi_pos.le]
    have h2 : √(2 * ν * t) = √2 * √ν * √t := by
      rw [sqrt_mul (by positivity), sqrt_mul zero_le_two]
    have hπ : √π ^ 2 = π := sq_sqrt pi_pos.le
    have ht2 : √t ^ 2 = t := sq_sqrt ht.le
    have h22 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    have : √t ≠ 0 := (sqrt_pos.2 ht).ne'
    have : √ν ≠ 0 := (sqrt_pos.2 hν).ne'
    have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    have : √2 ≠ 0 := (sqrt_pos.2 two_pos).ne'
    have : π ≠ 0 := pi_ne_zero
    rw [h1, hc, h2]
    field_simp
    rw [hπ, ht2, h22]
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hterm : ∀ n : ℕ, widthTerm ν Δ L t n
      = Δ * (2 * t) * ((1 - exp (-((n + 1) * (c / L)) ^ 2)) / ((n + 1) * (c / L)) ^ 2) := by
    intro n
    have hx : ((n + 1) * (c / L)) ^ 2 = 2 * (ν * waveNumber L n ^ 2) * t := by
      have h2 : √(2 * ν * t) ^ 2 = 2 * ν * t := sq_sqrt (by positivity)
      rw [waveNumber, hc]
      have := hL.ne'
      field_simp
      rw [h2]
    have hk : ν * waveNumber L n ^ 2 ≠ 0 :=
      (mul_pos hν (pow_pos (waveNumber_pos hL n) 2)).ne'
    rw [widthTerm, hx, neg_mul]
    have := ht.ne'
    field_simp
  rw [meanWidthSq_eq, tsum_congr hterm, tsum_mul_left, Function.comp_apply]
  have := hL.ne'
  have := hc0.ne'
  field_simp
  ring

/-- **The scaling form of Family and Vicsek**, `W²(L, t) = L f(t/L²)` with `f(τ) = W²(1, τ)`:
roughness exponent `1/2`, dynamic exponent `2`. -/
theorem meanWidthSq_scaling (hL : L ≠ 0) (t : ℝ) :
    meanWidthSq ν Δ L t = L * meanWidthSq ν Δ 1 (t / L ^ 2) := by
  have hk : ∀ n, waveNumber L n = waveNumber 1 n / L := fun n => by
    simp only [waveNumber, div_one]
  have hterm : ∀ n, widthTerm ν Δ L t n = L ^ 2 * widthTerm ν Δ 1 (t / L ^ 2) n := fun n => by
    have hexp : -(2 * (ν * (waveNumber 1 n / L) ^ 2)) * t
        = -(2 * (ν * waveNumber 1 n ^ 2)) * (t / L ^ 2) := by ring
    rw [widthTerm, widthTerm, hk, hexp]
    field_simp
  rw [meanWidthSq_eq, meanWidthSq_eq, tsum_congr hterm, tsum_mul_left]
  field_simp

end PhysicsMath.StatisticalMechanics.InterfaceGrowth
