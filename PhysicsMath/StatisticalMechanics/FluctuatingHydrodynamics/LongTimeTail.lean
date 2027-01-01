module

public import PhysicsMath.Mathematics.LatticeCellSums
public import PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics.ModeEquations

/-!
# The long tail of the velocity correlation

An incompressible fluid at temperature `T` on the torus of side `L` in `d` dimensions has the
velocity modes `k = 2πn/L`, `n ≠ 0`, transverse to `k`. Each transverse component has the variance
`T/(ρL^d)` and decays at the rate `νk²`. A small particle moves with the velocity of the fluid
averaged over its size, with a form factor `w_k`, and diffuses with the coefficient `D`. The
correlation of one component of its velocity, averaged over the `d` directions, is
`C_L(t) = (d-1)/d · T/(ρL^d) ∑_{k ≠ 0} |w_k|² e^{-(ν+D)k²t}`.
For `L → ∞` the sum becomes an integral, and **`t^{d/2} C(t) → (d-1)/d · (T/ρ) (4π(ν+D))^{-d/2}`**
(Alder and Wainwright): the velocity is forgotten only as a power of the time, and the limit does
not depend on the size or the mass of the particle. The Boltzmann constant is `1`.

## Physical assumptions
Linearized hydrodynamics with a random stress (Landau and Lifshitz): the modes of `ModeEquations`,
with the equilibrium variance `T/(ρL^d)` of equipartition as an input. The particle takes the
velocity of the fluid around it, and its own displacement, which is diffusive, is independent of
the fluid, so that `⟨e^{ik(X(t) - X(0))}⟩ = e^{-Dk²t}` multiplies the correlation of a mode. Both
are approximations for a particle much smaller than the scales that make up the tail. The form
factor is real here.

## Main definitions
- `torusCorrelation`: `C_L(t)`, written with the projector on the transverse directions
- `bulkCorrelation`: the integral over all wave vectors
- `gaussianFormFactor`: a particle of Gaussian shape

## Main results
- `sum_transverse`: there are `d - 1` transverse directions
- `torusCorrelation_eq`: the formula for `C_L`
- `tendsto_torusCorrelation`: **`C_L → C` as `L → ∞`**
- `tendsto_sqrt_pow_mul_bulkCorrelation`: **the long-time tail**
- `bulkCorrelation_gaussian`: `C(t)` in closed form for a Gaussian form factor

## Not covered
Basset's force on a sphere whose velocity changes, the feedback of the particle on the fluid,
nonlinear corrections (which matter in two dimensions), and particles on a lattice.

## References
- B. J. Alder, T. E. Wainwright, *Velocity autocorrelations for hard spheres*,
  Phys. Rev. Lett. **18**, 988 (1967)
- B. J. Alder, T. E. Wainwright, *Decay of the velocity autocorrelation function*,
  Phys. Rev. A **1**, 18 (1970)
- M. H. Ernst, E. H. Hauge, J. M. J. van Leeuwen, *Asymptotic time behavior of correlation
  functions*, Phys. Rev. Lett. **25**, 1254 (1970)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {d : ℕ} {L ν D a T ρ t ℓ : ℝ} {w : (Fin d → ℝ) → ℝ}

/-- The wave vector `k = 2πn/L` of a torus of side `L`. -/
noncomputable def torusWaveVector (L : ℝ) (n : Fin d → ℤ) : Fin d → ℝ :=
  fun i => 2 * π / L * n i

/-- The component `ii` of the projector `δ_ij - k_i k_j/k²` on the directions transverse to `k`. -/
noncomputable def transverseWeight (k : Fin d → ℝ) (i : Fin d) : ℝ :=
  1 - k i ^ 2 / ∑ j, k j ^ 2

/-- **There are `d - 1` transverse directions**: the trace of the projector. -/
theorem sum_transverse {k : Fin d → ℝ} (hk : ∑ j, k j ^ 2 ≠ 0) :
    ∑ i, transverseWeight k i = d - 1 := by
  simp only [transverseWeight, Finset.sum_sub_distrib, ← Finset.sum_div, div_self hk,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- A mode `n ≠ 0` has a wave number that is not zero. -/
theorem sum_sq_torusWaveVector_pos (hL : L ≠ 0) {n : Fin d → ℤ} (hn : n ≠ 0) :
    0 < ∑ j, torusWaveVector L n j ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h : torusWaveVector L n i ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hL) (Int.cast_ne_zero.2 hi)
  exact (sq_pos_of_ne_zero h).trans_le
    (Finset.single_le_sum (f := fun j => torusWaveVector L n j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

/-- **The velocity correlation of the particle on the torus**: the mean over the `d` directions of
the sum over the modes `k ≠ 0` of `|w_k|²`, times the equilibrium correlation
`T/(ρL^d) (δ_ii - k_i²/k²) e^{-νk²t}` of the fluid velocity, times the factor `e^{-Dk²t}` of the
displacement of the particle. -/
noncomputable def torusCorrelation (w : (Fin d → ℝ) → ℝ) (L ν D T ρ t : ℝ) : ℝ :=
  (d : ℝ)⁻¹ * ∑' n : Fin d → ℤ, if n = 0 then 0 else
    ∑ i, w (torusWaveVector L n) ^ 2
      * (T / (ρ * L ^ d) * transverseWeight (torusWaveVector L n) i
        * exp (-ν * (∑ j, torusWaveVector L n j ^ 2) * t))
      * exp (-D * (∑ j, torusWaveVector L n j ^ 2) * t)

/-- **One transverse component of the mode `n ≠ 0` of the fluid velocity**, with the decay rate
`νk²` and the equilibrium variance `T/(ρL^d)`, has the correlation `T/(ρL^d) e^{-νk²t}`. -/
theorem integral_velocityMode {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (E : Ensemble P) {n : Fin d → ℤ} (hn : n ≠ 0) (hL : L ≠ 0) (hν : 0 < ν)
    (hS : 0 ≤ T / (ρ * L ^ d))
    (h₀ : HasLaw E.initialVelocity (maxwell (T / (ρ * L ^ d)) 1) P) (ht : 0 ≤ t) :
    let M := noisyMode (ν * ∑ j, torusWaveVector L n j ^ 2) (T / (ρ * L ^ d))
      (mul_pos hν (sum_sq_torusWaveVector_pos hL hn))
    ∫ ω, E.velocity M 0 0 ω * E.velocity M 0 t ω ∂P
      = T / (ρ * L ^ d) * exp (-ν * (∑ j, torusWaveVector L n j ^ 2) * t) := by
  intro M
  rw [neg_mul ν]
  exact integral_noisyMode_mul_noisyMode E _ hS h₀ ht

/-- `C_L(t) = (d-1)/d · T/(ρL^d) ∑_{k ≠ 0} |w_k|² e^{-(ν+D)k²t}`. -/
theorem torusCorrelation_eq (hL : L ≠ 0) :
    torusCorrelation w L ν D T ρ t = (d - 1) / d * (T / (ρ * L ^ d))
      * ∑' n : Fin d → ℤ, if n = 0 then 0 else
        w (torusWaveVector L n) ^ 2 * exp (-((ν + D) * t) * ∑ j, torusWaveVector L n j ^ 2) := by
  have h : ∀ n : Fin d → ℤ, (if n = 0 then (0 : ℝ) else
      ∑ i, w (torusWaveVector L n) ^ 2
        * (T / (ρ * L ^ d) * transverseWeight (torusWaveVector L n) i
          * exp (-ν * (∑ j, torusWaveVector L n j ^ 2) * t))
        * exp (-D * (∑ j, torusWaveVector L n j ^ 2) * t))
      = (d - 1) * (T / (ρ * L ^ d)) * if n = 0 then 0 else
        w (torusWaveVector L n) ^ 2
          * exp (-((ν + D) * t) * ∑ j, torusWaveVector L n j ^ 2) := by
    intro n
    split_ifs with hn
    · rw [mul_zero]
    set k2 := ∑ j, torusWaveVector L n j ^ 2 with hk2
    have hexp : exp (-((ν + D) * t) * k2) = exp (-ν * k2 * t) * exp (-D * k2 * t) := by
      rw [← exp_add]
      ring_nf
    have hsum := sum_transverse (sum_sq_torusWaveVector_pos hL hn).ne'
    rw [hexp, ← hsum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [torusCorrelation, tsum_congr h, tsum_mul_left]
  ring

/-! ### The infinite fluid -/

/-- **The velocity correlation in the infinite fluid**, with `a = ν + D`:
`(d-1)/d · (T/ρ) ∫ |w_k|² e^{-ak²t} d^dk/(2π)^d`. The integral converges for `at > 0` if `w` is
bounded, and at `t = 0` if `w` is square integrable. -/
noncomputable def bulkCorrelation (w : (Fin d → ℝ) → ℝ) (a T ρ t : ℝ) : ℝ :=
  (d - 1) / d * (T / ρ) * (((2 * π) ^ d)⁻¹ * ∫ k, w k ^ 2 * exp (-(a * t) * ∑ j, k j ^ 2))

private theorem sq_le_one_of_abs_le (hw1 : ∀ k, |w k| ≤ 1) (k : Fin d → ℝ) : w k ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 (hw1 k)

/-- **The limit of a large torus**: the sum over the modes becomes the integral over all wave
vectors. -/
theorem tendsto_torusCorrelation (hd : d ≠ 0) (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (ha : 0 < ν + D) (ht : 0 < t) :
    Tendsto (fun L => torusCorrelation w L ν D T ρ t) atTop
      (𝓝 (bulkCorrelation w (ν + D) T ρ t)) := by
  set f : (Fin d → ℝ) → ℝ := fun k => w k ^ 2 * exp (-((ν + D) * t) * ∑ j, k j ^ 2) with hf
  have hM : ∀ k, |f k| ≤ 1 * exp (-((ν + D) * t) * ∑ j, k j ^ 2) := fun k => by
    rw [hf, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (sq_le_one_of_abs_le hw1 k) (exp_pos _).le
  have hlim := tendsto_lattice_sum_integral hd (mul_pos ha ht) (f := f) (M := 1)
    ((hw.pow 2).mul (by fun_prop)) hM
  have hh : Tendsto (fun L : ℝ => 2 * π / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact div_pos two_pi_pos hL
  have h := ((hlim.comp hh).const_mul (((2 * π) ^ d)⁻¹)).const_mul
    (((d : ℝ) - 1) / d * (T / ρ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [torusCorrelation_eq hL.ne', Function.comp_apply, div_pow]
  have hsum : (∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else f fun i => 2 * π / L * n i)
      = ∑' n : Fin d → ℤ, if n = 0 then (0 : ℝ) else
        w (torusWaveVector L n) ^ 2
          * exp (-((ν + D) * t) * ∑ j, torusWaveVector L n j ^ 2) :=
    tsum_congr fun n => by
      have hk : torusWaveVector L n = fun i => 2 * π / L * n i := rfl
      simp only [hf, hk]
  rw [hsum]
  have := pi_ne_zero
  have := hL.ne'
  field_simp

/-- The Gaussian integral `∫ e^{-ak²} d^dk = √(π/a)^d`. -/
private theorem integral_exp_neg_mul_sum_sq (a : ℝ) :
    ∫ k : Fin d → ℝ, exp (-a * ∑ j, k j ^ 2) = √(π / a) ^ d := by
  simp_rw [Finset.mul_sum, exp_sum]
  rw [integral_fintype_prod_volume_eq_pow (fun y : ℝ => exp (-a * y ^ 2)), integral_gaussian,
    Fintype.card_fin]

private theorem sqrt_pi_div_div (ha : 0 < a) :
    √(π / a) ^ d / (2 * π) ^ d = (√(4 * π * a) ^ d)⁻¹ := by
  have h : √(π / a) * √(4 * π * a) = 2 * π := by
    rw [← sqrt_mul (by positivity),
      show π / a * (4 * π * a) = (2 * π) ^ 2 by field_simp; ring, sqrt_sq two_pi_pos.le]
  have h4 : √(4 * π * a) ≠ 0 := by positivity
  rw [← h, mul_pow, div_mul_cancel_left₀ (by positivity)]

/-- **The long-time tail**: `t^{d/2} C(t) → (d-1)/d · (T/ρ) (4πa)^{-d/2} |w_0|²`. Of the form
factor only its value at `k = 0` remains, which is `1` for a normalized average: the limit does
not depend on the size or the shape of the particle. -/
theorem tendsto_sqrt_pow_mul_bulkCorrelation (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (ha : 0 < a) :
    Tendsto (fun t => √t ^ d * bulkCorrelation w a T ρ t) atTop
      (𝓝 ((d - 1) / d * (T / ρ) * (√(4 * π * a) ^ d)⁻¹ * w 0 ^ 2)) := by
  -- in the variable `q = √t k` only the form factor depends on the time
  have hlim : Tendsto (fun t => ∫ q : Fin d → ℝ, w ((√t)⁻¹ • q) ^ 2 * exp (-a * ∑ j, q j ^ 2))
      atTop (𝓝 (∫ q : Fin d → ℝ, w 0 ^ 2 * exp (-a * ∑ j, q j ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => exp (-a * ∑ j, q j ^ 2)) ?_ ?_ (integrable_exp_neg_mul_sum_sq ha) ?_
    · exact Eventually.of_forall fun t =>
        (((hw.comp (continuous_const_smul _)).pow 2).mul (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun q => ?_
      rw [norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (exp_pos _).le (sq_le_one_of_abs_le hw1 _)
    · refine ae_of_all _ fun q => ?_
      have h0 : Tendsto (fun t : ℝ => (√t)⁻¹ • q) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).smul_const q
      have h := (((hw.tendsto 0).comp h0).pow 2).mul_const (exp (-a * ∑ j, q j ^ 2))
      simpa [Function.comp_def] using h
  have h := hlim.const_mul (((d : ℝ) - 1) / d * (T / ρ) * ((2 * π) ^ d)⁻¹)
  rw [integral_const_mul, integral_exp_neg_mul_sum_sq] at h
  rw [show ((d : ℝ) - 1) / d * (T / ρ) * ((2 * π) ^ d)⁻¹ * (w 0 ^ 2 * √(π / a) ^ d)
      = (d - 1) / d * (T / ρ) * (√(π / a) ^ d / (2 * π) ^ d) * w 0 ^ 2 by ring,
    sqrt_pi_div_div ha] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs : 0 < √t := sqrt_pos.2 ht
  have hscale := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun k : Fin d → ℝ => w k ^ 2 * exp (-(a * t) * ∑ j, k j ^ 2)) hs.le
  have hpt : ∀ q : Fin d → ℝ,
      w ((√t)⁻¹ • q) ^ 2 * exp (-(a * t) * ∑ j, ((√t)⁻¹ • q) j ^ 2)
        = w ((√t)⁻¹ • q) ^ 2 * exp (-a * ∑ j, q j ^ 2) := fun q => by
    have hsum : ∑ j, ((√t)⁻¹ • q) j ^ 2 = t⁻¹ * ∑ j, q j ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq_sqrt ht.le, Finset.mul_sum]
    rw [hsum]
    congr 2
    have := ht.ne'
    field_simp
  simp only [hpt, Module.finrank_fin_fun, smul_eq_mul] at hscale
  rw [hscale, bulkCorrelation]
  ring

/-! ### A particle of Gaussian shape -/

/-- The form factor `e^{-ℓ²k²/2}` of a particle that averages the velocity with a Gaussian weight
of width `ℓ`. -/
noncomputable def gaussianFormFactor (ℓ : ℝ) (k : Fin d → ℝ) : ℝ :=
  exp (-(ℓ ^ 2 / 2) * ∑ j, k j ^ 2)

theorem continuous_gaussianFormFactor (ℓ : ℝ) :
    Continuous (gaussianFormFactor ℓ : (Fin d → ℝ) → ℝ) := by
  unfold gaussianFormFactor
  fun_prop

theorem abs_gaussianFormFactor_le_one (ℓ : ℝ) (k : Fin d → ℝ) : |gaussianFormFactor ℓ k| ≤ 1 := by
  rw [gaussianFormFactor, abs_exp, exp_le_one_iff, neg_mul, neg_nonpos]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem gaussianFormFactor_zero (ℓ : ℝ) : gaussianFormFactor ℓ (0 : Fin d → ℝ) = 1 := by
  simp [gaussianFormFactor]

theorem gaussianFormFactor_sq_mul_exp (ℓ a t : ℝ) (k : Fin d → ℝ) :
    gaussianFormFactor ℓ k ^ 2 * exp (-(a * t) * ∑ j, k j ^ 2)
      = exp (-(ℓ ^ 2 + a * t) * ∑ j, k j ^ 2) := by
  rw [gaussianFormFactor, ← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- A Gaussian form factor of nonzero width has an integrable square: the velocity of the particle
has a finite variance. -/
theorem integrable_gaussianFormFactor_sq (hℓ : ℓ ≠ 0) :
    Integrable fun k : Fin d → ℝ => gaussianFormFactor ℓ k ^ 2 := by
  refine (integrable_exp_neg_mul_sum_sq (pow_two_pos_of_ne_zero hℓ)).congr
    (ae_of_all _ fun k => ?_)
  have h := gaussianFormFactor_sq_mul_exp ℓ 0 0 k
  rw [zero_mul, neg_zero, zero_mul, exp_zero, mul_one, add_zero] at h
  exact h.symm

/-- **The correlation of a particle of Gaussian shape** at all times:
`C(t) = (d-1)/d · (T/ρ) (4π(ℓ² + at))^{-d/2}`. -/
theorem bulkCorrelation_gaussian (h : 0 < ℓ ^ 2 + a * t) :
    bulkCorrelation (gaussianFormFactor ℓ : (Fin d → ℝ) → ℝ) a T ρ t
      = (d - 1) / d * (T / ρ) * (√(4 * π * (ℓ ^ 2 + a * t)) ^ d)⁻¹ := by
  simp_rw [bulkCorrelation, gaussianFormFactor_sq_mul_exp]
  rw [integral_exp_neg_mul_sum_sq, inv_mul_eq_div, sqrt_pi_div_div h]

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
