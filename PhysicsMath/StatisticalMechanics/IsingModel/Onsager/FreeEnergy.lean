module

public import PhysicsMath.Mathematics.MidpointSum
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Spectrum

/-!
# The free energy of the two-dimensional Ising model in the limit of a large lattice

For couplings `K₁ > 0` and `K₂ ≥ 0` (including the inverse temperature) on the torus with `M`
rows of `N` sites,

`log Z(M, N) / (M N) → ½ log (2 sinh 2K₁) + (1/2π) ∫₀^π ε(q) dq`

as `M, N → ∞` jointly: **Onsager's solution**.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model on a torus is an input; its Gibbs state is the
canonical distribution.

## Not covered
The value `(1 - sinh⁻² 2K₁ sinh⁻² 2K₂)^(1/8)` of the spontaneous magnetization; correlation
functions (see `CorrelationDecay` for a bound); a magnetic field; negative couplings; finite-size
corrections. The derivatives of the
limit are studied in `Regularity`, but that the energy and the heat capacity of the finite lattices
converge to them is not shown.

## Main definitions
- `onsagerFreeEntropy`: the limit, `-β` times the free energy per site

## Main results
- `tendsto_log_torusPartitionFunction`: Onsager's formula

## References
- L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*,
  Phys. Rev. **65**, 117 (1944)
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Real Finset Filter PhysicsMath.Mathematics
open scoped Topology

variable {K₁ K₂ : ℝ}

/-- Onsager's value of `lim log Z / (M N)`:
`½ log (2 sinh 2K₁) + (1/2π) ∫₀^π ε(q) dq`. -/
noncomputable def onsagerFreeEntropy (K₁ K₂ : ℝ) : ℝ :=
  log (2 * sinh (2 * K₁)) / 2 + (∫ q in (0 : ℝ)..π, onsagerEnergy K₁ K₂ q) / (2 * π)

theorem onsagerEnergy_two_pi_sub (K₁ K₂ q : ℝ) :
    onsagerEnergy K₁ K₂ (2 * π - q) = onsagerEnergy K₁ K₂ q := by
  rw [onsagerEnergy, onsagerEnergy, dispersionArg, dispersionArg, cos_two_pi_sub]

/-- The integral over a period is twice the integral over half of it. -/
theorem integral_onsagerEnergy_two_pi (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    ∫ q in (0 : ℝ)..2 * π, onsagerEnergy K₁ K₂ q
      = 2 * ∫ q in (0 : ℝ)..π, onsagerEnergy K₁ K₂ q := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (onsagerEnergy K₁ K₂) MeasureTheory.volume a b :=
    fun a b => (continuous_onsagerEnergy hK₁ hK₂).intervalIntegrable a b
  have h : ∫ q in π..2 * π, onsagerEnergy K₁ K₂ q = ∫ q in (0 : ℝ)..π, onsagerEnergy K₁ K₂ q := by
    have h := intervalIntegral.integral_comp_sub_left (onsagerEnergy K₁ K₂) (2 * π)
      (a := (0 : ℝ)) (b := π)
    have e1 : 2 * π - π = π := by ring
    simp only [onsagerEnergy_two_pi_sub, e1, sub_zero] at h
    exact h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 π) (hint π (2 * π)), h,
    two_mul]

/-- `log λ / N` tends to Onsager's value. -/
theorem tendsto_log_onsagerEigenvalue (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    Tendsto (fun N : ℕ => log (onsagerEigenvalue N K₁ K₂) / N) atTop
      (𝓝 (onsagerFreeEntropy K₁ K₂)) := by
  have hsum := tendsto_midpointSum (f := fun x => onsagerEnergy K₁ K₂ (2 * π * x))
    ((continuous_onsagerEnergy hK₁ hK₂).comp (by fun_prop))
  have hint : ∫ x in (0 : ℝ)..1, onsagerEnergy K₁ K₂ (2 * π * x)
      = (∫ q in (0 : ℝ)..π, onsagerEnergy K₁ K₂ q) / π := by
    rw [intervalIntegral.integral_comp_mul_left _ two_pi_pos.ne', mul_zero, mul_one,
      integral_onsagerEnergy_two_pi hK₁ hK₂, smul_eq_mul]
    field_simp
  rw [hint] at hsum
  have h := (hsum.div_const 2).const_add (log (2 * sinh (2 * K₁)) / 2)
  have hlim : log (2 * sinh (2 * K₁)) / 2 + (∫ q in (0 : ℝ)..π, onsagerEnergy K₁ K₂ q) / π / 2
      = onsagerFreeEntropy K₁ K₂ := by
    rw [onsagerFreeEntropy, div_div, mul_comm π]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsinh : 0 ≤ 2 * sinh (2 * K₁) := by
    have : 0 ≤ sinh (2 * K₁) := sinh_nonneg_iff.mpr (by positivity)
    positivity
  have hmom : ∀ k : Fin N, 2 * π * ((2 * (k : ℝ) + 1) / (2 * N)) = antiMomentum N k := fun k => by
    rw [antiMomentum]
    field_simp
  simp only [hmom]
  rw [onsagerEigenvalue, log_mul (transferScale_pos hK₁).ne' (exp_ne_zero _), log_exp,
    transferScale, log_pow, log_sqrt hsinh]
  field_simp

/-- The partition function of a finite torus is close to `λ^M`. -/
theorem abs_log_torusPartitionFunction_sub_le (M N : ℕ) [NeZero M] [NeZero N] (hK₁ : 0 < K₁)
    (hK₂ : 0 ≤ K₂) :
    |log (torusPartitionFunction M N K₁ K₂) / (M * N)
        - log (onsagerEigenvalue N K₁ K₂) / N|
      ≤ log 2 / M + (2 * dualCoupling K₁ + 2 * K₂) / N := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  set C := 2 * dualCoupling K₁ + 2 * K₂ with hC
  set l := onsagerEigenvalue N K₁ K₂ with hl
  have hlpos : 0 < l := onsagerEigenvalue_pos hK₁
  have hC0 : 0 ≤ C := by
    have := dualCoupling_pos hK₁
    positivity
  have hlow := pow_le_torusPartitionFunction (N := N) M hK₁ hK₂
  have hup := torusPartitionFunction_le_pow (N := N) M hK₁ hK₂
  rw [← hl] at hlow hup
  have hpos : 0 < (l * exp (-C)) ^ M := pow_pos (mul_pos hlpos (exp_pos _)) _
  have h1 := log_le_log hpos hlow
  have h2 := log_le_log (hpos.trans_le hlow) hup
  rw [log_pow, log_mul hlpos.ne' (exp_ne_zero _), log_exp] at h1
  rw [log_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hlpos.ne'), log_pow, log_pow] at h2
  set z := log (torusPartitionFunction M N K₁ K₂) with hz
  have hdiff : z / (M * N) - log l / N = (z - M * log l) / (M * N) := by
    field_simp
  have hrhs : log 2 / M + C / N = (N * log 2 + M * C) / (M * N) := by
    field_simp
  have h2nn : 0 ≤ (N : ℝ) * log 2 := mul_nonneg hN.le (log_nonneg one_le_two)
  have hMC : 0 ≤ (M : ℝ) * C := mul_nonneg hM.le hC0
  rw [hdiff, hrhs, abs_div, abs_of_pos (mul_pos hM hN),
    div_le_div_iff_of_pos_right (mul_pos hM hN), abs_le]
  constructor <;> linarith

/-- **Onsager's solution of the two-dimensional Ising model**: as both sides of the torus grow,
`log Z(M, N) / (M N)` tends to `½ log (2 sinh 2K₁) + (1/2π) ∫₀^π ε(q) dq`. -/
theorem tendsto_log_torusPartitionFunction (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) :
    Tendsto (fun p : ℕ × ℕ => log (torusPartitionFunction (p.1 + 1) (p.2 + 1) K₁ K₂)
        / ((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ))) atTop (𝓝 (onsagerFreeEntropy K₁ K₂)) := by
  have hfst : Tendsto (fun p : ℕ × ℕ => p.1 + 1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact (tendsto_add_atTop_nat 1).comp tendsto_fst
  have hsnd : Tendsto (fun p : ℕ × ℕ => p.2 + 1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact (tendsto_add_atTop_nat 1).comp tendsto_snd
  have hmain := (tendsto_log_onsagerEigenvalue hK₁ hK₂).comp hsnd
  have herr : Tendsto (fun p : ℕ × ℕ => log 2 / ((p.1 + 1 : ℕ) : ℝ)
      + (2 * dualCoupling K₁ + 2 * K₂) / ((p.2 + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (log 2)).comp hfst).add
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * dualCoupling K₁ + 2 * K₂)).comp hsnd)
    rwa [add_zero] at h
  have hdiff := squeeze_zero_norm (fun p : ℕ × ℕ =>
    (norm_eq_abs _).trans_le (abs_log_torusPartitionFunction_sub_le (p.1 + 1) (p.2 + 1) hK₁ hK₂))
    herr
  have h := hdiff.add hmain
  rw [zero_add] at h
  exact h.congr fun p => sub_add_cancel _ _

end PhysicsMath.StatisticalMechanics.IsingModel
