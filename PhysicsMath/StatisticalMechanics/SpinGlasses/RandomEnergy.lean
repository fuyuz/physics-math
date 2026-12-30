module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.GaussianInterpolation
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# The random energy model

Derrida's random energy model: a system of `N` two-valued spins, so `2^N` states, whose energies
`E σ = -√(N/2) g σ` are independent Gaussian variables of variance `N/2`. The energies are drawn
once and do not change while the system moves (*quenched* disorder). The canonical distribution
is therefore that of `Canonical/`, for each realization of the energies, and what is averaged over
the disorder is the free energy, not the partition function: `p_N(β) = E[log Z_N(β)] / N`, and the
free energy per spin is `-p_N(β) / β`. Units with `k_B = 1`, `β = 1 / T`.

This file has the definitions and what holds for every `N`; the thermodynamic limit is in
`RandomEnergyLimit.lean`.

## Physical assumptions
No new postulate. The independent Gaussian energies are an input that describes the system.

## Not covered
Fluctuations of the free energy, the statistics of the weights of the lowest states, a magnetic
field, correlated energies (the generalized random energy model).

## Main definitions
- `remEnergy`: the energies for one realization of the disorder
- `remPressure`: `p_N(β) = E[log Z_N(β)] / N`

## Main results
- `integrable_log_partitionFunction_rem`: `log Z` is integrable
- `remPressure_le`: `p_N(β) ≤ log 2 + β² / 4`
- `convexOn_remPressure`, `hasDerivAt_remPressure`: `p_N` is convex, and
  `p_N'(β) = -E[⟨E⟩] / N`
- `deriv_remPressure_le`: `p_N'(β) ≤ √(log 2)`
- `integral_sum_canonical_sq_rem`: `E[∑ P σ²] = 1 - 2 p_N'(β) / β`

## References
- B. Derrida, *Random-energy model: limit of a family of disordered models*, Phys. Rev. Lett.
  **45**, 79 (1980)
- B. Derrida, *Random-energy model: an exactly solvable model of disordered systems*, Phys. Rev. B
  **24**, 2613 (1981)
-/

@[expose] public section

open MeasureTheory Real Finset PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

/-- The `2^N` states of `N` two-valued spins. -/
abbrev RemState (N : ℕ) := Fin N → ℤˣ

/-- The energies of the random energy model for the realization `g` of the disorder:
`E σ = -√(N/2) g σ`, Gaussian with variance `N/2` if `g σ` is standard Gaussian. -/
noncomputable def remEnergy (N : ℕ) (g : RemState N → ℝ) (σ : RemState N) : ℝ :=
  -(√(N / 2) * g σ)

/-- `p_N(β) = E[log Z_N(β)] / N`, the average over the disorder of the logarithm of the partition
function, per spin. -/
noncomputable def remPressure (N : ℕ) (β : ℝ) : ℝ :=
  (∫ g, log (partitionFunction (remEnergy N g) β) ∂stdGaussianPi (RemState N)) / N

/-- The coefficients of the Gaussian variables `-β E σ`. -/
noncomputable def remCoeff (N : ℕ) (β : ℝ) (σ τ : RemState N) : ℝ :=
  β * Pi.single (M := fun _ => ℝ) σ (√(N / 2)) τ

variable {N : ℕ} {β : ℝ}

theorem sum_remCoeff_mul (g : RemState N → ℝ) (σ : RemState N) :
    ∑ τ, remCoeff N β σ τ * g τ = -β * remEnergy N g σ := by
  simp only [remCoeff, Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true, remEnergy]
  ring

theorem expSum_remCoeff (g : RemState N → ℝ) :
    expSum 1 (remCoeff N β) g = partitionFunction (remEnergy N g) β :=
  sum_congr rfl fun σ _ => by rw [sum_remCoeff_mul, Pi.one_apply, one_mul]

theorem expWeight_remCoeff (g : RemState N → ℝ) (σ : RemState N) :
    expWeight 1 (remCoeff N β) g σ = canonical (remEnergy N g) β σ := by
  rw [expWeight, expSum_remCoeff, canonical, sum_remCoeff_mul, Pi.one_apply, one_mul]

/-- The covariances of `-β E`: the energies of different states are independent. -/
theorem sum_remCoeff_mul_remCoeff (β' : ℝ) (σ τ : RemState N) :
    ∑ ρ, remCoeff N β σ ρ * remCoeff N β' τ ρ
      = if σ = τ then β * β' * (N / 2) else 0 := by
  have h : √((N : ℝ) / 2) * √(N / 2) = N / 2 := mul_self_sqrt (by positivity)
  split_ifs with hστ
  · subst hστ
    simp only [remCoeff, Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true]
    linear_combination (β * β') * h
  · refine sum_eq_zero fun ρ _ => ?_
    rcases eq_or_ne ρ σ with rfl | hρ
    · simp [remCoeff, hστ]
    · simp [remCoeff, hρ]

theorem remPressure_eq (N : ℕ) (β : ℝ) :
    remPressure N β = gaussianLogSum 1 (remCoeff N β) / N := by
  simp only [remPressure, gaussianLogSum, expSum_remCoeff]

/-- `log Z` is integrable, so that `remPressure` is its mean. -/
theorem integrable_log_partitionFunction_rem (N : ℕ) (β : ℝ) :
    Integrable (fun g => log (partitionFunction (remEnergy N g) β))
      (stdGaussianPi (RemState N)) := by
  simpa only [expSum_remCoeff] using
    integrable_log_expSum (w := (1 : RemState N → ℝ)) (c := remCoeff N β) fun _ => one_pos

theorem card_remState (N : ℕ) : Fintype.card (RemState N) = 2 ^ N := by simp

/-- The annealed bound `p_N(β) ≤ log 2 + β² / 4` (Jensen: `E log Z ≤ log E Z`). -/
theorem remPressure_le (N : ℕ) (β : ℝ) : remPressure N β ≤ log 2 + β ^ 2 / 4 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · have := log_nonneg (x := 2) one_le_two
    simp only [remPressure, CharP.cast_eq_zero, div_zero]
    positivity
  have h := gaussianLogSum_le_log (w := (1 : RemState N → ℝ)) (c := remCoeff N β)
    fun _ => one_pos
  have hcov : ∀ σ, gaussianCov (remCoeff N β) σ σ = β * β * (N / 2) := fun σ => by
    rw [gaussianCov, sum_remCoeff_mul_remCoeff]
    simp
  simp only [hcov, Pi.one_apply, one_mul, sum_const, card_univ, card_remState,
    nsmul_eq_mul] at h
  rw [log_mul (by positivity) (exp_ne_zero _), log_exp, Nat.cast_pow, log_pow] at h
  push_cast at h
  rw [remPressure_eq, div_le_iff₀ (Nat.cast_pos.2 hN)]
  exact h.trans_eq (by ring)

/-- `p_N` is a convex function of `β`. -/
theorem convexOn_remPressure (N : ℕ) : ConvexOn ℝ Set.univ (remPressure N) := by
  have h := convexOn_gaussianLogSum_mul (w := (1 : RemState N → ℝ)) (c := remCoeff N 1)
    fun _ => one_pos
  have e : ∀ β, (fun σ τ => β * remCoeff N 1 σ τ) = remCoeff N β := fun β => by
    funext σ τ
    simp [remCoeff]
  simp only [e] at h
  refine (h.smul (c := (N : ℝ)⁻¹) (by positivity)).congr fun β _ => ?_
  simp only [remPressure_eq, smul_eq_mul, inv_mul_eq_div]

private theorem hasDerivAt_remCoeff (β : ℝ) (σ τ : RemState N) :
    HasDerivAt (fun β => remCoeff N β σ τ) (remCoeff N 1 σ τ) β := by
  unfold remCoeff
  exact (hasDerivAt_id β).mul_const _

private theorem abs_remCoeff_one_le (σ τ : RemState N) : |remCoeff N 1 σ τ| ≤ √(N / 2) := by
  simp only [remCoeff, one_mul, Pi.single_apply]
  split_ifs
  · exact (abs_of_nonneg (sqrt_nonneg _)).le
  · rw [abs_zero]
    exact sqrt_nonneg _

/-- `p_N'(β) = -E[⟨E⟩] / N`: the derivative of `p_N` is minus the mean energy per spin. -/
theorem hasDerivAt_remPressure (N : ℕ) (β : ℝ) :
    HasDerivAt (remPressure N)
      (-(∫ g, meanEnergy (remEnergy N g) (canonical (remEnergy N g) β)
          ∂stdGaussianPi (RemState N)) / N) β := by
  have h := hasDerivAt_gaussianLogSum_mean (w := (1 : RemState N → ℝ)) (fun _ => one_pos)
    (c := remCoeff N) (c' := fun _ => remCoeff N 1) (fun β σ τ => hasDerivAt_remCoeff β σ τ)
    (fun _ σ τ => abs_remCoeff_one_le σ τ) β
  have e : remPressure N = fun β => gaussianLogSum 1 (remCoeff N β) / N := by
    funext β
    rw [remPressure_eq]
  rw [e, ← integral_neg]
  refine (h.congr_deriv (integral_congr_ae (.of_forall fun g => ?_))).div_const _
  simp only [meanEnergy, ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [expWeight_remCoeff, sum_remCoeff_mul]
  ring

/-- The mean energy is integrable over the disorder. -/
theorem integrable_meanEnergy_rem (N : ℕ) (β : ℝ) :
    Integrable (fun g => meanEnergy (remEnergy N g) (canonical (remEnergy N g) β))
      (stdGaussianPi (RemState N)) := by
  refine integrable_finsetSum _ fun σ _ => ?_
  have h : HasExponentialGrowth (fun g : RemState N → ℝ => canonical (remEnergy N g) β σ
      * remEnergy N g σ) := by
    refine .mul ?_ (.of_abs_le (fun g => ?_) (.mul (.const (√(N / 2))) (.eval σ)))
    · simpa only [expWeight_remCoeff] using
        hasExponentialGrowth_expWeight (w := (1 : RemState N → ℝ)) (c := remCoeff N β)
          (fun _ => one_pos) σ
    · rw [remEnergy, abs_neg]
  refine h.integrable (Measurable.aestronglyMeasurable ?_)
  unfold canonical partitionFunction remEnergy
  fun_prop

/-- `p_N'(β) ≤ √(log 2)`: minus the mean energy per spin does not exceed the largest energy per
spin that is typical. -/
theorem deriv_remPressure_le (N : ℕ) (β : ℝ) : deriv (remPressure N) β ≤ √(log 2) := by
  rw [(hasDerivAt_remPressure N β).deriv]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hlog : 0 < log 2 := log_pos one_lt_two
  set s := √(log 2) with hs
  have hs0 : 0 < s := sqrt_pos.2 hlog
  have hs2 : s ^ 2 = log 2 := sq_sqrt hlog.le
  -- `t ⟨-E⟩ ≤ log Z(t)` for `t = 2 s`, pointwise in the disorder
  have hpt : ∀ g : RemState N → ℝ,
      -(2 * s) * meanEnergy (remEnergy N g) (canonical (remEnergy N g) β)
        ≤ log (partitionFunction (remEnergy N g) (2 * s)) := by
    intro g
    have hj := convexOn_exp.map_sum_le (t := univ)
      (w := canonical (remEnergy N g) β) (p := fun σ => -(2 * s) * remEnergy N g σ)
      (fun σ _ => (canonical_pos _ _ σ).le) (sum_canonical _ _) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    have e : ∑ σ, canonical (remEnergy N g) β σ * (-(2 * s) * remEnergy N g σ)
        = -(2 * s) * meanEnergy (remEnergy N g) (canonical (remEnergy N g) β) := by
      rw [meanEnergy, mul_sum]
      exact sum_congr rfl fun σ _ => by ring
    rw [e] at hj
    rw [le_log_iff_exp_le (partitionFunction_pos _ _)]
    refine hj.trans (sum_le_sum fun σ _ => ?_)
    refine mul_le_of_le_one_left (exp_pos _).le ?_
    exact (single_le_sum (fun τ _ => (canonical_pos _ _ τ).le) (mem_univ σ)).trans_eq
      (sum_canonical _ _)
  have hU := integrable_meanEnergy_rem N β
  have hint := integral_mono (hU.const_mul (-(2 * s)))
    (integrable_log_partitionFunction_rem N (2 * s)) hpt
  rw [integral_const_mul] at hint
  have hp := remPressure_le N (2 * s)
  rw [remPressure, div_le_iff₀ (Nat.cast_pos.2 hN)] at hp
  rw [div_le_iff₀ (Nat.cast_pos.2 hN)]
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hs0)
  have e : (log 2 + (2 * s) ^ 2 / 4) * (N : ℝ) = 2 * s * (s * N) := by
    linear_combination (-(N : ℝ)) * hs2
  linarith

/-- The probability that two copies are in the same state is integrable over the disorder. -/
theorem integrable_sum_canonical_sq_rem (N : ℕ) (β : ℝ) :
    Integrable (fun g => ∑ σ, canonical (remEnergy N g) β σ ^ 2)
      (stdGaussianPi (RemState N)) := by
  refine integrable_finsetSum _ fun σ _ => ?_
  have h := hasExponentialGrowth_expWeight (w := (1 : RemState N → ℝ)) (c := remCoeff N β)
    (fun _ => one_pos) σ
  simp only [pow_two, ← expWeight_remCoeff]
  exact (h.mul h).integrable (Measurable.aestronglyMeasurable (by fun_prop))

/-- **The probability that two copies of the system are in the same state** is, after averaging
over the disorder, `E[∑ P σ²] = 1 - 2 p_N'(β) / β`. -/
theorem integral_sum_canonical_sq_rem (hN : N ≠ 0) (hβ : β ≠ 0) :
    ∫ g, ∑ σ, canonical (remEnergy N g) β σ ^ 2 ∂stdGaussianPi (RemState N)
      = 1 - 2 * deriv (remPressure N) β / β := by
  have h := hasDerivAt_gaussianLogSum (w := (1 : RemState N → ℝ)) (fun _ => one_pos)
    (c := remCoeff N) (c' := fun _ => remCoeff N 1) (fun β σ τ => hasDerivAt_remCoeff β σ τ)
    (fun _ σ τ => abs_remCoeff_one_le σ τ) β
  have e : remPressure N = fun β => gaussianLogSum 1 (remCoeff N β) / N := by
    funext β
    rw [remPressure_eq]
  have hd : deriv (remPressure N) β
      = β / 2 * (1 - ∫ g, ∑ σ, canonical (remEnergy N g) β σ ^ 2
          ∂stdGaussianPi (RemState N)) := by
    have hpt : ∀ g : RemState N → ℝ,
        (∑ σ, expWeight 1 (remCoeff N β) g σ * (∑ ρ, remCoeff N 1 σ ρ * remCoeff N β σ ρ)
          - ∑ σ, ∑ τ, expWeight 1 (remCoeff N β) g σ * expWeight 1 (remCoeff N β) g τ
              * (∑ ρ, remCoeff N 1 σ ρ * remCoeff N β τ ρ))
          = β * (N / 2) * (1 - ∑ σ, canonical (remEnergy N g) β σ ^ 2) := by
      intro g
      simp only [sum_remCoeff_mul_remCoeff, expWeight_remCoeff, one_mul, ite_true, mul_ite,
        mul_zero, sum_ite_eq, mem_univ, ← sum_mul, sum_canonical, pow_two]
      ring
    have h' := (h.div_const (N : ℝ)).deriv
    rw [← e] at h'
    simp only [h', hpt]
    rw [integral_const_mul, integral_sub (integrable_const 1) (integrable_sum_canonical_sq_rem N β),
      integral_const, probReal_univ, one_smul]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
  rw [hd]
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.SpinGlasses
