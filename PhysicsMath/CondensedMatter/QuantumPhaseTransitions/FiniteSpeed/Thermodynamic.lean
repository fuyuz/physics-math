module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.FiniteSpeed.Modes
public import PhysicsMath.Mathematics.MidpointSum
public import PhysicsMath.Mathematics.SineSquaredLaplace

/-!
# Long rings and slow ramps: the law of Kibble and Zurek

The density of defects of `Density.lean`, `N⁻¹ ∑_q p_q`, tends for `N → ∞` to
`n(τ) = π⁻¹ ∫_0^π e^(-2πJτ sin² q / ħ) dq`, and `√τ n(τ) → π⁻¹ √(ħ / (2J))` for `τ → ∞`: each of
the two critical points `h = ±J`, whose modes are at `q = 0` and `q = π`, contributes
`(2π)⁻¹ √(ħ/(2Jτ))`. The number of defects decreases only like `τ^(-1/2)`, the power of Kibble's
and Zurek's argument for the exponents `ν = z = 1`: an infinite system does not pass adiabatically
through a critical point, however slow the change is. In a finite ring with an even number of spins
all spins follow the field if `τ ≫ N² ħ / J`. With an odd number they cannot: the momentum `π` has
no coupling, and the density of defects is at least `1/N`.

## Physical assumptions
Those of `Density.lean`.

## Main definitions
- `defectDensity ħ J τ`: `n(τ)`

## Main results
- `tendsto_mean_rampProbability`: the limit of the long ring
- `tendsto_sqrt_mul_defectDensity`: **the law `τ^(-1/2)`**
- `tendsto_sqrt_mul_critical_point`: the contribution of one critical point
- `mean_rampProbability_le`, `inv_le_mean_rampProbability`: finite rings

## Not covered
Scaling of other quantities (correlations, excess energy), other universality classes, nonlinear
ramps, disorder.

## References
- T. W. B. Kibble, *Topology of cosmic domains and strings*, J. Phys. A 9, 1387 (1976)
- W. H. Zurek, *Cosmological experiments in superfluid helium?*, Nature 317, 505 (1985)
- W. H. Zurek, U. Dorner, P. Zoller, *Dynamics of a Quantum Phase Transition*, Phys. Rev. Lett.
  95, 105701 (2005)
- J. Dziarmaga, *Dynamics of a Quantum Phase Transition: Exact Solution of the Quantum Ising
  Model*, Phys. Rev. Lett. 95, 245701 (2005)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Finset Real Filter MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.IsingModel
open scoped Topology

variable {ħ J τ : ℝ}

/-- The density of defects of the infinite chain, `n(τ) = π⁻¹ ∫_0^π p_q dq`. -/
noncomputable def defectDensity (ħ J τ : ℝ) : ℝ :=
  π⁻¹ * ∫ q in (0 : ℝ)..π, rampProbability ħ J τ q

private theorem rampProbability_eq (ħ J τ q : ℝ) :
    rampProbability ħ J τ q = exp (-(2 * π * J * τ / ħ * sin q ^ 2)) := by
  rw [rampProbability]
  congr 1
  ring

private theorem defectDensity_eq (ħ J τ : ℝ) :
    defectDensity ħ J τ
      = π⁻¹ * (2 * ∫ q in (0 : ℝ)..(π / 2), exp (-(2 * π * J * τ / ħ * sin q ^ 2))) := by
  simp only [defectDensity, rampProbability_eq, integral_exp_neg_sin_sq_zero_pi]

/-- **The long ring**: the mean over the momenta tends to the integral `n(τ)`. -/
theorem tendsto_mean_rampProbability (ħ J τ : ℝ) :
    Tendsto (fun N : ℕ => (∑ k : Fin N, rampProbability ħ J τ (closingMomentum 1 N k)) / N) atTop
      (𝓝 (defectDensity ħ J τ)) := by
  set f : ℝ → ℝ := fun q => exp (-(2 * π * J * τ / ħ * sin q ^ 2)) with hf
  have h := tendsto_midpointSum (f := fun x => f (2 * π * x)) (by fun_prop)
  have hint : ∫ x in (0 : ℝ)..1, f (2 * π * x) = defectDensity ħ J τ := by
    have hper : ∫ q in π..(2 * π), f q = ∫ q in (0 : ℝ)..π, f q := by
      have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π) f π
      rw [zero_add, ← two_mul] at h
      rw [← h]
      simp only [hf, sin_add_pi, neg_sq]
    have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
      (by fun_prop : Continuous f).intervalIntegrable a b
    rw [intervalIntegral.integral_comp_mul_left _ two_pi_pos.ne', mul_zero, mul_one,
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 π) (hi π _), hper, defectDensity]
    simp only [rampProbability_eq, ← hf, smul_eq_mul]
    field_simp
    ring
  rw [hint] at h
  refine h.congr fun N => ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have e : 2 * π * ((2 * (k : ℝ) + 1) / (2 * N)) = closingMomentum 1 N k := by
    rw [closingMomentum, Nat.cast_one]
    ring
  rw [e, rampProbability_eq]

/-- **The contribution of one critical point**: the momenta near `q = 0` give
`(2π)⁻¹ √(ħ/(2Jτ))`. -/
theorem tendsto_sqrt_mul_critical_point (hħ : 0 < ħ) (hJ : 0 < J) :
    Tendsto (fun τ => √τ * (π⁻¹ * ∫ q in (0 : ℝ)..(π / 2), rampProbability ħ J τ q)) atTop
      (𝓝 ((2 * π)⁻¹ * √(ħ / (2 * J)))) := by
  have hc : 0 < 2 * π * J / ħ := div_pos (mul_pos two_pi_pos hJ) hħ
  have h := (tendsto_sqrt_mul_integral_exp_neg_sin_sq.comp
    (tendsto_id.const_mul_atTop hc)).const_mul (π⁻¹ * (√(2 * π * J / ħ))⁻¹)
  have hv : π⁻¹ * (√(2 * π * J / ħ))⁻¹ * (√π / 2) = (2 * π)⁻¹ * √(ħ / (2 * J)) := by
    have e : √(ħ / (2 * J)) = (√(2 * π * J / ħ))⁻¹ * √π := by
      rw [← sqrt_inv, ← sqrt_mul (inv_nonneg.2 hc.le)]
      congr 1
      field_simp
    rw [e, mul_inv]
    ring
  rw [hv] at h
  refine h.congr fun τ => ?_
  have e : 2 * π * J / ħ * τ = 2 * π * J * τ / ħ := by ring
  simp only [Function.comp_apply, id_eq, rampProbability_eq]
  rw [sqrt_mul hc.le, e]
  have h0 : √(2 * π * J / ħ) ≠ 0 := (sqrt_pos.2 hc).ne'
  field_simp

/-- **The law of Kibble and Zurek** (Dziarmaga): `√τ n(τ) → π⁻¹ √(ħ/(2J))`. -/
theorem tendsto_sqrt_mul_defectDensity (hħ : 0 < ħ) (hJ : 0 < J) :
    Tendsto (fun τ => √τ * defectDensity ħ J τ) atTop (𝓝 (π⁻¹ * √(ħ / (2 * J)))) := by
  have h := (tendsto_sqrt_mul_critical_point hħ hJ).const_mul 2
  have hv : 2 * ((2 * π)⁻¹ * √(ħ / (2 * J))) = π⁻¹ * √(ħ / (2 * J)) := by
    rw [mul_inv]
    ring
  rw [hv] at h
  refine h.congr fun τ => ?_
  rw [defectDensity_eq]
  simp only [rampProbability_eq]
  ring

/-- The momenta of an even ring stay away from `0` and `π` by `π/N`. -/
private theorem two_div_le_abs_sin {N : ℕ} [NeZero N] (hN : Even N) (k : Fin N) :
    2 / (N : ℝ) ≤ |sin (closingMomentum 1 N k)| := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨m, hm⟩ := hN
  have hN2 : (2 : ℝ) ≤ N := by
    have : 2 ≤ N := by have := NeZero.pos N; omega
    exact_mod_cast this
  have hbase : ∀ x : ℝ, π / N ≤ x → x ≤ π - π / N → 2 / (N : ℝ) ≤ sin x := by
    intro x h1 h2
    have hπN : 0 ≤ π / N := by positivity
    have hπ2 : π / N ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos hN2
    have hj : 2 / (N : ℝ) ≤ sin (π / N) := by
      refine le_of_eq_of_le ?_ (mul_le_sin hπN hπ2)
      field_simp
    have hmono : ∀ y, π / N ≤ y → y ≤ π / 2 → sin (π / N) ≤ sin y := fun y hy1 hy2 =>
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hy2 hy1
    refine hj.trans ?_
    rcases le_total x (π / 2) with hx | hx
    · exact hmono x h1 hx
    · rw [← sin_pi_sub x]
      exact hmono _ (by linarith) (by linarith)
  have hk := k.isLt
  have hπ : ∀ n : ℕ, (n : ℝ) * (π / N) = n * π / N := fun n => by ring
  rw [closingMomentum, Nat.cast_one]
  set q := (2 * (k : ℝ) + 1) * π / N with hq
  have hq' : q = ((2 * (k : ℕ) + 1 : ℕ) : ℝ) * (π / N) := by
    rw [hq]
    push_cast
    ring
  have hπN : 0 ≤ π / (N : ℝ) := by positivity
  have hNπ : (N : ℝ) * (π / N) = π := mul_div_cancel₀ _ hN0.ne'
  have h1 : π / N ≤ q := by
    rw [hq']
    exact le_mul_of_one_le_left hπN (by exact_mod_cast Nat.le_add_left 1 _)
  rcases lt_or_gt_of_ne (show 2 * (k : ℕ) + 1 ≠ N by omega) with h | h
  · have h2 : q ≤ π - π / N := by
      have e : ((2 * (k : ℕ) + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right e hπN
      rw [hq']
      linarith
    exact (hbase q h1 h2).trans (le_abs_self _)
  · have h2 : π / N ≤ q - π := by
      have e : (N : ℝ) + 1 ≤ ((2 * (k : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right e hπN
      rw [hq']
      linarith
    have h3 : q - π ≤ π - π / N := by
      have e : ((2 * (k : ℕ) + 1 : ℕ) : ℝ) + 1 ≤ 2 * N := by
        exact_mod_cast (show 2 * (k : ℕ) + 1 + 1 ≤ 2 * N by omega)
      have := mul_le_mul_of_nonneg_right e hπN
      rw [hq']
      linarith
    have h4 := hbase _ h2 h3
    rw [sin_sub_pi] at h4
    exact h4.trans (neg_le_abs _)

/-- **In a finite ring** with an even number of spins all spins follow a slow ramp:
`N⁻¹ ∑_q p_q ≤ e^(-8πJτ/(ħN²))`. -/
theorem mean_rampProbability_le {N : ℕ} [NeZero N] (hN : Even N) (hħ : 0 < ħ) (hJ : 0 ≤ J)
    (hτ : 0 ≤ τ) :
    (∑ k : Fin N, rampProbability ħ J τ (closingMomentum 1 N k)) / N
      ≤ exp (-(8 * π * J * τ / (ħ * N ^ 2))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [div_le_iff₀ hN0, mul_comm]
  refine (sum_le_sum fun k _ => ?_).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [rampProbability_eq, exp_le_exp, neg_le_neg_iff]
  have h := pow_le_pow_left₀ (by positivity) (two_div_le_abs_sin hN k) 2
  rw [sq_abs] at h
  have hc : 0 ≤ 2 * π * J * τ / ħ := div_nonneg (by positivity) hħ.le
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h hc)
  field_simp
  ring

/-- **A ring with an odd number of spins** has at least one defect in the mean: the momentum `π`
is not coupled. -/
theorem inv_le_mean_rampProbability {N : ℕ} (hN : Odd N) (ħ J τ : ℝ) :
    (N : ℝ)⁻¹ ≤ (∑ k : Fin N, rampProbability ħ J τ (closingMomentum 1 N k)) / N := by
  obtain ⟨m, hm⟩ := hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : closingMomentum 1 N ⟨m, by omega⟩ = π := by
    have e : (2 * (m : ℝ) + 1) = N := by exact_mod_cast hm.symm
    rw [closingMomentum, Nat.cast_one, e, mul_div_cancel_left₀ _ hN0.ne']
  have h1 : rampProbability ħ J τ (closingMomentum 1 N ⟨m, by omega⟩) = 1 := by
    rw [hq, rampProbability_eq, sin_pi, zero_pow two_ne_zero, mul_zero, neg_zero, exp_zero]
  rw [inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ hN0.le
  rw [← h1]
  exact single_le_sum (f := fun k => rampProbability ħ J τ (closingMomentum 1 N k))
    (fun _ _ => (exp_pos _).le) (mem_univ _)

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
