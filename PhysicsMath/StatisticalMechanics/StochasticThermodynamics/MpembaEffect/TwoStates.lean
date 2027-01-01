module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MpembaEffect.Distance

/-!
# Two states never show the Mpemba effect

A system with two states has a single mode of relaxation. Every solution of the master equation
approaches the stationary distribution along the same line, `p(t) - π = e^{-(r₀₁+r₁₀)t}
(p(0) - π)`, so the order of the distances of two systems from equilibrium is preserved at all
times.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`) with
rates that do not depend on time.

## Main results
- `sub_eq_exp_mul_of_two_states`
- `sqDistance_lt_of_two_states`, `sum_abs_sub_lt_of_two_states`

## References
- Z. Lu, O. Raz, *Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse*,
  Proc. Natl. Acad. Sci. USA **114**, 5083 (2017)
-/

@[expose] public section

open Set
open Real (exp exp_pos exp_zero exp_add exp_neg)

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

variable {r : Fin 2 → Fin 2 → ℝ} {π : Fin 2 → ℝ} {p q : ℝ → Fin 2 → ℝ} {t : ℝ}

/-- **One mode only**: the deviation from a stationary distribution decays as a whole. -/
theorem sub_eq_exp_mul_of_two_states (hπ : IsStationaryDistribution r π) (hsum : ∑ i, π i = 1)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h1 : ∑ i, p 0 i = 1) (ht : 0 ≤ t)
    (i : Fin 2) : p t i - π i = exp (-((r 0 1 + r 1 0) * t)) * (p 0 i - π i) := by
  set k : ℝ := r 0 1 + r 1 0 with hk
  rw [Fin.sum_univ_two] at hsum h1
  have hmass : ∀ s, 0 ≤ s → p s 0 + p s 1 = 1 := fun s hs => by
    have h := sum_eq_of_solves (r := fun _ => r) (τ := s)
      (fun u hu j => (hp u hu.1 j).mono Icc_subset_Ici_self) s ⟨hs, le_rfl⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h1] at h
    exact h
  have hstat : π 1 * r 1 0 = π 0 * r 0 1 := by
    have h := hπ 0
    simpa [masterRHS, flux, Fin.sum_univ_two, sub_eq_zero] using h
  set y : ℝ → ℝ := fun s => (p s 0 - π 0) * exp (k * s) with hy
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y 0 (Ici 0) s := fun s hs => by
    have h0 := (hp s hs 0).sub_const (π 0)
    have he : HasDerivWithinAt (fun u => exp (k * u)) (exp (k * s) * k) (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp.hasDerivWithinAt
    refine (h0.mul he).congr_deriv ?_
    have e : masterRHS r (p s) 0 = p s 1 * r 1 0 - p s 0 * r 0 1 := by
      simp [masterRHS, flux, Fin.sum_univ_two]
    have e1 : p s 1 = 1 - p s 0 := by linarith [hmass s hs]
    have e2 : π 1 = 1 - π 0 := by linarith
    rw [e2] at hstat
    rw [e, e1, hk]
    linear_combination exp ((r 0 1 + r 1 0) * s) * hstat
  have hc : y t = y 0 :=
    constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  simp only [hy, mul_zero, exp_zero, mul_one] at hc
  have h0 : p t 0 - π 0 = exp (-(k * t)) * (p 0 0 - π 0) := by
    rw [← hc, mul_comm (exp (-(k * t))), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have e : ∀ s, 0 ≤ s → p s 1 - π 1 = -(p s 0 - π 0) := fun s hs => by
    linarith [hmass s hs]
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one]
    rw [e t ht, e 0 le_rfl, h0, mul_neg]

/-- **The order of the squared distances is preserved** by a system with two states. -/
theorem sqDistance_lt_of_two_states (hπ : IsStationaryDistribution r π) (hsum : ∑ i, π i = 1)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => r) q (Ici 0))
    (hp1 : ∑ i, p 0 i = 1) (hq1 : ∑ i, q 0 i = 1)
    (h : sqDistance π (p 0) < sqDistance π (q 0)) (ht : 0 ≤ t) :
    sqDistance π (p t) < sqDistance π (q t) := by
  have e : ∀ u : ℝ → Fin 2 → ℝ, SolvesMasterEquation (fun _ => r) u (Ici 0) → ∑ i, u 0 i = 1 →
      sqDistance π (u t) = exp (-((r 0 1 + r 1 0) * t)) ^ 2 * sqDistance π (u 0) :=
    fun u hu hu1 => by
      simp only [sqDistance, Finset.mul_sum, sub_eq_exp_mul_of_two_states hπ hsum hu hu1 ht]
      exact Finset.sum_congr rfl fun i _ => by ring
  rw [e p hp hp1, e q hq hq1]
  exact mul_lt_mul_of_pos_left h (pow_pos (exp_pos _) 2)

/-- The same for the distance `∑ |p i - π i|`. -/
theorem sum_abs_sub_lt_of_two_states (hπ : IsStationaryDistribution r π) (hsum : ∑ i, π i = 1)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => r) q (Ici 0))
    (hp1 : ∑ i, p 0 i = 1) (hq1 : ∑ i, q 0 i = 1)
    (h : ∑ i, |p 0 i - π i| < ∑ i, |q 0 i - π i|) (ht : 0 ≤ t) :
    ∑ i, |p t i - π i| < ∑ i, |q t i - π i| := by
  have e : ∀ u : ℝ → Fin 2 → ℝ, SolvesMasterEquation (fun _ => r) u (Ici 0) → ∑ i, u 0 i = 1 →
      ∑ i, |u t i - π i| = exp (-((r 0 1 + r 1 0) * t)) * ∑ i, |u 0 i - π i| :=
    fun u hu hu1 => by
      simp only [Finset.mul_sum, sub_eq_exp_mul_of_two_states hπ hsum hu hu1 ht, abs_mul,
        Real.abs_exp]
  rw [e p hp hp1, e q hq hq1]
  exact mul_lt_mul_of_pos_left h (exp_pos _)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
