module

public import PhysicsMath.Mathematics.ReversibleChains
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Relaxation from a conditioned equilibrium

A Markov chain with constant rates that are reversible with respect to the distribution `π` is
started in equilibrium conditioned on a set `B` of microstates. If the indicator of `B` has a small
Dirichlet form, the excess probability of `B` is forgotten slowly: it stays above
`(1 - π(B)) e^{-γt}`, where `γ` bounds the ratio of the Dirichlet form of the indicator to its
variance.

## Physical assumptions
The master equation (`Postulates.lean`) with detailed balance with respect to `π`.

## Main results
- `hasDerivWithinAt_div_sub_one`: the density relative to equilibrium solves `u' = L u`
- `le_sum_of_solves_conditioned`: the excess probability of `B` decays no faster than `e^{-γt}`

## References
- D. Aldous, J. A. Fill, *Reversible Markov chains and random walks on graphs*, Ch. 3 (2002)
-/

@[expose] public section

open Finset Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π : ι → ℝ}
  {p : ℝ → ι → ℝ} {s : Set ℝ}

/-- **With detailed balance the density relative to equilibrium evolves with the generator**:
`u = p / π - 1` solves `u' = L u`. -/
theorem hasDerivWithinAt_div_sub_one (hπ : ∀ i, π i ≠ 0)
    (hrev : ∀ i j, π i * r i j = π j * r j i)
    (hp : SolvesMasterEquation (fun _ => r) p s) {t : ℝ} (ht : t ∈ s) (i : ι) :
    HasDerivWithinAt (fun v => p v i / π i - 1)
      (chainGenerator r (fun j => p t j / π j - 1) i) s t := by
  refine (((hp t ht i).div_const _).sub_const 1).congr_deriv ?_
  rw [div_eq_iff (hπ i), masterRHS, chainGenerator, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rcases eq_or_ne i j with rfl | h
  · simp [flux]
  · beta_reduce
    rw [flux, flux, ite_eq_right h.symm, ite_eq_right h]
    have h1 := hπ i
    have h2 := hπ j
    have hr : r j i = π i * r i j / π j := by
      rw [eq_div_iff h2, mul_comm, hrev]
    rw [hr]
    field_simp
    ring

/-- **A set with a small Dirichlet form is left slowly**: started in equilibrium conditioned on
`B`, the probability of `B` exceeds its equilibrium value `π(B)` at least by
`(1 - π(B)) e^{-γt}`, if the Dirichlet form of the indicator of `B` is at most `γ` times its
variance `π(B) (1 - π(B))`. -/
theorem le_sum_of_solves_conditioned (hπ : ∀ i, 0 < π i) (h1 : ∑ i, π i = 1)
    (hrev : ∀ i j, π i * r i j = π j * r j i)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) {B : Finset ι}
    (h0 : ∀ i, p 0 i = if i ∈ B then π i / ∑ j ∈ B, π j else 0)
    (hvar : 0 < weightedVariance π (fun i => if i ∈ B then 1 else 0)) {γ : ℝ}
    (hD : chainDirichletForm r π (fun i => if i ∈ B then 1 else 0)
      ≤ γ * weightedVariance π (fun i => if i ∈ B then 1 else 0))
    {t : ℝ} (ht : 0 ≤ t) :
    (1 - ∑ i ∈ B, π i) * Real.exp (-γ * t) ≤ (∑ i ∈ B, p t i) - ∑ i ∈ B, π i := by
  set P := ∑ i ∈ B, π i with hP
  have hvarP : weightedVariance π (fun i => if i ∈ B then (1 : ℝ) else 0) = P * (1 - P) :=
    weightedVariance_indicator h1 B
  have hP0 : 0 < P := by
    refine (sum_nonneg fun i _ => (hπ i).le).lt_of_ne fun h => ?_
    rw [hvarP, hP, ← h, zero_mul] at hvar
    exact lt_irrefl 0 hvar
  have hP1 : 0 < 1 - P := pos_of_mul_pos_right (hvarP ▸ hvar) hP0.le
  set u : ℝ → ι → ℝ := fun v i => p v i / π i - 1 with hu
  have hsol : ∀ v, 0 ≤ v → ∀ i, HasDerivWithinAt (fun w => u w i)
      (chainGenerator r (u v) i) (Ici 0) v := fun v hv i =>
    hasDerivWithinAt_div_sub_one (fun j => (hπ j).ne') hrev hp hv i
  have hu0 : ∀ i, u 0 i = (if i ∈ B then (1 : ℝ) else 0) / P - 1 := fun i => by
    have := (hπ i).ne'
    simp only [hu, h0]
    split_ifs
    · field_simp
    · simp
  have hmean : weightedMean π (fun i => if i ∈ B then (1 : ℝ) else 0) = P := by
    simp [weightedMean, hP]
  have hg : ∑ i, π i * u 0 i * u 0 i = (1 - P) / P := by
    have h : ∑ i, π i * u 0 i * u 0 i
        = weightedVariance π (fun i => if i ∈ B then (1 : ℝ) else 0) / P ^ 2 := by
      rw [weightedVariance, hmean, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [hu0]
      field_simp
    rw [h, hvarP]
    field_simp
  have hDu : chainDirichletForm r π (u 0)
      = chainDirichletForm r π (fun i => if i ∈ B then (1 : ℝ) else 0) / P ^ 2 := by
    rw [chainDirichletForm, chainDirichletForm, div_right_comm]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hu0, hu0]
    ring
  have hratio : chainDirichletForm r π (u 0) / (∑ i, π i * u 0 i * u 0 i) ≤ γ := by
    rw [hg, hDu, div_le_iff₀ (div_pos hP1 hP0), div_le_iff₀ (by positivity)]
    refine hD.trans_eq ?_
    rw [hvarP]
    field_simp
  have hcorr := exp_mul_le_correlation hrev hsol (fun i => (hπ i).le)
    (hg ▸ div_pos hP1 hP0) ht
  have hsum : ∑ i, p t i = 1 := by
    have hp' : SolvesMasterEquation (fun _ => r) p (Icc 0 t) := fun v hv i =>
      (hp v hv.1 i).mono Icc_subset_Ici_self
    rw [sum_eq_of_solves hp' t ⟨ht, le_rfl⟩]
    simp only [h0, sum_ite_mem, Finset.univ_inter]
    rw [← sum_div, ← hP, div_self hP0.ne']
  have hrhs : ∑ i, π i * u 0 i * u t i = (∑ i ∈ B, p t i) / P - 1 := by
    have h : ∀ i, π i * u 0 i * u t i
        = (if i ∈ B then p t i else 0) / P - (if i ∈ B then π i else 0) / P
          - p t i + π i := fun i => by
      have := (hπ i).ne'
      rw [hu0]
      simp only [hu]
      split_ifs <;> field_simp <;> ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_ite_mem, Finset.univ_inter]
    rw [← hP, hsum, h1, div_self hP0.ne']
    ring
  rw [hg, hrhs] at hcorr
  have hexp : Real.exp (-γ * t)
      ≤ Real.exp (-(chainDirichletForm r π (u 0) / ((1 - P) / P)) * t) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hg ▸ hratio)) ht
  have h := (mul_le_mul_of_nonneg_left hexp (div_pos hP1 hP0).le).trans hcorr
  have h' := mul_le_mul_of_nonneg_right h hP0.le
  have e1 : (1 - P) / P * Real.exp (-γ * t) * P = (1 - P) * Real.exp (-γ * t) := by
    field_simp
  have e2 : ((∑ i ∈ B, p t i) / P - 1) * P = (∑ i ∈ B, p t i) - P := by
    field_simp
  rwa [e1, e2] at h'

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
