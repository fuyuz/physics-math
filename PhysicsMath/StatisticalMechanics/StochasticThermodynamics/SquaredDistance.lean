module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.ReversibleChains
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The squared distance to equilibrium

For rates with a stationary distribution `π` without zeros, the distance
`V = ∑ i, (p i - π i)² / π i` of a solution of the master equation changes at the rate
`dV/dt = -2 D(p/π - 1)`, where `D` is the Dirichlet form of the chain. The identity holds at every
time, also for rates that depend on time, if `π` does not.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). Detailed
balance is a hypothesis of `masterRHS_eq_mul_chainGenerator` only.

## Main definitions
- `sqDistance`

## Main results
- `masterRHS_eq_mul_chainGenerator`: `p' i = π i (L (p/π)) i`
- `hasDerivWithinAt_sqDistance`

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π p : ι → ℝ}

/-- The squared distance `∑ i, (p i - π i)² / π i` of `p` from `π`. It has this meaning only for
positive weights `π`. -/
noncomputable def sqDistance (π p : ι → ℝ) : ℝ := ∑ i, (p i - π i) ^ 2 / π i

omit [DecidableEq ι] in
/-- The squared distance is nonnegative. -/
theorem sqDistance_nonneg (hπ : ∀ i, 0 < π i) (p : ι → ℝ) : 0 ≤ sqDistance π p :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hπ i).le

omit [DecidableEq ι] in
/-- The squared distance vanishes only at `π`. -/
theorem sqDistance_eq_zero_iff (hπ : ∀ i, 0 < π i) : sqDistance π p = 0 ↔ p = π := by
  rw [sqDistance, Finset.sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (sq_nonneg _) (hπ i).le,
    funext_iff]
  simp [(hπ _).ne', sub_eq_zero]

/-- **The master equation in detailed balance**: `p' i = π i (L g) i` for `g = p/π - 1`, where `L`
is the generator of the chain. -/
theorem masterRHS_eq_mul_chainGenerator (hπ : ∀ i, π i ≠ 0)
    (hrev : ∀ i j, π i * r i j = π j * r j i) (p : ι → ℝ) (i : ι) :
    masterRHS r p i = π i * chainGenerator r (fun j => p j / π j - 1) i := by
  rw [masterRHS, chainGenerator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold flux
  rcases eq_or_ne j i with rfl | h
  · simp
  have h1 : π i * r i j * (p j / π j) = p j * r j i := by
    rw [hrev]
    field_simp [hπ j]
  have h2 : π i * r i j * (p i / π i) = p i * r i j := by field_simp [hπ i]
  rw [ite_eq_right h, ite_eq_right h.symm, ← h1, ← h2]
  ring

/-- The change of `∑ w² / π` for stationary `π`, in terms of the ratios `g = w/π`. -/
private theorem sum_mul_masterRHS (hπ : ∀ i, π i ≠ 0) (hst : IsStationaryDistribution r π)
    (w : ι → ℝ) : ∑ i, 2 * w i * masterRHS r w i / π i
      = -2 * chainDirichletForm r π (fun i => w i / π i) := by
  set g : ι → ℝ := fun i => w i / π i with hg
  have hflux : ∀ i j, flux r w i j = flux r π i j * g i := fun i j => by
    unfold flux
    split_ifs
    · rw [zero_mul]
    · rw [hg]
      field_simp [hπ i]
  have h1 : ∑ i, 2 * w i * masterRHS r w i / π i
      = ∑ i, ∑ j, flux r π i j * (2 * g i * (g j - g i)) := by
    have h : ∀ i, 2 * w i * masterRHS r w i / π i
        = ∑ j, (flux r π j i * (2 * g i * g j) - flux r π i j * (2 * g i * g i)) := fun i => by
      rw [masterRHS, show 2 * w i * (∑ j, (flux r w j i - flux r w i j)) / π i
        = 2 * g i * ∑ j, (flux r w j i - flux r w i j) by rw [hg]; ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hflux, hflux]; ring
    simp only [h, Finset.sum_sub_distrib]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, flux r π i j * (g j ^ 2 - g i ^ 2) = 0 := by
    have h : ∑ i, ∑ j, flux r π i j * (g j ^ 2 - g i ^ 2)
        = ∑ j, g j ^ 2 * masterRHS r π j := by
      simp only [masterRHS, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h]
    exact Finset.sum_eq_zero fun j _ => by rw [hst j, mul_zero]
  have h3 : ∑ i, ∑ j, flux r π i j * (2 * g i * (g j - g i))
      = (∑ i, ∑ j, flux r π i j * (g j ^ 2 - g i ^ 2))
        - ∑ i, ∑ j, flux r π i j * (g i - g j) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hg]; ring
  rw [h1, h3, h2, zero_sub, chainDirichletForm, neg_mul, mul_div_cancel₀ _ two_ne_zero, neg_inj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold flux
  split_ifs with h
  · simp [h]
  · ring

/-- **`dV/dt = -2 D`**: the change of the squared distance from a stationary distribution is given
by the Dirichlet form of `p/π - 1`. Detailed balance is not needed. -/
theorem hasDerivWithinAt_sqDistance (hπ : ∀ i, π i ≠ 0) (hst : IsStationaryDistribution r π)
    {p : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hp : ∀ i, HasDerivWithinAt (fun u => p u i) (masterRHS r (p t) i) s t) :
    HasDerivWithinAt (fun u => sqDistance π (p u))
      (-2 * chainDirichletForm r π (fun j => p t j / π j - 1)) s t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hp i).sub_const (π i)).fun_pow 2).div_const (π i)
  refine h.congr_deriv ?_
  have e : (fun j => p t j / π j - 1) = fun j => (p t j - π j) / π j := funext fun j => by
    rw [sub_div, div_self (hπ j)]
  rw [e, ← sum_mul_masterRHS hπ hst]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : masterRHS r (fun j => p t j - π j) i = masterRHS r (p t) i := by
    rw [masterRHS_sub, hst i, sub_zero]
  rw [hm]
  norm_num

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
