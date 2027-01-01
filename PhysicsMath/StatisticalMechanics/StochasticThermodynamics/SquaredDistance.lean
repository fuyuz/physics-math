module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.ReversibleChains
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The squared distance to equilibrium

For rates in detailed balance with positive weights `π`, the distance
`V = ∑ i, (p i - π i)² / π i` of a solution of the master equation changes at the rate
`dV/dt = -2 D(p/π)`, where `D` is the Dirichlet form of the chain. The identity holds at every
time, also for rates that depend on time, if `π` does not.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). Detailed
balance is a hypothesis on the rates.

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

/-- **`dV/dt = -2 D`**: the change of the squared distance is given by the Dirichlet form of
`p/π - 1`. -/
theorem hasDerivWithinAt_sqDistance (hπ : ∀ i, π i ≠ 0) (hrev : ∀ i j, π i * r i j = π j * r j i)
    {p : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hp : ∀ i, HasDerivWithinAt (fun u => p u i) (masterRHS r (p t) i) s t) :
    HasDerivWithinAt (fun u => sqDistance π (p u))
      (-2 * chainDirichletForm r π (fun j => p t j / π j - 1)) s t := by
  set g : ι → ℝ := fun j => p t j / π j - 1 with hg
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (((hp i).sub_const (π i)).fun_pow 2).div_const (π i)
  refine h.congr_deriv ?_
  have e : -2 * chainDirichletForm r π g = 2 * ∑ i, π i * g i * chainGenerator r g i := by
    rw [sum_mul_chainGenerator_self hrev]
    ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [masterRHS_eq_mul_chainGenerator hπ hrev]
  have := hπ i
  simp only [hg]
  field_simp
  norm_num
  ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
