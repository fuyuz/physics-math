module

public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Relaxation
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.TrapDistribution

/-!
# The trap model with finitely many traps does not age for ever

`M` traps with the depths `E_x`. From the trap `x` the system goes to each other trap `y` with the
rate `1/(M τ_x)`, `τ_x = τ₀ e^{E_x/T}`: it leaves at the rate `1/τ_x` and chooses a trap at random,
possibly the one it has just left, which changes nothing. The rates obey detailed balance for the
energies `-E_x`, so the Boltzmann weights `∝ τ_x` are stationary, and every solution of the master
equation tends to them.

The probability to stay from `t_w` to `t_w + t` is here `Π_M(t_w, t) = ∑_x p_x(t_w) e^{-t/τ_x}`.
**Convention**: a walker that returns to its trap at once counts as having left, so that the trap
`x` is left at the rate `1/τ_x`, as in the model with infinitely many traps (`Renewal.lean`), where
every jump leads to a new trap. For `t_w → ∞` it tends to a function of `t` alone: after a very
long time a finite system does not age, at any temperature.

## Physical assumptions (inputs that describe the system)
The depths `E_x` of finitely many traps and the rates above; a Markov jump process as in
`StochasticThermodynamics/Postulates.lean`. No property of the depths is used.

## Main definitions
- `trapRates τ₀ T E`, `equilibriumWeights τ₀ T E`, `finitePersistence τ₀ T E p t_w t`

## Main results
- `isLocalDetailedBalance_trapRates`, `isStationaryDistribution_equilibriumWeights`
- `tendsto_solution_equilibriumWeights`
- `tendsto_finitePersistence`
- `exists_solvesMasterEquation_trapRates`: the equations have a solution for every start

## Not covered
The times at which a large finite system still ages (shorter than the longest waiting time in any
of its traps).

## References
- J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, J. Phys. I France
  **2**, 1705 (1992)
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open StochasticThermodynamics Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {τ₀ T : ℝ} {E : ι → ℝ} {p : ℝ → ι → ℝ}

/-- The rates of the trap model: from `x` to every other trap with the rate `1/(M τ_x)`. -/
noncomputable def trapRates (τ₀ T : ℝ) (E : ι → ℝ) (x _y : ι) : ℝ :=
  (Fintype.card ι * meanTime τ₀ T (E x))⁻¹

/-- The Boltzmann weights `τ_x / ∑ τ_y`. -/
noncomputable def equilibriumWeights (τ₀ T : ℝ) (E : ι → ℝ) (x : ι) : ℝ :=
  meanTime τ₀ T (E x) / ∑ y, meanTime τ₀ T (E y)

/-- The probability `∑_x p_x(t_w) e^{-t/τ_x}` to stay from `t_w` to `t_w + t`. -/
noncomputable def finitePersistence (τ₀ T : ℝ) (E : ι → ℝ) (p : ℝ → ι → ℝ) (tw t : ℝ) : ℝ :=
  ∑ x, p tw x * Real.exp (-t / meanTime τ₀ T (E x))

omit [DecidableEq ι] in
private theorem card_pos' [Nonempty ι] : (0 : ℝ) < Fintype.card ι :=
  Nat.cast_pos.mpr Fintype.card_pos

omit [DecidableEq ι] in
theorem trapRates_pos [Nonempty ι] (hτ₀ : 0 < τ₀) (x y : ι) : 0 < trapRates τ₀ T E x y :=
  inv_pos.mpr (mul_pos card_pos' (meanTime_pos hτ₀ _ _))

omit [DecidableEq ι] in
theorem isRateMatrix_trapRates [Nonempty ι] (hτ₀ : 0 < τ₀) : IsRateMatrix (trapRates τ₀ T E) :=
  fun x y _ => (trapRates_pos hτ₀ x y).le

omit [DecidableEq ι] in
theorem isIrreducible_trapRates [Nonempty ι] (hτ₀ : 0 < τ₀) :
    IsIrreducible (trapRates τ₀ T E) := fun x y => by
  rcases eq_or_ne x y with rfl | h
  · exact .refl
  · exact .single ⟨h, trapRates_pos hτ₀ x y⟩

omit [DecidableEq ι] in
/-- **Detailed balance** for the energies `-E_x`: a trap of depth `E_x` has the energy `-E_x`. -/
theorem isLocalDetailedBalance_trapRates [Nonempty ι] (hτ₀ : 0 < τ₀) :
    IsLocalDetailedBalance T⁻¹ (fun x => -E x) (fun _ _ => 0) (trapRates τ₀ T E) := by
  intro x y _ _
  have hM : (Fintype.card ι : ℝ) ≠ 0 := card_pos'.ne'
  have h : trapRates τ₀ T E x y / trapRates τ₀ T E y x = Real.exp (E y / T - E x / T) := by
    have := hτ₀.ne'
    rw [trapRates, trapRates, inv_div_inv, meanTime, meanTime, Real.exp_sub]
    have := (Real.exp_pos (E x / T)).ne'
    field_simp
  rw [h, Real.log_exp]
  ring

omit [DecidableEq ι] in
/-- The Boltzmann weights form a probability distribution. -/
theorem isDistribution_equilibriumWeights [Nonempty ι] (hτ₀ : 0 < τ₀) :
    IsDistribution (equilibriumWeights τ₀ T E) := by
  have hZ : 0 < ∑ y, meanTime τ₀ T (E y) :=
    Finset.sum_pos (fun y _ => meanTime_pos hτ₀ _ _) Finset.univ_nonempty
  refine ⟨fun x => div_nonneg (meanTime_pos hτ₀ _ _).le hZ.le, ?_⟩
  simp only [equilibriumWeights, ← Finset.sum_div, div_self hZ.ne']

/-- **The Boltzmann weights are stationary.** -/
theorem isStationaryDistribution_equilibriumWeights [Nonempty ι] (hτ₀ : 0 < τ₀) :
    IsStationaryDistribution (trapRates τ₀ T E) (equilibriumWeights τ₀ T E) := by
  intro x
  refine Finset.sum_eq_zero fun y _ => sub_eq_zero.mpr ?_
  have h : ∀ z : ι, equilibriumWeights τ₀ T E z * (Fintype.card ι * meanTime τ₀ T (E z))⁻¹
      = (∑ y, meanTime τ₀ T (E y))⁻¹ * (Fintype.card ι : ℝ)⁻¹ := fun z => by
    have := (meanTime_pos hτ₀ T (E z)).ne'
    rw [equilibriumWeights, mul_inv]
    field_simp
  unfold flux trapRates
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [ite_eq_right hxy.symm, ite_eq_right hxy, h, h]

/-- The master equation of the trap model has a solution for every initial distribution. -/
theorem exists_solvesMasterEquation_trapRates (τ₀ T : ℝ) (E p₀ : ι → ℝ) :
    ∃ p : ℝ → ι → ℝ, p 0 = p₀ ∧ SolvesMasterEquation (fun _ => trapRates τ₀ T E) p univ :=
  exists_solution (r := fun _ => trapRates τ₀ T E) (fun _ _ => continuous_const) p₀

/-- **Every solution of the master equation tends to the Boltzmann weights.** -/
theorem tendsto_solution_equilibriumWeights [Nonempty ι] (hτ₀ : 0 < τ₀)
    (hp : SolvesMasterEquation (fun _ => trapRates τ₀ T E) p (Ici 0)) (h1 : ∑ x, p 0 x = 1)
    (x : ι) : Tendsto (fun t => p t x) atTop (𝓝 (equilibriumWeights τ₀ T E x)) :=
  tendsto_of_solvesMasterEquation (isRateMatrix_trapRates hτ₀) (isIrreducible_trapRates hτ₀)
    (isDistribution_equilibriumWeights hτ₀) (isStationaryDistribution_equilibriumWeights hτ₀)
    hp h1 x

/-- **A finite system does not age after a very long time**: for `t_w → ∞` the persistence tends
to a function of `t` alone. -/
theorem tendsto_finitePersistence [Nonempty ι] (hτ₀ : 0 < τ₀)
    (hp : SolvesMasterEquation (fun _ => trapRates τ₀ T E) p (Ici 0)) (h1 : ∑ x, p 0 x = 1)
    (t : ℝ) :
    Tendsto (fun tw => finitePersistence τ₀ T E p tw t) atTop
      (𝓝 (∑ x, equilibriumWeights τ₀ T E x * Real.exp (-t / meanTime τ₀ T (E x)))) :=
  tendsto_finsetSum _ fun x _ => (tendsto_solution_equilibriumWeights hτ₀ hp h1 x).mul_const _

end PhysicsMath.StatisticalMechanics.GlassyDynamics
