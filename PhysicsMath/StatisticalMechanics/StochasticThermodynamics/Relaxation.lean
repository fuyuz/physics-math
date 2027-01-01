module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.SquaredDistance
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty
public import PhysicsMath.Mathematics.FiniteChainPoincare

/-!
# Solutions of the master equation approach the stationary distribution

For irreducible rates that do not depend on time, every solution of total probability `1` of the
master equation converges to the stationary distribution `π`. Detailed balance is not needed:
`V = ∑ i, (p i - π i)² / π i` satisfies `dV/dt = -∑ i j, π i r i j (w i - w j)²` with
`w = (p - π)/π`. `QuantumMechanics/OpenSystems/Populations.lean` uses this for the populations of an
open quantum system.

## Main results
- `tendsto_of_solvesMasterEquation`

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. 48, 571 (1976)
- H. Spohn, *Entropy production for quantum dynamical semigroups*, J. Math. Phys. 19, 1227 (1978),
  for the decrease of the relative entropy
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π : ι → ℝ}

omit [DecidableEq ι] in
/-- There is a smallest rate of relaxation: Poincaré's inequality for the ratios `w / π`. -/
private theorem exists_le_chainDirichletForm (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hpos : ∀ i, 0 < π i) : ∃ m > 0, ∀ w : ι → ℝ, ∑ i, w i = 0 →
      m * ∑ i, w i ^ 2 / π i ≤ 2 * chainDirichletForm r π (fun i => w i / π i) := by
  obtain ⟨γ, hγ, h⟩ := exists_poincare_of_connected hpos hr hirr
  refine ⟨2 * γ, mul_pos two_pos hγ, fun w hsum => ?_⟩
  have hmean : ∑ i, π i * (w i / π i) = 0 := by
    simp only [fun i => mul_div_cancel₀ (w i) (hpos i).ne', hsum]
  have hV : ∑ i, π i * (w i / π i) ^ 2 = ∑ i, w i ^ 2 / π i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos i).ne'
    field_simp
  have hle := h _ hmean
  rw [hV] at hle
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hle zero_le_two

/-- **Every solution of the master equation with irreducible rates approaches the stationary
distribution.** -/
theorem tendsto_of_solvesMasterEquation (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) {p : ℝ → ι → ℝ}
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h1 : ∑ i, p 0 i = 1) (i : ι) :
    Tendsto (fun t => p t i) atTop (𝓝 (π i)) := by
  have hpos := pos_of_stationary hr hirr hd hπ
  set w : ℝ → ι → ℝ := fun t i => p t i - π i with hw
  have hwd : ∀ t ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun u => w u i) (masterRHS r (w t) i) (Ici 0) t := fun t ht i => by
    refine ((hp t ht i).sub_const (π i)).congr_deriv ?_
    rw [hw, masterRHS_sub, hπ i, sub_zero]
  have hsum : ∀ t ∈ Ici (0 : ℝ), ∑ i, w t i = 0 := fun t ht => by
    have hmass : ∑ i, p t i = ∑ i, p 0 i :=
      sum_eq_of_solves (r := fun _ => r) (τ := t) (fun s hs i =>
        (hp s hs.1 i).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩
    simp only [hw, Finset.sum_sub_distrib, hmass, h1, hd.sum_eq_one, sub_self]
  obtain ⟨m, hm, hle⟩ := exists_le_chainDirichletForm hr hirr hpos
  set V : ℝ → ℝ := fun t => sqDistance π (p t) with hV
  set g : ℝ → ℝ := fun t => V t * Real.exp (m * t) with hg
  have hgd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g
      ((-(2 * chainDirichletForm r π (fun i => w t i / π i)) + m * V t) * Real.exp (m * t))
      (Ici 0) t := fun t ht => by
    have hVd : HasDerivWithinAt V (-(2 * chainDirichletForm r π (fun i => w t i / π i)))
        (Ici 0) t := by
      have e : (fun i => p t i / π i - 1) = fun i => w t i / π i := by
        funext i
        rw [hw, sub_div, div_self (hpos i).ne']
      rw [← neg_mul, ← e]
      exact hasDerivWithinAt_sqDistance (fun i => (hpos i).ne') hπ (hp t ht)
    have he : HasDerivWithinAt (fun t => Real.exp (m * t)) (Real.exp (m * t) * m) (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul m).exp.hasDerivWithinAt
    refine (hVd.mul he).congr_deriv ?_
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hgd t ht).continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).mono interior_subset)
      fun t ht => ?_
    have h := hle (w t) (hsum t (interior_subset ht))
    exact mul_nonpos_of_nonpos_of_nonneg
      (by simp only [hV, sqDistance, hw] at h ⊢; linarith) (Real.exp_pos _).le
  have hbound : ∀ t, 0 ≤ t → w t i ^ 2 ≤ π i * (g 0 * Real.exp (-(m * t))) := fun t ht => by
    have h2 : w t i ^ 2 / π i ≤ V t :=
      Finset.single_le_sum (f := fun j => w t j ^ 2 / π j)
        (fun j _ => div_nonneg (sq_nonneg _) (hpos j).le) (Finset.mem_univ i)
    have h3 : V t ≤ g 0 * Real.exp (-(m * t)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact hanti (mem_Ici.mpr le_rfl) ht ht
    rw [mul_comm, ← div_le_iff₀ (hpos i)]
    exact h2.trans h3
  have hlim : Tendsto (fun t => π i * (g 0 * Real.exp (-(m * t)))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)
    simpa [Function.comp_def] using (h.const_mul (g 0)).const_mul (π i)
  have hsq : Tendsto (fun t => w t i ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩) hlim
  have habs : Tendsto (fun t => w t i) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    have h := hsq.sqrt
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  simpa [hw] using habs.add_const (π i)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
