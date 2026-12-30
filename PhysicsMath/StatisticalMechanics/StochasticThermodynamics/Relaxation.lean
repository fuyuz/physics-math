module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
- J. Schnakenberg, Rev. Mod. Phys. 48, 571 (1976)
- H. Spohn, J. Math. Phys. 19, 1227 (1978), for the decrease of the relative entropy
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π : ι → ℝ}

/-- The dissipation `∑ i j, π i r i j (w i / π i - w j / π j)²` of a deviation `w`. -/
private noncomputable def dissipation (r : ι → ι → ℝ) (π w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, flux r π i j * (w i / π i - w j / π j) ^ 2

/-- `d/dt ∑ w² / π = -dissipation`. -/
private theorem sum_mul_masterRHS (hπ : IsStationaryDistribution r π) (hpos : ∀ i, 0 < π i)
    (w : ι → ℝ) : ∑ i, 2 * w i * masterRHS r w i / π i = -dissipation r π w := by
  set g : ι → ℝ := fun i => w i / π i with hg
  have hflux : ∀ i j, flux r w i j = flux r π i j * g i := fun i j => by
    unfold flux
    split_ifs
    · rw [zero_mul]
    · rw [hg]
      field_simp [(hpos i).ne']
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
    exact Finset.sum_eq_zero fun j _ => by rw [hπ j, mul_zero]
  have h3 : ∑ i, ∑ j, flux r π i j * (2 * g i * (g j - g i))
      = (∑ i, ∑ j, flux r π i j * (g j ^ 2 - g i ^ 2)) - dissipation r π w := by
    rw [dissipation, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hg]; ring
  rw [h1, h3, h2, zero_sub]

/-- For irreducible rates, only `w = 0` has no dissipation among the `w` of total `0`. -/
private theorem dissipation_pos (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hpos : ∀ i, 0 < π i) {w : ι → ℝ} (hsum : ∑ i, w i = 0) (hw : w ≠ 0) :
    0 < dissipation r π w := by
  have hterm : ∀ i j, 0 ≤ flux r π i j * (w i / π i - w j / π j) ^ 2 := fun i j => by
    refine mul_nonneg ?_ (sq_nonneg _)
    unfold flux
    split_ifs with h
    exacts [le_rfl, mul_nonneg (hpos i).le (hr i j h)]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j)
    fun h0 => hw ?_
  have hjump : ∀ i j, i ≠ j → 0 < r i j → w i / π i = w j / π j := fun i j hij hrij => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hterm a b).mp h0.symm i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hterm i b).mp h1 j (Finset.mem_univ j)
    have h3 : flux r π i j ≠ 0 := by
      rw [flux, ite_eq_right hij]
      exact (mul_pos (hpos i) hrij).ne'
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h2).resolve_left h3))
  have hconst : ∀ i j, w i / π i = w j / π j := fun i j => by
    induction hirr i j with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hjump _ _ hbc.1 hbc.2)
  funext i
  have h1 : ∑ j, w j = (w i / π i) * ∑ j, π j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hconst i j, div_mul_cancel₀ _ (hpos j).ne']
  have h2 : 0 < ∑ j, π j := Finset.sum_pos (fun j _ => hpos j) ⟨i, Finset.mem_univ i⟩
  rw [hsum, eq_comm, mul_eq_zero] at h1
  exact (div_eq_zero_iff.mp (h1.resolve_right h2.ne')).resolve_right (hpos i).ne'

/-- The dissipation is twice the Dirichlet form of the ratios `w / π`. -/
private theorem dissipation_eq_two_mul_chainDirichletForm (w : ι → ℝ) :
    dissipation r π w = 2 * chainDirichletForm r π (fun i => w i / π i) := by
  rw [chainDirichletForm, mul_div_cancel₀ _ two_ne_zero, dissipation]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  rw [flux, ite_eq_right h]
  ring

/-- There is a smallest rate of relaxation: Poincaré's inequality for the ratios `w / π`. -/
private theorem exists_le_dissipation (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hpos : ∀ i, 0 < π i) : ∃ m > 0, ∀ w : ι → ℝ, ∑ i, w i = 0 →
      m * ∑ i, w i ^ 2 / π i ≤ dissipation r π w := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun w _ => by simp [dissipation]⟩
  set Z := ∑ i, π i with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
  obtain ⟨γ, hγ, h⟩ := exists_poincare_of_connected (r := r) (π := fun i => π i / Z)
    (fun i => div_pos (hpos i) hZ0) (by rw [← Finset.sum_div, div_self hZ0.ne']) hr hirr
  refine ⟨2 * γ, mul_pos two_pos hγ, fun w hsum => ?_⟩
  have hmean : ∑ i, π i / Z * (w i / π i) = 0 := by
    have e : ∀ i, π i / Z * (w i / π i) = w i / Z := fun i => by
      have := (hpos i).ne'
      field_simp
    simp only [e, ← Finset.sum_div, hsum, zero_div]
  have hV : ∑ i, π i / Z * (w i / π i) ^ 2 = (∑ i, w i ^ 2 / π i) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos i).ne'
    field_simp
  have hD : chainDirichletForm r (fun i => π i / Z) (fun i => w i / π i)
      = chainDirichletForm r π (fun i => w i / π i) / Z := by
    simp only [chainDirichletForm, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_right_comm]
  have hle := h _ hmean
  rw [hV, hD, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ0] at hle
  rw [dissipation_eq_two_mul_chainDirichletForm, mul_assoc]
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
  obtain ⟨m, hm, hle⟩ := exists_le_dissipation hr hirr hpos
  set V : ℝ → ℝ := fun t => ∑ i, w t i ^ 2 / π i with hV
  set g : ℝ → ℝ := fun t => V t * Real.exp (m * t) with hg
  have hgd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g
      ((-dissipation r π (w t) + m * V t) * Real.exp (m * t)) (Ici 0) t := fun t ht => by
    have hVd : HasDerivWithinAt V (-dissipation r π (w t)) (Ici 0) t := by
      rw [← sum_mul_masterRHS hπ hpos]
      refine HasDerivWithinAt.fun_sum fun i _ => ?_
      refine (((hwd t ht i).fun_pow 2).div_const (π i)).congr_deriv ?_
      norm_num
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
    exact mul_nonpos_of_nonpos_of_nonneg (by simp only [hV]; linarith) (Real.exp_pos _).le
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
