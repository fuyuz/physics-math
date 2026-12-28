module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CurrentMoments
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction

/-!
# The Poisson equation of a counted current

The mean current, the equation `∑ j, r i j (d i j + f j - f i) = c` and the variance rate defined
by its solution `f`. For irreducible rates the stationary distribution is positive and the equation
has a solution.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r d : ι → ι → ℝ} {π f : ι → ℝ}

/-! ### Currents -/

/-- The mean current `c = ∑_{i<j} J i j d i j` of the counter with the increments `d`. -/
noncomputable def meanCurrent (r : ι → ι → ℝ) (π : ι → ℝ) (d : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, current r π i j * d i j) / 2

/-- For antisymmetric increments the mean current is the mean increment per unit time,
`∑ i j, π i r i j d i j`. -/
theorem meanCurrent_eq (hd : ∀ i j, d j i = -d i j) :
    meanCurrent r π d = ∑ i, ∑ j, flux r π i j * d i j := by
  have h : ∑ i, ∑ j, flux r π j i * d i j = -∑ i, ∑ j, flux r π i j * d i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hd i j]; ring
  simp only [meanCurrent, current, sub_mul, Finset.sum_sub_distrib, h]
  ring

/-- The **Poisson equation** `∑ j, r i j (d i j + f j - f i) = c`: from every microstate the mean
increment per unit time of `J + f(X)` is `c`. -/
def IsPoissonSolution (r d : ι → ι → ℝ) (π f : ι → ℝ) : Prop :=
  ∀ i, ∑ j, (if i = j then 0 else r i j) * (d i j + f j - f i) = meanCurrent r π d

/-- The variance per unit time of the counter in terms of the solution `f` of the Poisson
equation. -/
def currentVariance (r : ι → ι → ℝ) (π : ι → ℝ) (d : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, flux r π i j * (d i j + f j - f i) ^ 2

/-! ### Stationary states of irreducible rates -/

omit [DecidableEq ι] in
/-- In the stationary state the increments of a function of the microstate vanish on average. -/
theorem sum_flux_mul_sub [DecidableEq ι] (hπ : IsStationaryDistribution r π)
    (g : ι → ℝ) : ∑ i, ∑ j, flux r π i j * (g j - g i) = 0 := by
  rw [← sum_masterRHS_mul_eq]
  exact Finset.sum_eq_zero fun i _ => by rw [hπ i, zero_mul]

/-- **The stationary distribution of irreducible rates is positive.** -/
theorem pos_of_stationary (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) : ∀ i, 0 < π i := by
  have step : ∀ a b, a ≠ b → 0 < r a b → π b = 0 → π a = 0 := by
    intro a b hab hrab hb
    have h := hπ b
    have h0 : ∀ j, flux r π b j = 0 := fun j => by simp [flux, hb]
    simp only [masterRHS, h0, sub_zero] at h
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ flux r π j b := fun j _ =>
      flux_nonneg hr hd.nonneg j b
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h a (Finset.mem_univ a)
    rw [flux, ite_eq_right hab] at this
    exact (mul_eq_zero.mp this).resolve_right hrab.ne'
  intro i
  refine (hd.nonneg i).lt_of_ne' fun hi => ?_
  have hall : ∀ j, π j = 0 := fun j => by
    refine Relation.ReflTransGen.head_induction_on (motive := fun a _ => π a = 0) (hirr j i) hi ?_
    intro a b hab _ hb
    exact step a b hab.1 hab.2 hb
  have := hd.sum_eq_one
  simp [hall] at this

/-- A function without mean change under the jumps is constant. -/
theorem eq_of_generator_eq_zero (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (g : ι → ℝ) (h : ∀ i, ∑ j, (if i = j then 0 else r i j) * (g j - g i) = 0) (i j : ι) :
    g i = g j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have step : ∀ a b, a ≠ b → 0 < r a b → g a = g m → g b = g m := by
    intro a b hab hrab ha
    have hle : ∀ k ∈ Finset.univ, (if a = k then 0 else r a k) * (g k - g a) ≤ 0 := fun k _ => by
      split_ifs with hk
      · rw [zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hr a k hk)
          (sub_nonpos.mpr (ha ▸ hm k (Finset.mem_univ k)))
    have := (Finset.sum_eq_zero_iff_of_nonpos hle).mp (h a) b (Finset.mem_univ b)
    rw [ite_eq_right hab, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hrab.ne'
    · rw [sub_eq_zero.mp h0, ha]
  have hall : ∀ k, g k = g m := fun k => by
    have := hirr m k
    induction this with
    | refl => rfl
    | tail _ hbc ih => exact step _ _ hbc.1 hbc.2 ih
  rw [hall i, hall j]

/-- **The Poisson equation `L h = g` of irreducible rates** has a solution for every `g` of
stationary mean zero. -/
theorem exists_generator_eq (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) (g : ι → ℝ)
    (hg : ∑ i, π i * g i = 0) :
    ∃ h : ι → ℝ, ∀ i, ∑ j, (if i = j then 0 else r i j) * (h j - h i) = g i := by
  classical
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hd.sum_eq_one
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun h i => ∑ j, (if i = j then 0 else r i j) * (h j - h i)
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c a => by
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  let ψ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h => ∑ i, π i * h i
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  have hL : ∀ h i, L h i = ∑ j, (if i = j then 0 else r i j) * (h j - h i) := fun _ _ => rfl
  have hψ : ∀ h, ψ h = ∑ i, π i * h i := fun _ => rfl
  have hker : L.ker = Submodule.span ℝ {fun _ : ι => (1 : ℝ)} := by
    refine le_antisymm (fun h hh => ?_) ?_
    · obtain ⟨i₀⟩ := hne
      refine Submodule.mem_span_singleton.mpr ⟨h i₀, funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
      refine eq_of_generator_eq_zero hr hirr h (fun k => ?_) i₀ i
      rw [← hL, LinearMap.mem_ker.mp hh, Pi.zero_apply]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      funext i
      rw [hL, Pi.zero_apply]
      simp
  have hrange : L.range ≤ ψ.ker := by
    rintro _ ⟨h, rfl⟩
    rw [LinearMap.mem_ker, hψ]
    rw [← sum_flux_mul_sub hπ h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  have hsurj : ψ.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    refine ⟨fun _ => a, ?_⟩
    rw [hψ, ← Finset.sum_mul, hd.sum_eq_one, one_mul]
  have h1 := L.finrank_range_add_finrank_ker
  have h2 := ψ.finrank_range_add_finrank_ker
  have hc : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h => by
    obtain ⟨i₀⟩ := hne
    exact one_ne_zero (congrFun h i₀)
  rw [hker, finrank_span_singleton hc] at h1
  rw [hsurj, finrank_top, Module.finrank_self] at h2
  have heq : L.range = ψ.ker := Submodule.eq_of_le_of_finrank_eq hrange (by omega)
  have hmem : g ∈ L.range := by
    rw [heq, LinearMap.mem_ker, hψ]
    exact hg
  obtain ⟨h, hh⟩ := hmem
  exact ⟨h, fun i => by rw [← hL, hh]⟩

/-- **The Poisson equation of the current has a solution.** -/
theorem exists_isPoissonSolution (hr : IsRateMatrix r) (hirr : IsIrreducible r)
    (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) (hanti : ∀ i j, d j i = -d i j) :
    ∃ f, IsPoissonSolution r d π f := by
  set b : ι → ℝ := fun i => ∑ j, (if i = j then 0 else r i j) * d i j with hb
  have hmean : ∑ i, π i * b i = meanCurrent r π d := by
    rw [meanCurrent_eq hanti]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  obtain ⟨f, hf⟩ := exists_generator_eq hr hirr hd hπ (fun i => meanCurrent r π d - b i) (by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd.sum_eq_one, one_mul, hmean,
      sub_self])
  refine ⟨f, fun i => ?_⟩
  have h : ∑ j, (if i = j then 0 else r i j) * (d i j + f j - f i)
      = b i + ∑ j, (if i = j then 0 else r i j) * (f j - f i) := by
    rw [hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, hf]
  ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
