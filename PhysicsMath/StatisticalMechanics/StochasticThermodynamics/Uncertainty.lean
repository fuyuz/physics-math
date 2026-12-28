module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CurrentMoments
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.EntropyProduction

/-!
# The thermodynamic uncertainty relation

Count the jumps of a jump process in its stationary state with antisymmetric increments `d i j`. The
counter `J_t` grows on average like `c t`, and its variance like `V t`. Then

`V σ ≥ 2 c²`,

where `σ` is the entropy production rate: a current can only be precise at the price of dissipation.
The relation was found by Barato and Seifert and proved in general, for large deviations of the
current, by Gingrich et al. The proof here is different: it uses the solution `f` of
`∑ j, r i j (d i j + f j - f i) = c`, for which `V = ∑ i j, π i r i j (d i j + f j - f i)²` and
`c = ½ ∑ i j, J i j (d i j + f j - f i)`, and then the Cauchy–Schwarz inequality with
`∑ i j, J² / a ≤ σ`.

`V` is not merely defined by this formula: `tendsto_variance_div` shows that it is the limit of
`Var(J_t) / t`, where the moments of `J_t` are those of any solution of `IsCurrentMoments`, and by
`CurrentMoments.lean` these are the moments of the jump process.

## Physical assumptions
Those of `Postulates`: a Markov jump process with rates that do not depend on time, and
reversibility of the jumps. The system is in a stationary state; for the inequality and for the
existence of `f` the rates are irreducible.

## Main definitions
- `meanCurrent`: `c`
- `IsPoissonSolution`: the equation for `f`
- `currentVariance`: `∑ i j, π i r i j (d i j + f j - f i)²`
- `accumulatedVariance`: `Var(J_t)`

## Main results
- `pos_of_stationary`: the stationary distribution of irreducible rates is positive
- `exists_generator_eq`: the Poisson equation `L h = g` has a solution
- `two_mul_sq_le_currentVariance_mul`: `2 c² ≤ V σ` for `V` as given by `f`
- `sum_currentMoment_one`: `E[J_t] = c t`
- `tendsto_variance_div`: **`Var(J_t) / t → V`**
- `uncertainty_relation`: the variance of the counter of the jump process grows like `V t`, and
  `V σ ≥ 2 c²`

## References
- A. C. Barato, U. Seifert, *Thermodynamic uncertainty relation for biomolecular processes*,
  Phys. Rev. Lett. **114**, 158101 (2015)
- T. R. Gingrich, J. M. Horowitz, N. Perunov, J. L. England, *Dissipation bounds all steady-state
  current fluctuations*, Phys. Rev. Lett. **116**, 120601 (2016)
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
private theorem sum_flux_mul_sub [DecidableEq ι] (hπ : IsStationaryDistribution r π)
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

/-! ### The inequality -/

/-- **The uncertainty relation** `2 c² ≤ V σ`, with `V` expressed by the solution of the Poisson
equation. -/
theorem two_mul_sq_le_currentVariance_mul (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hpos : ∀ i, 0 < π i) (hπ : IsStationaryDistribution r π) (hanti : ∀ i j, d j i = -d i j)
    (f : ι → ℝ) :
    2 * meanCurrent r π d ^ 2 ≤ currentVariance r π d f * entropyProductionRate r π := by
  have hnn := flux_nonneg hr fun i => (hpos i).le
  set x : ι → ι → ℝ := fun i j => d i j + f j - f i with hx
  have hanti' : ∀ i j, x j i = -x i j := fun i j => by
    simp only [hx, hanti i j]
    ring
  have hc : meanCurrent r π d = (∑ i, ∑ j, current r π i j * x i j) / 2 := by
    have h : meanCurrent r π x = meanCurrent r π d := by
      rw [meanCurrent_eq hanti', meanCurrent_eq hanti]
      have : ∀ i j, flux r π i j * x i j
          = flux r π i j * d i j + flux r π i j * (f j - f i) := fun i j => by
        simp only [hx]
        ring
      simp only [this, Finset.sum_add_distrib, sum_flux_mul_sub hπ, add_zero]
    rw [← h, meanCurrent]
  have hV : ∑ i, ∑ j, activity r π i j * x i j ^ 2 = 2 * currentVariance r π d f := by
    have h : ∑ i, ∑ j, flux r π j i * x i j ^ 2 = ∑ i, ∑ j, flux r π i j * x i j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hanti' i j, neg_sq]
    simp only [activity, add_mul, Finset.sum_add_distrib]
    rw [h]
    simp only [currentVariance, hx]
    ring
  have hcs : (∑ i, ∑ j, current r π i j * x i j) ^ 2
      ≤ (∑ i, ∑ j, current r π i j ^ 2 / activity r π i j)
        * ∑ i, ∑ j, activity r π i j * x i j ^ 2 := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => ?_) (fun z _ => ?_)
      fun z _ => ?_
    · exact div_nonneg (sq_nonneg _) (add_nonneg (hnn _ _) (hnn _ _))
    · exact mul_nonneg (add_nonneg (hnn _ _) (hnn _ _)) (sq_nonneg _)
    · rcases eq_or_ne (activity r π z.1 z.2) 0 with h | h
      · have h1 : flux r π z.1 z.2 = 0 := by
          unfold activity at h
          linarith [hnn z.1 z.2, hnn z.2 z.1]
        have h2 : flux r π z.2 z.1 = 0 := by
          unfold activity at h
          linarith [hnn z.1 z.2, hnn z.2 z.1]
        simp [current, h1, h2]
      · exact le_of_eq (by field_simp)
  have hVnn : 0 ≤ currentVariance r π d f :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
  have hσ := sum_current_sq_div_activity_le hr hrev hpos
  rw [hV] at hcs
  have h2 := hcs.trans (mul_le_mul_of_nonneg_right hσ (mul_nonneg zero_le_two hVnn))
  have h3 : (∑ i, ∑ j, current r π i j * x i j) = 2 * meanCurrent r π d := by
    rw [hc]
    ring
  rw [h3] at h2
  linarith

/-! ### The variance of the accumulated current -/

/-- The variance `E[J_t²] - E[J_t]²` of the counter at the time `t`. -/
def accumulatedVariance (m1 m2 : ℝ → ι → ℝ) (t : ℝ) : ℝ := ∑ i, m2 t i - (∑ i, m1 t i) ^ 2

/-- A solution of the master equation with constant rates is bounded. -/
private theorem abs_le_of_solves (hr : IsRateMatrix r) {w : ℝ → ι → ℝ}
    (hw : ∀ t i, HasDerivAt (fun u => w u i) (masterRHS r (w t) i) t) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) : |w t i| ≤ ∑ j, |w 0 j| := by
  have hrc : ∀ i j : ι, Continuous fun _ : ℝ => r i j := fun _ _ => continuous_const
  obtain ⟨a, ha0, ha⟩ := exists_solution (r := fun _ => r) hrc fun j => max (w 0 j) 0
  obtain ⟨b, hb0, hb⟩ := exists_solution (r := fun _ => r) hrc fun j => max (-w 0 j) 0
  have hrc' : ∀ i j : ι, ContinuousOn (fun _ : ℝ => r i j) (Icc 0 t) := fun _ _ =>
    continuousOn_const
  have ha' : SolvesMasterEquation (fun _ => r) a (Icc 0 t) := fun s _ k =>
    (ha s (mem_univ _) k).mono (subset_univ _)
  have hb' : SolvesMasterEquation (fun _ => r) b (Icc 0 t) := fun s _ k =>
    (hb s (mem_univ _) k).mono (subset_univ _)
  have hw' : SolvesMasterEquation (fun _ => r) w (Icc 0 t) := fun s _ k =>
    (hw s k).hasDerivWithinAt
  have hab : SolvesMasterEquation (fun _ => r) (fun s k => a s k - b s k) (Icc 0 t) :=
    fun s hs k => by
      rw [masterRHS_sub]
      exact (ha' s hs k).sub (hb' s hs k)
  have h0 : w 0 = fun k => a 0 k - b 0 k := funext fun k => by
    rw [ha0, hb0]
    exact (max_zero_sub_max_neg_zero_eq_self (w 0 k)).symm
  have htI : t ∈ Icc 0 t := right_mem_Icc.mpr ht
  have heq := eq_of_solves hrc' hw' hab h0 t htI
  have hanon := nonneg_of_solves hrc' (fun _ _ => hr) ha'
    (fun k => by rw [ha0]; exact le_max_right _ _) t htI
  have hbnon := nonneg_of_solves hrc' (fun _ _ => hr) hb'
    (fun k => by rw [hb0]; exact le_max_right _ _) t htI
  have hale : a t i ≤ ∑ j, max (w 0 j) 0 := by
    have h := sum_eq_of_solves ha' t htI
    rw [ha0] at h
    exact h ▸ Finset.single_le_sum (fun j _ => hanon j) (Finset.mem_univ i)
  have hble : b t i ≤ ∑ j, max (-w 0 j) 0 := by
    have h := sum_eq_of_solves hb' t htI
    rw [hb0] at h
    exact h ▸ Finset.single_le_sum (fun j _ => hbnon j) (Finset.mem_univ i)
  have hsum : ∑ j, max (w 0 j) 0 + ∑ j, max (-w 0 j) 0 = ∑ j, |w 0 j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => max_zero_add_max_neg_zero_eq_abs_self _
  rw [heq]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := hanon i
    have h2 : 0 ≤ ∑ j, max (w 0 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  · have := hbnon i
    have h2 : 0 ≤ ∑ j, max (-w 0 j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith

/-- **The equation `∑ j, (e j r j i - e i r i j) = g i`** has a solution if `g` is orthogonal to
every function that the generator of the jumps maps to `0`. -/
private theorem exists_masterRHS_eq {g : ι → ℝ}
    (hg : ∀ h : ι → ℝ, (∀ i, ∑ j, (if i = j then 0 else r i j) * (h j - h i) = 0) →
      ∑ i, h i * g i = 0) : ∃ e : ι → ℝ, ∀ i, masterRHS r e i = g i := by
  have hmem : g ∈ (masterOperator r).toLinearMap.range := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := (masterOperator r).toLinearMap.range),
      Submodule.mem_dualCoannihilator]
    intro φ hφ
    set h : ι → ℝ := fun i => φ (Pi.single i 1) with hh
    have hφv : ∀ v, φ v = ∑ i, v i * h i := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [hh]
    have h0 := hg h fun a => by
      have h1 := (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨Pi.single a 1, rfl⟩
      rw [ContinuousLinearMap.coe_coe, masterOperator_apply, hφv, sum_masterRHS_mul_eq,
        Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun j _ => by
          simp [flux, hi]) (fun ha => absurd (Finset.mem_univ a) ha)] at h1
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
      simp only [flux, Pi.single_eq_same, one_mul]
    rw [hφv]
    simpa only [mul_comm] using h0
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, fun i => by rw [← masterOperator_apply, ← ContinuousLinearMap.coe_coe, he]⟩

/-- A function that the generator maps to `0` does not change in the jumps that happen in a
stationary state. -/
private theorem flux_mul_sub_eq_zero (hr : IsRateMatrix r) (hπ0 : ∀ i, 0 ≤ π i)
    (hπ : IsStationaryDistribution r π) {h : ι → ℝ}
    (hh : ∀ i, ∑ j, (if i = j then 0 else r i j) * (h j - h i) = 0) (i j : ι) :
    flux r π i j * (h j - h i) = 0 := by
  have hcross : ∑ a, ∑ b, flux r π a b * (h a * (h b - h a)) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have e : ∀ b, flux r π a b * (h a * (h b - h a))
          = π a * h a * ((if a = b then 0 else r a b) * (h b - h a)) := fun b => by
        unfold flux
        split_ifs <;> ring
      simp only [e, ← Finset.mul_sum, hh, mul_zero]
  have hsq : ∑ a, ∑ b, flux r π a b * (h b - h a) ^ 2 = 0 := by
    have e : ∀ a b, flux r π a b * (h b - h a) ^ 2
        = flux r π a b * (h b ^ 2 - h a ^ 2) - 2 * (flux r π a b * (h a * (h b - h a))) :=
      fun a b => by ring
    simp only [e, Finset.sum_sub_distrib (s := Finset.univ), ← Finset.mul_sum]
    rw [sum_flux_mul_sub hπ fun a => h a ^ 2, hcross, mul_zero, sub_zero]
  have hnn : ∀ a b, 0 ≤ flux r π a b * (h b - h a) ^ 2 := fun a b =>
    mul_nonneg (flux_nonneg hr hπ0 a b) (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn a b).mp hsq i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp h1 j (Finset.mem_univ j)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rw [h3, zero_mul]
  · rw [pow_eq_zero_iff two_ne_zero |>.mp h3, mul_zero]

/-- The mean of the counter is `c t`. -/
private theorem sum_first_moment (hanti : ∀ i j, d j i = -d i j) {m1 m2 : ℝ → ι → ℝ}
    (hm : IsCurrentMoments r d π m1 m2) (t : ℝ) : ∑ i, m1 t i = meanCurrent r π d * t := by
  have hgsum : ∑ i, ∑ j, flux r π j i * d j i = meanCurrent r π d := by
    rw [meanCurrent_eq hanti, Finset.sum_comm]
  have hz : ∀ s, HasDerivAt (fun u => ∑ i, m1 u i - meanCurrent r π d * u) 0 s := fun s => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hm.first s i
    rw [Finset.sum_add_distrib, sum_masterRHS, zero_add, hgsum] at h
    have h' := h.sub ((hasDerivAt_id s).const_mul (meanCurrent r π d))
    rwa [mul_one, sub_self] at h'
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simp only [hm.initial_first, Finset.sum_const_zero, mul_zero, sub_self] at h
  exact sub_eq_zero.mp h

/-- **The variance of the accumulated current grows like `V t`**: `Var(J_t) / t → V`. The rates
need not be irreducible: it is enough that the Poisson equation has a solution. -/
theorem tendsto_variance_div (hr : IsRateMatrix r) (hd : IsDistribution π) (hπ : IsStationaryDistribution r π) (hanti : ∀ i j, d j i = -d i j)
    {f : ι → ℝ} (hf : IsPoissonSolution r d π f) {m1 m2 : ℝ → ι → ℝ}
    (hm : IsCurrentMoments r d π m1 m2) :
    Tendsto (fun t => accumulatedVariance m1 m2 t / t) atTop
      (𝓝 (currentVariance r π d f)) := by
  set c := meanCurrent r π d with hc
  -- normalize `f` to mean zero
  set F : ι → ℝ := fun i => f i - ∑ k, π k * f k with hF
  have hFmean : ∑ i, π i * F i = 0 := by
    simp only [hF, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd.sum_eq_one, one_mul,
      sub_self]
  have hsub : ∀ i j, F j - F i = f j - f i := fun i j => by
    simp only [hF]
    ring
  have hFP : ∀ i, ∑ j, (if i = j then 0 else r i j) * (d i j + F j - F i) = c := fun i => by
    refine Eq.trans ?_ (hf i)
    exact Finset.sum_congr rfl fun j _ => by rw [add_sub_assoc, hsub, ← add_sub_assoc]
  have hV : currentVariance r π d F = currentVariance r π d f :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [add_sub_assoc, hsub, ← add_sub_assoc]
  rw [← hV]
  set b : ι → ℝ := fun i => ∑ j, (if i = j then 0 else r i j) * d i j with hb
  set gain : ι → ℝ := fun i => ∑ j, flux r π j i * d j i with hgain
  set K := ∑ i, F i * gain i with hK
  set A2 := ∑ i, ∑ j, flux r π j i * d j i ^ 2 with hA2
  have hjump : ∀ v : ι → ℝ, ∑ i, ∑ j, flux r v j i * d j i = ∑ j, v j * b j := fun v => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold flux
    split_ifs <;> ring
  have hpb : ∑ j, π j * b j = c := by
    rw [← hjump, hc, meanCurrent_eq hanti, Finset.sum_comm]
  have hgsum : ∑ i, gain i = c := by rw [hgain, hjump, hpb]
  have hM1 : ∀ t, ∑ i, m1 t i = c * t := fun t => sum_first_moment hanti hm t
  -- the derivative of `∑ F m1`
  have hLF : ∀ v : ι → ℝ, ∑ i, F i * masterRHS r v i = ∑ j, v j * (c - b j) := fun v => by
    have h1 : ∑ i, F i * masterRHS r v i = ∑ i, ∑ j, flux r v i j * (F j - F i) := by
      simp only [mul_comm (F _), sum_masterRHS_mul_eq]
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : c - b i = ∑ j, (if i = j then 0 else r i j) * (F j - F i) := by
      rw [← hFP i, hb, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  have hGd : ∀ t, HasDerivAt (fun u => ∑ i, F i * m1 u i)
      (c * (c * t) - ∑ j, m1 t j * b j + K) t := fun t => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hm.first t i).const_mul (F i)
    have e : ∑ i, F i * (masterRHS r (m1 t) i + ∑ j, flux r π j i * d j i)
        = c * (c * t) - ∑ j, m1 t j * b j + K := by
      simp only [mul_add, Finset.sum_add_distrib, hLF, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hM1]
      rw [hK, hgain]
      ring
    rwa [e] at h
  -- the variance is `V t - 2 ∑ F m1`
  have hM2 : ∀ t, ∑ i, m2 t i
      = c ^ 2 * t ^ 2 + (2 * K + A2) * t - 2 * ∑ i, F i * m1 t i := by
    intro t
    have hz : ∀ s, HasDerivAt (fun u => ∑ i, m2 u i - c ^ 2 * u ^ 2 - (2 * K + A2) * u
        + 2 * ∑ i, F i * m1 u i) 0 s := fun s => by
      have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hm.second s i
      have e : ∑ i, (masterRHS r (m2 s) i + 2 * ∑ j, flux r (m1 s) j i * d j i
            + ∑ j, flux r π j i * d j i ^ 2)
          = 2 * (∑ j, m1 s j * b j) + A2 := by
        simp only [Finset.sum_add_distrib, sum_masterRHS, zero_add, ← Finset.mul_sum, hjump, hA2]
      rw [e] at h2
      have h := ((h2.sub ((hasDerivAt_pow 2 s).const_mul (c ^ 2))).sub
        ((hasDerivAt_id s).const_mul (2 * K + A2))).add ((hGd s).const_mul 2)
      have e0 : 2 * ∑ j, m1 s j * b j + A2 - c ^ 2 * (((2 : ℕ) : ℝ) * s ^ (2 - 1))
          - (2 * K + A2) * 1 + 2 * (c * (c * s) - ∑ j, m1 s j * b j + K) = 0 := by
        norm_num
        ring
      rw [e0] at h
      exact h
    have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    simp only [hm.initial_first, hm.initial_second, Finset.sum_const_zero, mul_zero,
      zero_pow two_ne_zero, sub_self, add_zero] at h
    linarith
  -- `V = A2 + 2 K`
  have hVK : currentVariance r π d F = A2 + 2 * K := by
    have h1 : ∑ i, ∑ j, flux r π i j * d i j ^ 2 = A2 := by
      rw [hA2, Finset.sum_comm]
    have h2 : ∑ i, ∑ j, flux r π i j * (d i j * F j) = K := by
      rw [hK, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hgain, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i, ∑ j, flux r π i j * (d i j * F i) = ∑ i, π i * F i * b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold flux
      split_ifs <;> ring
    have h4 : ∑ i, ∑ j, flux r π i j * (F j - F i) ^ 2 = 2 * ∑ i, π i * F i * b i := by
      have e : ∀ i j, flux r π i j * (F j - F i) ^ 2
          = flux r π i j * (F j ^ 2 - F i ^ 2)
            - 2 * (flux r π i j * (F i * (F j - F i))) := fun i j => by ring
      have h5 : ∑ i, ∑ j, flux r π i j * (F i * (F j - F i))
          = ∑ i, π i * F i * (c - b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : c - b i = ∑ j, (if i = j then 0 else r i j) * (F j - F i) := by
          rw [← hFP i, hb, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold flux
        split_ifs <;> ring
      simp only [e, Finset.sum_sub_distrib (s := Finset.univ), ← Finset.mul_sum]
      rw [sum_flux_mul_sub hπ fun i => F i ^ 2, h5]
      have h6 : ∑ i, π i * F i * (c - b i) = -∑ i, π i * F i * b i := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hFmean, zero_mul, zero_sub]
      rw [h6]
      ring
    have e : ∀ i j, flux r π i j * (d i j + F j - F i) ^ 2
        = flux r π i j * d i j ^ 2 + 2 * (flux r π i j * (d i j * F j))
          - 2 * (flux r π i j * (d i j * F i)) + flux r π i j * (F j - F i) ^ 2 := fun i j => by
      ring
    simp only [currentVariance, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [h1, h2, h3, h4]
    ring
  -- `∑ F m1` stays bounded
  -- the equation for `e` has a solution although the chain need not be irreducible: a function
  -- that the generator maps to `0` is constant along the jumps, so that `f` gives it the same
  -- current as to the whole system
  have horth : ∀ h : ι → ℝ, (∀ i, ∑ j, (if i = j then 0 else r i j) * (h j - h i) = 0) →
      ∑ i, h i * (c * π i - gain i) = 0 := by
    intro h hh
    have h0 := flux_mul_sub_eq_zero hr hd.nonneg hπ hh
    have h1 : ∑ i, h i * gain i = ∑ j, π j * h j * b j := by
      simp only [hgain, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : flux r π j i = π j * (if j = i then 0 else r j i) := by
        unfold flux
        split_ifs <;> ring
      linear_combination d j i * h0 j i + h j * d j i * e
    have h2 : ∑ j, π j * h j * (c - b j) = 0 := by
      rw [← sum_flux_mul_sub hπ fun i => h i * F i]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : c - b j = ∑ i, (if j = i then 0 else r j i) * (F i - F j) := by
        rw [← hFP j, hb, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e' : flux r π j i = π j * (if j = i then 0 else r j i) := by
        unfold flux
        split_ifs <;> ring
      linear_combination (-F i) * h0 j i - h j * (F i - F j) * e'
    have h3 : ∑ i, h i * (c * π i - gain i) = ∑ j, π j * h j * (c - b j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, h1]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h2]
  obtain ⟨estar, hestar⟩ := exists_masterRHS_eq horth
  set w : ℝ → ι → ℝ := fun t i => m1 t i - c * t * π i - estar i with hw
  have hwd : ∀ t i, HasDerivAt (fun u => w u i) (masterRHS r (w t) i) t := fun t i => by
    have h := ((hm.first t i).sub (((hasDerivAt_id t).const_mul c).mul_const (π i))).sub_const
      (estar i)
    have hlin : masterRHS r (w t) i
        = masterRHS r (m1 t) i - c * t * masterRHS r π i - masterRHS r estar i := by
      simp only [masterRHS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [flux, hw]
      split_ifs <;> ring
    have e : masterRHS r (m1 t) i + ∑ j, flux r π j i * d j i - c * 1 * π i
        = masterRHS r (w t) i := by
      rw [hlin, hπ i, hestar i, hgain]
      ring
    rw [e] at h
    exact h
  set C := ∑ i, |F i| * (∑ j, |w 0 j| + |estar i|) with hC
  have hbound : ∀ t, 0 ≤ t → |∑ i, F i * m1 t i| ≤ C := by
    intro t ht
    have h1 : ∑ i, F i * m1 t i = ∑ i, F i * (w t i + estar i) := by
      have h2 : ∑ i, F i * (c * t * π i) = 0 := by
        have e : ∀ i, F i * (c * t * π i) = c * t * (π i * F i) := fun i => by ring
        simp only [e, ← Finset.mul_sum, hFmean, mul_zero]
      have e : ∀ i, F i * m1 t i = F i * (w t i + estar i) + F i * (c * t * π i) := fun i => by
        simp only [hw]
        ring
      simp only [e, Finset.sum_add_distrib, h2, add_zero]
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    exact add_le_add_left (abs_le_of_solves hr hwd ht i) _
  have hlim : Tendsto (fun t => (∑ i, F i * m1 t i) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C / t) ?_ (tendsto_id.const_div_atTop C)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (hbound t ht.le) ht.le
  have h := (hlim.const_mul 2).const_sub (currentVariance r π d F)
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' := ht.ne'
  rw [accumulatedVariance, hM1, hM2, hVK]
  field_simp
  ring

/-- **The thermodynamic uncertainty relation** for any solution of the moment equations. -/
theorem uncertainty_relation_of_isCurrentMoments (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hirr : IsIrreducible r) (hd : IsDistribution π) (hπ : IsStationaryDistribution r π)
    (hanti : ∀ i j, d j i = -d i j) {m1 m2 : ℝ → ι → ℝ} (hm : IsCurrentMoments r d π m1 m2) :
    ∃ V, Tendsto (fun t => accumulatedVariance m1 m2 t / t) atTop (𝓝 V) ∧
      2 * meanCurrent r π d ^ 2 ≤ V * entropyProductionRate r π := by
  obtain ⟨f, hf⟩ := exists_isPoissonSolution hr hirr hd hπ hanti
  exact ⟨currentVariance r π d f, tendsto_variance_div hr hd hπ hanti hf hm,
    two_mul_sq_le_currentVariance_mul hr hrev (pos_of_stationary hr hirr hd hπ) hπ hanti f⟩

/-- **The mean of the counter of the jump process** in a stationary state is `E[J_t] = c t`. -/
theorem sum_currentMoment_one (hπ : IsStationaryDistribution r π) (hanti : ∀ i j, d j i = -d i j)
    (t : ℝ) : ∑ i, currentMoment r d π 1 t i = meanCurrent r π d * t :=
  sum_first_moment hanti (isCurrentMoments_currentMoment hπ d) t

/-- **The thermodynamic uncertainty relation**: the variance of the accumulated current of the jump
process grows linearly, `Var(J_t) / t → V`, and `V σ ≥ 2 c²`. -/
theorem uncertainty_relation (hr : IsRateMatrix r) (hrev : IsReversible r)
    (hirr : IsIrreducible r) (hd : IsDistribution π) (hπ : IsStationaryDistribution r π)
    (hanti : ∀ i j, d j i = -d i j) :
    ∃ V, Tendsto (fun t => accumulatedVariance (currentMoment r d π 1)
        (currentMoment r d π 2) t / t) atTop (𝓝 V) ∧
      2 * meanCurrent r π d ^ 2 ≤ V * entropyProductionRate r π :=
  uncertainty_relation_of_isCurrentMoments hr hrev hirr hd hπ hanti
    (isCurrentMoments_currentMoment hπ d)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
