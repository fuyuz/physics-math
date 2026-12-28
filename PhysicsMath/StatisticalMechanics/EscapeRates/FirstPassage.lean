module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# Mean first passage times of jump processes

A system jumps between finitely many microstates with rates `r i j`, and the motion stops when it
reaches the target set `A`. The probability `p t i` to be in `i ∉ A` and not yet to have been in
`A` obeys the master equation with the jumps out of `A` removed. The **survival probability**
`S(t) = ∑_{i ∉ A} p t i` is the probability that the target has not been reached at the time `t`,
and the **mean first passage time** is `∫₀^∞ S(t) dt`. If `h` solves the **backward equation**
`∑ⱼ r i j (h j - h i) = -1` outside `A`, `h = 0` on `A`, then `∫₀^∞ S = ∑ᵢ p 0 i h i`. Such an `h`
exists and is unique if the target can be reached from every state, and then the survival
probability decays exponentially.

## Physical assumptions
The system is a Markov jump process with rates that do not depend on time
(`StochasticThermodynamics/Postulates.lean`); only the master equation is used. The target set is an
input.

Not covered: the passage time as a random variable on a space of trajectories (`∫₀^∞ S` is its mean
if `S(t)` is the probability that it exceeds `t`), the exponential distribution of the escape time
out of a deep well, and jump processes with infinitely many states.

## Main definitions
- `absorbingRates A r`: the rates with the jumps out of `A` removed
- `survivalProbability A p t`: `∑_{i ∉ A} p t i`
- `SolvesBackwardEquation r A h`: the backward equation for the mean first passage time
- `CanReach r A`: every state is connected with `A` by jumps with positive rates

## Main results
- `integral_survivalProbability`: `∫₀^∞ S = ∑ p 0 i h i`
- `existsUnique_solvesBackwardEquation`
- `exists_survivalProbability_le_exp`

## References
- P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*,
  Rev. Mod. Phys. **62**, 251 (1990)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.EscapeRates

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {A : Finset ι} {h : ι → ℝ}
  {p : ℝ → ι → ℝ}

/-- The rates of the motion that stops in the target `A`: no jumps out of `A`. -/
def absorbingRates (A : Finset ι) (r : ι → ι → ℝ) (i j : ι) : ℝ := if i ∈ A then 0 else r i j

/-- **The survival probability** `S(t) = ∑_{i ∉ A} p t i`. -/
def survivalProbability (A : Finset ι) (p : ℝ → ι → ℝ) (t : ℝ) : ℝ := ∑ i ∈ Aᶜ, p t i

/-- **The backward equation** for the mean first passage time `h` to the target `A`. -/
structure SolvesBackwardEquation (r : ι → ι → ℝ) (A : Finset ι) (h : ι → ℝ) : Prop where
  /-- No time is needed from the target. -/
  boundary : ∀ i ∈ A, h i = 0
  /-- Outside the target `∑ⱼ r i j (h j - h i) = -1`. -/
  equation : ∀ i ∉ A, ∑ j, r i j * (h j - h i) = -1

/-- From every state the target `A` can be reached by jumps with positive rates. -/
def CanReach (r : ι → ι → ℝ) (A : Finset ι) : Prop :=
  ∀ i, ∃ a ∈ A, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < r x y) i a

/-- **The mean first passage time is never negative.** -/
theorem SolvesBackwardEquation.nonneg (hb : SolvesBackwardEquation r A h)
    (hr : IsRateMatrix (absorbingRates A r)) (i : ι) : 0 ≤ h i := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ h ⟨i, Finset.mem_univ i⟩
  refine le_trans ?_ (hm i (Finset.mem_univ i))
  by_cases hmA : m ∈ A
  · exact (hb.boundary m hmA).ge
  have h0 : 0 ≤ ∑ j, r m j * (h j - h m) := Finset.sum_nonneg fun j _ => by
    rcases eq_or_ne m j with rfl | hmj
    · simp
    · have := hr m j hmj
      rw [absorbingRates, ite_eq_right hmA] at this
      exact mul_nonneg this (sub_nonneg.2 (hm j (Finset.mem_univ j)))
  rw [hb.equation m hmA] at h0
  linarith

/-- The master equation with absorption, tested with a function `g` of the state. -/
private theorem sum_masterRHS_absorbing_mul (A : Finset ι) (r : ι → ι → ℝ) (q g : ι → ℝ) :
    ∑ i, masterRHS (absorbingRates A r) q i * g i
      = ∑ i ∈ Aᶜ, q i * ∑ j, r i j * (g j - g i) := by
  rw [sum_masterRHS_mul_eq, ← Finset.sum_add_sum_compl A]
  have h0 : ∑ i ∈ A, ∑ j, flux (absorbingRates A r) q i j * (g j - g i) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
      simp [flux, absorbingRates, hi]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_compl] at hi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold flux absorbingRates
  split_ifs with hij
  · simp [hij]
  · ring

section Solution

variable (hr : IsRateMatrix (absorbingRates A r))
  (hp : SolvesMasterEquation (fun _ => absorbingRates A r) p (Ici 0))
include hp

private theorem hasDerivWithinAt_sum (g : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∑ i, p u i * g i)
      (∑ i ∈ Aᶜ, p t i * ∑ j, r i j * (g j - g i)) (Ici 0) t := by
  rw [← sum_masterRHS_absorbing_mul]
  exact HasDerivWithinAt.fun_sum fun i _ => (hp t ht i).mul_const (g i)

include hr in
private theorem nonneg_of_solves_Ici (h0 : ∀ i, 0 ≤ p 0 i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ p t i :=
  nonneg_of_solves (r := fun _ => absorbingRates A r) (τ := t) (fun _ _ => continuousOn_const)
    (fun _ _ => hr) (fun s hs i => (hp s hs.1 i).mono Icc_subset_Ici_self) h0 t ⟨ht, le_rfl⟩ i

omit hp in
private theorem survivalProbability_eq_sum (q : ℝ → ι → ℝ) (t : ℝ) :
    survivalProbability A q t = ∑ i, q t i * if i ∈ A then 0 else 1 := by
  simp only [survivalProbability, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

include hr in
private theorem survivalProbability_nonneg (h0 : ∀ i, 0 ≤ p 0 i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ survivalProbability A p t :=
  Finset.sum_nonneg fun i _ => nonneg_of_solves_Ici hr hp h0 ht i

include hr in
/-- **The survival probability never increases.** -/
theorem antitoneOn_survivalProbability (h0 : ∀ i, 0 ≤ p 0 i) :
    AntitoneOn (survivalProbability A p) (Ici 0) := by
  set g : ι → ℝ := fun i => if i ∈ A then 0 else 1 with hg
  have heq : survivalProbability A p = fun u => ∑ i, p u i * g i :=
    funext fun u => survivalProbability_eq_sum p u
  rw [heq]
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => ∑ i, p u i * g i)
      (∑ i ∈ Aᶜ, p t i * ∑ j, r i j * (g j - g i)) (Ici 0) t := fun t ht =>
    hasDerivWithinAt_sum hp g ht
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
  refine Finset.sum_nonpos fun i hi => ?_
  rw [Finset.mem_compl] at hi
  refine mul_nonpos_of_nonneg_of_nonpos
    (nonneg_of_solves_Ici hr hp h0 (interior_subset ht) i) (Finset.sum_nonpos fun j _ => ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp
  have hrij := hr i j hij
  rw [absorbingRates, ite_eq_right hi] at hrij
  refine mul_nonpos_of_nonneg_of_nonpos hrij ?_
  simp only [hg, ite_eq_right hi]
  split_ifs <;> norm_num

/-- With a solution of the backward equation, `V(t) = ∑ p t i h i` decreases at the rate `S(t)`. -/
private theorem hasDerivWithinAt_sum_passage (hb : SolvesBackwardEquation r A h) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt (fun u => ∑ i, p u i * h i) (-survivalProbability A p t)
      (Ici 0) t := by
  refine (hasDerivWithinAt_sum hp h ht).congr_deriv ?_
  rw [survivalProbability, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hb.equation i (Finset.mem_compl.1 hi), mul_neg_one]

include hr in
/-- **The mean first passage time**: if `h` solves the backward equation, then the survival
probability is integrable and `∫₀^∞ S(t) dt = ∑ᵢ p 0 i h i`, the mean of `h` over the initial
distribution. -/
theorem integral_survivalProbability (hb : SolvesBackwardEquation r A h) (h0 : ∀ i, 0 ≤ p 0 i) :
    IntegrableOn (survivalProbability A p) (Ioi 0) ∧
      ∫ t in Ioi 0, survivalProbability A p t = ∑ i, p 0 i * h i := by
  set S := survivalProbability A p with hS
  set V : ℝ → ℝ := fun u => ∑ i, p u i * h i with hV
  have hnn := hb.nonneg hr
  have hVd : ∀ t, 0 ≤ t → HasDerivWithinAt V (-S t) (Ici 0) t := fun t ht =>
    hasDerivWithinAt_sum_passage hp hb ht
  have hV0 : ∀ t, 0 ≤ t → 0 ≤ V t := fun t ht =>
    Finset.sum_nonneg fun i _ => mul_nonneg (nonneg_of_solves_Ici hr hp h0 ht i) (hnn i)
  have hS0 : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht => survivalProbability_nonneg hr hp h0 ht
  have hanti : AntitoneOn S (Ici 0) := antitoneOn_survivalProbability hr hp h0
  -- `t S(t) ≤ V(0) - V(t)`, hence `S → 0`
  have hmean : ∀ t, 0 ≤ t → t * S t ≤ V 0 := by
    intro t ht
    have hmono : AntitoneOn (fun u => V u + S t * u) (Icc 0 t) := by
      have hd : ∀ u, 0 ≤ u → HasDerivWithinAt (fun u => V u + S t * u) (-S u + S t) (Ici 0) u :=
        fun u hu => by
          have h := (hVd u hu).add ((hasDerivWithinAt_id u (Ici 0)).const_mul (S t))
          rw [mul_one] at h
          exact h
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
        (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun u hu => (hd u (interior_subset hu).1).mono
          (interior_subset.trans Icc_subset_Ici_self)) fun u hu => ?_
      have hu' := interior_subset hu
      have := hanti hu'.1 (mem_Ici.2 ht) hu'.2
      linarith
    have h := hmono (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
    simp only [mul_zero, add_zero] at h
    rw [mul_comm]
    linarith [hV0 t ht]
  have hSlim : Tendsto S atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => V 0 / t) atTop (𝓝 0))
      ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hS0 t ht
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [le_div_iff₀ ht, mul_comm]
      exact hmean t ht.le
  -- `V ≤ (∑ h) S`, hence `V → 0`
  have hVS : ∀ t, 0 ≤ t → V t ≤ (∑ i, h i) * S t := by
    intro t ht
    have hsum : V t = ∑ i ∈ Aᶜ, p t i * h i := by
      rw [hV]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      rw [Finset.mem_compl, not_not] at hi
      rw [hb.boundary i hi, mul_zero]
    rw [hsum, hS, survivalProbability, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))
      (nonneg_of_solves_Ici hr hp h0 ht i)
  have hVlim : Tendsto V atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hSlim.const_mul (∑ i, h i)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hV0 t ht
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hVS t ht
  have hcont : ContinuousWithinAt (fun u => -V u) (Ici 0) 0 :=
    (hVd 0 le_rfl).continuousWithinAt.neg
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u => -V u) (S t) t := fun t ht => by
    have h := ((hVd t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).fun_neg
    rwa [neg_neg] at h
  have hlim : Tendsto (fun u => -V u) atTop (𝓝 0) := by simpa using hVlim.neg
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ S t := fun t ht => hS0 t (le_of_lt ht)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hpos hlim, zero_sub, neg_neg]

end Solution

/-- **The survival probability decays exponentially** if the backward equation has a solution: there
are constants `C` and `κ > 0` with `S(t) ≤ C S(0) e^{-κt}` for every solution of the master
equation. -/
theorem exists_survivalProbability_le_exp (hb : SolvesBackwardEquation r A h)
    (hr : IsRateMatrix (absorbingRates A r)) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ p : ℝ → ι → ℝ,
      SolvesMasterEquation (fun _ => absorbingRates A r) p (Ici 0) → (∀ i, 0 ≤ p 0 i) →
      ∀ t, 0 ≤ t → survivalProbability A p t ≤ C * survivalProbability A p 0 * Real.exp (-κ * t)
    := by
  have hnn := hb.nonneg hr
  set H := ∑ i, h i + 1 with hH
  have hH0 : 0 < H := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hnn i) one_pos
  have hle : ∀ i, h i ≤ H := fun i =>
    (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  -- outside the target the time is bounded from below
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i ∈ Aᶜ, m ≤ h i := by
    have hpos : ∀ i ∈ Aᶜ, 0 < h i := by
      intro i hi
      rw [Finset.mem_compl] at hi
      refine (hnn i).lt_of_ne fun h0 => ?_
      have h1 : 0 ≤ ∑ j, r i j * (h j - h i) := Finset.sum_nonneg fun j _ => by
        rcases eq_or_ne i j with rfl | hij
        · simp
        have hrij := hr i j hij
        rw [absorbingRates, ite_eq_right hi] at hrij
        rw [← h0, sub_zero]
        exact mul_nonneg hrij (hnn j)
      rw [hb.equation i hi] at h1
      linarith
    rcases (Aᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ h hne
    exact ⟨h i, hpos i hi, hmin⟩
  refine ⟨H / m, H⁻¹, inv_pos.2 hH0, fun p hp h0 t ht => ?_⟩
  set S := survivalProbability A p with hS
  set V : ℝ → ℝ := fun u => ∑ i, p u i * h i with hV
  have hpt : ∀ u, 0 ≤ u → ∀ i, 0 ≤ p u i := fun u hu i => nonneg_of_solves_Ici hr hp h0 hu i
  have hsum : ∀ u, V u = ∑ i ∈ Aᶜ, p u i * h i := by
    intro u
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    rw [Finset.mem_compl, not_not] at hi
    rw [hb.boundary i hi, mul_zero]
  have hupper : ∀ u, 0 ≤ u → V u ≤ H * S u := by
    intro u hu
    rw [hsum, hS, survivalProbability, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left (hle i) (hpt u hu i)
  have hlower : m * S t ≤ V t := by
    rw [hsum, hS, survivalProbability, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (hm i hi) (hpt t ht i)
  have hanti : AntitoneOn (fun u => V u * Real.exp (H⁻¹ * u)) (Ici 0) := by
    have hd : ∀ u, 0 ≤ u → HasDerivWithinAt (fun u => V u * Real.exp (H⁻¹ * u))
        ((V u * H⁻¹ - S u) * Real.exp (H⁻¹ * u)) (Ici 0) u := by
      intro u hu
      have h1 := (((hasDerivAt_id u).const_mul H⁻¹).exp).hasDerivWithinAt (s := Ici 0)
      refine ((hasDerivWithinAt_sum_passage hp hb hu).mul h1).congr_deriv ?_
      simp only [id, hV, hS]
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (Real.exp_pos _).le
    rw [← div_eq_mul_inv, div_le_iff₀ hH0, mul_comm]
    exact hupper u (interior_subset hu)
  have h1 := hanti self_mem_Ici (mem_Ici.2 ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h1
  have h2 : V t ≤ H * S 0 * Real.exp (-H⁻¹ * t) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h1.trans (hupper 0 le_rfl)
  have h3 := hlower.trans h2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm0, mul_comm (S t)]
  exact h3

/-- A solution of the homogeneous backward equation is not positive anywhere. -/
private theorem nonpos_of_homogeneous (hr : IsRateMatrix (absorbingRates A r))
    (hc : CanReach r A) {g : ι → ℝ} (hb : ∀ i ∈ A, g i = 0)
    (he : ∀ i ∉ A, ∑ j, r i j * (g j - g i) = 0) (i : ι) : g i ≤ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g ⟨i, Finset.mem_univ i⟩
  refine (hm i (Finset.mem_univ i)).trans (not_lt.1 fun hpos => ?_)
  -- the maximum is passed on along the possible jumps
  have hstep : ∀ x y, x ≠ y ∧ 0 < r x y → g x = g m → g y = g m := by
    intro x y hxy hx
    have hxA : x ∉ A := fun h => hpos.ne' (hx.symm.trans (hb x h))
    have h0 : ∀ j ∈ Finset.univ, r x j * (g j - g x) ≤ 0 := fun j _ => by
      rcases eq_or_ne x j with rfl | hxj
      · simp
      have hrxj := hr x j hxj
      rw [absorbingRates, ite_eq_right hxA] at hrxj
      exact mul_nonpos_of_nonneg_of_nonpos hrxj
        (sub_nonpos.2 (hx ▸ hm j (Finset.mem_univ j)))
    have h := (Finset.sum_eq_zero_iff_of_nonpos h0).1 (he x hxA) y (Finset.mem_univ y)
    rw [mul_eq_zero, sub_eq_zero] at h
    exact (h.resolve_left hxy.2.ne').trans hx
  obtain ⟨a, ha, hma⟩ := hc m
  have hmax : ∀ y, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < r x y) m y → g y = g m := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ h ih => exact hstep _ _ h ih
  exact hpos.ne' ((hmax a hma).symm.trans (hb a ha))

/-- **The backward equation has exactly one solution** if the target can be reached from every
state. -/
theorem existsUnique_solvesBackwardEquation (hr : IsRateMatrix (absorbingRates A r))
    (hc : CanReach r A) : ∃! h : ι → ℝ, SolvesBackwardEquation r A h := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun g i => if i ∈ A then g i else ∑ j, r i j * (g j - g i)
      map_add' := fun f g => by
        funext i
        simp only [Pi.add_apply]
        split_ifs
        · rfl
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c g => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · rfl
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hL : ∀ g i, L g i = if i ∈ A then g i else ∑ j, r i j * (g j - g i) := fun _ _ => rfl
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun g hg => ?_
    have h1 : ∀ i ∈ A, g i = 0 := fun i hi => by
      simpa [hL, hi] using congrFun hg i
    have h2 : ∀ i ∉ A, ∑ j, r i j * (g j - g i) = 0 := fun i hi => by
      simpa [hL, hi] using congrFun hg i
    funext i
    refine le_antisymm (nonpos_of_homogeneous hr hc h1 h2 i) (neg_nonpos.1 ?_)
    refine nonpos_of_homogeneous hr hc (g := fun i => -g i) (fun i hi => by simp [h1 i hi])
      (fun i hi => ?_) i
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h2 i hi]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hiff : ∀ g, SolvesBackwardEquation r A g ↔ L g = fun i => if i ∈ A then 0 else -1 := by
    intro g
    constructor
    · intro h
      funext i
      rw [hL]
      split_ifs with hi
      exacts [h.boundary i hi, h.equation i hi]
    · intro h
      exact ⟨fun i hi => by simpa [hL, hi] using congrFun h i,
        fun i hi => by simpa [hL, hi] using congrFun h i⟩
  obtain ⟨g, hg⟩ := LinearMap.injective_iff_surjective.1 hinj fun i => if i ∈ A then 0 else -1
  exact ⟨g, (hiff g).2 hg, fun g' hg' => hinj (((hiff g').1 hg').trans hg.symm)⟩

end PhysicsMath.StatisticalMechanics.EscapeRates
