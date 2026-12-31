module

public import Mathlib.Analysis.ODE.Gronwall
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.HalfLineODE
public import PhysicsMath.Mathematics.PositiveInvariance
public import PhysicsMath.StatisticalMechanics.Canonical.Basic

/-!
# The replicator equation and Fisher's theorem

A population of several types with the fractions `x i`. The fitness `f i x`, the growth rate of the
type `i`, may depend on the composition, and the fractions obey
`x i' = x i (f i x - ∑ j, x j f j x)`.

The fractions stay a probability distribution, and a type that is present stays present. For
constant fitness the solution is explicit and the fittest type present takes over. **Fisher's
theorem**: the mean fitness `⟨f⟩` increases at the rate of the variance of the fitness; for a
fitness `A x` with a symmetric matrix `A`, `d(x·Ax)/dt` is twice the variance.

## Physical assumptions
The fitness is an input that describes the types; the population is large, and offspring are of the
type of their parent.

## Main definitions
- `replicatorField f`, `SolvesReplicator f x`
- `meanFitness f x`, `fitnessVariance f x`

## Main results
- `SolvesReplicator.isDistribution`: **the simplex is invariant**
- `exists_solvesReplicator`: solutions exist for all times
- `eq_of_constant_fitness`, `tendsto_fittest`
- `hasDerivWithinAt_meanFitness`, `hasDerivWithinAt_meanFitness_symmetric`: **Fisher's theorem**

Not covered: finite populations (see `Moran.lean`), mutation (see `Quasispecies.lean`).

## References
- P. D. Taylor, L. B. Jonker, *Evolutionary stable strategies and game dynamics*, Math. Biosci.
  **40**, 145 (1978), doi 10.1016/0025-5564(78)90077-9
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ}

/-- The mean fitness `∑ j, x j f j x`. -/
def meanFitness (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ j, x j * f x j

/-- The variance of the fitness in the population. -/
def fitnessVariance (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ j, x j * (f x j - meanFitness f x) ^ 2

/-- The right-hand side `x i (f i x - ⟨f⟩)` of the replicator equation. -/
def replicatorField (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * (f x i - meanFitness f x)

/-- **The replicator equation** for all times `t ≥ 0`. -/
def SolvesReplicator (f : (ι → ℝ) → ι → ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (replicatorField f (x t)) (Ici 0) t

omit [DecidableEq ι] in
theorem SolvesReplicator.continuousOn (h : SolvesReplicator f x) : ContinuousOn x (Ici 0) :=
  fun t ht => (h t ht).continuousWithinAt

omit [DecidableEq ι] in
theorem SolvesReplicator.component (h : SolvesReplicator f x) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivWithinAt (fun u => x u i) (x t i * (f (x t) i - meanFitness f (x t))) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (h t ht) i

omit [DecidableEq ι] in
private theorem continuousOn_fitness (hf : Continuous f) (h : SolvesReplicator f x) (i : ι) :
    ContinuousOn (fun t => f (x t) i) (Ici 0) :=
  (continuous_apply i).comp_continuousOn (hf.comp_continuousOn h.continuousOn)

omit [DecidableEq ι] in
private theorem continuousOn_meanFitness (hf : Continuous f) (h : SolvesReplicator f x) :
    ContinuousOn (fun t => meanFitness f (x t)) (Ici 0) :=
  continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn h.continuousOn).mul (continuousOn_fitness hf h i)

omit [DecidableEq ι] in
/-- A fraction is its initial value times the exponential of the integrated growth rate. -/
theorem SolvesReplicator.eq_mul_exp (hf : Continuous f) (h : SolvesReplicator f x) (i : ι)
    {t : ℝ} (ht : 0 ≤ t) :
    x t i = x 0 i * exp (∫ s in (0 : ℝ)..t,
      (f (x (max s 0)) i - meanFitness f (x (max s 0)))) :=
  eq_mul_exp_of_hasDerivWithinAt (c := fun s => f (x s) i - meanFitness f (x s))
    (w := fun s => x s i) ((continuousOn_fitness hf h i).sub (continuousOn_meanFitness hf h))
    (fun _ hs => (h.component hs i).congr_deriv (mul_comm _ _)) ht

omit [DecidableEq ι] in
/-- **A type that is present stays present**, and an absent one stays absent. -/
theorem SolvesReplicator.pos_iff (hf : Continuous f) (h : SolvesReplicator f x) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) : 0 < x t i ↔ 0 < x 0 i := by
  rw [h.eq_mul_exp hf i ht, mul_pos_iff_of_pos_right (exp_pos _)]

omit [DecidableEq ι] in
/-- **The fractions stay a probability distribution.** -/
theorem SolvesReplicator.isDistribution (hf : Continuous f) (h : SolvesReplicator f x)
    (h0 : IsDistribution (x 0)) {t : ℝ} (ht : 0 ≤ t) : IsDistribution (x t) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [h.eq_mul_exp hf i ht]
    exact mul_nonneg (h0.nonneg i) (exp_pos _).le
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => ∑ i, x u i - 1)
      (-meanFitness f (x s) * (∑ i, x s i - 1)) (Ici 0) s := fun _ hs => by
    refine ((HasDerivWithinAt.fun_sum fun i _ => h.component hs i).sub_const 1).congr_deriv ?_
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, meanFitness]
    ring
  have := eq_mul_exp_of_hasDerivWithinAt (c := fun s => -meanFitness f (x s))
    (continuousOn_meanFitness hf h).neg hd ht
  rw [h0.sum_eq_one, sub_self, zero_mul, sub_eq_zero] at this
  exact this

/-! ### Existence -/

omit [DecidableEq ι] in
private theorem contDiff_replicatorField (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (replicatorField f) := by
  have hi : ∀ i : ι, ContDiff ℝ 1 fun y : ι → ℝ => y i := fun i => contDiff_pi.1 contDiff_id i
  have hfi : ∀ i : ι, ContDiff ℝ 1 fun y => f y i := fun i => contDiff_pi.1 hf i
  exact contDiff_pi.2 fun i =>
    (hi i).mul ((hfi i).sub (ContDiff.sum fun j _ => (hi j).mul (hfi j)))

omit [DecidableEq ι] in
/-- **Solutions exist for all times** from every distribution, if the fitness is continuously
differentiable. -/
theorem exists_solvesReplicator (hf : ContDiff ℝ 1 f) {x₀ : ι → ℝ} (h0 : IsDistribution x₀) :
    ∃ x : ℝ → ι → ℝ, x 0 = x₀ ∧ SolvesReplicator f x := by
  set F : (ι → ℝ) → ι → ℝ := fun y => replicatorField f (boxClip 1 y) with hF
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    (contDiff_replicatorField hf).locallyLipschitz zero_le_one
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_of_lipschitzWith hL x₀
  have hqp : IsQuasipositive (replicatorField f) := fun c _ i hi => by
    simp [replicatorField, hi]
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i := fun t ht i =>
    nonneg_of_quasipositive hL.locallyLipschitz (hqp.comp_boxClip zero_le_one)
      (fun s _ => (hy s).hasDerivWithinAt) (by rw [hy0]; exact h0.nonneg) ht i
  -- the sum of the fractions is `1`
  have hsum : ∀ T, 0 ≤ T → ∑ i, y T i = 1 := by
    intro T hT
    have hfc : Continuous fun t => meanFitness f (boxClip 1 (y t)) := by
      have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
      have hcl : Continuous fun t => boxClip 1 (y t) := by
        refine continuous_pi fun i => ?_
        exact (((continuous_apply i).comp hyc).min continuous_const).max continuous_const
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hcl).mul
        ((continuous_apply i).comp (hf.continuous.comp hcl))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hfc.continuousOn
    have hd : ∀ t, HasDerivAt (fun u => ∑ i, y u i - 1)
        (meanFitness f (boxClip 1 (y t)) * (1 - ∑ i, boxClip 1 (y t) i)) t := fun t => by
      refine ((HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hy t) i).sub_const 1
        ).congr_deriv ?_
      simp only [replicatorField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, meanFitness]
      ring
    have hclip : ∀ t, 0 ≤ t → |1 - ∑ i, boxClip 1 (y t) i| ≤ |∑ i, y t i - 1| := by
      intro t ht
      have hc : ∀ i, boxClip 1 (y t) i = min (y t i) 1 := fun i =>
        max_eq_left (le_min (hnn t ht i) zero_le_one)
      simp only [hc]
      by_cases hall : ∀ i, y t i ≤ 1
      · simp only [min_eq_left (hall _), abs_sub_comm, le_refl]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      have h1 : 1 ≤ ∑ i, min (y t i) 1 := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => min (y t i) 1)
          (fun i _ => le_min (hnn t ht i) zero_le_one) (Finset.mem_univ j))
        rw [min_eq_right hj.le]
      have h2 : ∑ i, min (y t i) 1 ≤ ∑ i, y t i := Finset.sum_le_sum fun i _ => min_le_left _ _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2
        (h1.trans h2))]
      linarith
    have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := B) (a := 0) (b := T)
      (f := fun u => ∑ i, y u i - 1)
      (f' := fun t => meanFitness f (boxClip 1 (y t)) * (1 - ∑ i, boxClip 1 (y t) i))
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
      (by rw [hy0, h0.sum_eq_one, sub_self]) (fun t ht => by
        rw [norm_mul]
        exact mul_le_mul (hB t (Ico_subset_Icc_self ht)) (hclip t ht.1) (norm_nonneg _)
          ((norm_nonneg _).trans (hB t (Ico_subset_Icc_self ht))))
      T ⟨hT, le_rfl⟩
    exact sub_eq_zero.1 this
  refine ⟨y, hy0, fun t ht => (hy t).hasDerivWithinAt.congr_deriv ?_⟩
  have hle : ∀ i, y t i ≤ 1 := fun i => by
    rw [← hsum t ht]
    exact Finset.single_le_sum (fun j _ => hnn t ht j) (Finset.mem_univ i)
  rw [boxClip_eq_self (hnn t ht) hle]

/-! ### Constant fitness -/

variable {g : ι → ℝ}

omit [DecidableEq ι] in
/-- **The solution for constant fitness**: `x i t = x i 0 e^{g i t}/∑ x j 0 e^{g j t}`. -/
theorem eq_of_constant_fitness (h : SolvesReplicator (fun _ => g) x) (h0 : IsDistribution (x 0))
    {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    x t i = x 0 i * exp (g i * t) / ∑ j, x 0 j * exp (g j * t) := by
  have hf : Continuous fun _ : ι → ℝ => g := continuous_const
  set M := fun s => meanFitness (fun _ => g) (x (max s 0)) with hM
  have hMc : Continuous M :=
    (continuousOn_meanFitness hf h).comp_continuous (continuous_id.max continuous_const)
      fun s => le_max_right s 0
  have he : ∀ j, x t j = x 0 j * exp (g j * t) * exp (-∫ s in (0 : ℝ)..t, M s) := fun j => by
    rw [h.eq_mul_exp hf j ht, intervalIntegral.integral_sub intervalIntegrable_const
      (hMc.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_comm t, sub_eq_add_neg, exp_add, mul_assoc]
  have hs := (h.isDistribution hf h0 ht).sum_eq_one
  simp only [he, ← Finset.sum_mul] at hs
  rw [he i, eq_inv_of_mul_eq_one_right hs, div_eq_mul_inv]

/-- **The fittest type present takes over.** -/
theorem tendsto_fittest (h : SolvesReplicator (fun _ => g) x) (h0 : IsDistribution (x 0)) {i : ι}
    (hi : 0 < x 0 i) (hfit : ∀ j, j ≠ i → 0 < x 0 j → g j < g i) :
    Tendsto (fun t => x t i) atTop (𝓝 1) := by
  have hratio : ∀ j, Tendsto (fun t => x 0 j * exp ((g j - g i) * t)) atTop
      (𝓝 (if j = i then x 0 i else 0)) := by
    intro j
    split_ifs with hj
    · simp [hj]
    rcases (h0.nonneg j).eq_or_lt with h | h
    · simp [← h]
    have := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (sub_neg.2 (hfit j hj h)))).const_mul (x 0 j)
    rwa [mul_zero] at this
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hratio j
  rw [Finset.sum_ite_eq' Finset.univ i fun _ => x 0 i, ite_eq_left (Finset.mem_univ i)] at hsum
  have hlim := (hratio i).div hsum hi.ne'
  rw [ite_eq_left rfl, div_self hi.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : ∀ j, x 0 j * exp ((g j - g i) * t) = x 0 j * exp (g j * t) * exp (-(g i * t)) :=
    fun j => by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
  rw [Pi.div_apply, eq_of_constant_fitness h h0 ht, e i]
  simp only [e, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ (exp_ne_zero _)]

/-! ### Fisher's theorem -/

omit [DecidableEq ι] in
private theorem sum_replicatorField_mul (hx : ∑ i, x 0 i = 1) (v : ι → ℝ) :
    ∑ i, replicatorField f (x 0) i * v i
      = ∑ i, x 0 i * ((f (x 0) i - meanFitness f (x 0)) * (v i - ∑ j, x 0 j * v j)) := by
  have h : ∑ i, x 0 i * (f (x 0) i - meanFitness f (x 0)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, one_mul, meanFitness,
      sub_self]
  have e : ∀ i, x 0 i * ((f (x 0) i - meanFitness f (x 0)) * (v i - ∑ j, x 0 j * v j))
      = replicatorField f (x 0) i * v i
        - x 0 i * (f (x 0) i - meanFitness f (x 0)) * ∑ j, x 0 j * v j := fun i => by
    unfold replicatorField
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul,
    sub_zero]

omit [DecidableEq ι] in
/-- **Fisher's theorem** for constant fitness: the mean fitness increases at the rate of the
variance of the fitness. -/
theorem hasDerivWithinAt_meanFitness (h : SolvesReplicator (fun _ => g) x)
    (h0 : IsDistribution (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => meanFitness (fun _ => g) (x u))
      (fitnessVariance (fun _ => g) (x t)) (Ici 0) t := by
  have hs := (h.isDistribution continuous_const h0 ht).sum_eq_one
  refine (HasDerivWithinAt.fun_sum fun i _ => (h.component ht i).mul_const (g i)).congr_deriv ?_
  refine (sum_replicatorField_mul (f := fun _ => g) (x := fun _ => x t) hs g).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [sq, meanFitness]

/-- The fitness `∑ j, A i j x j` of a game with the payoffs `A`. -/
def linearFitness (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * x j

omit [DecidableEq ι] in
theorem contDiff_linearFitness (A : ι → ι → ℝ) : ContDiff ℝ 1 (linearFitness A) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pi.1 contDiff_id j)

omit [DecidableEq ι] in
/-- **Fisher's theorem** for a symmetric game: `d(x·Ax)/dt = 2 Var`. -/
theorem hasDerivWithinAt_meanFitness_symmetric {A : ι → ι → ℝ} (hA : ∀ i j, A i j = A j i)
    (h : SolvesReplicator (linearFitness A) x) (h0 : IsDistribution (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => meanFitness (linearFitness A) (x u))
      (2 * fitnessVariance (linearFitness A) (x t)) (Ici 0) t := by
  have hs := (h.isDistribution (contDiff_linearFitness A).continuous h0 ht).sum_eq_one
  have hfi : ∀ i, HasDerivWithinAt (fun u => linearFitness A (x u) i)
      (∑ j, A i j * replicatorField (linearFitness A) (x t) j) (Ici 0) t := fun i =>
    HasDerivWithinAt.fun_sum fun j _ => (h.component ht j).const_mul (A i j)
  refine (HasDerivWithinAt.fun_sum fun i _ => (h.component ht i).mul (hfi i)).congr_deriv ?_
  have hswap : ∑ i, x t i * ∑ j, A i j * replicatorField (linearFitness A) (x t) j
      = ∑ i, replicatorField (linearFitness A) (x t) i * linearFitness A (x t) i := by
    simp only [linearFitness, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hA j i]
      ring
  have hv := sum_replicatorField_mul (f := linearFitness A) (x := fun _ => x t) hs
    (linearFitness A (x t))
  have hvar : ∑ i, replicatorField (linearFitness A) (x t) i * linearFitness A (x t) i
      = fitnessVariance (linearFitness A) (x t) := by
    refine hv.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [sq, meanFitness]
  rw [Finset.sum_add_distrib, hswap, two_mul, ← hvar]
  simp only [replicatorField]

end PhysicsMath.StatisticalMechanics.Evolution
