module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.CooperativeSystem
public import PhysicsMath.Mathematics.LinearODE
public import PhysicsMath.StatisticalMechanics.Canonical.Basic
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Postulates

/-!
# Solutions of the master equation

For continuous rates the master equation has a solution for every initial distribution. The total
probability is conserved, nonnegative probabilities stay nonnegative and positive ones stay
positive, and the solution is unique.

## Main results
- `exists_solution`: existence for all times
- `sum_eq_of_solves`: conservation of probability
- `nonneg_of_solves`, `pos_of_solves`: positivity
- `eq_of_solves`: uniqueness
- `isDistribution_of_solves`: a probability distribution stays one
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℝ → ι → ι → ℝ} {p q : ℝ → ι → ℝ} {τ : ℝ}

/-- Probability only moves between microstates: the gains and losses add up to zero. -/
theorem sum_masterRHS (r : ι → ι → ℝ) (p : ι → ℝ) : ∑ i, masterRHS r p i = 0 := by
  simp only [masterRHS, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, sub_self]

/-- **The master equation tested with a function of the microstate**: `∑ i, (p' i) g i` is the sum
of the increments `g j - g i` of all jumps, weighted with their fluxes. -/
theorem sum_masterRHS_mul_eq (r : ι → ι → ℝ) (p g : ι → ℝ) :
    ∑ i, masterRHS r p i * g i = ∑ i, ∑ j, flux r p i j * (g j - g i) := by
  simp only [masterRHS, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

omit [Fintype ι] in
/-- The flux is additive in the distribution. -/
theorem flux_sub (r : ι → ι → ℝ) (p q : ι → ℝ) (i j : ι) :
    flux r (fun k => p k - q k) i j = flux r p i j - flux r q i j := by
  unfold flux
  split_ifs <;> ring

/-- The master equation is linear. -/
theorem masterRHS_sub (r : ι → ι → ℝ) (p q : ι → ℝ) (i : ι) :
    masterRHS r (fun k => p k - q k) i = masterRHS r p i - masterRHS r q i := by
  simp only [masterRHS, flux_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The right-hand side of the master equation as a continuous linear map of the distribution. -/
noncomputable def masterOperator (r : ι → ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := masterRHS r
      map_add' := fun a b => by
        funext i
        simp only [Pi.add_apply, masterRHS, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [flux, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun c a => by
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, masterRHS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [flux, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring }

@[simp]
theorem masterOperator_apply (r : ι → ι → ℝ) (p : ι → ℝ) : masterOperator r p = masterRHS r p :=
  (rfl)

/-- **A linear system `y' = K y + g(t)` with the matrix of the master equation has only one
solution** for a given value at `0`, at all times. -/
theorem eq_of_hasDerivAt_masterRHS_add {r : ι → ι → ℝ} {g y z : ℝ → ι → ℝ}
    (hy : ∀ t i, HasDerivAt (fun u => y u i) (masterRHS r (y t) i + g t i) t)
    (hz : ∀ t i, HasDerivAt (fun u => z u i) (masterRHS r (z t) i + g t i) t)
    (h0 : y 0 = z 0) : y = z := by
  have h : ∀ w : ℝ → ι → ℝ,
      (∀ t i, HasDerivAt (fun u => w u i) (masterRHS r (w t) i + g t i) t) →
      ∀ t, HasDerivAt w (masterOperator r (w t) + g t) t := fun w hw t =>
    hasDerivAt_pi.mpr fun i => by simpa using hw t i
  refine ODE_solution_unique_univ (v := fun t x => masterOperator r x + g t)
    (s := fun _ => univ) (K := ‖masterOperator r‖₊) (t₀ := 0) (fun t => ?_)
    (fun t => ⟨h y hy t, mem_univ _⟩) (fun t => ⟨h z hz t, mem_univ _⟩) h0
  refine (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
  rw [dist_add_right]
  exact (masterOperator r).lipschitzWith.dist_le_mul a b

omit [Fintype ι] in
/-- The fluxes along a continuous curve of distributions with continuous rates are continuous. -/
theorem continuousOn_flux {s : Set ℝ} (hr : ∀ i j, ContinuousOn (fun t => r t i j) s)
    (hp : ∀ i, ContinuousOn (fun t => p t i) s) (i j : ι) :
    ContinuousOn (fun t => flux (r t) (p t) i j) s := by
  unfold flux
  split_ifs
  exacts [continuousOn_const, (hp i).mul (hr i j)]

/-- The matrix `K` of the master equation `p' i = ∑ j, K i j p j`. -/
private def generator (r : ι → ι → ℝ) (i j : ι) : ℝ :=
  (if j = i then 0 else r j i) - if j = i then ∑ k, (if i = k then 0 else r i k) else 0

private theorem sum_generator (r : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    ∑ j, generator r i j * p j = masterRHS r p i := by
  simp only [generator, masterRHS, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold flux
    split_ifs <;> ring

private theorem continuousOn_generator {s : Set ℝ}
    (hr : ∀ i j, ContinuousOn (fun t => r t i j) s) (i j : ι) :
    ContinuousOn (fun t => generator (r t) i j) s := by
  unfold generator
  refine ContinuousOn.sub ?_ ?_
  · split_ifs
    exacts [continuousOn_const, hr j i]
  · split_ifs
    · refine continuousOn_finsetSum _ fun k _ => ?_
      split_ifs
      exacts [continuousOn_const, hr i k]
    · exact continuousOn_const

/-- **The master equation has a solution** for every initial vector, if the rates are
continuous. -/
theorem exists_solution (hr : ∀ i j, Continuous fun t => r t i j) (p₀ : ι → ℝ) :
    ∃ p : ℝ → ι → ℝ, p 0 = p₀ ∧ SolvesMasterEquation r p univ := by
  set A : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun t =>
    ∑ i, ∑ j, generator (r t) i j
      • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).smulRight
          (Pi.single i 1 : ι → ℝ) with hA
  have hAc : Continuous A := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have h : Continuous fun t => generator (r t) i j := by
      rw [← continuousOn_univ]
      exact continuousOn_generator (fun i j => (hr i j).continuousOn) i j
    exact h.fun_smul continuous_const
  have hAv : ∀ t v i, A t v i = masterRHS (r t) v i := fun t v i => by
    rw [← sum_generator]
    simp only [hA, _root_.sum_apply, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_linear hAc (g := fun _ => 0) continuous_const p₀
  refine ⟨y, hy0, fun t _ i => ?_⟩
  have h := hasDerivAt_pi.mp (hy t) i
  rw [add_zero, hAv] at h
  exact h.hasDerivWithinAt

/-- **Conservation of probability.** -/
theorem sum_eq_of_solves (h : SolvesMasterEquation r p (Icc 0 τ)) :
    ∀ t ∈ Icc 0 τ, ∑ i, p t i = ∑ i, p 0 i := by
  have hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun u => ∑ i, p u i) 0 (Icc 0 τ) t := fun t ht => by
    have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => h t ht i
    rwa [sum_masterRHS] at this
  refine constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt) fun t ht => ?_
  exact (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private theorem hyps (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (h : SolvesMasterEquation r p (Icc 0 τ)) :
    (∀ i j, ContinuousOn (fun t => generator (r t) i j) (Icc 0 τ)) ∧
      (∀ t ∈ Icc 0 τ, ∀ i j, i ≠ j → 0 ≤ generator (r t) i j) ∧
      ∀ t ∈ Icc 0 τ, ∀ i,
        HasDerivWithinAt (fun s => p s i) (∑ j, generator (r t) i j * p t j) (Icc 0 τ) t := by
  refine ⟨continuousOn_generator hr, fun t ht i j hij => ?_, fun t ht i => ?_⟩
  · rw [generator, ite_eq_right hij.symm, ite_eq_right hij.symm, sub_zero]
    exact hrate t ht j i hij.symm
  · rw [sum_generator]
    exact h t ht i

/-- **Nonnegative probabilities stay nonnegative.** -/
theorem nonneg_of_solves (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (h : SolvesMasterEquation r p (Icc 0 τ))
    (h0 : ∀ i, 0 ≤ p 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 ≤ p t i :=
  nonneg_of_cooperative (hyps hr hrate h).1 (hyps hr hrate h).2.1 (hyps hr hrate h).2.2 h0

/-- **Positive probabilities stay positive.** -/
theorem pos_of_solves (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (h : SolvesMasterEquation r p (Icc 0 τ))
    (h0 : ∀ i, 0 < p 0 i) : ∀ t ∈ Icc 0 τ, ∀ i, 0 < p t i :=
  pos_of_cooperative (hyps hr hrate h).1 (hyps hr hrate h).2.1 (hyps hr hrate h).2.2 h0

/-- A probability distribution stays a probability distribution. -/
theorem isDistribution_of_solves (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (h : SolvesMasterEquation r p (Icc 0 τ))
    (h0 : IsDistribution (p 0)) : ∀ t ∈ Icc 0 τ, IsDistribution (p t) := fun t ht =>
  ⟨nonneg_of_solves hr hrate h h0.nonneg t ht,
    (sum_eq_of_solves h t ht).trans h0.sum_eq_one⟩

/-- **The solution is unique**, for rates of any sign. -/
theorem eq_of_solves (hr : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ))
    (hp : SolvesMasterEquation r p (Icc 0 τ)) (hq : SolvesMasterEquation r q (Icc 0 τ))
    (h0 : p 0 = q 0) : ∀ t ∈ Icc 0 τ, p t = q t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => ∑ i, ∑ j, |generator (r t) i j|) (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (continuousOn_generator hr i j).abs)
  have hlip : ∀ t ∈ Ico 0 τ, LipschitzOnWith K.toNNReal (fun x => masterRHS (r t) x) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t (Ico_subset_Icc_self ht))
    rw [Real.coe_toNNReal K hK0, dist_eq_norm, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg _))]
    intro i
    have hrow : ∑ j, |generator (r t) i j| ≤ K := by
      refine le_trans ?_ ((Real.le_norm_self _).trans (hK t (Ico_subset_Icc_self ht)))
      exact Finset.single_le_sum
        (f := fun i => ∑ j, |generator (r t) i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [Pi.sub_apply, ← sum_generator, ← sum_generator, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_trans (Finset.sum_le_sum (g := fun j =>
      |generator (r t) i j| * ‖x - y‖) fun j _ => ?_) (Finset.sum_mul _ _ _).ge)
      (mul_le_mul_of_nonneg_right hrow (norm_nonneg (x - y)))
    rw [← mul_sub, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) j) (abs_nonneg _)
  have hd : ∀ {a : ℝ → ι → ℝ}, SolvesMasterEquation r a (Icc 0 τ) →
      ContinuousOn a (Icc 0 τ) ∧
        ∀ t ∈ Ico 0 τ, HasDerivWithinAt a (masterRHS (r t) (a t)) (Ici t) t := by
    intro a ha
    have h : ∀ t ∈ Icc 0 τ, HasDerivWithinAt a (masterRHS (r t) (a t)) (Icc 0 τ) t :=
      fun t ht => hasDerivWithinAt_pi.mpr (ha t ht)
    exact ⟨fun t ht => (h t ht).continuousWithinAt, fun t ht =>
      (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => masterRHS (r t) x)
    (s := fun _ => univ) hlip (hd hp).1 (hd hp).2 (fun _ _ => mem_univ _) (hd hq).1 (hd hq).2
    (fun _ _ => mem_univ _) h0

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
