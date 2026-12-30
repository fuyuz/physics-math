module

public import PhysicsMath.StatisticalMechanics.OrderingDynamics.TwoTime
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.VoterModel

/-!
# Duality of the voter model: two walks that coalesce

The pair correlations `⟨σ_i σ_j⟩` of the voter model evolve like an observable of two walkers on
the sites: each jumps from `k` to `l` at rate `a_kl`, independently while they are at different
sites, and together once they have met. Hence `⟨σ_i σ_j⟩_t` is the mean of the initial
correlation at the positions of the two walkers started at `i` and `j`.

## Physical assumptions
Those of `VoterModel.lean`.

## Main definitions
- `coalescingRates a`: the rates of the two walkers

## Main results
- `pairSpin_eq_transitionOp`

## References
- P. Clifford, A. Sudbury, *A model for spatial conflict*, Biometrika **60**, 581 (1973)
- R. A. Holley, T. M. Liggett, *Ergodic Theorems for Weakly Interacting Infinite Systems and the
  Voter Model*, Ann. Probab. **3**, 643 (1975)
-/

@[expose] public section

open Finset Set NormedSpace
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {V : Type*} [Fintype V] [DecidableEq V] {a : V → V → ℝ}

/-- The rates of two walkers on `V` that move independently until they meet and together
afterwards. -/
noncomputable def coalescingRates (a : V → V → ℝ) (x y : V × V) : ℝ :=
  if x.1 = x.2 then (if y.1 = y.2 then a x.1 y.1 else 0)
  else (if y.2 = x.2 then a x.1 y.1 else 0) + (if y.1 = x.1 then a x.2 y.2 else 0)

omit [Fintype V] in
theorem isRateMatrix_coalescingRates (ha : ∀ i j, 0 ≤ a i j) : IsRateMatrix (coalescingRates a) :=
  fun x y _ => by
    unfold coalescingRates
    split_ifs
    exacts [ha _ _, le_rfl, add_nonneg (ha _ _) (ha _ _), add_nonneg (ha _ _) le_rfl,
      add_nonneg le_rfl (ha _ _), add_nonneg le_rfl le_rfl]

/-- The equation of the pair correlations is the backward equation of the two walkers. -/
theorem hasDerivWithinAt_pairSpin {p : ℝ → (V → ℤˣ) → ℝ} {s : Set ℝ} {t : ℝ}
    (hp : SolvesMasterEquation (fun _ => voterRates a) p s) (ht : t ∈ s)
    (hsum : ∀ u ∈ s, ∑ σ, p u σ = 1) (x : V × V) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ x.1 * spin σ x.2)
      (backwardOp (coalescingRates a)
        (fun y => meanOf (p t) fun σ => spin σ y.1 * spin σ y.2) x) s t := by
  obtain ⟨i, j⟩ := x
  set C : V × V → ℝ := fun y => meanOf (p t) fun σ => spin σ y.1 * spin σ y.2 with hC
  have hdiag : ∀ u ∈ s, ∀ k, (meanOf (p u) fun σ => spin σ k * spin σ k) = 1 := fun u hu k => by
    simp only [meanOf, spin_mul_self, mul_one, hsum u hu]
  rw [backwardOp_apply]
  dsimp only
  rcases eq_or_ne i j with rfl | hij
  · have h0 : ∑ y, coalescingRates a (i, i) y * (C y - C (i, i)) = 0 := by
      refine sum_eq_zero fun y _ => ?_
      obtain ⟨k, l⟩ := y
      unfold coalescingRates
      rw [ite_eq_left (show (i, i).1 = (i, i).2 from rfl)]
      split_ifs with h
      · dsimp only at h
        subst h
        simp only [hC, hdiag t ht, sub_self, mul_zero]
      · rw [zero_mul]
    rw [h0]
    exact (hasDerivWithinAt_const t s (1 : ℝ)).congr (fun u hu => hdiag u hu i) (hdiag t ht i)
  have h := hasDerivWithinAt_meanOf ht hp fun σ => spin σ i * spin σ j
  refine h.congr_deriv ?_
  have hsplit : ∑ y, coalescingRates a (i, j) y * (C y - C (i, j))
      = ∑ k, a i k * (C (k, j) - C (i, j)) + ∑ k, a j k * (C (i, k) - C (i, j)) := by
    simp only [coalescingRates, ite_eq_right hij, add_mul, sum_add_distrib, ite_mul, zero_mul,
      Fintype.sum_prod_type]
    congr 1
    · simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    · rw [sum_comm]
      simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  have hgen : ∀ σ, generatorOn flipSpin (voterRate a) (fun σ => spin σ i * spin σ j) σ
      = ∑ k, a i k * (spin σ k * spin σ j - spin σ i * spin σ j)
        + ∑ k, a j k * (spin σ i * spin σ k - spin σ i * spin σ j) := by
    intro σ
    rw [generatorOn_spin_mul _ hij, voterRate, voterRate, ← sum_add_distrib, ← sum_add_distrib,
      mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    linear_combination (a i k * spin σ k * spin σ j) * spin_mul_self σ i
      + (a j k * spin σ i * spin σ k) * spin_mul_self σ j
  rw [hsplit]
  simp only [hC, meanOf, hgen, mul_add, sum_add_distrib, mul_sum, ← sum_sub_distrib]
  congr 1 <;>
  · rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun σ _ => by ring

/-- **Duality**: the pair correlations at the time `t` are the initial ones, averaged over the
positions of two coalescing walkers run for the time `t`. -/
theorem pairSpin_eq_transitionOp {p : ℝ → (V → ℤˣ) → ℝ}
    (hp : SolvesMasterEquation (fun _ => voterRates a) p (Ici 0))
    (h0 : ∑ σ, p 0 σ = 1) {t : ℝ} (ht : 0 ≤ t) (i j : V) :
    (meanOf (p t) fun σ => spin σ i * spin σ j)
      = transitionOp (coalescingRates a) t
        (fun y => meanOf (p 0) fun σ => spin σ y.1 * spin σ y.2) (i, j) := by
  set C : ℝ → V × V → ℝ := fun u y => meanOf (p u) fun σ => spin σ y.1 * spin σ y.2 with hC
  set L := backwardOp (coalescingRates a) with hL
  have hsum : ∀ u ∈ Ici (0 : ℝ), ∑ σ, p u σ = 1 := fun u hu =>
    (sum_eq_of_solves (r := fun _ => voterRates a) (τ := u)
      (fun v hv σ => (hp v hv.1 σ).mono Icc_subset_Ici_self) u ⟨hu, le_rfl⟩).trans h0
  have hCd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt C (L (C u)) (Ici 0) u := fun u hu =>
    hasDerivWithinAt_pi.2 fun y => hasDerivWithinAt_pairSpin hp hu hsum y
  set G : ℝ → V × V → ℝ := fun u => transitionOp (coalescingRates a) (t - u) (C u) with hG
  have hGd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt G 0 (Ici 0) u := fun u hu => by
    have hP : HasDerivAt (fun u => transitionOp (coalescingRates a) (t - u))
        (-(transitionOp (coalescingRates a) (t - u) * L)) u := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - u)).scomp u
        ((hasDerivAt_id u).const_sub t)
      rwa [neg_one_smul] at h
    refine (hP.hasDerivWithinAt.clm_apply (hCd u hu)).congr_deriv ?_
    rw [neg_apply, mul_apply_eq_comp, neg_add_cancel]
  have h : G t = G 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu => ((hGd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun u hu => (hGd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  have h1 : G t = C t := by
    simp only [hG, sub_self, transitionOp_zero]
  have h2 : G 0 = transitionOp (coalescingRates a) t (C 0) := by
    simp only [hG, sub_zero]
  rw [h1, h2] at h
  exact congrFun h (i, j)

end PhysicsMath.StatisticalMechanics.OrderingDynamics
