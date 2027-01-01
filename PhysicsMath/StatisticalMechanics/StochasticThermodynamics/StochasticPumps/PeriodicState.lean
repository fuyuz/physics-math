module

public import PhysicsMath.Mathematics.CompactConvexFixedPoint
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# A driven system has a periodic state

For continuous rates and any time `τ ≥ 0` there is a probability distribution that the master
equation brings back to itself after the time `τ`. The map from the initial to the final
distribution is linear and sends the simplex into itself. For rates of period `τ` the solution is
the periodic state of the driven system.

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`).

## Main results
- `exists_periodic_solution`

## Not covered
Uniqueness of the periodic state and the approach to it; rates that jump in time
(`ThreeStatePump.lean` solves such a protocol explicitly).

## References
- A. Markov, *Quelques théorèmes sur les ensembles abéliens*, Dokl. Akad. Nauk SSSR **10**, 311
  (1936), for the fixed point
- S. Kakutani, *Two fixed-point theorems concerning bicompact convex sets*, Proc. Imp. Acad. Tokyo
  **14**, 242 (1938), for the fixed point
-/

@[expose] public section

open Set

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {r : ℝ → ι → ι → ℝ} {τ : ℝ}

/-- **There is a periodic state**: some probability distribution returns to itself after the time
`τ`. -/
theorem exists_periodic_solution (hr : ∀ i j, Continuous fun t => r t i j)
    (hrate : ∀ t ∈ Icc 0 τ, IsRateMatrix (r t)) (hτ : 0 ≤ τ) :
    ∃ p : ℝ → ι → ℝ, SolvesMasterEquation r p (Icc 0 τ) ∧ p τ = p 0 ∧ IsDistribution (p 0) := by
  choose S hS0 hS using fun p₀ : ι → ℝ => exists_solution hr p₀
  have hSI : ∀ p₀, SolvesMasterEquation r (S p₀) (Icc 0 τ) := fun p₀ t _ i =>
    (hS p₀ t (mem_univ t) i).mono (subset_univ _)
  have hτm : τ ∈ Icc (0 : ℝ) τ := right_mem_Icc.2 hτ
  have hc : ∀ i j, ContinuousOn (fun t => r t i j) (Icc 0 τ) := fun i j => (hr i j).continuousOn
  -- The map over one period is linear, because the solution is unique.
  set P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun p₀ => S p₀ τ
      map_add' := fun a b => by
        refine eq_of_solves (q := fun t => S a t + S b t) hc (hSI _) (fun t ht i => ?_)
          (by simp only [hS0]) τ hτm
        have h := (hSI a t ht i).add (hSI b t ht i)
        simp only [← masterOperator_apply] at h ⊢
        rw [map_add]
        exact h
      map_smul' := fun c a => by
        refine eq_of_solves (q := fun t => c • S a t) hc (hSI _) (fun t ht i => ?_)
          (by simp only [hS0]) τ hτm
        have h := (hSI a t ht i).const_mul c
        simp only [← masterOperator_apply] at h ⊢
        rw [map_smul]
        exact h } with hP
  set K : Set (ι → ℝ) := {x | IsDistribution x} with hK
  have hmaps : MapsTo P.toContinuousLinearMap K K := fun x hx =>
    isDistribution_of_solves hc hrate (hSI x) (by rw [hS0]; exact hx) τ hτm
  have hKcomp : IsCompact K := by
    have e : K = (univ.pi fun _ : ι => Icc (0 : ℝ) 1) ∩ {x | ∑ i, x i = 1} := by
      ext x
      refine ⟨fun h => ⟨fun i _ => ⟨h.nonneg i, h.sum_eq_one ▸ Finset.single_le_sum
        (fun j _ => h.nonneg j) (Finset.mem_univ i)⟩, h.sum_eq_one⟩,
        fun h => ⟨fun i => (h.1 i (mem_univ i)).1, h.2⟩⟩
    rw [e]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.sum_eq_one, hy.sum_eq_one, mul_one, hab]
  obtain ⟨x, hx, hfix⟩ := exists_isFixedPt_of_mapsTo P.toContinuousLinearMap hKcomp hKconv
    ⟨_, isDistribution_single (Classical.arbitrary ι)⟩ hmaps
  refine ⟨S x, hSI x, ?_, ?_⟩
  · rw [hS0]
    exact hfix
  · rw [hS0]
    exact hx

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
