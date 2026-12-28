module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.Encodable
public import PhysicsMath.Mathematics.FinsuppSeries
public import PhysicsMath.StatisticalMechanics.IdealGases.Bosons

/-!
# The ideal Bose gas with countably many one-particle states

The one-particle states `k` form a countable set, such as the plane waves in a box. A microstate of
the gas is a finitely supported function `n : κ →₀ ℕ`: the occupation numbers of finitely many
particles. It has the energy `∑ n k ε k` and the particle number `∑ n k`. There are countably many
microstates, so the states are densities with respect to the counting measure
(`GrandCanonical/Density.lean`). The finite case is in `IdealGases/Bosons.lean`.

The grand partition function converges if `β > 0`, `μ < ε k` for all `k` and
`∑ exp (-β (ε k - μ)) < ∞`. These conditions do not imply that the mean energy is finite, which the
principle of maximum entropy needs: for this `∑ (ε k - μ) exp (-β (ε k - μ)) < ∞` is assumed in
addition.

The σ-algebra on the microstates is any one that contains every point; it is a variable here.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The indistinguishability of the particles, in the choice of the microstates; no interaction, so
  that the energy is the sum of the one-particle energies.

## Main results
- `grandPartitionFunction_fock`: `Ξ = ∏' 1/(1 - exp (-β (ε k - μ)))`
- `meanOccupation_fock`: `⟨n k⟩ = 1/(exp (β (ε k - μ)) - 1)`
- `meanNumber_fock`: `⟨N⟩ = ∑' ⟨n k⟩`
- `isEquilibrium_fock`: the grand canonical distribution is an equilibrium state

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §54
-/

@[expose] public section

open Real MeasureTheory Filter PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {κ : Type*} {ε : κ → ℝ} {β μ : ℝ}

/-- The energy `∑ n k ε k` of the microstate with occupation numbers `n`. -/
noncomputable def fockEnergy (ε : κ → ℝ) (n : κ →₀ ℕ) : ℝ :=
  n.sum fun k a => a * ε k

/-- The number of particles in the microstate `n`. -/
noncomputable def fockNumber (n : κ →₀ ℕ) : ℝ :=
  n.sum fun _ a => (a : ℝ)

/-- The grand canonical distribution of the gas, as a density for the counting measure. -/
noncomputable def fockDistribution [MeasurableSpace (κ →₀ ℕ)] (ε : κ → ℝ) (β μ : ℝ) :
    (κ →₀ ℕ) → ℝ :=
  gibbsDensity Measure.count (grandEnergy (fockEnergy ε) fockNumber μ) β

private theorem grandEnergy_fock (ε : κ → ℝ) (μ : ℝ) (n : κ →₀ ℕ) :
    grandEnergy (fockEnergy ε) fockNumber μ n = n.sum fun k a => a * (ε k - μ) := by
  simp only [grandEnergy, fockEnergy, fockNumber, Finsupp.sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The weight of a microstate factorizes over the occupied one-particle states. -/
private theorem exp_grandEnergy_fock (ε : κ → ℝ) (β μ : ℝ) (n : κ →₀ ℕ) :
    exp (-β * grandEnergy (fockEnergy ε) fockNumber μ n)
      = n.prod fun k a => exp (-β * (ε k - μ)) ^ a := by
  rw [grandEnergy_fock, Finsupp.sum, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only
  rw [← exp_natCast_mul]
  congr 1
  ring

private theorem exp_neg_mul_sub_lt_one (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    exp (-β * (ε k - μ)) < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (sub_pos.mpr (hμ k)))

/-- The mean occupations are summable if the Boltzmann factors are. -/
theorem summable_boseOccupation (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) : Summable (boseOccupation ε β μ) := by
  refine Summable.of_norm_bounded_eventually (hs.mul_left 2) ?_
  filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with k hk
  have h1 := exp_neg_mul_sub_lt_one hβ hμ k
  rw [norm_of_nonneg (boseOccupation_pos hβ hμ k).le, boseOccupation_eq_div hβ hμ,
    div_le_iff₀ (sub_pos.mpr h1)]
  nlinarith [exp_pos (-β * (ε k - μ))]

private theorem tsum_geometric_sub_one (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    ∑' a : ℕ, exp (-β * (ε k - μ)) ^ a - 1 = boseOccupation ε β μ k := by
  have h1 := exp_neg_mul_sub_lt_one hβ hμ k
  have hne := (sub_pos.mpr h1).ne'
  rw [tsum_geometric_of_lt_one (exp_pos _).le h1, boseOccupation_eq_div hβ hμ]
  generalize exp (-β * (ε k - μ)) = x at hne ⊢
  field_simp
  ring

private theorem hasSum_weight_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) :
    HasSum (fun n => exp (-β * grandEnergy (fockEnergy ε) fockNumber μ n))
      (∏' k, (1 - exp (-β * (ε k - μ)))⁻¹) := by
  have h := hasSum_finsupp_prod (f := fun k (a : ℕ) => exp (-β * (ε k - μ)) ^ a)
    (fun _ _ => by positivity) (fun _ => pow_zero _)
    (fun k => summable_geometric_of_lt_one (exp_pos _).le (exp_neg_mul_sub_lt_one hβ hμ k))
    ((summable_boseOccupation hβ hμ hs).congr fun k => (tsum_geometric_sub_one hβ hμ k).symm)
  simp only [tsum_geometric_of_lt_one (exp_pos _).le (exp_neg_mul_sub_lt_one hβ hμ _)] at h
  exact h.congr_fun fun n => exp_grandEnergy_fock ε β μ n

/-- **The grand partition function of bosons** with countably many one-particle states:
`Ξ = ∏' 1/(1 - exp (-β (ε k - μ)))`. -/
theorem grandPartitionFunction_fock [Countable κ] [MeasurableSpace (κ →₀ ℕ)]
    [MeasurableSingletonClass (κ →₀ ℕ)] (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) :
    statePartitionFunction Measure.count (grandEnergy (fockEnergy ε) fockNumber μ) β
      = ∏' k, (1 - exp (-β * (ε k - μ)))⁻¹ := by
  rw [statePartitionFunction, integral_count_eq_tsum]
  exact (hasSum_weight_fock hβ hμ hs).tsum_eq

/-- The weights with one factor `1 + n l`: the sum over the microstates gains the factor
`1/(1 - x_l)`. -/
private theorem hasSum_weight_mul_succ (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) (l : κ) :
    HasSum (fun n => exp (-β * grandEnergy (fockEnergy ε) fockNumber μ n) * (1 + n l))
      ((∏' k, (1 - exp (-β * (ε k - μ)))⁻¹) * (1 - exp (-β * (ε l - μ)))⁻¹) := by
  classical
  set x : κ → ℝ := fun k => exp (-β * (ε k - μ)) with hx
  have hx0 : ∀ k, 0 ≤ x k := fun k => (exp_pos _).le
  have hx1 : ∀ k, x k < 1 := fun k => exp_neg_mul_sub_lt_one hβ hμ k
  set g : κ → ℕ → ℝ := fun k a => (if k = l then 1 + (a : ℝ) else 1) * x k ^ a with hg
  have hgeo : ∀ k, HasSum (fun a => x k ^ a) (1 - x k)⁻¹ := fun k =>
    hasSum_geometric_of_lt_one (hx0 k) (hx1 k)
  have hgl : HasSum (g l) ((1 - x l)⁻¹ * (1 - x l)⁻¹) := by
    have hn : ‖x l‖ < 1 := (norm_of_nonneg (hx0 l)).trans_lt (hx1 l)
    have h := (hgeo l).add (hasSum_coe_mul_geometric_of_norm_lt_one hn)
    have hne := (sub_pos.mpr (hx1 l)).ne'
    have hval : (1 - x l)⁻¹ + x l / (1 - x l) ^ 2 = (1 - x l)⁻¹ * (1 - x l)⁻¹ := by
      field_simp
      ring
    rw [hval] at h
    refine h.congr_fun fun a => ?_
    simp only [hg, ite_true]
    ring
  have hgne : ∀ k, k ≠ l → g k = fun a => x k ^ a := fun k hk => by
    funext a
    simp only [hg, hk, ite_false, one_mul]
  have hsum : ∀ k, ∑' a, g k a
      = (1 - x k)⁻¹ * if k = l then (1 - x l)⁻¹ else 1 := fun k => by
    split_ifs with hk
    · rw [hk, hgl.tsum_eq]
    · rw [hgne k hk, (hgeo k).tsum_eq, mul_one]
  have hmult : Multipliable fun k => (1 - x k)⁻¹ := by
    refine (Real.multipliable_one_add_of_summable (summable_boseOccupation hβ hμ hs)).congr
      fun k => ?_
    rw [← tsum_geometric_sub_one hβ hμ k, (hgeo k).tsum_eq]
    ring
  have h := hasSum_finsupp_prod (f := g)
    (fun k a => mul_nonneg (by split_ifs <;> positivity) (pow_nonneg (hx0 k) a))
    (fun k => by simp [hg])
    (fun k => by
      by_cases hk : k = l
      · rw [hk]; exact hgl.summable
      · rw [hgne k hk]; exact (hgeo k).summable)
    (by
      refine (summable_boseOccupation hβ hμ hs).congr_cofinite ?_
      filter_upwards [(Set.finite_singleton l).compl_mem_cofinite] with k hk
      rw [hgne k hk, ← tsum_geometric_sub_one hβ hμ k])
  have hprod : ∏' k, ∑' a, g k a = (∏' k, (1 - x k)⁻¹) * (1 - x l)⁻¹ := by
    have h1 : HasProd (fun k => if k = l then (1 - x l)⁻¹ else 1) (1 - x l)⁻¹ :=
      hasProd_ite_eq l _
    rw [tprod_congr hsum, hmult.tprod_mul h1.multipliable, h1.tprod_eq]
  rw [hprod] at h
  refine h.congr_fun fun n => ?_
  have hn : (n.prod g) = (n.prod fun k a => x k ^ a) * (1 + n l) := by
    have h1 : (n.prod fun k a => if k = l then 1 + (a : ℝ) else 1) = 1 + n l := by
      rw [Finsupp.prod, Finset.prod_ite_eq']
      split_ifs with hl
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hl, Nat.cast_zero, add_zero]
    rw [← h1, mul_comm]
    exact Finsupp.prod_mul
  rw [hn, exp_grandEnergy_fock]

/-- The series for the mean occupation of the one-particle state `l`, before normalization. -/
private theorem hasSum_weight_mul_occupation (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) (l : κ) :
    HasSum (fun n => exp (-β * grandEnergy (fockEnergy ε) fockNumber μ n) * n l)
      ((∏' k, (1 - exp (-β * (ε k - μ)))⁻¹) * boseOccupation ε β μ l) := by
  have h := (hasSum_weight_mul_succ hβ hμ hs l).sub (hasSum_weight_fock hβ hμ hs)
  have hne := (sub_pos.mpr (exp_neg_mul_sub_lt_one hβ hμ l)).ne'
  have hval : ∀ P : ℝ, P * (1 - exp (-β * (ε l - μ)))⁻¹ - P = P * boseOccupation ε β μ l := by
    intro P
    rw [boseOccupation_eq_div hβ hμ]
    generalize exp (-β * (ε l - μ)) = x at hne ⊢
    field_simp
    ring
  rw [hval] at h
  exact h.congr_fun fun n => by ring

section Expectation

variable [MeasurableSpace (κ →₀ ℕ)] [MeasurableSingletonClass (κ →₀ ℕ)] [Countable κ]

private theorem hasSum_distribution_mul_occupation (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) (l : κ) :
    HasSum (fun n => fockDistribution ε β μ n * n l) (boseOccupation ε β μ l) := by
  have hZ : 0 < ∏' k, (1 - exp (-β * (ε k - μ)))⁻¹ := by
    rw [← (hasSum_weight_fock hβ hμ hs).tsum_eq]
    exact (hasSum_weight_fock hβ hμ hs).summable.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)
  have h := (hasSum_weight_mul_occupation hβ hμ hs l).div_const
    (∏' k, (1 - exp (-β * (ε k - μ)))⁻¹)
  rw [mul_div_cancel_left₀ _ hZ.ne'] at h
  refine h.congr_fun fun n => ?_
  rw [fockDistribution, gibbsDensity, grandPartitionFunction_fock hβ hμ hs, div_mul_eq_mul_div]

/-- **The mean occupation of a one-particle state** is given by the Bose–Einstein distribution. -/
theorem meanOccupation_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) (l : κ) :
    expectation Measure.count (fockDistribution ε β μ) (fun n => n l)
      = boseOccupation ε β μ l := by
  rw [expectation, integral_count_eq_tsum]
  exact (hasSum_distribution_mul_occupation hβ hμ hs l).tsum_eq

/-- The mean of `∑ n k c k` is `∑' c k ⟨n k⟩`, for nonnegative `c`. -/
private theorem hasSum_distribution_mul_sum_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) {c : κ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hcs : Summable fun k => c k * boseOccupation ε β μ k) :
    HasSum (fun n => fockDistribution ε β μ n * n.sum fun k a => a * c k)
      (∑' k, c k * boseOccupation ε β μ k) := by
  have h0 : ∀ n, 0 ≤ fockDistribution ε β μ n := fun n =>
    div_nonneg (exp_pos _).le (integral_nonneg fun _ => (exp_pos _).le)
  set F : κ × (κ →₀ ℕ) → ℝ := fun p => c p.1 * (fockDistribution ε β μ p.2 * p.2 p.1) with hF
  have hk : ∀ k, HasSum (fun n => F (k, n)) (c k * boseOccupation ε β μ k) := fun k =>
    (hasSum_distribution_mul_occupation hβ hμ hs k).mul_left (c k)
  have hFs : Summable F := by
    refine (summable_prod_of_nonneg fun p => ?_).mpr
      ⟨fun k => (hk k).summable, hcs.congr fun k => ((hk k).tsum_eq).symm⟩
    exact mul_nonneg (hc _) (mul_nonneg (h0 _) (Nat.cast_nonneg _))
  have hF' : HasSum F (∑' k, c k * boseOccupation ε β μ k) := by
    have h := hFs.hasSum
    rwa [(h.prod_fiberwise hk).tsum_eq.symm] at h
  have hn : ∀ n : κ →₀ ℕ,
      HasSum (fun k => F (k, n)) (fockDistribution ε β μ n * n.sum fun k a => a * c k) := by
    intro n
    have h : HasSum (fun k => F (k, n)) (∑ k ∈ n.support, F (k, n)) :=
      hasSum_sum_of_ne_finset_zero fun k hk' => by
        simp [hF, Finsupp.notMem_support_iff.mp hk']
    convert h using 1
    rw [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact ((Equiv.prodComm (κ →₀ ℕ) κ).hasSum_iff.mpr hF').prod_fiberwise hn

/-- **The mean particle number** is the sum of the mean occupations. -/
theorem meanNumber_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ))) :
    expectation Measure.count (fockDistribution ε β μ) fockNumber
      = ∑' k, boseOccupation ε β μ k := by
  have h := hasSum_distribution_mul_sum_fock hβ hμ hs (c := fun _ => 1) (fun _ => zero_le_one)
    ((summable_boseOccupation hβ hμ hs).congr fun k => (one_mul _).symm)
  simp only [mul_one, one_mul] at h
  rw [expectation, integral_count_eq_tsum]
  exact h.tsum_eq

/-- The gas has a grand canonical state with finite mean energy if the Boltzmann factors, also
multiplied by the energies, are summable. -/
theorem isGibbsIntegrable_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ)))
    (hE : Summable fun k => (ε k - μ) * exp (-β * (ε k - μ))) :
    IsGibbsIntegrable Measure.count (grandEnergy (fockEnergy ε) fockNumber μ) β := by
  have hw := (hasSum_weight_fock hβ hμ hs).summable
  refine ⟨integrable_count_iff.mpr (summable_norm_iff.mpr hw),
    integrable_count_iff.mpr (summable_norm_iff.mpr ?_)⟩
  have hocc : Summable fun k => (ε k - μ) * boseOccupation ε β μ k := by
    refine Summable.of_norm_bounded_eventually (hE.mul_left 2) ?_
    filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
      with k hk
    have h1 := exp_neg_mul_sub_lt_one hβ hμ k
    have h2 : 0 ≤ ε k - μ := (sub_pos.mpr (hμ k)).le
    have h3 : boseOccupation ε β μ k ≤ 2 * exp (-β * (ε k - μ)) := by
      rw [boseOccupation_eq_div hβ hμ, div_le_iff₀ (sub_pos.mpr h1)]
      nlinarith [exp_pos (-β * (ε k - μ))]
    rw [norm_of_nonneg (mul_nonneg h2 (boseOccupation_pos hβ hμ k).le)]
    exact (mul_le_mul_of_nonneg_left h3 h2).trans_eq (by ring)
  have h := (hasSum_distribution_mul_sum_fock hβ hμ hs (c := fun k => ε k - μ)
    (fun k => (sub_pos.mpr (hμ k)).le) hocc).summable.mul_left
    (statePartitionFunction Measure.count (grandEnergy (fockEnergy ε) fockNumber μ) β)
  have hZ :
      statePartitionFunction Measure.count (grandEnergy (fockEnergy ε) fockNumber μ) β ≠ 0 := by
    rw [statePartitionFunction, integral_count_eq_tsum]
    exact (hw.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)).ne'
  refine h.congr fun n => ?_
  rw [← grandEnergy_fock, fockDistribution, gibbsDensity, ← mul_assoc, mul_div_cancel₀ _ hZ]

/-- **The grand canonical distribution of the Bose gas is an equilibrium state** for the function
`E - μ N`: it has the largest entropy among all states with the same mean of `E - μ N`. -/
theorem isEquilibrium_fock (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    (hs : Summable fun k => exp (-β * (ε k - μ)))
    (hE : Summable fun k => (ε k - μ) * exp (-β * (ε k - μ))) :
    IsEquilibrium Measure.count (grandEnergy (fockEnergy ε) fockNumber μ)
      (expectation Measure.count (fockDistribution ε β μ)
        (grandEnergy (fockEnergy ε) fockNumber μ))
      (fockDistribution ε β μ) :=
  isEquilibrium_gibbsDensity (isGibbsIntegrable_fock hβ hμ hs hE)

end Expectation

end PhysicsMath.StatisticalMechanics.IdealGases
