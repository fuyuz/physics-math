module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Cast
public import PhysicsMath.Mathematics.BoseOccupation
public import PhysicsMath.Mathematics.PiSeries
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs

/-!
# The ideal Bose gas with finitely many one-particle states

Identical bosons without interaction, with finitely many one-particle states `k` of energies
`ε k`. A microstate of the gas is the function `n : κ → ℕ` that says how many particles are in each
one-particle state; it does not matter which of the identical particles they are. This is part of
the description of the system. There are countably infinitely many microstates, so the states are
densities with respect to the counting measure (`GrandCanonical/Density.lean`).

The grand canonical distribution exists for `β > 0` exactly if `μ < ε k` for all `k`
(`summable_weight_boson_iff_of_pos`). The results below assume these two conditions.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The indistinguishability of the particles, in the choice of the microstates; no interaction, so
  that the energy is the sum of the one-particle energies.

## Main results
- `summable_weight_boson_iff`: the series `Ξ` converges exactly if all `exp (-β (ε k - μ)) < 1`
- `grandPartitionFunction_boson`: `Ξ = ∏ 1/(1 - exp (-β (ε k - μ)))`
- `isEquilibrium_boson`: the grand canonical distribution maximizes the entropy
- `expectation_prod_boson`: the occupations are independent, with geometric distributions
- `meanOccupation_boson`: `n k = 1/(exp (β (ε k - μ)) - 1)`
- `occupationVariance_boson`: the variance is `n (n + 1)`
- `meanNumber_boson`, `meanEnergy_boson`, `entropy_boson`
- `meanNumber_boson_eq_deriv`: `⟨N⟩ = β⁻¹ ∂ log Ξ/∂μ`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §54, §55
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases

variable {κ : Type*} [Fintype κ] {ε : κ → ℝ} {β μ : ℝ}

/-- The energy `∑ n k ε k` of the microstate with occupation numbers `n`. -/
def bosonEnergy (ε : κ → ℝ) (n : κ → ℕ) : ℝ :=
  ∑ k, n k * ε k

/-- The number of particles in the microstate `n`. -/
def bosonNumber (n : κ → ℕ) : ℝ :=
  ∑ k, (n k : ℝ)

/-- The **Bose–Einstein distribution** `1/(exp (β (ε k - μ)) - 1)`. It is an occupation number only
if `β (ε k - μ) > 0`. -/
noncomputable def boseOccupation (ε : κ → ℝ) (β μ : ℝ) (k : κ) : ℝ :=
  1 / (exp (β * (ε k - μ)) - 1)

/-- The occupation of a state is `1/(eˣ - 1)` at `x = β(ε - μ)`, the function also used for
photons (`Mathematics/BoseOccupation.lean`). -/
theorem boseOccupation_eq_bose {κ : Type*}
    (ε : κ → ℝ) (β μ : ℝ) (k : κ) :
    boseOccupation ε β μ k = bose (β * (ε k - μ)) :=
  one_div _

/-- The grand canonical distribution of the Bose gas, as a density for the counting measure. -/
noncomputable def boseDistribution (ε : κ → ℝ) (β μ : ℝ) : (κ → ℕ) → ℝ :=
  gibbsDensity Measure.count (grandEnergy (bosonEnergy ε) bosonNumber μ) β

/-- The grand partition function `Ξ` of the Bose gas. It is zero, by the convention for divergent
integrals, if the series does not converge. -/
noncomputable def bosePartitionFunction (ε : κ → ℝ) (β μ : ℝ) : ℝ :=
  statePartitionFunction Measure.count (grandEnergy (bosonEnergy ε) bosonNumber μ) β

/-- The weight of a microstate factorizes over the one-particle states. -/
private theorem exp_grandEnergy_boson (ε : κ → ℝ) (β μ : ℝ) (n : κ → ℕ) :
    exp (-β * grandEnergy (bosonEnergy ε) bosonNumber μ n)
      = ∏ k, exp (-β * (ε k - μ)) ^ n k := by
  simp only [← exp_natCast_mul]
  rw [← exp_sum]
  congr 1
  rw [grandEnergy, bosonEnergy, bosonNumber, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

omit [Fintype κ] in
/-- For `μ` below every level the Boltzmann factor `e^{-β(ε-μ)}` is below `1`. -/
theorem exp_lt_one_of (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    exp (-β * (ε k - μ)) < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (sub_pos.mpr (hμ k)))

private theorem hasSum_weight (h : ∀ k, exp (-β * (ε k - μ)) < 1) :
    HasSum (fun n => exp (-β * grandEnergy (bosonEnergy ε) bosonNumber μ n))
      (∏ k, (1 - exp (-β * (ε k - μ)))⁻¹) := by
  simp only [exp_grandEnergy_boson]
  have := hasSum_pi_prod (f := fun k (a : ℕ) => exp (-β * (ε k - μ)) ^ a)
    (fun k => summable_geometric_of_lt_one (exp_pos _).le (h k)) (fun k a => by positivity)
  simpa only [tsum_geometric_of_lt_one (exp_pos _).le (h _)] using this

/-- **The series for `Ξ` converges exactly if `exp (-β (ε k - μ)) < 1` for every `k`.** -/
theorem summable_weight_boson_iff (ε : κ → ℝ) (β μ : ℝ) :
    Summable (fun n => exp (-β * grandEnergy (bosonEnergy ε) bosonNumber μ n))
      ↔ ∀ k, exp (-β * (ε k - μ)) < 1 := by
  refine ⟨fun h k => ?_, fun h => (hasSum_weight h).summable⟩
  classical
  have h1 := h.comp_injective (Pi.single_injective (M := fun _ : κ => ℕ) k)
  have h2 : (fun n => exp (-β * grandEnergy (bosonEnergy ε) bosonNumber μ n)) ∘ Pi.single k
      = fun a : ℕ => exp (-β * (ε k - μ)) ^ a := by
    funext a
    rw [Function.comp_apply, exp_grandEnergy_boson, Finset.prod_eq_single k]
    · rw [Pi.single_eq_same]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl, pow_zero]
    · exact fun h => absurd (Finset.mem_univ k) h
  rw [h2, summable_geometric_iff_norm_lt_one, norm_of_nonneg (exp_pos _).le] at h1
  exact h1

/-- For `β > 0` the series for `Ξ` converges exactly if the chemical potential is below all
one-particle energies. -/
theorem summable_weight_boson_iff_of_pos (ε : κ → ℝ) (hβ : 0 < β) (μ : ℝ) :
    Summable (fun n => exp (-β * grandEnergy (bosonEnergy ε) bosonNumber μ n))
      ↔ ∀ k, μ < ε k := by
  rw [summable_weight_boson_iff]
  refine forall_congr' fun k => ?_
  rw [exp_lt_one_iff, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hβ, sub_pos]

/-- **The grand partition function of bosons**: `Ξ = ∏ 1/(1 - exp (-β (ε k - μ)))`. -/
theorem grandPartitionFunction_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    bosePartitionFunction ε β μ = ∏ k, (1 - exp (-β * (ε k - μ)))⁻¹ := by
  rw [bosePartitionFunction, statePartitionFunction, integral_count_eq_tsum]
  exact (hasSum_weight (exp_lt_one_of hβ hμ)).tsum_eq

private theorem bosePartitionFunction_pos (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    0 < bosePartitionFunction ε β μ := by
  rw [grandPartitionFunction_boson hβ hμ]
  exact Finset.prod_pos fun k _ => inv_pos.mpr (sub_pos.mpr (exp_lt_one_of hβ hμ k))

/-- The distribution is a product of geometric distributions. -/
theorem boseDistribution_eq_prod (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (n : κ → ℕ) :
    boseDistribution ε β μ n
      = ∏ k, (1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ n k := by
  have h := grandPartitionFunction_boson hβ hμ
  rw [bosePartitionFunction] at h
  rw [boseDistribution, gibbsDensity, h, exp_grandEnergy_boson, Finset.prod_inv_distrib,
    div_inv_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

private theorem summable_distribution_mul_prod (hβ : 0 < β) (hμ : ∀ k, μ < ε k)
    {g : κ → ℕ → ℝ} (hg0 : ∀ k a, 0 ≤ g k a)
    (hg : ∀ k, Summable fun a => g k a * exp (-β * (ε k - μ)) ^ a) :
    HasSum (fun n => boseDistribution ε β μ n * ∏ k, g k (n k))
      (∏ k, ∑' a, g k a * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a)) := by
  have h1 : ∀ k, 0 ≤ 1 - exp (-β * (ε k - μ)) := fun k =>
    (sub_pos.mpr (exp_lt_one_of hβ hμ k)).le
  have h := hasSum_pi_prod
    (f := fun k a => g k a * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a))
    (fun k => ((hg k).mul_left (1 - exp (-β * (ε k - μ)))).congr fun a => by ring)
    (fun k a => mul_nonneg (hg0 k a) (mul_nonneg (h1 k) (by positivity)))
  refine h.congr_fun fun n => ?_
  rw [boseDistribution_eq_prod hβ hμ, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => mul_comm _ _

/-- **The occupation numbers are independent**, and each has the geometric distribution
`(1 - x) x ^ a` with `x = exp (-β (ε k - μ))`. -/
theorem expectation_prod_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) {g : κ → ℕ → ℝ}
    (hg0 : ∀ k a, 0 ≤ g k a)
    (hg : ∀ k, Summable fun a => g k a * exp (-β * (ε k - μ)) ^ a) :
    expectation Measure.count (boseDistribution ε β μ) (fun n => ∏ k, g k (n k))
      = ∏ k, ∑' a, g k a * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a) := by
  rw [expectation, integral_count_eq_tsum]
  exact (summable_distribution_mul_prod hβ hμ hg0 hg).tsum_eq

/-! ### Moments of the occupation numbers -/

private theorem hasSum_sq_mul_geometric {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun a : ℕ => (a : ℝ) ^ 2 * x ^ a) (x * (1 + x) / (1 - x) ^ 3) := by
  have hx : ‖x‖ < 1 := by rwa [norm_of_nonneg h0]
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 hx).mul_left 2).sub
    ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left 3)).sub
    ((hasSum_geometric_of_lt_one h0 h1).mul_left 2)
  have hne : (1 : ℝ) - x ≠ 0 := (sub_pos.mpr h1).ne'
  have hval : 2 * (1 / (1 - x) ^ (2 + 1)) - 3 * (x / (1 - x) ^ 2) - 2 * (1 - x)⁻¹
      = x * (1 + x) / (1 - x) ^ 3 := by
    field_simp
    ring
  rw [hval] at h
  refine h.congr_fun fun a => ?_
  rw [Nat.cast_choose_two]
  push_cast
  ring

omit [Fintype κ] in
/-- `1/(exp y - 1) = x/(1 - x)` with `x = exp (-y)`. -/
theorem boseOccupation_eq_div (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    boseOccupation ε β μ k = exp (-β * (ε k - μ)) / (1 - exp (-β * (ε k - μ))) := by
  have h1 := exp_lt_one_of hβ hμ k
  rw [neg_mul, exp_neg] at h1 ⊢
  have h2 := exp_pos (β * (ε k - μ))
  have h3 : 1 < exp (β * (ε k - μ)) := (inv_lt_one₀ h2).mp h1
  have h4 := (sub_pos.mpr h3).ne'
  rw [boseOccupation]
  field_simp

omit [Fintype κ] in
/-- The Bose–Einstein occupation is positive. -/
theorem boseOccupation_pos (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    0 < boseOccupation ε β μ k := by
  rw [boseOccupation_eq_div hβ hμ]
  exact div_pos (exp_pos _) (sub_pos.mpr (exp_lt_one_of hβ hμ k))

/-- The factor of the one-particle state `k` in a function of `n k` alone. -/
private theorem prod_update_one [DecidableEq κ] (k : κ) (g : ℕ → ℝ) (n : κ → ℕ) :
    ∏ l, (if l = k then g (n l) else 1) = g (n k) := by
  rw [Finset.prod_ite_eq' Finset.univ k fun l => g (n l)]
  simp

private theorem summable_distribution_mul_single (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ)
    {g : ℕ → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable fun a => g a * exp (-β * (ε k - μ)) ^ a) :
    HasSum (fun n => boseDistribution ε β μ n * g (n k))
      (∑' a, g a * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a)) := by
  classical
  have h := summable_distribution_mul_prod (ε := ε) hβ hμ
    (g := fun l a => if l = k then g a else 1) (fun l a => by split_ifs <;> simp [hg0]) (fun l => by
      by_cases hl : l = k
      · subst hl; simpa using hg
      · simpa [hl] using summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_of hβ hμ l))
  simp only [prod_update_one] at h
  convert h using 1
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hl
    have h1 := exp_lt_one_of hβ hμ l
    simp only [ite_eq_right hl, one_mul]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le h1,
      mul_inv_cancel₀ (sub_pos.mpr h1).ne']
  · exact fun h => absurd (Finset.mem_univ k) h

private theorem hasSum_occupation (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    HasSum (fun n => boseDistribution ε β μ n * n k) (boseOccupation ε β μ k) := by
  have h1 := exp_lt_one_of hβ hμ k
  have hx : ‖exp (-β * (ε k - μ))‖ < 1 := by rwa [norm_of_nonneg (exp_pos _).le]
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hx
  have h := summable_distribution_mul_single (ε := ε) hβ hμ k (g := fun a => a)
    (fun a => Nat.cast_nonneg a) hs.summable
  have hne := (sub_pos.mpr h1).ne'
  convert h using 1
  rw [boseOccupation_eq_div hβ hμ]
  have : (fun a : ℕ => (a : ℝ) * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a))
      = fun a : ℕ => (1 - exp (-β * (ε k - μ))) * ((a : ℝ) * exp (-β * (ε k - μ)) ^ a) := by
    funext a; ring
  rw [this, tsum_mul_left, hs.tsum_eq]
  generalize exp (-β * (ε k - μ)) = x at hne ⊢
  field_simp

private theorem hasSum_occupation_sq (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    HasSum (fun n => boseDistribution ε β μ n * (n k : ℝ) ^ 2)
      (boseOccupation ε β μ k * (2 * boseOccupation ε β μ k + 1)) := by
  have h1 := exp_lt_one_of hβ hμ k
  have hs := hasSum_sq_mul_geometric (exp_pos _).le h1
  have h := summable_distribution_mul_single (ε := ε) hβ hμ k (g := fun a => (a : ℝ) ^ 2)
    (fun a => sq_nonneg _) hs.summable
  have hne := (sub_pos.mpr h1).ne'
  convert h using 1
  rw [boseOccupation_eq_div hβ hμ]
  have : (fun a : ℕ => (a : ℝ) ^ 2 * ((1 - exp (-β * (ε k - μ))) * exp (-β * (ε k - μ)) ^ a))
      = fun a : ℕ => (1 - exp (-β * (ε k - μ))) * ((a : ℝ) ^ 2 * exp (-β * (ε k - μ)) ^ a) := by
    funext a; ring
  rw [this, tsum_mul_left, hs.tsum_eq]
  generalize exp (-β * (ε k - μ)) = x at hne ⊢
  field_simp
  ring

/-- **The mean occupation of a one-particle state** is given by the Bose–Einstein distribution. -/
theorem meanOccupation_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    expectation Measure.count (boseDistribution ε β μ) (fun n => n k)
      = boseOccupation ε β μ k := by
  rw [expectation, integral_count_eq_tsum]
  exact (hasSum_occupation hβ hμ k).tsum_eq

/-- **The variance of an occupation number** of bosons is `n (n + 1)`. -/
theorem occupationVariance_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (k : κ) :
    expectation Measure.count (boseDistribution ε β μ)
        (fun n => ((n k : ℝ) - boseOccupation ε β μ k) ^ 2)
      = boseOccupation ε β μ k * (boseOccupation ε β μ k + 1) := by
  set m := boseOccupation ε β μ k with hm
  have h0 : HasSum (boseDistribution ε β μ) 1 := by
    have h := summable_distribution_mul_prod (ε := ε) hβ hμ (g := fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun k => by
        simpa using summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_of hβ hμ k))
    simp only [Finset.prod_const_one, mul_one, one_mul] at h
    convert h using 1
    refine (Finset.prod_eq_one fun l _ => ?_).symm
    have h1 := exp_lt_one_of hβ hμ l
    rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le h1,
      mul_inv_cancel₀ (sub_pos.mpr h1).ne']
  have h := ((hasSum_occupation_sq hβ hμ k).sub
    ((hasSum_occupation hβ hμ k).mul_left (2 * m))).add (h0.mul_left (m ^ 2))
  rw [expectation, integral_count_eq_tsum]
  have hval : m * (2 * m + 1) - 2 * m * m + m ^ 2 * 1 = m * (m + 1) := by ring
  rw [← hm, hval] at h
  exact (h.congr_fun fun n => by ring).tsum_eq

/-! ### The gas as a whole -/

private theorem hasSum_distribution_mul_sum (hβ : 0 < β) (hμ : ∀ k, μ < ε k) (c : κ → ℝ) :
    HasSum (fun n => boseDistribution ε β μ n * ∑ k, n k * c k)
      (∑ k, c k * boseOccupation ε β μ k) := by
  have h := hasSum_sum (s := Finset.univ) fun k _ => (hasSum_occupation hβ hμ k).mul_left (c k)
  refine h.congr_fun fun n => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The mean particle number of the Bose gas is `∑ n k`. -/
theorem meanNumber_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    expectation Measure.count (boseDistribution ε β μ) bosonNumber
      = ∑ k, boseOccupation ε β μ k := by
  rw [expectation, integral_count_eq_tsum]
  have h := hasSum_distribution_mul_sum hβ hμ fun _ => 1
  simp only [mul_one, one_mul] at h
  exact h.tsum_eq

/-- The mean energy of the Bose gas is `∑ ε k n k`. -/
theorem meanEnergy_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    expectation Measure.count (boseDistribution ε β μ) (bosonEnergy ε)
      = ∑ k, ε k * boseOccupation ε β μ k := by
  rw [expectation, integral_count_eq_tsum]
  exact (hasSum_distribution_mul_sum hβ hμ ε).tsum_eq

/-- The Bose gas has a grand canonical state for `β > 0` and `μ` below all one-particle
energies. -/
theorem isGibbsIntegrable_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    IsGibbsIntegrable Measure.count (grandEnergy (bosonEnergy ε) bosonNumber μ) β := by
  have hs := (hasSum_weight (exp_lt_one_of hβ hμ)).summable
  refine ⟨integrable_count_iff.mpr (summable_norm_iff.mpr hs),
    integrable_count_iff.mpr (summable_norm_iff.mpr ?_)⟩
  have h := (hasSum_distribution_mul_sum hβ hμ fun k => ε k - μ).summable.mul_left
    (bosePartitionFunction ε β μ)
  refine h.congr fun n => ?_
  have hZ := (bosePartitionFunction_pos hβ hμ).ne'
  have hE : ∑ k, (n k : ℝ) * (ε k - μ) = grandEnergy (bosonEnergy ε) bosonNumber μ n := by
    rw [grandEnergy, bosonEnergy, bosonNumber, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hE, boseDistribution, gibbsDensity, ← bosePartitionFunction, ← mul_assoc,
    mul_div_cancel₀ _ hZ]

/-- **The grand canonical distribution of bosons is an equilibrium state** for the function
`E - μ N`: it has the largest entropy among all states with the same mean of `E - μ N`. -/
theorem isEquilibrium_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    IsEquilibrium Measure.count (grandEnergy (bosonEnergy ε) bosonNumber μ)
      (expectation Measure.count (boseDistribution ε β μ)
        (grandEnergy (bosonEnergy ε) bosonNumber μ))
      (boseDistribution ε β μ) :=
  isEquilibrium_gibbsDensity (isGibbsIntegrable_boson hβ hμ)

/-- **The entropy of the ideal Bose gas** is `S = ∑ ((1 + n) log (1 + n) - n log n)`. -/
theorem entropy_boson (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    stateEntropy Measure.count (boseDistribution ε β μ)
      = ∑ k, ((1 + boseOccupation ε β μ k) * log (1 + boseOccupation ε β μ k)
          - boseOccupation ε β μ k * log (boseOccupation ε β μ k)) := by
  have hmean : expectation Measure.count (boseDistribution ε β μ)
      (grandEnergy (bosonEnergy ε) bosonNumber μ)
      = ∑ k, (ε k - μ) * boseOccupation ε β μ k := by
    rw [expectation, integral_count_eq_tsum]
    refine (tsum_congr fun n => ?_).trans
      (hasSum_distribution_mul_sum hβ hμ fun k => ε k - μ).tsum_eq
    rw [grandEnergy, bosonEnergy, bosonNumber, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have hZ := grandPartitionFunction_boson (ε := ε) hβ hμ
  rw [bosePartitionFunction] at hZ
  have hlog : log (statePartitionFunction Measure.count
      (grandEnergy (bosonEnergy ε) bosonNumber μ) β)
      = ∑ k, -log (1 - exp (-β * (ε k - μ))) := by
    rw [hZ, log_prod fun k _ => (inv_pos.mpr (sub_pos.mpr (exp_lt_one_of hβ hμ k))).ne']
    exact Finset.sum_congr rfl fun k _ => log_inv _
  have h := stateEntropy_gibbsDensity (isGibbsIntegrable_boson (ε := ε) hβ hμ)
  rw [← boseDistribution, hmean, hlog, Finset.mul_sum, ← Finset.sum_add_distrib] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := exp_lt_one_of hβ hμ k
  have hne := (sub_pos.mpr h1).ne'
  have hn : 1 + boseOccupation ε β μ k = (1 - exp (-β * (ε k - μ)))⁻¹ := by
    rw [boseOccupation_eq_div hβ hμ]
    generalize exp (-β * (ε k - μ)) = x at hne ⊢
    field_simp
    ring
  have hlogn : log (boseOccupation ε β μ k)
      = -β * (ε k - μ) - log (1 - exp (-β * (ε k - μ))) := by
    rw [boseOccupation_eq_div hβ hμ, log_div (exp_ne_zero _) hne, log_exp]
  rw [hlogn, hn, log_inv, ← hn]
  ring

/-- **The mean particle number** is `⟨N⟩ = β⁻¹ ∂ log Ξ/∂μ`. -/
theorem meanNumber_boson_eq_deriv (hβ : 0 < β) (hμ : ∀ k, μ < ε k) :
    expectation Measure.count (boseDistribution ε β μ) bosonNumber
      = β⁻¹ * deriv (fun m => log (bosePartitionFunction ε β m)) μ := by
  have hopen : ∀ᶠ m in nhds μ, ∀ k, m < ε k :=
    Filter.eventually_all.mpr fun k => Iio_mem_nhds (hμ k)
  have heq : (fun m => log (bosePartitionFunction ε β m))
      =ᶠ[nhds μ] fun m => ∑ k, -log (1 - exp (-β * (ε k - m))) := by
    filter_upwards [hopen] with m hm
    rw [grandPartitionFunction_boson hβ hm,
      log_prod fun k _ => (inv_pos.mpr (sub_pos.mpr (exp_lt_one_of hβ hm k))).ne']
    exact Finset.sum_congr rfl fun k _ => log_inv _
  have hd : HasDerivAt (fun m => ∑ k, -log (1 - exp (-β * (ε k - m))))
      (∑ k, β * boseOccupation ε β μ k) μ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 : HasDerivAt (fun m => -β * (ε k - m)) β μ :=
      (((hasDerivAt_id μ).const_sub (ε k)).const_mul (-β)).congr_deriv (by ring)
    have hne := (sub_pos.mpr (exp_lt_one_of hβ hμ k)).ne'
    refine ((h1.exp.const_sub 1).log hne).neg.congr_deriv ?_
    rw [boseOccupation_eq_div hβ hμ]
    ring
  rw [meanNumber_boson hβ hμ, heq.deriv_eq, hd.deriv, ← Finset.mul_sum,
    inv_mul_cancel_left₀ hβ.ne']

end PhysicsMath.StatisticalMechanics.IdealGases
