module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import PhysicsMath.ParticlePhysics.ScatteringBounds.PartialWaveSums

/-!
# The black disc, and waves that vanish above an angular momentum

A target that absorbs all waves with `l ≤ L` and none above has `a_l = i/2`, `S_l = 0`. Then
`σ_el = σ_inel = π(L+1)²/k²`, half of `σ_tot`: an absorber always scatters. For any waves that
conserve probability and vanish above `L`, `σ_tot ≤ 4π(L+1)²/k²`, `σ_inel ≤ π(L+1)²/k²` and
`σ_tot² ≤ (4π(L+1)²/k²) σ_el`.

## Physical assumptions
The conservation of probability for the partial waves (`PartialWaveSums.lean`); that only the
waves up to `L` take part, which holds approximately for a target of radius `R` with `L ≈ kR`.
Units `ħ = c = 1`.

## Main definitions
- `blackDisc L`

## Main results
- `crossSections_blackDisc`
- `totalCrossSection_le_of_vanishing`, `inelasticCrossSection_le_of_vanishing`,
  `sq_totalCrossSection_le_of_vanishing`

## Not covered
That a given interaction produces a black disc.

## References
- A. Martin, *Unitarity and High-Energy Behavior of Scattering Amplitudes*, Phys. Rev. **129**,
  1432 (1963), doi 10.1103/PhysRev.129.1432
-/

@[expose] public section

open Complex Finset
open scoped Real

namespace PhysicsMath.ParticlePhysics.ScatteringBounds

open Mathematics ParticlePhysics.WeakBosons

variable {a : ℕ → ℂ} {L : ℕ}

private theorem tsum_eq_sum_of_vanishing {f : ℕ → ℝ} (hf : ∀ l, L < l → f l = 0) :
    ∑' l, f l = ∑ l ∈ range (L + 1), f l :=
  tsum_eq_sum fun l hl => hf l (by rw [mem_range] at hl; omega)

/-- Waves that vanish above `L` and conserve probability are unitary waves. -/
theorem isUnitaryWaves_of_vanishing (ha : ∀ l, IsElasticUnitary (a l))
    (hv : ∀ l, L < l → a l = 0) : IsUnitaryWaves a :=
  ⟨ha, summable_of_ne_finset_zero (s := range (L + 1)) fun l hl => by
    rw [mem_range] at hl
    simp [hv l (by omega)]⟩

private theorem sum_wave_le (k c : ℝ) {t : ℕ → ℝ} (ht : ∀ l, t l ≤ c)
    (h0 : ∀ l, L < l → t l = 0) :
    4 * π / k ^ 2 * ∑' l : ℕ, (2 * (l : ℝ) + 1) * t l ≤ 4 * π * c * (L + 1) ^ 2 / k ^ 2 := by
  rw [tsum_eq_sum_of_vanishing (L := L) fun l hl => by rw [h0 l hl, mul_zero]]
  have h : ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * t l ≤ c * (L + 1) ^ 2 := by
    have e := sum_range_two_mul_add_one (L + 1)
    push_cast at e
    rw [← e, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (ht l) (by positivity)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

/-- `σ_tot ≤ 4π(L+1)²/k²`. -/
theorem totalCrossSection_le_of_vanishing (ha : ∀ l, IsElasticUnitary (a l))
    (hv : ∀ l, L < l → a l = 0) (k : ℝ) :
    totalCrossSection k a ≤ 4 * π * (L + 1) ^ 2 / k ^ 2 := by
  simpa [totalCrossSection] using sum_wave_le (L := L) k 1 (t := fun l => (a l).im)
    (fun l => im_le_one_of_unitary (ha l)) fun l hl => by simp [hv l hl]

/-- `σ_inel ≤ π(L+1)²/k²`. -/
theorem inelasticCrossSection_le_of_vanishing (ha : ∀ l, IsElasticUnitary (a l))
    (hv : ∀ l, L < l → a l = 0) (k : ℝ) :
    inelasticCrossSection k a ≤ π * (L + 1) ^ 2 / k ^ 2 := by
  rw [(isUnitaryWaves_of_vanishing ha hv).inelasticCrossSection_eq]
  refine (sum_wave_le (L := L) k (1 / 4) (t := fun l => (a l).im - ‖a l‖ ^ 2)
    (fun l => im_sub_normSq_le_of_unitary (a l)) fun l hl => by simp [hv l hl]).trans_eq ?_
  ring

/-- **A large total cross section needs elastic scattering**:
`σ_tot² ≤ (4π(L+1)²/k²) σ_el`. It is the inequality of Cauchy and Schwarz. -/
theorem sq_totalCrossSection_le_of_vanishing (hv : ∀ l, L < l → a l = 0) (k : ℝ) :
    totalCrossSection k a ^ 2 ≤ 4 * π * (L + 1) ^ 2 / k ^ 2 * elasticCrossSection k a := by
  have h1 := tsum_eq_sum_of_vanishing (L := L) (f := fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im)
    fun l hl => by simp [hv l hl]
  have h2 := tsum_eq_sum_of_vanishing (L := L) (f := fun l : ℕ => (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2)
    fun l hl => by simp [hv l hl]
  have hw := sum_range_two_mul_add_one (L + 1)
  push_cast at hw
  have key : (∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * (a l).im) ^ 2
      ≤ (L + 1) ^ 2 * ∑ l ∈ range (L + 1), (2 * (l : ℝ) + 1) * ‖a l‖ ^ 2 := by
    rw [← hw]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) fun l _ => ?_
    have h : (a l).im ^ 2 ≤ ‖a l‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm _) 2
    rw [mul_pow, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  rw [totalCrossSection, elasticCrossSection, h1, h2, mul_pow]
  refine (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans_eq ?_
  ring

/-! ### The black disc -/

/-- **The black disc**: total absorption, `a_l = i/2`, for `l ≤ L`, and no interaction above. -/
noncomputable def blackDisc (L l : ℕ) : ℂ := if l ≤ L then I / 2 else 0

theorem isElasticUnitary_blackDisc (L l : ℕ) : IsElasticUnitary (blackDisc L l) := by
  have h : 1 + 2 * I * (I / 2) = 0 := by linear_combination I_sq
  unfold IsElasticUnitary blackDisc
  split_ifs
  · simp [h]
  · simp

theorem isUnitaryWaves_blackDisc (L : ℕ) : IsUnitaryWaves (blackDisc L) :=
  isUnitaryWaves_of_vanishing (L := L) (isElasticUnitary_blackDisc L) fun _ hl =>
    ite_eq_right (not_le.2 hl)

/-- **The cross sections of the black disc**: `σ_tot = 2π(L+1)²/k²`, and half of it is elastic
scattering. -/
theorem crossSections_blackDisc (k : ℝ) (L : ℕ) :
    totalCrossSection k (blackDisc L) = 2 * π * (L + 1) ^ 2 / k ^ 2 ∧
      elasticCrossSection k (blackDisc L) = π * (L + 1) ^ 2 / k ^ 2 ∧
      inelasticCrossSection k (blackDisc L) = π * (L + 1) ^ 2 / k ^ 2 := by
  have hw := sum_range_two_mul_add_one (L + 1)
  push_cast at hw
  have key : ∀ (t : ℂ → ℝ) (c : ℝ), t (I / 2) = c → t 0 = 0 →
      ∑' l : ℕ, (2 * (l : ℝ) + 1) * t (blackDisc L l) = (L + 1) ^ 2 * c := by
    intro t c h1 h0
    rw [tsum_eq_sum_of_vanishing (L := L) fun l hl => by
      rw [blackDisc, ite_eq_right (not_le.2 hl), h0, mul_zero], ← hw, sum_mul]
    refine sum_congr rfl fun l hl => ?_
    rw [blackDisc, ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hl)), h1]
  have htot : totalCrossSection k (blackDisc L) = 2 * π * (L + 1) ^ 2 / k ^ 2 := by
    rw [totalCrossSection, key Complex.im (1 / 2) (by simp) zero_im]
    ring
  have hel : elasticCrossSection k (blackDisc L) = π * (L + 1) ^ 2 / k ^ 2 := by
    rw [elasticCrossSection, key (fun z => ‖z‖ ^ 2) (1 / 4) (by norm_num) (by simp)]
    ring
  refine ⟨htot, hel, ?_⟩
  rw [inelasticCrossSection, htot, hel]
  ring

end PhysicsMath.ParticlePhysics.ScatteringBounds
