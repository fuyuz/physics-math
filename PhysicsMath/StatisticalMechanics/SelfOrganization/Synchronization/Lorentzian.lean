module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.SelfConsistency

/-!
# The Lorentz distribution of frequencies

For the density `g(ω) = γ/(π(γ² + ω²))` the self-consistency equation can be solved: the critical
coupling is `K_c = 2γ` and above it `r = √(1 - K_c/K)` (Kuramoto).

## Physical assumptions
None; see `SelfConsistency.lean` for what the self-consistent state is.

## Main results
- `lockingIntegral_lorentzian`: `h(a) = 1/(√(γ² + a²) + γ)`
- `selfConsistent_lorentzian_iff`

## References
- S. H. Strogatz, *From Kuramoto to Crawford*, Physica D **143**, 1 (2000)
-/

@[expose] public section

open Real Set MeasureTheory

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {γ a K r : ℝ}

/-- The **Lorentz distribution** `γ/(π(γ² + ω²))` of half width `γ`. -/
noncomputable def lorentzian (γ ω : ℝ) : ℝ := γ / (π * (γ ^ 2 + ω ^ 2))

theorem continuous_lorentzian (hγ : 0 < γ) : Continuous (lorentzian γ) :=
  continuous_const.div (by fun_prop) fun ω => by positivity

theorem lorentzian_eq_mul_inv (hγ : γ ≠ 0) (ω : ℝ) :
    lorentzian γ ω = (π * γ)⁻¹ * (1 + (ω / γ) ^ 2)⁻¹ := by
  rw [lorentzian, ← mul_inv, ← one_div, eq_comm, div_eq_div_iff]
  · field_simp
  · exact mul_ne_zero (mul_ne_zero pi_ne_zero hγ) (by positivity)
  · exact mul_ne_zero pi_ne_zero (by positivity)

theorem integrable_lorentzian (hγ : 0 < γ) : Integrable (lorentzian γ) := by
  rw [funext (lorentzian_eq_mul_inv hγ.ne')]
  exact (integrable_inv_one_add_sq.comp_div hγ.ne').const_mul _

/-- The Lorentz distribution is normalized. -/
theorem integral_lorentzian (hγ : 0 < γ) : ∫ ω, lorentzian γ ω = 1 := by
  rw [funext (lorentzian_eq_mul_inv hγ.ne'), integral_const_mul,
    Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) γ, integral_univ_inv_one_add_sq,
    abs_of_pos hγ, smul_eq_mul]
  field_simp

theorem strictAntiOn_lorentzian (hγ : 0 < γ) : StrictAntiOn (lorentzian γ) (Ici 0) :=
  fun x hx y _ hxy => by
    have h : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx two_ne_zero
    refine div_lt_div_of_pos_left hγ (by positivity) ?_
    exact mul_lt_mul_of_pos_left (by linarith) pi_pos

private theorem integral_one_div_sq_add (hγ : 0 < γ) :
    ∫ θ in -(π / 2)..π / 2, 1 / (γ ^ 2 + a ^ 2 * sin θ ^ 2)
      = π / (γ * √(γ ^ 2 + a ^ 2)) := by
  set A := γ ^ 2 + a ^ 2 / 2 with hA
  set B := a ^ 2 / 2 with hB
  set f : ℝ → ℝ := fun u => 1 / (A - B * cos u) with hf
  have h1 : ∀ θ, 1 / (γ ^ 2 + a ^ 2 * sin θ ^ 2) = f (2 * θ) := fun θ => by
    simp only [hf, hA, hB]
    rw [cos_two_mul']
    congr 1
    linear_combination (a ^ 2 / 2) * sin_sq_add_cos_sq θ
  have hper : Function.Periodic f (2 * π) := fun u => by simp only [hf, cos_add_two_pi]
  have hBA : |B| < A := by
    rw [abs_of_nonneg (by positivity)]
    have := pow_pos hγ 2
    linarith
  have h2 : ∫ u in -π..π, f u = 2 * π / √(A ^ 2 - B ^ 2) := by
    have h := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h
    rw [h]
    exact integral_one_div_sub_mul_cos hBA
  have h3 : √(A ^ 2 - B ^ 2) = γ * √(γ ^ 2 + a ^ 2) := by
    rw [show A ^ 2 - B ^ 2 = γ ^ 2 * (γ ^ 2 + a ^ 2) by
      simp only [hA, hB]; ring, sqrt_mul (sq_nonneg _), sqrt_sq hγ.le]
  simp only [h1]
  rw [intervalIntegral.integral_comp_mul_left f two_ne_zero,
    show 2 * -(π / 2) = -π by ring, show 2 * (π / 2) = π by ring, h2, h3, smul_eq_mul]
  ring

/-- The locking integral of the Lorentz distribution. -/
theorem lockingIntegral_lorentzian (hγ : 0 < γ) (ha : a ≠ 0) :
    lockingIntegral (lorentzian γ) a = 1 / (√(γ ^ 2 + a ^ 2) + γ) := by
  set s := √(γ ^ 2 + a ^ 2) with hs
  have hs2 : s ^ 2 = γ ^ 2 + a ^ 2 := sq_sqrt (by positivity)
  have hs0 : 0 < s := sqrt_pos.mpr (by positivity)
  have hd : ∀ θ, γ ^ 2 + a ^ 2 * sin θ ^ 2 ≠ 0 := fun θ => by positivity
  have h1 : ∀ θ, cos θ ^ 2 * lorentzian γ (a * sin θ)
      = γ / (π * a ^ 2) * ((γ ^ 2 + a ^ 2) * (1 / (γ ^ 2 + a ^ 2 * sin θ ^ 2)) - 1) :=
    fun θ => by
      have := hd θ
      rw [lorentzian, mul_pow, cos_sq']
      field_simp
      ring
  have hc : Continuous fun θ => 1 / (γ ^ 2 + a ^ 2 * sin θ ^ 2) :=
    continuous_const.div (by fun_prop) hd
  simp only [lockingIntegral, h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((hc.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_one_div_sq_add hγ, ← hs, ← hs2,
    intervalIntegral.integral_const, smul_eq_mul]
  have : s + γ ≠ 0 := by positivity
  field_simp
  linear_combination 2 * hs2

/-- **Kuramoto's solution**: for the Lorentz distribution a state with `r > 0` exists exactly for
`K > 2γ`, with `r = √(1 - 2γ/K)`. -/
theorem selfConsistent_lorentzian_iff (hγ : 0 < γ) :
    (0 < r ∧ 1 = K * lockingIntegral (lorentzian γ) (K * r))
      ↔ 2 * γ < K ∧ r = √(1 - 2 * γ / K) := by
  have key : ∀ K r : ℝ, 0 < r → 0 < K →
      (1 = K * lockingIntegral (lorentzian γ) (K * r) ↔ K * r ^ 2 = K - 2 * γ) := by
    intro K r hr hK
    rw [lockingIntegral_lorentzian hγ (mul_pos hK hr).ne', mul_one_div]
    set s := √(γ ^ 2 + (K * r) ^ 2) with hs
    have hs2 : s ^ 2 = γ ^ 2 + (K * r) ^ 2 := sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := sqrt_nonneg _
    rw [eq_div_iff (by positivity), one_mul]
    constructor
    · intro h
      have h1 : s = K - γ := by linarith
      rw [h1] at hs2
      exact mul_left_cancel₀ hK.ne' (by linear_combination -hs2)
    · intro h
      have h1 : 0 ≤ K - γ := by nlinarith [mul_nonneg hK.le (sq_nonneg r)]
      have h2 : s = K - γ := by
        rw [hs, show γ ^ 2 + (K * r) ^ 2 = (K - γ) ^ 2 by linear_combination K * h, sqrt_sq h1]
      linarith
  constructor
  · rintro ⟨hr, h⟩
    have hK : 0 < K := by
      by_contra hK
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK) (lockingIntegral_nonneg
        (g := lorentzian γ) (fun ω => div_nonneg hγ.le (by positivity)) (K * r))
      linarith
    have h1 := (key K r hr hK).mp h
    have h2 : 2 * γ < K := by nlinarith [mul_pos hK (pow_pos hr 2)]
    refine ⟨h2, ?_⟩
    have h3 : 1 - 2 * γ / K = r ^ 2 := by
      field_simp
      linear_combination -h1
    rw [h3, sqrt_sq hr.le]
  · rintro ⟨hK, hr⟩
    have hK0 : 0 < K := by linarith
    have h1 : 0 < 1 - 2 * γ / K := by rwa [sub_pos, div_lt_one hK0]
    have hr0 : 0 < r := hr ▸ sqrt_pos.mpr h1
    refine ⟨hr0, (key K r hr0 hK0).mpr ?_⟩
    rw [hr, sq_sqrt h1.le]
    field_simp

end PhysicsMath.StatisticalMechanics.SelfOrganization
