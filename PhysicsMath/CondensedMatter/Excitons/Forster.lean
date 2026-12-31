module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.SphereMoments

/-!
# Transfer of an excitation between two dipoles (Förster)

The coupling of two transition dipoles with the directions `d₁`, `d₂` at the distance `R` along the
unit vector `R̂` is `κ/(4πR³)` times their strengths, with the orientation factor
`κ = d₁·d₂ - 3 (d₁·R̂)(d₂·R̂)`.

## Physical assumptions
- Point dipoles at a distance large compared with the molecules (the near field), in units with
  `ε₀ = 1`; the strengths of the dipoles are inputs.
- The transfer rate `(R₀/R)⁶/τ` next to the decay rate `1/τ` of the donor: the golden rule with the
  coupling above; the Förster radius `R₀` is an input. No back transfer.

## Main results
- `sq_orientationFactor_le`, `exists_orientationFactor`: `0 ≤ κ² ≤ 4`, both values occur
- `mean_sq_orientationFactor`: the mean of `κ²` over independent directions is `2/3`
- `orientationFactor_row`: for equal dipoles at the angle `θ` with the line `κ = 1 - 3 cos²θ`
- `transfer_efficiency`: the fraction of excitations transferred is `1/(1 + (R/R₀)⁶)`

## References
- Th. Förster, Ann. Phys. **437**, 55 (1948), doi 10.1002/andp.19484370105
- M. Kasha, Radiat. Res. **20**, 55 (1963), doi 10.2307/3571331
-/

@[expose] public section

open MeasureTheory Real Set PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Excitons

/-- The orientation factor `κ = d₁·d₂ - 3 (d₁·R̂)(d₂·R̂)`. -/
def orientationFactor (d₁ d₂ r : Fin 3 → ℝ) : ℝ := d₁ ⬝ᵥ d₂ - 3 * (d₁ ⬝ᵥ r) * (d₂ ⬝ᵥ r)

/-- The dipole coupling `κ μ₁ μ₂/(4πR³)`. -/
noncomputable def dipoleCoupling (μ₁ μ₂ R : ℝ) (d₁ d₂ r : Fin 3 → ℝ) : ℝ :=
  orientationFactor d₁ d₂ r * μ₁ * μ₂ / (4 * π * R ^ 3)

/-- The vector `d₂ - 3 (d₂·R̂) R̂`, the direction of the field of the second dipole. -/
private def fieldDirection (d r : Fin 3 → ℝ) : Fin 3 → ℝ := d - (3 * (d ⬝ᵥ r)) • r

private theorem orientationFactor_eq (d₁ d₂ r : Fin 3 → ℝ) :
    orientationFactor d₁ d₂ r = d₁ ⬝ᵥ fieldDirection d₂ r := by
  rw [orientationFactor, fieldDirection, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

private theorem fieldDirection_sq {d r : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) (hr : r ⬝ᵥ r = 1) :
    fieldDirection d r ⬝ᵥ fieldDirection d r = 1 + 3 * (d ⬝ᵥ r) ^ 2 := by
  simp only [fieldDirection, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm r d, hd, hr]
  ring

private theorem sq_dotProduct_le (u v : Fin 3 → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, ← pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- **`κ² ≤ 4`** for unit vectors. -/
theorem sq_orientationFactor_le {d₁ d₂ r : Fin 3 → ℝ} (h1 : d₁ ⬝ᵥ d₁ = 1) (h2 : d₂ ⬝ᵥ d₂ = 1)
    (hr : r ⬝ᵥ r = 1) : orientationFactor d₁ d₂ r ^ 2 ≤ 4 := by
  rw [orientationFactor_eq]
  refine (sq_dotProduct_le _ _).trans ?_
  rw [h1, one_mul, fieldDirection_sq h2 hr]
  have h := sq_dotProduct_le d₂ r
  rw [h2, hr, mul_one] at h
  linarith

/-- The values `κ = 0` and `κ² = 4` occur. -/
theorem exists_orientationFactor :
    (∃ d₁ d₂ r : Fin 3 → ℝ, d₁ ⬝ᵥ d₁ = 1 ∧ d₂ ⬝ᵥ d₂ = 1 ∧ r ⬝ᵥ r = 1 ∧
      orientationFactor d₁ d₂ r = 0) ∧
    ∃ d₁ d₂ r : Fin 3 → ℝ, d₁ ⬝ᵥ d₁ = 1 ∧ d₂ ⬝ᵥ d₂ = 1 ∧ r ⬝ᵥ r = 1 ∧
      orientationFactor d₁ d₂ r ^ 2 = 4 := by
  refine ⟨⟨![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ?_, ?_, ?_, ?_⟩,
    ⟨![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ?_, ?_, ?_, ?_⟩⟩ <;>
  norm_num [orientationFactor, dotProduct, Fin.sum_univ_three]

private theorem integrable_dotProduct_sq (v : Fin 3 → ℝ) :
    Integrable (fun n : Fin 3 → ℝ => (n ⬝ᵥ v) ^ 2) (sphereMeasure 3) := by
  have h : (fun n : Fin 3 → ℝ => (n ⬝ᵥ v) ^ 2)
      = fun n => ∑ i, ∑ j, v i * v j * (n i * n j) := by
    funext n
    rw [pow_two, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_sphereMeasure_mul i j).const_mul _

private theorem integral_dotProduct_sq (v : Fin 3 → ℝ) :
    ∫ n, (n ⬝ᵥ v) ^ 2 ∂sphereMeasure 3 = 4 * π / 3 * (v ⬝ᵥ v) := by
  have h : ∀ n : Fin 3 → ℝ, (n ⬝ᵥ v) ^ 2 = ∑ i, ∑ j, v i * v j * (n i * n j) := fun n => by
    rw [pow_two, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j : Fin 3, Integrable (fun n : Fin 3 → ℝ => v i * v j * (n i * n j))
      (sphereMeasure 3) := fun i j => (integrable_sphereMeasure_mul i j).const_mul _
  simp only [h]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp only [integral_const_mul, integral_sphereMeasure_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **The mean of `κ²`** over independent, uniformly distributed directions of the dipoles is
`2/3`. -/
theorem mean_sq_orientationFactor {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r = 1) :
    (∫ d₂, ∫ d₁, orientationFactor d₁ d₂ r ^ 2 ∂sphereMeasure 3 ∂sphereMeasure 3)
      / (4 * π) ^ 2 = 2 / 3 := by
  have h1 : ∀ᵐ d₂ ∂sphereMeasure 3, ∫ d₁, orientationFactor d₁ d₂ r ^ 2 ∂sphereMeasure 3
      = 4 * π / 3 + 4 * π * (d₂ ⬝ᵥ r) ^ 2 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with d₂ h2
    simp only [orientationFactor_eq]
    rw [integral_dotProduct_sq, fieldDirection_sq h2 hr]
    ring
  rw [integral_congr_ae h1, integral_add (integrable_const _)
    ((integrable_dotProduct_sq r).const_mul _), integral_const, integral_const_mul,
    integral_dotProduct_sq, sphereMeasure_three_real_univ, hr, smul_eq_mul]
  field_simp
  ring

/-- **Equal dipoles in a row**: `κ = 1 - 3 cos²θ` with the angle `θ` between dipole and line. So
the coupling is positive for `cos²θ < 1/3` and negative for `cos²θ > 1/3`. -/
theorem orientationFactor_row {d r : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) {θ : ℝ}
    (hθ : d ⬝ᵥ r = cos θ) : orientationFactor d d r = 1 - 3 * cos θ ^ 2 := by
  rw [orientationFactor, hd, hθ]
  ring

/-- The population `p` of the excited donor, with the decay rate `1/τ` and the transfer rate `k`,
starting with the donor excited. -/
def IsDonorDecay (τ k : ℝ) (p : ℝ → ℝ) : Prop :=
  p 0 = 1 ∧ ∀ t, HasDerivAt p (-(τ⁻¹ + k) * p t) t

theorem IsDonorDecay.eq_exp {τ k : ℝ} {p : ℝ → ℝ} (h : IsDonorDecay τ k p) (t : ℝ) :
    p t = exp (-(τ⁻¹ + k) * t) := by
  have hd : ∀ s, HasDerivAt (fun s => p s * exp ((τ⁻¹ + k) * s)) 0 s := fun s => by
    refine ((h.2 s).mul ((hasDerivAt_id' s).const_mul (τ⁻¹ + k)).exp).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h.1, mul_zero, exp_zero, mul_one] at hc
  rw [neg_mul, exp_neg]
  exact eq_inv_of_mul_eq_one_left hc

/-- **The efficiency of the transfer**: the fraction `∫₀^∞ k p dt` of the excitations that reach
the acceptor is `1/(1 + (R/R₀)⁶)`. -/
theorem transfer_efficiency {τ R R₀ : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hR₀ : 0 < R₀) {p : ℝ → ℝ}
    (h : IsDonorDecay τ ((R₀ / R) ^ 6 / τ) p) :
    ∫ t in Ioi 0, (R₀ / R) ^ 6 / τ * p t = 1 / (1 + (R / R₀) ^ 6) := by
  set k := (R₀ / R) ^ 6 / τ with hk
  have hr : -(τ⁻¹ + k) < 0 := by
    have : 0 < τ⁻¹ + k := by positivity
    linarith
  simp only [h.eq_exp]
  rw [integral_const_mul, integral_exp_mul_Ioi hr, mul_zero, exp_zero, neg_div_neg_eq,
    hk, div_pow, div_pow]
  field_simp
  ring

end PhysicsMath.CondensedMatter.Excitons
