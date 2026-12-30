module

public import PhysicsMath.Electromagnetism.Multipoles.Expansion
public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.TaylorSecondOrder

/-!
# A charge distribution in an external field

A distribution of extent `s` in an external static potential `φ` has the energy
`∫ρφ = qφ(0) - p·E(0) + …`, the force `qE(0) + (p·∇)E(0) + …` and the torque `p × E(0) + …`, with
errors bounded by the derivatives of the field, `s²` and `∫|ρ|`. In a uniform field the force
`qE` and the torque `p × E` are exact.

## Physical assumptions
- **The external field** is static, `E = -∇φ`; it is given, and the distribution does not act on
  it. The charge distribution feels the force density `ρE`.
- The charge density `ρ` is integrable and vanishes for `|y| > s`.

Heaviside–Lorentz units.

## Main definitions
- `externalEnergy ρ φ`, `externalForce ρ E`, `externalTorque ρ E`

## Main results
- `abs_externalEnergy_sub_le`, `abs_externalForce_sub_le`, `abs_externalTorque_sub_le`
- `externalForce_uniform`, `externalTorque_uniform`

## References
- J. D. Jackson, *Classical Electrodynamics*, §4.2
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §42
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Multipoles

variable {ρ φ : Space → ℝ} {E : Space → Space} {s M : ℝ}

/-- The energy `∫ρφ` of the distribution `ρ` in the external potential `φ`. -/
noncomputable def externalEnergy (ρ φ : Space → ℝ) : ℝ :=
  ∫ y, φ y * ρ y

/-- The force `∫ρE` on the distribution. -/
noncomputable def externalForce (ρ : Space → ℝ) (E : Space → Space) : Space :=
  fun i => ∫ y, E y i * ρ y

/-- The torque `∫ y × ρE` on the distribution about the origin. -/
noncomputable def externalTorque (ρ : Space → ℝ) (E : Space → Space) : Space :=
  fun i => ∫ y, (y ⨯₃ E y) i * ρ y

/-- A bound of `f ρ` that only uses the values of `f` where the charge is. -/
private theorem abs_integral_mul_density_le (hρ : Integrable ρ)
    (hs : ∀ y, s < radius y → ρ y = 0) {f : Space → ℝ} {K : ℝ}
    (h : ∀ y, radius y ≤ s → |f y| ≤ K) : |∫ y, f y * ρ y| ≤ K * ∫ y, |ρ y| := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hρ.abs.const_mul K) (ae_of_all _ fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases lt_or_ge s (radius y) with hy | hy
  · simp [hs y hy]
  · exact mul_le_mul_of_nonneg_right (h y hy) (abs_nonneg _)

/-- **Energy**: `∫ρφ = qφ(0) + p·∇φ(0)`, that is `qφ(0) - p·E(0)`, with an error of at most
`(M/2) s² ∫|ρ|`, where `M` bounds the second derivative of `φ` where the charge is. -/
theorem abs_externalEnergy_sub_le (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hφ : ContDiff ℝ 2 φ)
    (h : ∀ z, radius z ≤ s → ∀ v, |fderiv ℝ (fderiv ℝ φ) z v v| ≤ M * radius v ^ 2) :
    |externalEnergy ρ φ - (totalCharge ρ * φ 0 - dipoleMoment ρ ⬝ᵥ negGrad φ 0)|
      ≤ M / 2 * s ^ 2 * ∫ y, |ρ y| := by
  have i1 := integrable_mul_density hρ hs hφ.continuous
  have im : ∀ i : Fin 3, Integrable fun y => partialDeriv i φ 0 * (y i * ρ y) := fun i =>
    (integrable_mul_density hρ hs (continuous_apply i)).const_mul _
  have isum : Integrable fun y => ∑ i, partialDeriv i φ 0 * (y i * ρ y) :=
    integrable_finsetSum _ fun i _ => im i
  have e : externalEnergy ρ φ - (totalCharge ρ * φ 0 - dipoleMoment ρ ⬝ᵥ negGrad φ 0)
      = ∫ y, (φ y - φ 0 - ∑ i, y i * partialDeriv i φ 0) * ρ y := by
    have e : ∀ y : Space, (φ y - φ 0 - ∑ i, y i * partialDeriv i φ 0) * ρ y
        = φ y * ρ y - φ 0 * ρ y - ∑ i, partialDeriv i φ 0 * (y i * ρ y) := fun y => by
      simp only [Fin.sum_univ_three]
      ring
    simp only [e]
    rw [integral_sub (by exact i1.sub (hρ.const_mul _)) isum,
      integral_sub i1 (hρ.const_mul _), integral_finsetSum _ fun i _ => im i]
    simp only [integral_const_mul, externalEnergy, totalCharge, dipoleMoment, negGrad,
      dotProduct, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [← sub_sub, mul_comm (φ 0)]
    simp only [mul_comm (partialDeriv _ φ 0)]
  rw [e]
  refine abs_integral_mul_density_le hρ hs fun y hy => ?_
  refine (abs_sub_sub_fderiv_le hφ h hy).trans ?_
  have := radius_nonneg y
  have hM : 0 ≤ M := by
    have h1 := (abs_nonneg _).trans (h y hy (Pi.single 0 1))
    rwa [radius_single 1 zero_le_one, one_pow, mul_one] at h1
  gcongr

/-- **Force**: `F_i = qE_i(0) + (p·∇)E_i(0)` with an error of at most `(M/2) s² ∫|ρ|`, where `M`
bounds the second derivative of `∂_iφ` where the charge is. -/
theorem abs_externalForce_sub_le (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hφ : ContDiff ℝ 3 φ) (i : Fin 3)
    (h : ∀ z, radius z ≤ s → ∀ v,
      |fderiv ℝ (fderiv ℝ (partialDeriv i φ)) z v v| ≤ M * radius v ^ 2) :
    |externalForce ρ (negGrad φ) i - (totalCharge ρ * negGrad φ 0 i
        + ∑ j, dipoleMoment ρ j * partialDeriv j (fun y => negGrad φ y i) 0)|
      ≤ M / 2 * s ^ 2 * ∫ y, |ρ y| := by
  have h' := abs_externalEnergy_sub_le hρ hs (contDiff_partialDeriv (n := 2) (i := i) hφ) h
  have e1 : externalForce ρ (negGrad φ) i = -externalEnergy ρ (partialDeriv i φ) := by
    simp only [externalForce, externalEnergy, negGrad, neg_mul, integral_neg]
  have e2 : ∀ j : Fin 3, partialDeriv j (fun y => negGrad φ y i) 0
      = -partialDeriv j (partialDeriv i φ) 0 := fun j => by
    simp only [negGrad, partialDeriv_neg]
  have e3 : totalCharge ρ * negGrad φ 0 i
      + ∑ j, dipoleMoment ρ j * partialDeriv j (fun y => negGrad φ y i) 0
      = -(totalCharge ρ * partialDeriv i φ 0 - dipoleMoment ρ ⬝ᵥ negGrad (partialDeriv i φ) 0) := by
    simp only [e2]
    simp only [negGrad, dotProduct, mul_neg, Finset.sum_neg_distrib]
    ring
  rw [e1, e3, neg_sub_neg, abs_sub_comm]
  exact h'

/-- In a uniform field the force is `qE`. -/
theorem externalForce_uniform (E₀ : Space) :
    externalForce ρ (fun _ => E₀) = totalCharge ρ • E₀ := by
  funext i
  rw [externalForce, integral_const_mul, Pi.smul_apply, smul_eq_mul, totalCharge, mul_comm]

/-- **In a uniform field the torque is `p × E`.** -/
theorem externalTorque_uniform (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (E₀ : Space) : externalTorque ρ (fun _ => E₀) = dipoleMoment ρ ⨯₃ E₀ := by
  have im : ∀ (j : Fin 3) (c : ℝ), Integrable fun y => c * (y j * ρ y) := fun j c =>
    (integrable_mul_density hρ hs (continuous_apply j)).const_mul c
  have key : ∀ j k : Fin 3, ∫ y, (y j * E₀ k - y k * E₀ j) * ρ y
      = dipoleMoment ρ j * E₀ k - dipoleMoment ρ k * E₀ j := by
    intro j k
    have e : ∀ y : Space, (y j * E₀ k - y k * E₀ j) * ρ y
        = E₀ k * (y j * ρ y) - E₀ j * (y k * ρ y) := fun y => by ring
    simp only [e]
    rw [integral_sub (im _ _) (im _ _), integral_const_mul, integral_const_mul]
    simp only [dipoleMoment, mul_comm]
  funext i
  fin_cases i <;>
    simp only [externalTorque, cross_apply, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> exact key _ _

/-- **Torque** in a field that varies: `p × E(0)` with an error of at most `2L s² ∫|ρ|`, if
`|E_k(y) - E_k(0)| ≤ L |y|` where the charge is. -/
theorem abs_externalTorque_sub_le (hρ : Integrable ρ) (hs : ∀ y, s < radius y → ρ y = 0)
    (hE : Continuous E) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ y, radius y ≤ s → ∀ k, |E y k - E 0 k| ≤ L * radius y) (i : Fin 3) :
    |externalTorque ρ E i - (dipoleMoment ρ ⨯₃ E 0) i| ≤ 2 * L * s ^ 2 * ∫ y, |ρ y| := by
  have key : ∀ j k : Fin 3,
      |(∫ y, (y j * E y k - y k * E y j) * ρ y)
        - ∫ y, (y j * E 0 k - y k * E 0 j) * ρ y| ≤ 2 * L * s ^ 2 * ∫ y, |ρ y| := by
    intro j k
    have i1 : Integrable fun y => (y j * E y k - y k * E y j) * ρ y :=
      integrable_mul_density hρ hs (f := fun y => y j * E y k - y k * E y j) (by fun_prop)
    have i2 : Integrable fun y => (y j * E 0 k - y k * E 0 j) * ρ y :=
      integrable_mul_density hρ hs (f := fun y => y j * E 0 k - y k * E 0 j) (by fun_prop)
    have e : ∀ y : Space, (y j * E y k - y k * E y j) * ρ y - (y j * E 0 k - y k * E 0 j) * ρ y
        = (y j * (E y k - E 0 k) - y k * (E y j - E 0 j)) * ρ y := fun y => by ring
    rw [← integral_sub i1 i2]
    simp only [e]
    refine abs_integral_mul_density_le hρ hs fun y hy => ?_
    have b : ∀ a c : Fin 3, |y a * (E y c - E 0 c)| ≤ L * s ^ 2 := fun a c => by
      have h1 := (abs_apply_le_radius y a).trans hy
      have h2 := (h y hy c).trans (mul_le_mul_of_nonneg_left hy hL)
      rw [abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) ((radius_nonneg y).trans hy)).trans_eq ?_
      ring
    refine (abs_sub _ _).trans ((add_le_add (b j k) (b k j)).trans_eq ?_)
    ring
  have e0 := externalTorque_uniform hρ hs (E 0)
  rw [← e0]
  fin_cases i <;>
    simp only [externalTorque, cross_apply, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> exact key _ _

end PhysicsMath.Electromagnetism.Multipoles
