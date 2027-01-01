module

public import Mathlib.Analysis.Complex.Exponential
public import PhysicsMath.Mathematics.LeeYang
public import PhysicsMath.StatisticalMechanics.IsingModel.Ferromagnet

/-!
# The zeros of the partition function of a finite ferromagnet

The partition function of a finite ferromagnet in a uniform complex field `h` vanishes only if `h`
is purely imaginary, that is, only if `e^{-2βh}` lies on the unit circle (Lee and Yang). So the
free energy of a finite system is analytic in the field away from the imaginary axis, and in
particular for all real fields: a phase transition needs infinitely many spins.

## Physical assumptions
- The model is ferromagnetic: `0 ≤ J x y`, at inverse temperature `0 ≤ β`.

## Main results
- `re_eq_zero_of_partitionFunctionField_eq_zero`: the circle theorem

## References
- T. D. Lee, C. N. Yang, *Statistical theory of equations of state and phase transitions. II.
  Lattice gas and Ising model*, Phys. Rev. **87**, 410 (1952)
-/

@[expose] public section

open Complex Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The partition function `∑ exp (-β E σ)` of the ferromagnet with couplings `J` in the uniform
complex field `h`, where `E σ = -∑ J x y σ_x σ_y - h ∑ σ_x`. -/
noncomputable def partitionFunctionField (J : V → V → ℝ) (β : ℝ) (h : ℂ) : ℂ :=
  ∑ σ : V → ℤˣ, exp (β * ((∑ x, ∑ y, J x y * (signValue (σ x) * signValue (σ y)) : ℝ)
    + h * ∑ x, (signValue (σ x) : ℂ)))

/-- For a real field this is the partition function of `ferromagnetEnergy`. -/
theorem partitionFunctionField_ofReal (J : V → V → ℝ) (β h : ℝ) :
    partitionFunctionField J β h
      = (Canonical.partitionFunction (ferromagnetEnergy J fun _ => h) β : ℂ) := by
  rw [partitionFunctionField, Canonical.partitionFunction, ofReal_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [ofReal_exp, ferromagnetEnergy, ← mul_sum]
  congr 1
  push_cast
  ring

/-- The configuration that is minus exactly on `S`. -/
private def minusOn : Finset V ≃ (V → ℤˣ) where
  toFun S x := if x ∈ S then -1 else 1
  invFun σ := univ.filter fun x => σ x = -1
  left_inv S := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx, show (1 : ℤˣ) ≠ -1 by decide]
  right_inv σ := funext fun x => by
    rcases Int.units_eq_one_or (σ x) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]

/-- The partition function is a nonvanishing factor times the Lee–Yang polynomial in
`e^{-2βh}`. -/
private theorem partitionFunctionField_eq (J : V → V → ℝ) (β : ℝ) (h : ℂ) :
    partitionFunctionField J β h
      = exp (β * ((∑ x, ∑ y, J x y : ℝ) + h * Fintype.card V))
        * leeYangPolynomial univ (fun p => Real.exp (-(2 * β * J p.1 p.2)))
            (fun _ => exp (-(2 * β * h))) := by
  rw [partitionFunctionField, leeYangPolynomial, mul_sum]
  refine (Fintype.sum_equiv minusOn _ _ fun S => ?_).symm
  have hspin : ∀ x, signValue (minusOn S x) = 1 - 2 * if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    change signValue (if x ∈ S then -1 else 1) = _
    split <;> norm_num
  have hpair : ∀ p : V × V, (pairWeight (fun p => Real.exp (-(2 * β * J p.1 p.2))) p S : ℂ)
      = exp (β * (J p.1 p.2 * (signValue (minusOn S p.1) * signValue (minusOn S p.2)) : ℝ)
        - β * J p.1 p.2) := by
    intro p
    rw [hspin, hspin, pairWeight]
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;> simp [h1, h2] <;> ring_nf; simp
  have hfield : ∑ x, (signValue (minusOn S x) : ℂ) = Fintype.card V - 2 * S.card := by
    simp only [hspin]
    simp only [ofReal_sub, ofReal_mul, ofReal_one, ofReal_ofNat, apply_ite ofReal, ofReal_zero,
      sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
  rw [prod_congr rfl fun p _ => hpair p, ← exp_sum, prod_const, ← exp_natCast_mul, ← exp_add,
    ← exp_add]
  congr 1
  rw [hfield, sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  push_cast
  simp only [← mul_sum]
  ring

/-- **The Lee–Yang theorem**: for a ferromagnet, the partition function vanishes only for purely
imaginary fields. -/
theorem re_eq_zero_of_partitionFunctionField_eq_zero {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y)
    {β : ℝ} (hβ : 0 ≤ β) {h : ℂ} (h0 : partitionFunctionField J β h = 0) : h.re = 0 := by
  rcases hβ.eq_or_lt with rfl | hβ'
  · simp [partitionFunctionField] at h0
  rw [partitionFunctionField_eq] at h0
  have hz := norm_eq_one_of_leeYang_eq_zero _ (fun p => ?_)
    ((mul_eq_zero.mp h0).resolve_left (exp_ne_zero _))
  · rw [Complex.norm_exp, Real.exp_eq_one_iff] at hz
    simp at hz
    exact hz.resolve_left hβ'.ne'
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := mul_nonneg hβ (hJ p.1 p.2)
    linarith

end PhysicsMath.StatisticalMechanics.IsingModel
