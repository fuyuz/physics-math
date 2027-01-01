module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.CondensedMatter.QuantumHall.Spectrum

/-!
# The filled lowest Landau level

In the symmetric gauge the states `z^k e^{-|z|²/4ℓ²}` of the lowest level are orthogonal. The
Slater determinant of the first `N` of them is a Vandermonde determinant times a Gaussian, and its
density tends to `1/2πℓ²`: a filled level holds one electron per flux quantum.

## Physical assumptions
Those of `Basic.lean`; non-interacting spinless electrons.

## Main results
- `orbital_lowest_level`: the orbitals are in the lowest level
- `integral_conj_orbital_mul`: they are orthogonal, `‖φ_k‖² = π k! (2ℓ²)^{k+1}`
- `det_orbital`: **the Slater determinant is `∏_{i<j} (z_j - z_i) ∏_i e^{-|z_i|²/4ℓ²}`**
- `integral_filledDensity`: the density of the `N` filled orbitals integrates to `N`
- `tendsto_filledDensity`: **it tends to `1/2πℓ²` as `N → ∞`**

## References
- R. B. Laughlin, *Anomalous quantum Hall effect: An incompressible quantum fluid with fractionally
  charged excitations*, Phys. Rev. Lett. **50**, 1395 (1983)
- J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, J. Math. Phys.
  **6**, 440 (1965)
-/

@[expose] public section

open Complex MeasureTheory Filter
open scoped Real Topology ComplexConjugate Nat

namespace PhysicsMath.CondensedMatter.QuantumHall

variable (p : ChargedParticle)

/-- The state `φ_k(z) = z^k e^{-|z|²/4ℓ²}` of the lowest Landau level. -/
noncomputable def orbital (k : ℕ) (z : ℂ) : ℂ :=
  z ^ k * (Real.exp (-(‖z‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ)

/-- An entire function times the Gaussian is in the lowest level. -/
theorem lowest_level_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (r : ℝ × ℝ) :
    let ψ := fun r : ℝ × ℝ => f (r.1 + r.2 * I)
      * (Real.exp (-(‖(r.1 : ℂ) + r.2 * I‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ)
    kineticX p (linearGauge p (1 / 2)).toFun ψ r
      + I * kineticY p (linearGauge p (1 / 2)).toFun ψ r = 0 := by
  intro ψ
  have e : ψ = fun r : ℝ × ℝ => f (r.1 + r.2 * I)
      * exp (-(((r.1 : ℂ) ^ 2 + (r.2 : ℂ) ^ 2) / (4 * p.magneticLength ^ 2))) := by
    funext r
    have h : ‖(r.1 : ℂ) + r.2 * I‖ ^ 2 = r.1 ^ 2 + r.2 ^ 2 := by
      rw [Complex.sq_norm, normSq_add_mul_I]
    simp only [ψ, h]
    push_cast
    rfl
  have hψ : Differentiable ℝ ψ := by
    rw [e]
    have h1 : Differentiable ℝ fun r : ℝ × ℝ => (r.1 : ℂ) :=
      ofRealCLM.differentiable.comp differentiable_fst
    have h2 : Differentiable ℝ fun r : ℝ × ℝ => (r.2 : ℂ) :=
      ofRealCLM.differentiable.comp differentiable_snd
    have h3 : Differentiable ℝ fun r : ℝ × ℝ => f (r.1 + r.2 * I) :=
      (hf.restrictScalars ℝ).comp (h1.add (h2.mul_const I))
    fun_prop
  refine (lower_eq_zero_iff_differentiable p hψ).2 ?_ r
  have h : (fun z : ℂ => ψ (z.re, z.im)
      * exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ))) = f := by
    funext z
    have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, sq, sq]
    simp only [ψ, re_add_im, h]
    rw [mul_assoc, ofReal_exp, ← Complex.exp_add, ofReal_neg, neg_add_cancel, Complex.exp_zero,
      mul_one]
  rw [h]
  exact hf

/-- The orbitals are annihilated by the lowering operator in the symmetric gauge. -/
theorem orbital_lowest_level (k : ℕ) (r : ℝ × ℝ) :
    let ψ := fun r : ℝ × ℝ => orbital p k (r.1 + r.2 * I)
    kineticX p (linearGauge p (1 / 2)).toFun ψ r
      + I * kineticY p (linearGauge p (1 / 2)).toFun ψ r = 0 :=
  lowest_level_of_differentiable p (differentiable_pow k) r

theorem conj_orbital_mul (j k : ℕ) (z : ℂ) :
    conj (orbital p j z) * orbital p k z = conj z ^ j * z ^ k
      * (Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2))) : ℂ) := by
  have h : Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2)))
      = Real.exp (-(‖z‖ ^ 2 / (4 * p.magneticLength ^ 2)))
        * Real.exp (-(‖z‖ ^ 2 / (4 * p.magneticLength ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [orbital, orbital, map_mul, map_pow, conj_ofReal, h, ofReal_mul]
  ring

/-- **The orbitals are orthogonal**, and `‖φ_k‖² = π k! (2ℓ²)^{k+1}`. -/
theorem integral_conj_orbital_mul (j k : ℕ) :
    ∫ z : ℂ, conj (orbital p j z) * orbital p k z
      = if j = k then ((π * k ! * (2 * p.magneticLength ^ 2) ^ (k + 1) : ℝ) : ℂ) else 0 := by
  have hl : 0 < 2 * p.magneticLength ^ 2 := by
    have := p.magneticLength_pos
    positivity
  split_ifs with h
  · subst h
    have e : ∀ z : ℂ, conj (orbital p j z) * orbital p j z
        = ((‖z‖ ^ (2 * j : ℝ)
          * Real.exp (-(2 * p.magneticLength ^ 2)⁻¹ * ‖z‖ ^ (2 : ℝ)) : ℝ) : ℂ) := by
      intro z
      have h1 : ‖z‖ ^ (2 * j : ℝ) = (‖z‖ ^ 2) ^ j := by
        rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      rw [conj_orbital_mul, ← mul_pow, conj_mul', h1, Real.rpow_two, ofReal_mul,
        ofReal_pow, ofReal_pow, neg_mul, inv_mul_eq_div]
    simp only [e]
    rw [integral_complex_ofReal, Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (inv_pos.2 hl)]
    have h2 : ((2 * j : ℝ) + 2) / 2 = (j : ℝ) + 1 := by ring
    have h3 : -((2 * j : ℝ) + 2) / 2 = -(((j + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [h2, h3, Real.Gamma_nat_eq_factorial, Real.rpow_neg (inv_nonneg.2 hl.le),
      Real.rpow_natCast, inv_pow, inv_inv]
    congr 1
    ring
  · -- rotate by an angle that changes the sign
    set d : ℝ := (k : ℝ) - j with hd
    have hd0 : d ≠ 0 := by
      rw [hd, sub_ne_zero]
      exact fun h' => h (by exact_mod_cast h'.symm)
    set a : Circle := Circle.exp (π / d) with ha
    have hrot : ∀ z : ℂ, conj (orbital p j (a * z)) * orbital p k (a * z)
        = -(conj (orbital p j z) * orbital p k z) := by
      intro z
      have hphase : conj (a : ℂ) ^ j * (a : ℂ) ^ k = -1 := by
        rw [ha, Circle.coe_exp, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
          ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← exp_pi_mul_I]
        congr 1
        have hd' : (k : ℂ) - j ≠ 0 := by
          have : ((d : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hd0
          simpa [hd] using this
        rw [hd]
        push_cast
        field_simp
        ring
      rw [conj_orbital_mul, conj_orbital_mul, norm_mul, Circle.norm_coe, one_mul, map_mul,
        mul_pow, mul_pow]
      linear_combination (conj z ^ j * z ^ k
        * (Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2))) : ℂ)) * hphase
    have hm := (rotation a).measurePreserving.integral_comp
      (rotation a).toHomeomorph.measurableEmbedding
      (fun z => conj (orbital p j z) * orbital p k z)
    simp only [rotation_apply, hrot, integral_neg] at hm
    exact CharZero.neg_eq_self_iff.1 hm

/-- **The Slater determinant of the first `N` orbitals** is a Vandermonde determinant times a
Gaussian. -/
theorem det_orbital (N : ℕ) (z : Fin N → ℂ) :
    (Matrix.of fun i k : Fin N => orbital p k (z i)).det
      = (∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i))
        * ∏ i, (Real.exp (-(‖z i‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ) := by
  rw [← Matrix.det_vandermonde, mul_comm, ← Matrix.det_mul_column]
  congr 1
  ext i k
  rw [Matrix.of_apply, Matrix.of_apply, Matrix.vandermonde_apply, orbital, mul_comm]

/-- The density `∑_{k < N} |φ_k|² / ‖φ_k‖²` of the `N` filled orbitals. -/
noncomputable def filledDensity (N : ℕ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range N,
    ‖orbital p k z‖ ^ 2 / (π * k ! * (2 * p.magneticLength ^ 2) ^ (k + 1))

theorem filledDensity_eq (N : ℕ) (z : ℂ) :
    filledDensity p N z = (2 * π * p.magneticLength ^ 2)⁻¹
      * (Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2)))
        * ∑ k ∈ Finset.range N, (‖z‖ ^ 2 / (2 * p.magneticLength ^ 2)) ^ k / k !) := by
  have hl : p.magneticLength ≠ 0 := p.magneticLength_pos.ne'
  rw [filledDensity, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ‖orbital p k z‖ ^ 2
      = (‖z‖ ^ 2) ^ k * Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2))) := by
    have e : Real.exp (-(‖z‖ ^ 2 / (2 * p.magneticLength ^ 2)))
        = Real.exp (-(‖z‖ ^ 2 / (4 * p.magneticLength ^ 2))) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [orbital, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow, ← pow_mul, mul_comm k, pow_mul, e]
  rw [h, div_pow, pow_succ]
  field_simp
  ring

/-- The density of `N` filled orbitals integrates to `N`. -/
theorem integral_filledDensity (N : ℕ) : ∫ z : ℂ, filledDensity p N z = N := by
  have hl : p.magneticLength ≠ 0 := p.magneticLength_pos.ne'
  have h : ∀ k : ℕ, (∫ z : ℂ, ‖orbital p k z‖ ^ 2)
      = π * k ! * (2 * p.magneticLength ^ 2) ^ (k + 1) := by
    intro k
    have h := integral_conj_orbital_mul p k k
    rw [ite_eq_left rfl] at h
    simp only [conj_mul', ← ofReal_pow, integral_complex_ofReal, ofReal_inj] at h
    exact h
  have hpos : ∀ k : ℕ, 0 < π * k ! * (2 * p.magneticLength ^ 2) ^ (k + 1) := fun k => by
    have := p.magneticLength_pos
    positivity
  have hi : ∀ k : ℕ, Integrable fun z : ℂ => ‖orbital p k z‖ ^ 2 := fun k =>
    Integrable.of_integral_ne_zero (by rw [h]; exact (hpos k).ne')
  simp only [filledDensity]
  rw [integral_finsetSum _ fun k _ => (hi k).div_const _]
  simp only [integral_div, h]
  rw [Finset.sum_congr rfl fun k _ => div_self (hpos k).ne', Finset.sum_const,
    Finset.card_range, nsmul_one]

/-- A finite number of filled orbitals never exceeds the density of the filled level. -/
theorem filledDensity_le (N : ℕ) (z : ℂ) :
    filledDensity p N z ≤ (2 * π * p.magneticLength ^ 2)⁻¹ := by
  have hl : 0 < p.magneticLength := p.magneticLength_pos
  set X := ‖z‖ ^ 2 / (2 * p.magneticLength ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  rw [filledDensity_eq, ← hX]
  refine mul_le_of_le_one_right (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hX0 N) (Real.exp_pos (-X)).le
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

/-- **The filled lowest level has the density `1/2πℓ²`**, one electron per flux quantum. -/
theorem tendsto_filledDensity (z : ℂ) :
    Tendsto (fun N => filledDensity p N z) atTop (𝓝 (2 * π * p.magneticLength ^ 2)⁻¹) := by
  set X := ‖z‖ ^ 2 / (2 * p.magneticLength ^ 2) with hX
  have h : HasSum (fun k : ℕ => X ^ k / k !) (Real.exp X) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp X
  have h' := (h.tendsto_sum_nat.const_mul (Real.exp (-X))).const_mul
    (2 * π * p.magneticLength ^ 2)⁻¹
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h'
  refine h'.congr fun N => ?_
  rw [filledDensity_eq]

end PhysicsMath.CondensedMatter.QuantumHall
