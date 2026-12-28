module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.Hardy

/-!
# Weak attraction binds in one dimension, not in three

In one dimension every attractive potential, however weak, lowers the energy of some state below
zero: for `V` continuous with compact support and `∫ V < 0` there is a smooth `ψ` of compact
support with `⟨ψ, H ψ⟩ < 0`. In three dimensions this is not so: if
`V ≥ -ħ²/(8m‖x‖²)`, then `⟨ψ, H ψ⟩ ≥ 0` for all Schwartz functions, by Hardy's inequality.

## Physical assumptions
- The Hamiltonian `H = -(ħ²/2m) Δ + V`, of which only the expectation values are used.

## Main results
- `exists_expectation_neg`: **every attractive potential binds in one dimension**
- `expectation_nonneg_of_inverse_square`: **not in three dimensions**

## Not covered
That a negative expectation value implies an eigenvalue below zero; this needs the
self-adjoint operator and its essential spectrum. Two dimensions, and `∫ V = 0`.

## References
- B. Simon, *The bound state of weakly coupled Schrödinger operators in one and two dimensions*,
  Ann. Phys. **97**, 279 (1976)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Set SchwartzMap
open scoped ContDiff SchwartzMap LineDeriv ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics

/-- **In one dimension every attractive potential binds**: if `∫ V < 0`, some smooth state of
compact support has a negative energy. -/
theorem exists_expectation_neg {V : ℝ → ℝ} (hV : Continuous V) (hc : HasCompactSupport V)
    (hneg : ∫ x, V x < 0) (m ħ : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ ≠ 0 ∧
      ∫ x, ψ x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x) < 0 := by
  -- a fixed bump, stretched by the factor `R`
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hfs : HasCompactSupport f := f.hasCompactSupport
  have hdf : Continuous (deriv f) := hf.continuous_deriv (by simp)
  set C := ∫ y, deriv f y ^ 2 with hC
  have C0 : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set A := -∫ x, V x with hA
  have A0 : 0 < A := neg_pos.2 hneg
  set R := max (max r 1) (ħ ^ 2 / (2 * m) * C / A + 1) with hR
  have R1 : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have R0 : 0 < R := one_pos.trans_le R1
  set ψ : ℝ → ℝ := fun x => f (x / R) with hψ
  have smooth : ContDiff ℝ ∞ ψ := hf.comp (contDiff_id.div_const R)
  have supp : HasCompactSupport ψ := by
    have := hfs.comp_smul (inv_ne_zero R0.ne')
    have e : ψ = fun x => f (R⁻¹ • x) := by
      funext x
      rw [hψ, smul_eq_mul, inv_mul_eq_div]
    rwa [e]
  have one : ∀ x, |x| ≤ R → ψ x = 1 := by
    intro x hx
    refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos R0]
    exact (div_le_one R0).2 hx
  have dψ : deriv ψ = fun x => R⁻¹ * deriv f (x / R) := by
    funext x
    have h := ((hf.differentiable (by simp)) (x / R)).hasDerivAt.comp x
      ((hasDerivAt_id x).div_const R)
    rw [mul_comm, inv_eq_one_div]
    exact h.deriv
  have smooth' : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 smooth).2
  have d1 : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x =>
    ((smooth.differentiable (by simp)) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := fun x =>
    ((smooth'.differentiable (by simp)) x).hasDerivAt
  have c2 : Continuous (deriv (deriv ψ)) := smooth'.continuous_deriv (by simp)
  have supp' : HasCompactSupport (deriv ψ) := supp.deriv
  have i1 : Integrable fun x => ψ x * deriv (deriv ψ) x :=
    (smooth.continuous.mul c2).integrable_of_hasCompactSupport supp.mul_right
  have i2 : Integrable fun x => deriv ψ x * deriv ψ x :=
    (smooth'.continuous.mul smooth'.continuous).integrable_of_hasCompactSupport supp'.mul_right
  have i3 : Integrable fun x => ψ x * deriv ψ x :=
    (smooth.continuous.mul smooth'.continuous).integrable_of_hasCompactSupport supp.mul_right
  have parts : ∫ x, ψ x * deriv (deriv ψ) x = -∫ x, deriv ψ x * deriv ψ x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := ψ) (v := deriv ψ)
      (fun x _ => d1 x) (fun x _ => d2 x) i1 i2 i3
  have kinetic : ∫ x, deriv ψ x * deriv ψ x = C / R := by
    have e : (fun x => deriv ψ x * deriv ψ x)
        = fun x => (R⁻¹) ^ 2 * (fun y => deriv f y ^ 2) (x / R) := by
      funext x
      rw [dψ]
      ring
    rw [e, integral_const_mul, Measure.integral_comp_div (fun y => deriv f y ^ 2), ← hC,
      abs_of_pos R0, smul_eq_mul]
    field_simp
  have potential : ∫ x, V x * ψ x ^ 2 = -A := by
    rw [hA, neg_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : V x = 0
    · simp [hx]
    have : |x| ≤ R := by
      have := hr (subset_tsupport V hx)
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    simp only [one x this, one_pow, mul_one]
  have i4 : Integrable fun x => V x * ψ x ^ 2 :=
    (hV.mul (smooth.continuous.pow 2)).integrable_of_hasCompactSupport hc.mul_right
  refine ⟨ψ, smooth, supp, fun h => ?_, ?_⟩
  · have := one 0 (by rw [abs_zero]; exact R0.le)
    rw [h] at this
    exact zero_ne_one this
  have split : ∫ x, ψ x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x)
      = ħ ^ 2 / (2 * m) * (C / R) - A := by
    have e : (fun x => ψ x * (-(ħ ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x))
        = fun x => -(ħ ^ 2 / (2 * m)) * (ψ x * deriv (deriv ψ) x) + V x * ψ x ^ 2 := by
      funext x
      ring
    rw [e, integral_add (i1.const_mul _) i4, integral_const_mul, parts, kinetic, potential]
    ring
  rw [split, sub_neg, ← mul_div_assoc, div_lt_iff₀ R0, mul_comm A]
  have : ħ ^ 2 / (2 * m) * C / A < R := (lt_add_one _).trans_le (le_max_right _ _)
  exact (div_lt_iff₀ A0).1 this

/-- **In three dimensions a weak attraction does not bind**: if `V ≥ -ħ²/(8m‖x‖²)`, the energy
`⟨ψ, H ψ⟩` of no state is negative. -/
theorem expectation_nonneg_of_inverse_square {m ħ : ℝ} (hm : 0 < m)
    {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV : ∀ x, -(ħ ^ 2 / (8 * m * ‖x‖ ^ 2)) ≤ V x) (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hf : Integrable fun x => V x * ‖f x‖ ^ 2) :
    0 ≤ (∫ x, (conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
        * (∑ i : Fin 3, (∂_{EuclideanSpace.single i (1 : ℝ)}
          (∂_{EuclideanSpace.single i (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
            𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x))).re) + ∫ x, V x * ‖f x‖ ^ 2 := by
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1 with he
  set df : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := fun i => ∂_{e i} f with hdf
  set L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap with hL
  -- integration by parts in each direction
  have parts : ∀ i, ∫ x, conj (f x) * (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x
      = -((∫ x, ‖df i x‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f (df i) L (e i)
    refine h.trans ?_
    rw [← integral_complex_ofReal]
    refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have integrable : ∀ i, Integrable fun x =>
      conj (f x) * (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x := fun i => by
    set g := (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖g x‖ ≤ B :=
      ⟨‖g.toBoundedContinuousFunction‖, g.toBoundedContinuousFunction.norm_coe_le_norm⟩
    refine (f.integrable.norm.mul_const B).mono'
      ((Complex.continuous_conj.comp f.continuous).mul g.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  have kinetic : ∫ x, (conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
      * (∑ i, (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x)))
      = ((ħ ^ 2 / (2 * m) * ∑ i, ∫ x, ‖df i x‖ ^ 2 : ℝ) : ℂ) := by
    have c : ∀ x, conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
        * (∑ i, (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x))
        = -((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
          * ∑ i, conj (f x) * (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x := fun x => by
      rw [← Finset.mul_sum]
      ring
    simp_rw [c]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable i]
    simp_rw [parts]
    rw [Finset.sum_neg_distrib, Complex.ofReal_mul, Complex.ofReal_sum, neg_mul_neg]
  obtain ⟨hi, hardy⟩ := hardy_inequality f
  have potential : -(ħ ^ 2 / (8 * m)) * ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2
      ≤ ∫ x, V x * ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (hi.const_mul _) hf fun x => ?_
    have e' : -(ħ ^ 2 / (8 * m)) * (‖f x‖ ^ 2 / ‖x‖ ^ 2)
        = -(ħ ^ 2 / (8 * m * ‖x‖ ^ 2)) * ‖f x‖ ^ 2 := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    simp only [e']
    exact mul_le_mul_of_nonneg_right (hV x) (sq_nonneg _)
  have bound := mul_le_mul_of_nonneg_left hardy
    (by positivity : 0 ≤ ħ ^ 2 / (8 * m))
  have e4 : ∀ S : ℝ, ħ ^ 2 / (8 * m) * (4 * S) = ħ ^ 2 / (2 * m) * S := fun S => by
    field_simp
    ring
  rw [e4] at bound
  have re : ∫ x, (conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
      * (∑ i, (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x))).re
      = ħ ^ 2 / (2 * m) * ∑ i, ∫ x, ‖df i x‖ ^ 2 := by
    have int : Integrable fun x => conj (f x) * (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ)
        * (∑ i, (∂_{e i} (df i) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) x)) := by
      refine ((integrable_finsetSum Finset.univ fun i _ => integrable i).const_mul
        (-((ħ ^ 2 / (2 * m) : ℝ) : ℂ))).congr (Filter.Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [← Finset.mul_sum]
      ring
    have := integral_re (𝕜 := ℂ) int
    rw [kinetic] at this
    rw [RCLike.re_to_complex, Complex.ofReal_re] at this
    exact this
  simp only [he, hdf] at re potential bound
  rw [re]
  linarith

end PhysicsMath.QuantumMechanics.OneDimension
