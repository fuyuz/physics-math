module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.CondensedMatter.NeutronScattering.ThermalOscillator
public import PhysicsMath.Mathematics.PhaseMultiplication

/-!
# The thermal average of the recoil on an oscillator

A neutron that gives an oscillator the momentum `ħk` multiplies its wave function by `e^{ikx}`,
which is the Weyl operator `D(α)` with `α = ikℓ/√2`, `ℓ² = ħ/(mω)`. Its average at the temperature
`T` is

`⟨e^{ikx}⟩ = exp(-|α|² coth(ħω/2T)/2)`.

The thermal state is a mixture of coherent states with a Gaussian weight
(`ThermalOscillator.lean`); a coherent state is a Gaussian wave packet, for which the average of
`e^{ikx}` is the characteristic function of a Gaussian, and the average over `β` is another one.
Units with `k_B = 1`.

## Physical assumptions (inputs and approximations)
- Equilibrium is the Gibbs state of the oscillator.
No new postulate.

## Main definitions
- `recoilPhase k`

## Main results
- `oscillatorThermalMean_recoilPhase`: **the thermal average of `D(α)`**
- `norm_sq_oscillatorThermalMean_le`: its square is at most the probability to stay in the level

## References
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.HarmonicOscillator
  PhysicsMath.Optics.QuantumOptics
open scoped InnerProductSpace ComplexConjugate SchwartzMap NNReal

namespace PhysicsMath.CondensedMatter.NeutronScattering

variable (o : Oscillator) {T : ℝ}

/-- The **recoil** `e^{ikx}`: multiplication of the wave function by a phase. -/
noncomputable def recoilPhase (k : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (phaseMul (fun x : ℝ => Complex.exp ((k * x : ℝ) * Complex.I)) (by fun_prop)
    fun _ => Complex.norm_exp_ofReal_mul_I _).toLinearIsometry.toContinuousLinearMap

/-- `⟨f|e^{ikx}|f⟩ = ∫ e^{ikx} |f(x)|²`. -/
theorem inner_recoilPhase (k : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪f, recoilPhase k f⟫_ℂ
      = ∫ x, Complex.exp ((k * x : ℝ) * Complex.I) * ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
  inner_phaseMul (by fun_prop) (fun _ => Complex.norm_exp_ofReal_mul_I _) f

private theorem integral_eq_gaussian_prod {ν : ℝ≥0} (hν : ν ≠ 0) (F : ℂ → ℂ) :
    ∫ β : ℂ, ((Real.exp (-(‖β‖ ^ 2 / (2 * ν))) / (π * (2 * ν)) : ℝ) : ℂ) * F β
      = ∫ p : ℝ × ℝ, F ⟨p.1, p.2⟩ ∂(gaussianReal 0 ν).prod (gaussianReal 0 ν) := by
  have hν' : (0 : ℝ) < ν := lt_of_le_of_ne ν.2 fun h => hν (NNReal.coe_eq_zero.1 h.symm)
  rw [gaussianReal_of_var_ne_zero 0 hν,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    integral_withDensity_eq_integral_toReal_smul
      (by fun_prop : Measurable fun z : ℝ × ℝ => gaussianPDF 0 ν z.1 * gaussianPDF 0 ν z.2)
      (ae_of_all _ fun p => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
    ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun β => ?_)
  have e : Real.exp (-(‖β‖ ^ 2 / (2 * ν))) / (π * (2 * ν))
      = gaussianPDFReal 0 ν β.re * gaussianPDFReal 0 ν β.im := by
    have h1 : √(2 * π * ν) * √(2 * π * ν) = 2 * π * ν :=
      mul_self_sqrt (by positivity)
    rw [show π * (2 * (ν : ℝ)) = 2 * π * ν by ring, gaussianPDFReal,
      gaussianPDFReal, mul_mul_mul_comm, ← mul_inv, h1,
      ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply, inv_mul_eq_div]
    congr 2
    ring
  simp only [Complex.measurableEquivRealProd_apply, ENNReal.toReal_mul, toReal_gaussianPDF,
    Complex.real_smul, e, Complex.eta]

/-- The average of the recoil in a coherent state is the characteristic function of the Gaussian
density of the wave packet. -/
private theorem inner_recoilPhase_coherent (k : ℝ) (β : ℂ) :
    ⟪toL2 (coherentState o β), recoilPhase k (toL2 (coherentState o β))⟫_ℂ
      = Complex.exp ((k * (√2 * o.length * β.re) : ℝ) * Complex.I
        - (k ^ 2 * o.length ^ 2 / 4 : ℝ)) := by
  have hl := o.length_pos
  set μ := √2 * o.length * β.re with hμ
  set s : ℝ≥0 := (o.length ^ 2 / 2).toNNReal with hs
  have hs0 : s ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have hsr : (s : ℝ) = o.length ^ 2 / 2 := Real.coe_toNNReal _ (by positivity)
  have h1 : ⟪toL2 (coherentState o β), recoilPhase k (toL2 (coherentState o β))⟫_ℂ
      = ∫ x, Complex.exp ((k * x : ℝ) * Complex.I) * ((‖coherentState o β x‖ ^ 2 : ℝ) : ℂ) := by
    refine (inner_recoilPhase k _).trans (integral_congr_ae ?_)
    have h : (toL2 (coherentState o β) : ℝ → ℂ) =ᵐ[volume] coherentState o β :=
      SchwartzMap.coeFn_toLp _ two_ne_zero volume
    filter_upwards [h] with x hx
    rw [hx]
  have h2 : ∀ x, ‖coherentState o β x‖ ^ 2 = gaussianPDFReal μ s x := by
    intro x
    rw [norm_sq_coherentState_apply, gaussianPDFReal, hsr, ← hμ]
    have e1 : √(2 * π * (o.length ^ 2 / 2)) = √π * o.length := by
      rw [show 2 * π * (o.length ^ 2 / 2) = π * o.length ^ 2 by ring,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hl.le]
    rw [e1]
    congr 2
    field_simp
  have h3 := charFun_gaussianReal (μ := μ) (v := s) k
  rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hs0] at h3
  rw [h1]
  simp only [h2]
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h3.trans ?_)
  · simp only [Complex.real_smul]
    rw [mul_comm, Complex.ofReal_mul]
  · congr 1
    have hsc : ((s : ℝ) : ℂ) = (o.length : ℂ) ^ 2 / 2 := by
      rw [hsr]
      push_cast
      rfl
    rw [hsc]
    push_cast
    ring

/-- **The thermal average of the recoil** `e^{ikx} = D(α)`, `α = ikℓ/√2`, on an oscillator:
`exp(-|α|² coth(ħω/2T)/2)`. -/
theorem oscillatorThermalMean_recoilPhase (hT : 0 < T) (k : ℝ) :
    oscillatorThermalMean o T (recoilPhase k)
      = Real.exp (-((k * o.length) ^ 2 / 2
          * (Real.cosh (o.hbar * o.freq / (2 * T)) / Real.sinh (o.hbar * o.freq / (2 * T))))
        / 2) := by
  set q := boltzmannFactor o T with hqdef
  have hq : 0 < q := boltzmannFactor_pos o T
  have hq1 : q < 1 := boltzmannFactor_lt_one o hT
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  set ν : ℝ≥0 := (q / (1 - q) / 2).toNNReal with hν
  have hνr : (ν : ℝ) = q / (1 - q) / 2 := Real.coe_toNNReal _ (by positivity)
  have hν0 : ν ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  have h2 : q / (1 - q) = 2 * ν := by
    rw [hνr]
    ring
  rw [oscillatorThermalMean_eq_integral_coherent o hT, ← hqdef]
  simp only [h2]
  rw [integral_eq_gaussian_prod hν0]
  simp only [inner_recoilPhase_coherent]
  have hsplit : ∀ p : ℝ × ℝ, Complex.exp ((k * (√2 * o.length * p.1) : ℝ) * Complex.I
        - (k ^ 2 * o.length ^ 2 / 4 : ℝ))
      = Complex.exp ((k * √2 * o.length : ℝ) * p.1 * Complex.I)
        * Complex.exp (-(k ^ 2 * o.length ^ 2 / 4 : ℝ)) := by
    intro p
    rw [← Complex.exp_add, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  simp only [hsplit]
  rw [integral_mul_const,
    integral_fun_fst (μ := gaussianReal 0 ν) (ν := gaussianReal 0 ν)
      (fun x : ℝ => Complex.exp ((k * √2 * o.length : ℝ) * x * Complex.I)), probReal_univ,
    one_smul, ← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have hc : Real.cosh (o.hbar * o.freq / (2 * T)) / Real.sinh (o.hbar * o.freq / (2 * T))
      = (1 + q) / (1 - q) := by
    set y := o.hbar * o.freq / (2 * T) with hy
    have hqy : q = Real.exp (-y) * Real.exp (-y) := by
      rw [hqdef, boltzmannFactor, ← Real.exp_add, hy]
      congr 1
      ring
    have h1 : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hy0 : 0 < y := div_pos (mul_pos o.hbar_pos o.freq_pos) (mul_pos two_pos hT)
    rw [div_eq_div_iff (Real.sinh_pos_iff.2 hy0).ne' h1q.ne', hqy, Real.cosh_eq, Real.sinh_eq]
    linear_combination -Real.exp (-y) * h1
  have h2s : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hνc : ((ν : ℝ) : ℂ) = (q : ℂ) / (1 - q) / 2 := by
    rw [hνr]
    push_cast
    rfl
  have h1qc : (1 : ℂ) - q ≠ 0 := by exact_mod_cast h1q.ne'
  rw [hc, hνc]
  push_cast
  field_simp
  linear_combination (-(k : ℂ) ^ 2 * o.length ^ 2 * q * 4) * h2s

/-- The square of the thermal average is at most the average of the squares. The left side is the
weight of the elastic line in the limit of many modes; the right side with `D = e^{ikx}` is the
probability that the oscillator stays in its level. -/
theorem norm_sq_oscillatorThermalMean_le (hT : 0 < T)
    (D : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    ‖oscillatorThermalMean o T D‖ ^ 2
      ≤ ∑' n : ℕ, (1 - boltzmannFactor o T) * boltzmannFactor o T ^ n
        * ‖⟪eigenbasis o n, D (eigenbasis o n)⟫_ℂ‖ ^ 2 := by
  set q := boltzmannFactor o T with hqdef
  have hq : 0 < q := boltzmannFactor_pos o T
  have hq1 : q < 1 := boltzmannFactor_lt_one o hT
  set p : ℕ → ℝ := fun n => (1 - q) * q ^ n with hp
  set a : ℕ → ℝ := fun n => ‖⟪eigenbasis o n, D (eigenbasis o n)⟫_ℂ‖ with ha
  have hp0 : ∀ n, 0 ≤ p n := fun n => mul_nonneg (sub_pos.2 hq1).le (pow_nonneg hq.le _)
  have hps : HasSum p 1 := by
    have h := (hasSum_geometric_of_lt_one hq.le hq1).mul_left (1 - q)
    rwa [mul_inv_cancel₀ (sub_pos.2 hq1).ne'] at h
  have haD : ∀ n, a n ≤ ‖D‖ := by
    intro n
    have h1 : ‖eigenbasis o n‖ = 1 := (eigenbasis o).orthonormal.1 n
    refine (norm_inner_le_norm _ _).trans ?_
    rw [h1, one_mul]
    simpa [h1] using D.le_opNorm (eigenbasis o n)
  have hpa : Summable fun n => p n * a n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (norm_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (haD n) (hp0 n)) (hps.summable.mul_right _)
  have hpa2 : Summable fun n => p n * a n ^ 2 :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (haD n) 2) (hp0 n))
      (hps.summable.mul_right _)
  have h1 : ‖oscillatorThermalMean o T D‖ ≤ ∑' n, p n * a n := by
    have e : ∀ n, ‖((p n : ℝ) : ℂ) * ⟪eigenbasis o n, D (eigenbasis o n)⟫_ℂ‖ = p n * a n :=
      fun n => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp0 n)]
    refine (norm_tsum_le_tsum_norm (hpa.congr fun n => (e n).symm)).trans_eq ?_
    exact tsum_congr e
  set m := ∑' n, p n * a n with hm
  have h2 : 0 ≤ ∑' n, p n * (a n - m) ^ 2 :=
    tsum_nonneg fun n => mul_nonneg (hp0 n) (sq_nonneg _)
  have h3 : HasSum (fun n => p n * (a n - m) ^ 2)
      ((∑' n, p n * a n ^ 2) - 2 * m * m + m ^ 2 * 1) :=
    ((hpa2.hasSum.sub (hpa.hasSum.mul_left (2 * m))).add (hps.mul_left (m ^ 2))).congr_fun
      fun n => by ring
  rw [h3.tsum_eq] at h2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  change ‖oscillatorThermalMean o T D‖ ^ 2 ≤ ∑' n, p n * a n ^ 2
  linear_combination h4 + h2

end PhysicsMath.CondensedMatter.NeutronScattering
