module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.YukawaFourier

/-!
# The ground state of hydrogen in momentum space

The wave function `e^(-r/a)/√(πa³)` has the Fourier transform

`φ̃(p) = 8π / (√(πa³) a (a⁻² + p²)²)`,

and `∫ |φ̃|² d³p = (2π)³`.

## Physical assumptions
None; the wave function is that of `QuantumMechanics/Hydrogen/` with the Bohr radius `a`.

## Main definitions
- `groundWave`, `groundMomentumAmplitude`

## Main results
- `integral_cexp_inner_mul_groundWave`: **the momentum wave function**
- `integral_sq_groundMomentumAmplitude`: **its normalization**

## References
- M. Stobbe, *Zur Quantenmechanik photoelektrischer Prozesse*, Ann. Phys. **399**, 661 (1930)
-/

@[expose] public section

namespace PhysicsMath.AtomicPhysics.Photoionization

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- The ground state `e^(-r/a)/√(πa³)` of hydrogen with the Bohr radius `a`. -/
noncomputable def groundWave (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (√(π * a ^ 3))⁻¹ * exp (-(a⁻¹ * ‖x‖))

/-- `8π / (√(πa³) a (a⁻² + p²)²)`, the momentum wave function at the momentum `p`. -/
noncomputable def groundMomentumAmplitude (a p : ℝ) : ℝ :=
  8 * π / (√(π * a ^ 3) * a * ((a ^ 2)⁻¹ + p ^ 2) ^ 2)

private theorem integral_cexp_mul_exp_neg_norm {μ : ℝ} (hμ : 0 < μ)
    (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(Complex.I * (inner ℝ k x : ℝ))) * (exp (-(μ * ‖x‖)) : ℝ)
      = (8 * π * μ / (‖k‖ ^ 2 + μ ^ 2) ^ 2 : ℝ) := by
  set c : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x => Complex.exp (-(Complex.I * (inner ℝ k x : ℝ))) with hc
  have hcm : Continuous c := by
    rw [hc]
    fun_prop
  have hcn : ∀ x, ‖c x‖ = 1 := by
    intro x
    rw [hc, Complex.norm_exp]
    simp
  set F : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun ν x => c x * (exp (-(ν * ‖x‖)) / ‖x‖ : ℝ) with hF
  set F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun ν x => -(c x * (exp (-(ν * ‖x‖)) : ℝ)) with hF'
  have hmeas : ∀ ν, AEStronglyMeasurable (F ν) volume := fun ν => by
    refine (hcm.aestronglyMeasurable).mul (Measurable.aestronglyMeasurable ?_)
    fun_prop
  have hint : Integrable (F μ) := by
    refine (integrable_exp_neg_div_norm hμ).mono' (hmeas μ) (Eventually.of_forall fun x => ?_)
    rw [hF, norm_mul, hcn, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (exp_pos _).le (norm_nonneg _))]
  have hF'm : AEStronglyMeasurable (F' μ) volume := by
    refine ((hcm.mul (Complex.continuous_ofReal.comp ?_)).neg).aestronglyMeasurable
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := μ)
    (s := Ioi (μ / 2)) (F := F) (F' := F')
    (bound := fun x => exp (-(μ / 2 * ‖x‖))) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall hmeas) hint hF'm ?_ ?_ ?_
  rotate_left
  · refine Eventually.of_forall fun x ν (hν : μ / 2 < ν) => ?_
    rw [hF', norm_neg, norm_mul, hcn, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hν.le (norm_nonneg x)
  · have h := integrable_norm_pow_mul_exp_neg_norm (half_pos hμ) 0
    simpa only [pow_zero, one_mul] using h
  · filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ (Fin 3))] with x hx ν _
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h := ((((hasDerivAt_id ν).mul_const ‖x‖).neg.exp).div_const ‖x‖).ofReal_comp.const_mul
      (c x)
    refine h.congr_deriv ?_
    rw [hF']
    simp only [id_eq, Pi.neg_apply, one_mul]
    rw [mul_neg, neg_div, mul_div_assoc, div_self hn, mul_one, Complex.ofReal_neg, mul_neg]
  have hG : (fun ν => ∫ x, F ν x) =ᶠ[𝓝 μ] fun ν => ((4 * π / (‖k‖ ^ 2 + ν ^ 2) : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds hμ] with ν hν
    exact integral_cexp_inner_mul_exp_neg_div_norm hν k
  have h0 : ‖k‖ ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun ν => 4 * π / (‖k‖ ^ 2 + ν ^ 2))
      (-(8 * π * μ / (‖k‖ ^ 2 + μ ^ 2) ^ 2)) μ := by
    have h := (hasDerivAt_const μ (4 * π)).div ((hasDerivAt_pow 2 μ).const_add (‖k‖ ^ 2)) h0
    refine h.congr_deriv ?_
    rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    ring
  have h3 := (hd.2.congr_of_eventuallyEq hG.symm).unique h2.ofReal_comp
  rw [hF', integral_neg, Complex.ofReal_neg, neg_inj] at h3
  exact h3

/-- **The momentum wave function of the ground state**:
`∫ e^(-ik·x) ψ(x) d³x = 8π/(√(πa³) a (a⁻² + k²)²)`. -/
theorem integral_cexp_inner_mul_groundWave {a : ℝ} (ha : 0 < a)
    (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(Complex.I * (inner ℝ k x : ℝ))) * (groundWave a x : ℂ)
      = (groundMomentumAmplitude a ‖k‖ : ℝ) := by
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-(Complex.I * (inner ℝ k x : ℝ))) * (groundWave a x : ℂ)
        = ((√(π * a ^ 3))⁻¹ : ℝ) * (Complex.exp (-(Complex.I * (inner ℝ k x : ℝ)))
          * (exp (-(a⁻¹ * ‖x‖)) : ℝ)) := by
    intro x
    rw [groundWave, Complex.ofReal_mul]
    ring
  simp only [e]
  rw [integral_const_mul, integral_cexp_mul_exp_neg_norm (inv_pos.2 ha), ← Complex.ofReal_mul,
    groundMomentumAmplitude, inv_pow, add_comm (‖k‖ ^ 2)]
  generalize (a ^ 2)⁻¹ + ‖k‖ ^ 2 = D
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  congr 1
  ring

/-- `∫₀^∞ p² dp/(p² + b²)⁴ = π/(32 b⁵)`. -/
private theorem integral_sq_div_pow_four {b : ℝ} (hb : 0 < b) :
    ∫ p in Ioi (0 : ℝ), p ^ 2 / (p ^ 2 + b ^ 2) ^ 4 = π / (32 * b ^ 5) := by
  set F : ℝ → ℝ := fun p => p * (3 * p ^ 4 + 8 * b ^ 2 * p ^ 2 - 3 * b ^ 4)
    / (48 * b ^ 4 * (p ^ 2 + b ^ 2) ^ 3) + arctan (p / b) / (16 * b ^ 5) with hF
  have hd : ∀ p : ℝ, HasDerivAt F (p ^ 2 / (p ^ 2 + b ^ 2) ^ 4) p := by
    intro p
    have h0 : p ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hn := (hasDerivAt_id p).mul ((((hasDerivAt_pow 4 p).const_mul 3).add
      ((hasDerivAt_pow 2 p).const_mul (8 * b ^ 2))).sub_const (3 * b ^ 4))
    have hm := (((hasDerivAt_pow 2 p).add_const (b ^ 2)).fun_pow 3).const_mul (48 * b ^ 4)
    have h := (hn.div hm (mul_ne_zero (by positivity) (pow_ne_zero 3 h0))).add
      ((((hasDerivAt_id p).div_const b).arctan).div_const (16 * b ^ 5))
    refine h.congr_deriv ?_
    have := hb.ne'
    have h1 : 1 + (p / b) ^ 2 = (p ^ 2 + b ^ 2) / b ^ 2 := by
      field_simp
      ring
    simp only [id_eq, Pi.add_apply, Pi.mul_apply, Nat.cast_ofNat, h1]
    field_simp
    ring
  have hlim : Tendsto F atTop (𝓝 (0 + π / 2 / (16 * b ^ 5))) := by
    refine Tendsto.add ?_ (Tendsto.div_const ?_ _)
    · have h1 : Tendsto (fun p : ℝ => (p⁻¹ * (3 + 8 * b ^ 2 * p⁻¹ ^ 2 - 3 * b ^ 4 * p⁻¹ ^ 4))
          / (48 * b ^ 4 * (1 + b ^ 2 * p⁻¹ ^ 2) ^ 3)) atTop
          (𝓝 ((0 * (3 + 8 * b ^ 2 * 0 ^ 2 - 3 * b ^ 4 * 0 ^ 4))
            / (48 * b ^ 4 * (1 + b ^ 2 * 0 ^ 2) ^ 3))) := by
        have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
        refine (h.mul (((h.pow 2).const_mul _ |>.const_add 3).sub ((h.pow 4).const_mul _))).div
          ((((h.pow 2).const_mul _ |>.const_add 1).pow 3).const_mul _) ?_
        have := hb.ne'
        simp [this]
      rw [zero_mul, zero_div] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with p hp
      have := hp.ne'
      have h0 : p ^ 2 + b ^ 2 ≠ 0 := by positivity
      field_simp
    · exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hb)
  have h0 : ∀ p ∈ Ioi (0 : ℝ), 0 ≤ p ^ 2 / (p ^ 2 + b ^ 2) ^ 4 := fun p _ => by positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun p _ => hd p) h0 hlim, hF]
  simp only [zero_mul, zero_div, arctan_zero, add_zero, sub_zero, zero_add]
  ring

/-- **The momentum wave function is normalized**: `∫ |φ̃(k)|² d³k = (2π)³`. -/
theorem integral_sq_groundMomentumAmplitude {a : ℝ} (ha : 0 < a) :
    ∫ k : EuclideanSpace ℝ (Fin 3), groundMomentumAmplitude a ‖k‖ ^ 2 = (2 * π) ^ 3 := by
  have hs : √(π * a ^ 3) ^ 2 = π * a ^ 3 := sq_sqrt (by positivity)
  have e : ∀ r : ℝ, r ^ 2 * groundMomentumAmplitude a r ^ 2
      = 64 * π / a ^ 5 * (r ^ 2 / (r ^ 2 + a⁻¹ ^ 2) ^ 4) := by
    intro r
    have := ha.ne'
    have := pi_ne_zero
    rw [groundMomentumAmplitude, div_pow, mul_pow (√(π * a ^ 3) * a),
      mul_pow (√(π * a ^ 3)), hs, inv_pow, add_comm (r ^ 2)]
    field_simp
    ring
  rw [integral_comp_norm_fin_three fun r => groundMomentumAmplitude a r ^ 2]
  simp only [e]
  rw [integral_const_mul, integral_sq_div_pow_four (inv_pos.2 ha)]
  have := ha.ne'
  have := pi_ne_zero
  field_simp
  ring

end PhysicsMath.AtomicPhysics.Photoionization
