module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Instances.Matrix
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.Discriminant

/-!
# The stationary current and the discriminant

The current of a single cycle follows from the discriminant `D` of `Discriminant.lean`:
`J D'(0) = P - Q`. So the current, the affinity and the exponents of all modes are determined by
the numbers `ν j`, and the same holds for the numbers `μ j`.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates.

## Main results
- `SingleCycle.current_mul_derivative`: **`J D'(0) = P - Q`**
- `SingleCycle.derivative_eq_nu`, `SingleCycle.derivative_eq_mu`: `D'(0) = ∏ ν j ∑ 1/ν j`
- `SingleCycle.current_mul_sum_inv_nu`: **`J ∑ 1/ν j = coth (A/4)`**, and
  `SingleCycle.current_mul_sum_inv_mu`: `J ∑ 1/μ j = tanh (A/4)`
- `SingleCycle.entropyRate_mul_sum_inv_nu`: **`σ ∑ 1/ν j = A coth (A/4)`**

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Complex Finset Filter Polynomial
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N)

/-- The determinant of `x - L_z` with the first row replaced by `ξ`. -/
private noncomputable def rowDet (x z : ℂ) (ξ : ZMod N → ℂ) : ℂ :=
  ((Matrix.scalar (ZMod N) x - S.twisted z).updateRow 0 ξ).det

/-- The part of the column sums that comes from the factor `z`. -/
private noncomputable def twistRow (z : ℂ) (k : ZMod N) : ℂ :=
  (if k = 0 then S.b (-1) / z else 0) - if k = -1 then (S.a (-1) : ℂ) else 0

/-- Adding all rows to the first one does not change the determinant. -/
private theorem det_eq_rowDet {z : ℂ} (hz : z ≠ 0) (x : ℂ) :
    (Matrix.scalar (ZMod N) x - S.twisted z).det
      = x * S.rowDet x z 1 + (z - 1) * S.rowDet x z (S.twistRow z) := by
  have h1 := Matrix.det_updateRow_sum (Matrix.scalar (ZMod N) x - S.twisted z) 0 fun _ => 1
  rw [one_smul] at h1
  rw [← h1, rowDet, rowDet, ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_smul,
    ← Matrix.det_updateRow_add]
  congr 2
  funext k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (sub_add_cancel k 1).symm⟩
  refine ((Finset.sum_apply _ _ _).trans (sum_congr rfl fun i _ => one_mul _)).trans ?_
  rw [twisted, scalar_sub_cyclicTridiagonal, sum_cyclicTridiagonal_col S.three_le,
    add_sub_cancel_right, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply, twistRow,
    smul_eq_mul, smul_eq_mul]
  have e1 : j + 1 = 0 ↔ j = -1 := eq_neg_iff_add_eq_zero.symm
  simp only [e1]
  by_cases h2 : j = -1
  · have h3 : j + 1 ≠ -1 := fun h => cyclic_add_one_ne S.three_le j (by rw [h, h2])
    rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h3, ite_eq_right h3, h2]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : j + 1 = -1
    · rw [ite_eq_left h3, ite_eq_left h3, h3]
      push_cast
      ring
    · rw [ite_eq_right h3, ite_eq_right h3]
      push_cast
      ring

/-- The stationary distribution solves the system with a suitable first row. -/
private theorem current_mul_rowDet : S.current * S.rowDet 0 1 1 = -S.rowDet 0 1 (S.twistRow 1) := by
  have h : S.rowDet 0 1 (S.twistRow 1 + (S.current : ℂ) • (1 : ZMod N → ℂ)) = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun i => S.stationary i, fun h0 => ?_,
      funext fun i => ?_⟩
    · exact (S.stationary_pos 0).ne' (ofReal_eq_zero.1 (congrFun h0 0))
    · by_cases hi : i = 0
      · subst hi
        refine (sum_congr rfl fun k _ => congrArg (· * (S.stationary k : ℂ))
          ((Matrix.updateRow_apply ..).trans (ite_eq_left rfl))).trans ?_
        have h1 := S.stationary_mul_sub (-1)
        rw [neg_add_cancel] at h1
        have h2 := S.isDistribution_stationary.sum_eq_one
        have h3 : ∀ k, (S.twistRow 1 + (S.current : ℂ) • (1 : ZMod N → ℂ)) k * S.stationary k
            = ((if k = 0 then S.b (-1) * S.stationary 0 else 0)
              - (if k = -1 then S.a (-1) * S.stationary (-1) else 0)
              + S.current * S.stationary k : ℝ) := fun k => by
          rw [Pi.add_apply, Pi.smul_apply, Pi.one_apply, twistRow, smul_eq_mul, div_one]
          split_ifs with h4 h5 h5 <;> simp_all <;> ring
        rw [sum_congr rfl fun k _ => h3 k, ← ofReal_sum, sum_add_distrib, sum_sub_distrib,
          sum_ite_eq' univ (0 : ZMod N), sum_ite_eq' univ (-1 : ZMod N), ite_eq_left (mem_univ _),
          ite_eq_left (mem_univ _), ← mul_sum, h2, ← h1]
        simp only [Pi.zero_apply, ofReal_eq_zero]
        ring
      · refine (sum_congr rfl fun k _ => congrArg (· * (S.stationary k : ℂ))
          ((Matrix.updateRow_apply ..).trans (ite_eq_right hi))).trans ?_
        have h1 := S.isStationaryDistribution_stationary i
        rw [S.masterRHS_rates] at h1
        have h2 := cyclicTridiagonal_mulVec S.three_le
          (fun i => 0 - ((-(S.a i + S.b (i - 1)) : ℝ) : ℂ)) (fun i => -(S.b i : ℂ))
          (fun i => -(S.a i : ℂ)) (i - 1) fun i => S.stationary i
        rw [sub_add_cancel, Matrix.mulVec, dotProduct] at h2
        rw [twisted, scalar_sub_cyclicTridiagonal]
        simp only [div_one, one_mul, ite_self]
        rw [h2, Pi.zero_apply]
        exact_mod_cast (by linear_combination -h1 : -S.a (i - 1) * S.stationary (i - 1)
          + (0 - -(S.a i + S.b (i - 1))) * S.stationary i + -S.b i * S.stationary (i + 1) = 0)
  rw [rowDet, Matrix.det_updateRow_add, Matrix.det_updateRow_smul] at h
  rw [rowDet, rowDet]
  linear_combination h

private theorem continuous_rowDet {f g : ℂ → ℂ} {ξ : ℂ → ZMod N → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hg' : Continuous fun t => (g t)⁻¹) (hξ : ∀ k, Continuous fun t => ξ t k) :
    Continuous fun t => S.rowDet (f t) (g t) (ξ t) := by
  refine Continuous.matrix_det (Continuous.matrix_updateRow 0 ?_ (continuous_pi hξ))
  refine continuous_matrix fun i j => ?_
  simp only [twisted, scalar_sub_cyclicTridiagonal, cyclicTridiagonal_apply, div_eq_mul_inv]
  split_ifs <;> fun_prop

/-- The limit `z → 1` of the determinant without the factor `z - 1`. -/
private theorem rowDet_twistRow :
    S.rowDet 0 1 (S.twistRow 1) = (∏ i, S.b i : ℝ) - (∏ i, S.a i : ℝ) := by
  have h1 : Continuous fun t => S.rowDet 0 (exp t) (S.twistRow (exp t)) := by
    refine S.continuous_rowDet continuous_const Complex.continuous_exp ?_ fun k => ?_
    · simp only [← exp_neg]
      fun_prop
    · simp only [twistRow, div_eq_mul_inv, ← exp_neg]
      split_ifs <;> fun_prop
  have h2 : Continuous fun t => ((∏ i, S.b i : ℝ) : ℂ) * exp (-t) - (∏ i, S.a i : ℝ) := by fun_prop
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), exp t ≠ 1 := by
    have := (hasDerivAt_exp 0).eventually_ne (c := 1) (by rw [exp_zero]; exact one_ne_zero)
    exact this
  have h4 : (fun t => S.rowDet 0 (exp t) (S.twistRow (exp t)))
      =ᶠ[𝓝[≠] (0 : ℂ)] fun t => ((∏ i, S.b i : ℝ) : ℂ) * exp (-t) - (∏ i, S.a i : ℝ) := by
    refine h3.mono fun t ht => ?_
    have h5 := S.det_eq_rowDet (exp_ne_zero t) 0
    rw [S.det_sub_twisted (exp_ne_zero t), S.aeval_zero_discriminant, zero_mul, zero_add] at h5
    refine mul_left_cancel₀ (sub_ne_zero.2 ht) (h5.symm.trans ?_)
    have h6 := exp_ne_zero t
    simp only [exp_neg]
    push_cast
    field_simp
    ring
  have h5 := tendsto_nhds_unique_of_eventuallyEq
    (h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h4
  simpa using h5

/-- The derivative of the discriminant at `0` as a determinant. -/
private theorem hasDerivAt_discriminant :
    HasDerivAt (fun x : ℂ => aeval x S.discriminant) (S.rowDet 0 1 1) 0 := by
  have h1 : ∀ x : ℂ, aeval x S.discriminant
      = x * S.rowDet x 1 1 + (∏ i, S.a i + ∏ i, S.b i : ℝ) := fun x => by
    have h2 := S.det_eq_rowDet one_ne_zero x
    rw [S.det_sub_twisted one_ne_zero, sub_self, zero_mul, add_zero, one_mul, div_one] at h2
    push_cast at h2 ⊢
    linear_combination h2
  have h3 : Continuous fun x => S.rowDet x 1 1 :=
    S.continuous_rowDet continuous_id continuous_const continuous_const fun _ => continuous_const
  rw [hasDerivAt_iff_tendsto_slope]
  refine (h3.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_mem_nhdsWithin.mono fun x hx => ?_
  rw [slope_def_field, h1, h1, zero_mul, zero_add, add_sub_cancel_right, sub_zero,
    mul_div_cancel_left₀ _ hx]

/-- **The stationary current of a single cycle**: `J D'(0) = P - Q`. -/
theorem current_mul_derivative :
    S.current * S.discriminant.derivative.eval 0 = ∏ i, S.a i - ∏ i, S.b i := by
  have h1 : S.rowDet 0 1 1 = ((S.discriminant.derivative.eval 0 : ℝ) : ℂ) := by
    refine S.hasDerivAt_discriminant.unique ((S.discriminant.hasDerivAt_aeval 0).congr_deriv ?_)
    rw [← ofReal_zero, ← coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have h2 := S.current_mul_rowDet
  rw [S.rowDet_twistRow, h1] at h2
  have h3 : ((S.current * S.discriminant.derivative.eval 0 : ℝ) : ℂ)
      = (∏ i, S.a i - ∏ i, S.b i : ℝ) := by
    push_cast at h2 ⊢
    linear_combination h2
  exact_mod_cast h3

/-- The derivative at `0` of a product of linear factors. -/
private theorem derivative_eq_of_prod {η : ZMod N → ℝ} {c : ℂ} (hη : ∀ j, η j ≠ 0)
    (h : ∀ x : ℂ, aeval x S.discriminant + c = ∏ j, (x + η j)) :
    S.discriminant.derivative.eval 0 = (∏ j, η j) * ∑ j, (η j)⁻¹ := by
  have h1 : HasDerivAt (fun x : ℂ => ∏ j, (x + η j))
      (∑ j, (∏ k ∈ univ.erase j, (0 + η k : ℂ)) • (1 : ℂ)) 0 :=
    HasDerivAt.fun_finsetProd fun j _ => (hasDerivAt_id (0 : ℂ)).add_const _
  have h2 := (S.discriminant.hasDerivAt_aeval (0 : ℂ)).add_const c
  rw [funext h] at h2
  have h3 := h2.unique h1
  have h4 : aeval (0 : ℂ) S.discriminant.derivative
      = ((S.discriminant.derivative.eval 0 : ℝ) : ℂ) := by
    rw [← ofReal_zero, ← coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
  rw [h4] at h3
  have h5 : ∑ j, (∏ k ∈ univ.erase j, (0 + η k : ℂ)) • (1 : ℂ)
      = ((∏ j, η j) * ∑ j, (η j)⁻¹ : ℝ) := by
    rw [mul_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    have h6 := mul_prod_erase univ (fun k => (η k : ℂ)) (mem_univ j)
    have h7 := ofReal_ne_zero.2 (hη j)
    simp only [zero_add, smul_eq_mul, mul_one]
    rw [← h6]
    field_simp
  exact_mod_cast h3.trans h5

/-- `D'(0) = ∏ ν j ∑ 1/ν j`. -/
theorem derivative_eq_nu (hA : S.affinity ≠ 0) :
    S.discriminant.derivative.eval 0 = (∏ j, S.nu j) * ∑ j, (S.nu j)⁻¹ :=
  S.derivative_eq_of_prod (fun j => (S.nu_pos hA j).ne') fun x => by
    rw [← S.discriminant_sub_eq_prod, sub_eq_add_neg]

/-- `D'(0) = ∏ μ j ∑ 1/μ j`. -/
theorem derivative_eq_mu :
    S.discriminant.derivative.eval 0 = (∏ j, S.mu j) * ∑ j, (S.mu j)⁻¹ :=
  S.derivative_eq_of_prod (fun j => (S.mu_pos j).ne') fun x => (S.discriminant_add_eq_prod x)

/-- `√P = √Q e^{A/2}`. -/
private theorem sqrt_prod_eq :
    √(∏ i, S.a i) = √(∏ i, S.b i) * Real.exp (S.affinity / 2) := by
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  have h1 : Real.exp (S.affinity / 2) ^ 2 = (∏ i, S.a i) / ∏ i, S.b i := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, S.affinity_eq_log,
      Real.exp_log (div_pos hP hQ)]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos (Real.sqrt_pos.2 hQ) (Real.exp_pos _)),
    ← sq, mul_pow, Real.sq_sqrt hQ.le, h1, mul_div_cancel₀ _ hQ.ne']

/-- **The current and the numbers `ν j`**: `J ∑ 1/ν j = coth (A/4)`. -/
theorem current_mul_sum_inv_nu (hA : S.affinity ≠ 0) :
    S.current * ∑ j, (S.nu j)⁻¹ = Real.cosh (S.affinity / 4) / Real.sinh (S.affinity / 4) := by
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  have h1 := S.current_mul_derivative
  have h0 := prod_pos fun j (_ : j ∈ univ) => S.nu_pos hA j
  rw [S.derivative_eq_nu hA, S.prod_nu] at h1
  rw [S.prod_nu] at h0
  have hs : Real.sinh (S.affinity / 4) ≠ 0 := fun h => hA (by
    have := Real.sinh_eq_zero.1 h
    linarith)
  have h2 : ∏ i, S.a i - ∏ i, S.b i
      = (√(∏ i, S.a i) - √(∏ i, S.b i)) * (√(∏ i, S.a i) + √(∏ i, S.b i)) := by
    linear_combination -Real.sq_sqrt hP.le + Real.sq_sqrt hQ.le
  have h3 : √(∏ i, S.a i) - √(∏ i, S.b i) ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at h0
    exact h0.false
  have h4 : S.current * ∑ j, (S.nu j)⁻¹ = (√(∏ i, S.a i) + √(∏ i, S.b i))
      / (√(∏ i, S.a i) - √(∏ i, S.b i)) := by
    rw [eq_div_iff h3]
    refine mul_left_cancel₀ h3 ?_
    linear_combination h1 + h2
  have h5 : Real.exp (S.affinity / 2) = Real.exp (S.affinity / 4) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h6 := (Real.exp_pos (S.affinity / 4)).ne'
  have h7 := (Real.sqrt_pos.2 hQ).ne'
  rw [S.sqrt_prod_eq, h5] at h3
  rw [h4, S.sqrt_prod_eq, h5, div_eq_div_iff h3 hs, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  field_simp

/-- **The current and the numbers `μ j`**: `J ∑ 1/μ j = tanh (A/4)`. -/
theorem current_mul_sum_inv_mu :
    S.current * ∑ j, (S.mu j)⁻¹ = Real.tanh (S.affinity / 4) := by
  have hP := prod_pos fun i (_ : i ∈ univ) => S.a_pos i
  have hQ := prod_pos fun i (_ : i ∈ univ) => S.b_pos i
  have h1 := S.current_mul_derivative
  rw [S.derivative_eq_mu, S.prod_mu] at h1
  have h7 := Real.sqrt_pos.2 hQ
  have h3 : √(∏ i, S.a i) + √(∏ i, S.b i) ≠ 0 := (add_pos (Real.sqrt_pos.2 hP) h7).ne'
  have h4 : S.current * ∑ j, (S.mu j)⁻¹ = (√(∏ i, S.a i) - √(∏ i, S.b i))
      / (√(∏ i, S.a i) + √(∏ i, S.b i)) := by
    rw [eq_div_iff h3]
    refine mul_left_cancel₀ h3 ?_
    linear_combination h1 - Real.sq_sqrt hP.le + Real.sq_sqrt hQ.le
  have h5 : Real.exp (S.affinity / 2) = Real.exp (S.affinity / 4) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h6 := (Real.exp_pos (S.affinity / 4)).ne'
  have h8 := (Real.cosh_pos (S.affinity / 4)).ne'
  have h7 := h7.ne'
  rw [S.sqrt_prod_eq, h5] at h3
  rw [h4, S.sqrt_prod_eq, h5, Real.tanh_eq_sinh_div_cosh, div_eq_div_iff h3 h8, Real.cosh_eq,
    Real.sinh_eq, Real.exp_neg]
  field_simp

/-- **The entropy production rate and the numbers `ν j`**: `σ ∑ 1/ν j = A coth (A/4)`. -/
theorem entropyRate_mul_sum_inv_nu (hA : S.affinity ≠ 0) :
    S.entropyRate * ∑ j, (S.nu j)⁻¹
      = S.affinity * (Real.cosh (S.affinity / 4) / Real.sinh (S.affinity / 4)) := by
  rw [S.entropyRate_eq, ← S.current_mul_sum_inv_nu hA]
  ring

/-- `|A| ≤ σ ∑ 1/ν j`, because `|coth| ≥ 1`. -/
theorem abs_affinity_le (hA : S.affinity ≠ 0) :
    |S.affinity| ≤ S.entropyRate * ∑ j, (S.nu j)⁻¹ := by
  rw [S.entropyRate_mul_sum_inv_nu hA]
  rcases hA.lt_or_gt with h | h
  · have h1 := Real.sinh_neg_iff.2 (show S.affinity / 4 < 0 by linarith)
    rw [abs_of_neg h, mul_div_assoc', le_div_iff_of_neg h1]
    nlinarith [Real.exp_pos (S.affinity / 4), Real.cosh_add_sinh (S.affinity / 4)]
  · have h1 := Real.sinh_pos_iff.2 (show 0 < S.affinity / 4 by linarith)
    rw [abs_of_pos h, mul_div_assoc', le_div_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh _).le h.le

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
