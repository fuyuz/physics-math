module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import PhysicsMath.ParticlePhysics.Partons.SplittingLimit

/-!
# The equation of evolution has a solution

For every finite positive measure on `[0, 1]` there is a solution of the equation of evolution of
`Splitting.lean` that starts there. With the rate cut off at `z ≤ 1 - δ` the total rate `λ` is
finite, and the solution is that of a compound Poisson process in `log x`,
`q_τ = e^{-λτ} ∑ (τⁿ/n!) Tⁿ q₀`, where `T` multiplies the fraction by the fraction `z` of one
branching. For `δ → 0` the moments converge and the measures on `[0, 1]` have a limit; the limit
solves the equation with the full rate.

## Physical assumptions
Those of `Splitting.lean`; this file only shows that they are consistent.

## Main results
- `isQuarkEvolution_of_moments`: measures whose moments decay like `e^{-γ τ}` solve the equation
- `exists_isQuarkEvolution`: **existence**

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real Polynomial PhysicsMath.Mathematics
open scoped Topology ENNReal NNReal

variable {μ : ℝ → Measure ℝ} {φ : ℝ → ℝ} {N : ℕ → ℝ}

/-! ### From the moments to the equation -/

/-- The operator of a polynomial. -/
private theorem splittingOperator_eval (p : ℝ[X]) (y : ℝ) :
    splittingOperator (fun x => p.eval x) y = ∑ m ∈ Finset.range (p.natDegree + 1),
      p.coeff m * (-anomalousDimension (m + 1) * y ^ m) := by
  have hi : ∀ m : ℕ, IntegrableOn (fun z => splittingKernel z * ((z * y) ^ m - y ^ m))
      (Ioo 0 1) := by
    intro m
    refine IntegrableOn.congr_fun (f := fun z => -colourFactor * y ^ m * ∑ j ∈ Finset.range m,
      (z ^ j + z ^ (j + 2))) ?_ (fun z hz => ?_) measurableSet_Ioo
    · exact ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have h1 : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    have e : ∑ j ∈ Finset.range m, (z ^ j + z ^ (j + 2))
        = (1 + z ^ 2) * ((1 - z ^ m) / (1 - z)) := by
      rw [one_sub_pow_div_one_sub hz.2.ne, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e, splittingKernel, mul_pow]
    field_simp
    ring
  have e : ∀ z, splittingKernel z * (p.eval (z * y) - p.eval y)
      = ∑ m ∈ Finset.range (p.natDegree + 1),
        p.coeff m * (splittingKernel z * ((z * y) ^ m - y ^ m)) := fun z => by
    simp only [eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  unfold splittingOperator
  simp only [e]
  rw [integral_finsetSum _ fun m _ => (hi m).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul]
  exact congrArg _ (splittingOperator_pow m y)

private theorem contDiffOn_eval (p : ℝ[X]) (s : Set ℝ) :
    ContDiffOn ℝ 1 (fun t => p.eval t) s := by
  simp only [eval_eq_sum_range]
  exact (ContDiff.sum fun m _ => contDiff_const.mul (contDiff_id.pow m)).contDiffOn

/-- A polynomial that is close to `φ` together with its derivative. -/
private theorem exists_polynomial_derivative_near (hφ : ContDiffOn ℝ 1 φ (Icc 0 1)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ p : ℝ[X], p.eval 0 = φ 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) x - p.derivative.eval x| ≤ δ := by
  have hc : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc δ hδ
  set p : ℝ[X] := C (φ 0) + ∑ m ∈ Finset.range (q.natDegree + 1),
    C (q.coeff m / ((m : ℝ) + 1)) * X ^ (m + 1) with hp
  have h1 : p.derivative = q := by
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [hp, derivative_add, derivative_C, zero_add, derivative_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ this]
  refine ⟨p, ?_, fun x hx => ?_⟩
  · simp [hp, eval_finsetSum]
  · rw [h1, abs_sub_comm]
    exact (hq x hx).le

/-- The error of the approximation, for the function and for the operator. -/
private theorem abs_sub_polynomial_le (hφ : ContDiffOn ℝ 1 φ (Icc 0 1)) {δ : ℝ} (hδ : 0 ≤ δ)
    {p : ℝ[X]} (h0 : p.eval 0 = φ 0)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) x - p.derivative.eval x| ≤ δ) :
    (∀ x ∈ Icc (0 : ℝ) 1, |φ x - p.eval x| ≤ δ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |splittingOperator φ x - splittingOperator (fun t => p.eval t) x|
        ≤ 2 * colourFactor * δ := by
  have hL : LipschitzOnWith δ.toNNReal (fun x => φ x - p.eval x) (Icc 0 1) := by
    refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x => derivWithin φ (Icc 0 1) x - p.derivative.eval x) (fun x hx => ?_)
      fun x hx => ?_
    · exact ((hφ.differentiableOn one_ne_zero x hx).hasDerivWithinAt).sub
        (p.hasDerivAt x).hasDerivWithinAt
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hδ, Real.norm_eq_abs]
      exact hd x hx
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, |φ x - p.eval x| ≤ δ := by
    intro x hx
    have := hL.dist_le_mul x hx 0 (left_mem_Icc.2 zero_le_one)
    rw [Real.dist_eq, Real.dist_eq, h0, sub_self, sub_zero, sub_zero, Real.coe_toNNReal _ hδ,
      abs_of_nonneg hx.1] at this
    exact this.trans (mul_le_of_le_one_right hδ hx.2)
  refine ⟨hb, fun x hx => ?_⟩
  obtain ⟨Φ, hΦ, he⟩ := hL.extend_real
  have e1 : splittingOperator Φ x = splittingOperator (fun t => φ t - p.eval t) x :=
    splittingOperator_eqOn he.symm hx
  obtain ⟨F, K, hF, hFe⟩ := exists_lipschitzWith_eqOn hφ
  obtain ⟨G, L, hG, hGe⟩ := exists_lipschitzWith_eqOn (φ := fun t => p.eval t)
    (contDiffOn_eval p _)
  have e2 : splittingOperator Φ x = splittingOperator F x - splittingOperator G x := by
    unfold splittingOperator
    rw [← integral_sub (integrableOn_splitting hF x) (integrableOn_splitting hG x)]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hzx : z * x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hz.1.le hx.1,
      (mul_le_mul hz.2.le hx.2 hx.1 zero_le_one).trans_eq (one_mul 1)⟩
    simp only [hFe hzx, hFe hx, hGe hzx, hGe hx, ← he hzx, ← he hx]
    ring
  rw [← splittingOperator_eqOn hFe hx, ← splittingOperator_eqOn hGe hx, ← e2]
  unfold splittingOperator
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 2 * colourFactor * δ) measure_Ioo_lt_top
    fun z hz => ?_).trans_eq (by simp [Measure.real])
  rw [Real.norm_eq_abs]
  refine (abs_splittingKernel_mul_sub_le hΦ hz x).trans ?_
  rw [Real.coe_toNNReal _ hδ, abs_of_nonneg hx.1]
  refine mul_le_of_le_one_right ?_ hx.2
  unfold colourFactor
  positivity

/-- **Measures whose moments decay like `e^{-γ_{m+1} τ}` solve the equation.** -/
theorem isQuarkEvolution_of_moments [∀ τ, IsFiniteMeasure (μ τ)]
    (hμ : ∀ τ, ∀ᵐ x ∂μ τ, x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ (m : ℕ) (τ : ℝ),
      ∫ x, x ^ m ∂μ τ = N m * exp (-anomalousDimension (m + 1) * max τ 0)) :
    IsQuarkEvolution μ (fun _ => 0) where
  finite_pos := inferInstance
  finite_neg _ := inferInstance
  supported_pos := hμ
  supported_neg _ := by simp
  evolves φ hφ τ hτ := by
    simp only [integral_zero_measure, sub_zero]
    have hmass : ∀ τ, (μ τ).real univ = N 0 := fun τ => by
      simpa [anomalousDimension_one] using hm 0 τ
    have hN : 0 ≤ N 0 := hmass 0 ▸ measureReal_nonneg
    have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        Continuous fun τ => ∫ x, f x ∂μ τ := by
      intro f hf
      refine continuous_iff_continuousAt.2 fun t => ?_
      refine tendsto_integral_of_tendsto_moments (C := N 0) (Eventually.of_forall hμ) (hμ t)
        (Eventually.of_forall fun s => (hmass s).le) (fun m => ?_) hf
      simp only [hm]
      exact Continuous.tendsto (by fun_prop) t
    have hKφ := continuousOn_splittingOperator hφ
    have hg := hcont _ hKφ
    -- the integrated equation
    have key : ∀ t, 0 ≤ t → ∫ x, φ x ∂μ t
        = (∫ x, φ x ∂μ 0) + ∫ s in (0 : ℝ)..t, ∫ x, splittingOperator φ x ∂μ s := by
      intro t ht
      set D : ℝ := (∫ x, φ x ∂μ t) - ((∫ x, φ x ∂μ 0)
        + ∫ s in (0 : ℝ)..t, ∫ x, splittingOperator φ x ∂μ s) with hD
      have hbound : ∀ δ > 0, |D| ≤ δ * (N 0 * (2 + 2 * colourFactor * t)) := by
        intro δ hδ
        obtain ⟨p, hp0, hpd⟩ := exists_polynomial_derivative_near hφ hδ
        obtain ⟨h1, h2⟩ := abs_sub_polynomial_le hφ hδ.le hp0 hpd
        set P : ℝ → ℝ := fun x => p.eval x with hP
        have hPc : ContinuousOn P (Icc 0 1) := p.continuousOn
        have hKP := continuousOn_splittingOperator (φ := P) (contDiffOn_eval p _)
        set c : ℕ → ℝ := fun m => p.coeff m * N m with hc
        have hPm : ∀ s, 0 ≤ s → ∫ x, P x ∂μ s = ∑ m ∈ Finset.range (p.natDegree + 1),
            c m * exp (-anomalousDimension (m + 1) * s) := by
          intro s hs
          rw [hP, integral_polynomial_eval (hμ s)]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hm, max_eq_left hs, hc, mul_assoc]
        have hKPm : ∀ s, 0 ≤ s → ∫ x, splittingOperator P x ∂μ s
            = ∑ m ∈ Finset.range (p.natDegree + 1),
              c m * (exp (-anomalousDimension (m + 1) * s) * -anomalousDimension (m + 1)) := by
          intro s hs
          simp only [hP, splittingOperator_eval]
          have hi : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) (μ s) := fun m =>
            integrable_of_continuousOn_unit (hμ s) (by fun_prop)
          rw [integral_finsetSum _ fun m _ => ((hi m).const_mul _).const_mul _]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [integral_const_mul, integral_const_mul, hm, max_eq_left hs, hc]
          ring
        have hFTC : ∫ s in (0 : ℝ)..t, ∫ x, splittingOperator P x ∂μ s
            = (∫ x, P x ∂μ t) - ∫ x, P x ∂μ 0 := by
          have e : EqOn (fun s => ∫ x, splittingOperator P x ∂μ s)
              (fun s => ∑ m ∈ Finset.range (p.natDegree + 1),
                c m * (exp (-anomalousDimension (m + 1) * s) * -anomalousDimension (m + 1)))
              (uIcc 0 t) := fun s hs => by
            rw [uIcc_of_le ht] at hs
            exact hKPm s hs.1
          rw [intervalIntegral.integral_congr e, hPm t ht, hPm 0 le_rfl]
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s =>
            ∑ m ∈ Finset.range (p.natDegree + 1),
              c m * exp (-anomalousDimension (m + 1) * s)) (fun s _ => ?_)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
          refine HasDerivAt.fun_sum fun m _ => ?_
          have := (((hasDerivAt_id s).const_mul (-anomalousDimension (m + 1))).exp).const_mul (c m)
          simpa only [id, mul_one] using this
        have e1 : ∀ s, |(∫ x, φ x ∂μ s) - ∫ x, P x ∂μ s| ≤ δ * N 0 := fun s => by
          have := abs_integral_sub_integral_le (hμ s) hφ.continuousOn hPc h1
          rwa [hmass] at this
        have e2 : ∀ s, |(∫ x, splittingOperator φ x ∂μ s) - ∫ x, splittingOperator P x ∂μ s|
            ≤ 2 * colourFactor * δ * N 0 := fun s => by
          have := abs_integral_sub_integral_le (hμ s) hKφ hKP h2
          rwa [hmass] at this
        have e3 : |(∫ s in (0 : ℝ)..t, ∫ x, splittingOperator φ x ∂μ s)
            - ∫ s in (0 : ℝ)..t, ∫ x, splittingOperator P x ∂μ s|
            ≤ 2 * colourFactor * δ * N 0 * t := by
          rw [← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
            ((hcont _ hKP).intervalIntegrable _ _), ← Real.norm_eq_abs]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := 2 * colourFactor * δ * N 0) fun s _ => ?_).trans_eq ?_
          · rw [Real.norm_eq_abs]
            exact e2 s
          · rw [sub_zero, abs_of_nonneg ht]
        rw [hFTC] at e3
        have a := abs_le.1 (e1 t)
        have b := abs_le.1 (e1 0)
        have d := abs_le.1 e3
        rw [abs_le, hD]
        constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]
      have hD0 : |D| ≤ 0 := by
        set M : ℝ := N 0 * (2 + 2 * colourFactor * t) with hM
        have hM0 : 0 ≤ M := by
          exact mul_nonneg hN (by unfold colourFactor; positivity)
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h := hbound (ε / (M + 1)) (div_pos hε (by positivity))
        rw [zero_add]
        refine h.trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
      have := abs_nonpos_iff.1 hD0
      rw [hD, sub_eq_zero] at this
      exact this
    have hprim : HasDerivAt (fun t => (∫ x, φ x ∂μ 0)
        + ∫ s in (0 : ℝ)..t, ∫ x, splittingOperator φ x ∂μ s)
        (∫ x, splittingOperator φ x ∂μ τ) τ :=
      (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_add _
    exact hprim.hasDerivWithinAt.congr_of_mem key hτ

/-! ### The cut off rate -/

/-- The rate of the branchings with `z < 1 - 1/(k+2)`. -/
private noncomputable def cutRate (k : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 (1 - 1 / ((k : ℝ) + 2)))).withDensity
    fun z => ENNReal.ofReal (splittingKernel z)

private theorem cut_subset (k : ℕ) : Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)) ⊆ Ioo 0 1 :=
  Ioo_subset_Ioo_right (sub_le_self _ (by positivity))

private theorem splittingKernel_nonneg_of_mem {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 ≤ splittingKernel z := by
  have : 0 < 1 - z := sub_pos.2 hz.2
  unfold splittingKernel colourFactor
  positivity

private instance (k : ℕ) : IsFiniteMeasure (cutRate k) := by
  refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral ?_)
  refine (ContinuousOn.integrableOn_compact (μ := volume)
    (K := Icc 0 (1 - 1 / ((k : ℝ) + 2))) isCompact_Icc ?_).mono_set Ioo_subset_Icc_self
  unfold splittingKernel
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  exact ne_of_gt (by linarith [hz.2])

private theorem integral_cutRate (k : ℕ) (f : ℝ → ℝ) :
    ∫ z, f z ∂cutRate k
      = ∫ z in Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)), splittingKernel z * f z := by
  rw [cutRate, integral_withDensity_eq_integral_toReal_smul
    (measurable_splittingKernel.ennreal_ofReal) (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [ENNReal.toReal_ofReal (splittingKernel_nonneg_of_mem (cut_subset k hz)),
    smul_eq_mul]

private theorem ae_cutRate (k : ℕ) : ∀ᵐ z ∂cutRate k, z ∈ Icc (0 : ℝ) 1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact Ioo_subset_Icc_self (cut_subset k hz)

/-- One branching: the fraction is multiplied by `z`. -/
private noncomputable def branch (σ ρ : Measure ℝ) : Measure ℝ :=
  (σ.prod ρ).map fun x => x.1 * x.2

private instance (σ ρ : Measure ℝ) [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    IsFiniteMeasure (branch σ ρ) := by
  unfold branch
  infer_instance

private theorem ae_branch {σ ρ : Measure ℝ} [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (hσ : ∀ᵐ x ∂σ, x ∈ Icc (0 : ℝ) 1) (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂branch σ ρ, x ∈ Icc (0 : ℝ) 1 := by
  unfold branch
  rw [ae_map_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) (by fun_prop) measurableSet_Icc]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hσ,
    Measure.quasiMeasurePreserving_snd.ae hρ] with x h1 h2
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

private theorem integral_pow_branch (σ ρ : Measure ℝ) [IsFiniteMeasure σ] [IsFiniteMeasure ρ]
    (m : ℕ) : ∫ x, x ^ m ∂branch σ ρ = (∫ x, x ^ m ∂σ) * ∫ x, x ^ m ∂ρ := by
  rw [branch, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  exact integral_prod_mul (fun x : ℝ => x ^ m) fun x : ℝ => x ^ m

/-- **The cut off equation**: measures on `[0, 1]` of the same mass as `ρ` whose moments decay
with the rate of the cut off kernel. -/
private theorem exists_cut_solution (k : ℕ) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : Measure ℝ, IsFiniteMeasure q ∧ (∀ᵐ x ∂q, x ∈ Icc (0 : ℝ) 1) ∧ ∀ m : ℕ,
      ∫ x, x ^ m ∂q = (∫ x, x ^ m ∂ρ)
        * exp (-((∫ _, (1 : ℝ) ∂cutRate k) - ∫ x, x ^ m ∂cutRate k) * t) := by
  set σ := cutRate k with hσ
  set T : ℕ → Measure ℝ := fun n => (branch σ)^[n] ρ with hT
  have hTs : ∀ n, T (n + 1) = branch σ (T n) := fun n => by
    simp only [hT, Function.iterate_succ_apply']
  have hTn : ∀ n, IsFiniteMeasure (T n) ∧ ∀ᵐ x ∂T n, x ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact ⟨‹_›, hρ⟩
    | succ n ih =>
      have := ih.1
      rw [hTs]
      exact ⟨inferInstance, ae_branch (ae_cutRate k) ih.2⟩
  have hTm : ∀ n m : ℕ, ∫ x, x ^ m ∂T n = (∫ x, x ^ m ∂σ) ^ n * ∫ x, x ^ m ∂ρ := by
    intro n m
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have := (hTn n).1
      rw [hTs, integral_pow_branch, ih, pow_succ']
      ring
  set lam : ℝ := ∫ _, (1 : ℝ) ∂σ with hlam
  set w : ℕ → ℝ := fun n => exp (-lam * t) * (t ^ n / n.factorial) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw]
    positivity
  set q : Measure ℝ := Measure.sum fun n => ENNReal.ofReal (w n) • T n with hq
  have hser : ∀ c : ℝ, HasSum (fun n => w n * c ^ n) (exp (-(lam - c) * t)) := by
    intro c
    have h := (NormedSpace.expSeries_div_hasSum_exp (c * t)).mul_left (exp (-lam * t))
    rw [← Real.exp_eq_exp_ℝ, ← exp_add] at h
    have e : -(lam - c) * t = -lam * t + c * t := by ring
    rw [e]
    refine h.congr_fun fun n => ?_
    simp only [hw, mul_pow]
    ring
  have hmass : ∀ n, (T n).real univ = lam ^ n * ρ.real univ := fun n => by
    have := hTm n 0
    simpa [hlam] using this
  have hfin : IsFiniteMeasure q := by
    refine ⟨?_⟩
    have e : ∀ n, (ENNReal.ofReal (w n) • T n) univ
        = ENNReal.ofReal (w n * lam ^ n * ρ.real univ) := fun n => by
      have := (hTn n).1
      rw [smul_apply, smul_eq_mul, ← ofReal_measureReal (measure_ne_top (T n) univ),
        ← ENNReal.ofReal_mul (hw0 n), hmass]
      congr 1
      simp only [hw]
      ring
    rw [hq, Measure.sum_apply _ MeasurableSet.univ]
    simp only [e]
    have hl : 0 ≤ lam := by
      rw [hlam]
      exact integral_nonneg fun _ => zero_le_one
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (mul_nonneg (hw0 n) (pow_nonneg hl n)) measureReal_nonneg)
      ((hser lam).summable.mul_right _)]
    exact ENNReal.ofReal_lt_top
  have hsupp : ∀ᵐ x ∂q, x ∈ Icc (0 : ℝ) 1 := by
    rw [hq, Measure.ae_sum_iff]
    exact fun n => Measure.ae_smul_measure (hTn n).2 _
  refine ⟨q, hfin, hsupp, fun m => ?_⟩
  have hi : Integrable (fun x : ℝ => x ^ m) q :=
    integrable_of_continuousOn_unit hsupp (by fun_prop)
  have h1 := hasSum_integral_measure (μ := fun n => ENNReal.ofReal (w n) • T n)
    (f := fun x : ℝ => x ^ m) hi
  have h2 : HasSum (fun n => ∫ x, x ^ m ∂(ENNReal.ofReal (w n) • T n))
      (exp (-(lam - ∫ x, x ^ m ∂σ) * t) * ∫ x, x ^ m ∂ρ) := by
    refine ((hser _).mul_right _).congr_fun fun n => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 n), hTm, smul_eq_mul]
    simp only [hw]
    ring
  rw [hq, h1.unique h2, mul_comm]

/-- The rates of the cut off kernel tend to the anomalous dimensions. -/
private theorem tendsto_cutRate (m : ℕ) :
    Tendsto (fun k => (∫ _, (1 : ℝ) ∂cutRate k) - ∫ x, x ^ m ∂cutRate k) atTop
      (𝓝 (anomalousDimension (m + 1))) := by
  set f : ℝ → ℝ := fun z => splittingKernel z * (1 - z ^ m) with hf
  have hfi : IntegrableOn f (Ioo 0 1) := by
    obtain ⟨Φ, K, hΦ, he⟩ := exists_lipschitzWith_eqOn (φ := fun x : ℝ => x ^ m)
      (contDiffOn_id.pow m)
    refine IntegrableOn.congr_fun (integrableOn_splitting hΦ 1).neg (fun z hz => ?_)
      measurableSet_Ioo
    simp only [Pi.neg_apply, mul_one, one_pow, hf, he (Ioo_subset_Icc_self hz),
      he (right_mem_Icc.2 zero_le_one)]
    ring
  have hval : ∫ z in Ioo (0 : ℝ) 1, f z = anomalousDimension (m + 1) := by
    have h := splittingOperator_pow m 1
    rw [one_pow, mul_one] at h
    rw [← neg_neg (anomalousDimension (m + 1)), ← h]
    unfold splittingOperator
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    simp only [mul_one, one_pow, hf]
    ring
  have hU : ⋃ k : ℕ, Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)) = Ioo 0 1 := by
    refine Subset.antisymm (iUnion_subset cut_subset) fun z hz => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hz.2)
    refine mem_iUnion.2 ⟨k, hz.1, ?_⟩
    have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hmono : Monotone fun k : ℕ => Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 2)) := by
    intro a b hab
    refine Ioo_subset_Ioo_right (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) 1)
    exact_mod_cast Nat.add_le_add_right hab 2
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hmono
    (hU.symm ▸ hfi)
  rw [hU, hval] at h
  refine h.congr fun k => ?_
  have hi : ∀ j : ℕ, Integrable (fun x : ℝ => x ^ j) (cutRate k) := fun j =>
    integrable_of_continuousOn_unit (ae_cutRate k) (by fun_prop)
  rw [← integral_sub (by simp) (hi m), integral_cutRate]

/-- The limit of the cut off solutions at one time. -/
private theorem exists_measure_moments (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : Measure ℝ, IsFiniteMeasure q ∧ (∀ᵐ x ∂q, x ∈ Icc (0 : ℝ) 1) ∧ ∀ m : ℕ,
      ∫ x, x ^ m ∂q = (∫ x, x ^ m ∂ρ) * exp (-anomalousDimension (m + 1) * t) := by
  choose q hq hqs hqm using fun k => exists_cut_solution k ρ hρ ht
  set Q : ℕ → FiniteMeasure ℝ := fun k => ⟨q k, hq k⟩ with hQ
  set C : ℝ≥0 := (ρ univ).toNNReal with hC
  have hmem : ∀ k, Q k ∈ {p : FiniteMeasure ℝ | p.mass ≤ C ∧ p (Icc (0 : ℝ) 1)ᶜ = 0} := by
    intro k
    have := hq k
    have h1 : (q k).real univ = ρ.real univ := by
      have := hqm k 0
      simpa using this
    have h2 : q k univ = ρ univ := by
      rw [← ofReal_measureReal (measure_ne_top (q k) univ),
        ← ofReal_measureReal (measure_ne_top ρ univ), h1]
    refine ⟨le_of_eq ?_, ?_⟩
    · exact congrArg ENNReal.toNNReal h2
    · have h3 : q k (Icc (0 : ℝ) 1)ᶜ = 0 := mem_ae_iff.1 (hqs k)
      exact congrArg ENNReal.toNNReal h3
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFle : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨p, hp, hlim⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact C
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).ultrafilter_le_nhds (F.map Q)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' hmem)
  have hps : ∀ᵐ x ∂(p : Measure ℝ), x ∈ Icc (0 : ℝ) 1 := by
    refine mem_ae_iff.2 ?_
    have h := hp.2
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast h
  refine ⟨p, inferInstance, hps, fun m => ?_⟩
  have htend : Tendsto Q F (𝓝 p) := by
    rwa [Ultrafilter.coe_map] at hlim
  -- the monomial, made bounded
  set g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (max 0 (min x 1)) ^ m) (by fun_prop) 1 (fun _ => by
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_one₀ (abs_nonneg _) ?_
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)) with hg
  have hge : ∀ r : Measure ℝ, (∀ᵐ x ∂r, x ∈ Icc (0 : ℝ) 1) → ∫ x, g x ∂r = ∫ x, x ^ m ∂r := by
    intro r hr
    refine integral_congr_ae ?_
    filter_upwards [hr] with x hx
    change (max 0 (min x 1)) ^ m = x ^ m
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 htend) g
  have h2 : Tendsto (fun k => ∫ x, g x ∂(Q k : Measure ℝ)) F
      (𝓝 ((∫ x, x ^ m ∂ρ) * exp (-anomalousDimension (m + 1) * t))) := by
    have e : ∀ k, ∫ x, g x ∂(Q k : Measure ℝ) = (∫ x, x ^ m ∂ρ)
        * exp (-((∫ _, (1 : ℝ) ∂cutRate k) - ∫ x, x ^ m ∂cutRate k) * t) := fun k => by
      change ∫ x, g x ∂q k = _
      rw [hge _ (hqs k), hqm]
    simp only [e]
    have h := ((tendsto_cutRate m).neg.mul_const t).rexp.const_mul (∫ x, x ^ m ∂ρ)
    exact h.mono_left hFle
  rw [← hge _ hps]
  exact tendsto_nhds_unique h1 h2

/-- **The equation of evolution has a solution** for every positive initial density. -/
theorem exists_isQuarkEvolution (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) :
    ∃ μ : ℝ → Measure ℝ, IsQuarkEvolution μ (fun _ => 0) ∧ μ 0 = ρ := by
  choose q hq hqs hqm using fun t : ℝ => exists_measure_moments ρ hρ (le_max_right t 0)
  have h : IsQuarkEvolution q (fun _ => 0) :=
    isQuarkEvolution_of_moments (N := fun m => ∫ x, x ^ m ∂ρ) hqs fun m τ => hqm τ m
  refine ⟨q, h, ?_⟩
  have := hq 0
  refine measure_eq_of_moments_eq (hqs 0) hρ fun m => ?_
  rw [hqm, max_self, mul_zero, exp_zero, mul_one]

end PhysicsMath.ParticlePhysics.Partons
