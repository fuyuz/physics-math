module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.MomentCascade
public import PhysicsMath.ParticlePhysics.Partons.SplittingLimit

/-!
# The equation of evolution has a solution

For every finite positive measure on `[0, 1]` there is a solution of the equation of evolution of
`Splitting.lean` that starts there. With the rate cut off at `z ≤ 1 - δ` the total rate is finite
and the solution is a cascade of `Mathematics/MomentCascade.lean` with one species; for `δ → 0`
the moments converge. The equation with the full rate follows from the moments by
`Mathematics/MomentEquations.lean`.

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

/-- The operator changes little if the function changes little together with its derivative. -/
private theorem abs_splittingOperator_sub_le {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hg : ContDiffOn ℝ 1 g (Icc 0 1)) {δ : ℝ≥0}
    (hL : LipschitzOnWith δ (fun x => f x - g x) (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |splittingOperator f x - splittingOperator g x| ≤ 2 * colourFactor * δ := by
  obtain ⟨Φ, hΦ, he⟩ := hL.extend_real
  have e1 : splittingOperator Φ x = splittingOperator (fun t => f t - g t) x :=
    splittingOperator_eqOn he.symm hx
  obtain ⟨F, K, hF, hFe⟩ := exists_lipschitzWith_eqOn hf
  obtain ⟨G, L, hG, hGe⟩ := exists_lipschitzWith_eqOn hg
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
  rw [abs_of_nonneg hx.1]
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
    have h := hasDerivWithinAt_sum_integral_of_polynomial (σ := Unit) (q := fun τ _ => μ τ)
      (L := fun F _ => splittingOperator (F ())) (N := N 0) (C := 2 * colourFactor)
      (fun τ _ => hμ τ) (fun τ _ => (hmass τ).le)
      (fun _ m => by simp only [hm]; fun_prop)
      (fun F hF _ => continuousOn_splittingOperator (hF ()))
      (fun F G hF hG δ hL _ _ x hx =>
        abs_splittingOperator_sub_le (hF ()) (hG ()) (hL ()) hx)
      (fun P t ht => ?_) (F := fun _ => φ) (fun _ => hφ) hτ
    · simpa using h
    simp only [Finset.univ_unique, Finset.sum_singleton]
    set p := P default with hp
    set c : ℕ → ℝ := fun m => p.coeff m * N m with hc
    have hi : ∀ (s : ℝ) (m : ℕ), Integrable (fun x : ℝ => x ^ m) (μ s) := fun s m =>
      integrable_of_continuousOn_of_ae_mem_Icc (hμ s) (by fun_prop)
    have hPm : ∀ s ∈ Ici (0 : ℝ), ∫ x, p.eval x ∂μ s = ∑ m ∈ Finset.range (p.natDegree + 1),
        c m * exp (-anomalousDimension (m + 1) * s) := by
      intro s (hs : 0 ≤ s)
      rw [integral_polynomial_eval (hμ s)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hm, max_eq_left hs, hc, mul_assoc]
    have hKPm : ∫ x, splittingOperator (fun x => p.eval x) x ∂μ t
        = ∑ m ∈ Finset.range (p.natDegree + 1),
          c m * (exp (-anomalousDimension (m + 1) * t) * -anomalousDimension (m + 1)) := by
      simp only [splittingOperator_eval]
      rw [integral_finsetSum _ fun m _ => ((hi t m).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_const_mul, integral_const_mul, hm, max_eq_left (show (0 : ℝ) ≤ t from ht), hc]
      ring
    have hd : HasDerivAt (fun s => ∑ m ∈ Finset.range (p.natDegree + 1),
        c m * exp (-anomalousDimension (m + 1) * s))
        (∑ m ∈ Finset.range (p.natDegree + 1),
          c m * (exp (-anomalousDimension (m + 1) * t) * -anomalousDimension (m + 1))) t := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have := (((hasDerivAt_id t).const_mul (-anomalousDimension (m + 1))).exp).const_mul (c m)
      simpa only [id, mul_one] using this
    rw [hKPm]
    exact hd.hasDerivWithinAt.congr_of_mem hPm ht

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
    integrable_of_continuousOn_of_ae_mem_Icc (ae_cutRate k) (by fun_prop)
  rw [← integral_sub (by simp) (hi m), integral_cutRate]

/-- The limit of the cut off cascades at one time. -/
private theorem exists_measure_moments (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : Measure ℝ, IsFiniteMeasure q ∧ (∀ᵐ x ∂q, x ∈ Icc (0 : ℝ) 1) ∧ ∀ m : ℕ,
      ∫ x, x ^ m ∂q = (∫ x, x ^ m ∂ρ) * exp (-anomalousDimension (m + 1) * t) := by
  have hlim : ∀ (m : ℕ) (_ _ : Unit), Tendsto (fun k => (∫ z, z ^ m ∂cutRate k)
      - if () = () then ∫ _, (1 : ℝ) ∂cutRate k else 0) atTop
      (𝓝 (-anomalousDimension (m + 1))) := by
    intro m _ _
    simp only [ite_true]
    refine (tendsto_cutRate m).neg.congr fun k => ?_
    rw [neg_sub]
  obtain ⟨q, hq, hqs, hqm⟩ := exists_cascade_limit (σ := Unit) (fun k _ _ => cutRate k)
    (fun k _ _ => ae_cutRate k) (fun k _ => ∫ _, (1 : ℝ) ∂cutRate k)
    (fun m _ _ => -anomalousDimension (m + 1)) hlim (fun _ => ρ) (fun _ => hρ) ht
  refine ⟨q (), hq (), hqs (), fun m => ?_⟩
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun s => fun _ : Unit => (∫ x, x ^ m ∂ρ) * exp (-anomalousDimension (m + 1) * s))
      (matrixOp (fun _ _ => -anomalousDimension (m + 1))
        fun _ : Unit => (∫ x, x ^ m ∂ρ) * exp (-anomalousDimension (m + 1) * s)) (Ici 0) s := by
    intro s _
    refine hasDerivWithinAt_pi.2 fun _ => ?_
    rw [matrixOp_apply, Finset.univ_unique, Finset.sum_singleton]
    have := (((hasDerivAt_id s).const_mul (-anomalousDimension (m + 1))).exp).const_mul
      (∫ x, x ^ m ∂ρ)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    ring
  have h := eq_exp_smul_of_hasDerivWithinAt _ hd ht
  simp only [mul_zero, exp_zero, mul_one] at h
  exact congrFun ((hqm m).trans h.symm) ()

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
