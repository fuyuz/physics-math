module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.StatisticalMechanics.Fluids.CanonicalGas

/-!
# The pressure from the virial

`N` particles with a smooth pair potential `u(|x|)` in a bounded region `Λ` of a `d`-dimensional
space. Scaling the region, `Λ_s = s Λ`, gives
`∂ log Q_N(sΛ)/∂s = d N - β ⟨∑_{i<j} r_{ij} u'(r_{ij})⟩` at `s = 1`, hence for the pressure
`p = T ∂ log Q_N/∂V` of a change of volume by scaling

`p V = N T - (1/d) ⟨∑_{i<j} r_{ij} u'(r_{ij})⟩`.

This is exact for every finite system.

## Physical assumptions
- A pair potential `u(|x|)` with `u : ℝ → ℝ` continuously differentiable (an input that describes
  the system).
- The pressure is `T ∂ log Z/∂V`, and the region changes its volume by scaling.

## Main results
- `hasDerivAt_log_configIntegral_smul`
- `virial_theorem`: `p V = N T - ⟨W⟩/d`

## Not covered
Hard cores, where the derivative of the potential is replaced by the contact density.

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
-/

@[expose] public section

open MeasureTheory Real Set Finset Module
open scoped Pointwise Topology

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] {N : ℕ} {β : ℝ}
  {u u' : ℝ → ℝ} {Λ : Set E}

/-- The virial `∑_{i<j} r_{ij} u'(r_{ij})` of the configuration `x`, where `u'` is the derivative
of the potential. -/
def pairVirial (u' : ℝ → ℝ) (x : Fin N → E) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, ‖x i - x j‖ * u' ‖x i - x j‖

/-- The integral over the configurations in `sΛ` is an integral over those in `Λ`. -/
private theorem configIntegral_smul {s : ℝ} (hs : 0 < s) (e : E → ℝ) :
    configIntegral (volume.restrict (s • Λ)) e N
      = s ^ (N * finrank ℝ E)
        * ∫ x, boltzmannWeight e (s • x) ∂(Measure.pi fun _ : Fin N => volume.restrict Λ) := by
  have hr : ∀ A : Set E, (Measure.pi fun _ : Fin N => volume.restrict A)
      = volume.restrict (univ.pi fun _ => A) := fun A => by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hset : (univ.pi fun _ : Fin N => s • Λ) = s • univ.pi fun _ : Fin N => Λ := by
    ext x
    simp only [mem_univ_pi, mem_smul_set_iff_inv_smul_mem₀ hs.ne', Pi.smul_apply]
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin N → E))
    (boltzmannWeight e) (univ.pi fun _ : Fin N => Λ) hs
  have hf : finrank ℝ (Fin N → E) = N * finrank ℝ E := by
    rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [configIntegral, hr, hr, hset, h, hf, smul_eq_mul, mul_inv_cancel_left₀
    (pow_ne_zero _ hs.ne')]

/-- The integral of `exp (F s)` over a finite measure may be differentiated in `s` if `F` is
bounded above and its derivative is bounded near `s₀`. -/
private theorem hasDerivAt_integral_exp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {F F' : ℝ → Ω → ℝ} {S : Set ℝ} {s₀ C C' : ℝ} (hS : S ∈ 𝓝 s₀)
    (hF : ∀ s, AEStronglyMeasurable (F s) ν) (hF' : AEStronglyMeasurable (F' s₀) ν)
    (hb : ∀ᵐ x ∂ν, ∀ s ∈ S, F s x ≤ C ∧ |F' s x| ≤ C')
    (hd : ∀ x s, HasDerivAt (F · x) (F' s x) s) :
    Integrable (fun x => exp (F s₀ x)) ν ∧
      HasDerivAt (fun s => ∫ x, exp (F s x) ∂ν) (∫ x, exp (F s₀ x) * F' s₀ x ∂ν) s₀ := by
  have hm : ∀ s, AEStronglyMeasurable (fun x => exp (F s x)) ν := fun s =>
    continuous_exp.comp_aestronglyMeasurable (hF s)
  have hi : Integrable (fun x => exp (F s₀ x)) ν := by
    refine .of_bound (hm s₀) (exp C) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    exact (hx s₀ (mem_of_mem_nhds hS)).1
  refine ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => exp (F s x)) (F' := fun s x => exp (F s x) * F' s x)
    (bound := fun _ => exp C * C') hS (Filter.Eventually.of_forall hm) hi ((hm s₀).mul hF') ?_
    (integrable_const _) (ae_of_all _ fun x s _ => (hd x s).exp)).2⟩
  filter_upwards [hb] with x hx s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.2 (hx s hs).1) (hx s hs).2 (abs_nonneg _) (exp_pos _).le

/-- For a bounded region the pair energy of the scaled distances and its derivative with respect
to the scale are bounded, uniformly for scales between `1/2` and `2`. -/
private theorem exists_bound_scaled_pairSums (huc : Continuous u) (hu' : Continuous u')
    (hΛ : Bornology.IsBounded Λ) :
    ∃ C C', ∀ᵐ x ∂(Measure.pi fun _ : Fin N => volume.restrict Λ),
      ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2,
        |∑ i, ∑ j ∈ Ioi i, u (s * ‖x i - x j‖)| ≤ C ∧
          |∑ i, ∑ j ∈ Ioi i, ‖x i - x j‖ * u' (s * ‖x i - x j‖)| ≤ C' := by
  obtain ⟨R, hR⟩ := hΛ.exists_norm_le
  set D := 2 * max R 0 with hD
  have hD0 : 0 ≤ D := mul_nonneg zero_le_two (le_max_right _ _)
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => volume.restrict Λ),
      ∀ i j : Fin N, ‖x i - x j‖ ≤ D := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin N => volume.restrict Λ),
        ∀ i, ‖x i‖ ≤ max R 0 := by
      have : Fact (volume Λ < ⊤) := ⟨hΛ.measure_lt_top⟩
      refine Filter.eventually_all.2 fun i => ?_
      have h2 : ∀ᵐ y ∂(volume.restrict Λ), ‖y‖ ≤ max R 0 := by
        rw [ae_restrict_iff (measurableSet_le measurable_norm measurable_const)]
        exact ae_of_all _ fun y hy => (hR y hy).trans (le_max_left _ _)
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin N => volume.restrict Λ) (i := i)).eventually h2
    filter_upwards [h1] with x hx i j
    rw [hD, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hx i) (hx j))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := 2 * D)).exists_bound_of_continuousOn
    huc.continuousOn
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := 0) (b := 2 * D)).exists_bound_of_continuousOn
    hu'.continuousOn
  refine ⟨∑ i : Fin N, ∑ _j ∈ Ioi i, M, ∑ i : Fin N, ∑ _j ∈ Ioi i, D * M', ?_⟩
  filter_upwards [hae] with x hx s hs
  have hmem : ∀ i j : Fin N, s * ‖x i - x j‖ ∈ Set.Icc 0 (2 * D) := fun i j =>
    ⟨mul_nonneg (by linarith [hs.1]) (norm_nonneg _),
      mul_le_mul hs.2.le (hx i j) (norm_nonneg _) zero_le_two⟩
  constructor
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hM _ (hmem i j)))
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul, abs_norm]
    exact mul_le_mul (hx i j) (hM' _ (hmem i j)) (abs_nonneg _) hD0

/-- **Scaling the region**: `∂ log Q_N(sΛ)/∂s = d N - β ⟨∑_{i<j} r_{ij} u'(r_{ij})⟩` at
`s = 1`. -/
theorem hasDerivAt_log_configIntegral_smul (hu : ∀ r, HasDerivAt u (u' r) r)
    (hu' : Continuous u') (hΛ : Bornology.IsBounded Λ) (hV : volume Λ ≠ 0) :
    HasDerivAt
      (fun s : ℝ => log (configIntegral (volume.restrict (s • Λ))
        (boltzmannFactor β fun t => u ‖t‖) N))
      (finrank ℝ E * N - β * canonicalMean (volume.restrict Λ)
        (boltzmannFactor β fun t => u ‖t‖) N (pairVirial u')) 1 := by
  set e : E → ℝ := boltzmannFactor β fun t => u ‖t‖ with he
  set ν : Measure (Fin N → E) := Measure.pi fun _ : Fin N => volume.restrict Λ with hν
  have : Fact (volume Λ < ⊤) := ⟨hΛ.measure_lt_top⟩
  have huc : Continuous u := continuous_iff_continuousAt.2 fun r => (hu r).continuousAt
  set U : ℝ → (Fin N → E) → ℝ := fun s x => ∑ i, ∑ j ∈ Ioi i, u (s * ‖x i - x j‖) with hU
  set W : ℝ → (Fin N → E) → ℝ := fun s x =>
    ∑ i, ∑ j ∈ Ioi i, ‖x i - x j‖ * u' (s * ‖x i - x j‖) with hW
  have hUc : ∀ s, Continuous (U s) := fun s => by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => huc.comp ?_
    fun_prop
  have hWc : Continuous (W 1) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply i).sub (continuous_apply j)).norm.mul
      (hu'.comp (by fun_prop))
  have hw : ∀ (s : ℝ) (x : Fin N → E), 0 < s →
      boltzmannWeight e (s • x) = exp (-β * U s x) := fun s x hs => by
    rw [he, boltzmannWeight_boltzmannFactor]
    refine congrArg exp (congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
    beta_reduce
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
  obtain ⟨C, C', hUb⟩ := exists_bound_scaled_pairSums (N := N) huc hu' hΛ
  have hH := hasDerivAt_integral_exp (ν := ν) (F := fun s x => -β * U s x)
    (F' := fun s x => -β * W s x) (s₀ := 1) (C := |β| * C) (C' := |β| * C')
    (Ioo_mem_nhds (a := 1 / 2) (b := 2) (by norm_num) (by norm_num))
    (fun s => ((hUc s).const_mul _).aestronglyMeasurable)
    (hWc.const_mul _).aestronglyMeasurable (by
      filter_upwards [hUb] with x hx s hs
      refine ⟨(le_abs_self _).trans ?_, ?_⟩ <;> rw [abs_mul, abs_neg]
      exacts [mul_le_mul_of_nonneg_left (hx s hs).1 (abs_nonneg _),
        mul_le_mul_of_nonneg_left (hx s hs).2 (abs_nonneg _)])
    (fun x s => by
      refine HasDerivAt.const_mul (-β) ?_
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      refine ((hu _).comp s ((hasDerivAt_id s).mul_const _)).congr_deriv ?_
      rw [one_mul, mul_comm, id])
  -- the configuration integral does not vanish
  have h1 : configIntegral (volume.restrict Λ) e N = ∫ x, exp (-β * U 1 x) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => by
      have := hw 1 x one_pos
      rwa [one_smul] at this)
  have : NeZero (volume.restrict Λ) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  have hpos : 0 < ∫ x, exp (-β * U 1 x) ∂ν := by
    have : NeZero ν := ⟨by
      rw [← Measure.measure_univ_ne_zero, hν, Measure.pi_univ]
      exact prod_ne_zero_iff.2 fun _ _ => Measure.measure_univ_ne_zero.2 (NeZero.ne _)⟩
    exact integral_exp_pos hH.1
  have hQ : (fun s : ℝ => log (configIntegral (volume.restrict (s • Λ)) e N))
      =ᶠ[𝓝 1] fun s => log (s ^ (N * finrank ℝ E) * ∫ x, exp (-β * U s x) ∂ν) := by
    filter_upwards [eventually_gt_nhds one_pos] with s hs
    rw [configIntegral_smul hs]
    exact congrArg (fun y => log (s ^ (N * finrank ℝ E) * y))
      (integral_congr_ae (ae_of_all _ fun x => hw s x hs))
  refine HasDerivAt.congr_of_eventuallyEq ?_ hQ
  refine (((hasDerivAt_pow (N * finrank ℝ E) (1 : ℝ)).mul hH.2).log
    (by simp only [one_pow, Pi.mul_apply, one_mul]; exact hpos.ne')).congr_deriv ?_
  have hmean : canonicalMean (volume.restrict Λ) e N (pairVirial u')
      = (∫ x, exp (-β * U 1 x) * W 1 x ∂ν) / ∫ x, exp (-β * U 1 x) ∂ν := by
    rw [canonicalMean, h1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 := hw 1 x one_pos
    rw [one_smul] at h2
    beta_reduce
    rw [h2, mul_comm]
    simp only [pairVirial, hW, one_mul]
  have hint : ∫ x, exp (-β * U 1 x) * (-β * W 1 x) ∂ν
      = -β * ∫ x, exp (-β * U 1 x) * W 1 x ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hmean, hint]
  simp only [one_pow, mul_one, one_mul, Pi.mul_apply]
  rw [div_eq_iff hpos.ne', sub_mul, mul_assoc β, div_mul_cancel₀ _ hpos.ne']
  push_cast
  ring

/-- **The virial theorem**: `p V = N T - (1/d) ⟨∑_{i<j} r_{ij} u'(r_{ij})⟩`, where
`p = T ∂ log Q_N/∂V` for the regions `(V'/V)^{1/d} Λ` of volume `V'`. -/
theorem virial_theorem {T : ℝ} (hT : T ≠ 0) (hd : finrank ℝ E ≠ 0)
    (hu : ∀ r, HasDerivAt u (u' r) r) (hu' : Continuous u') (hΛ : Bornology.IsBounded Λ)
    (hV : volume Λ ≠ 0) :
    ∃ p, HasDerivAt
        (fun V => T * log (configIntegral
          (volume.restrict ((V / volume.real Λ) ^ ((finrank ℝ E : ℝ)⁻¹) • Λ))
          (boltzmannFactor T⁻¹ fun t => u ‖t‖) N)) p (volume.real Λ) ∧
      p * volume.real Λ = N * T - canonicalMean (volume.restrict Λ)
        (boltzmannFactor T⁻¹ fun t => u ‖t‖) N (pairVirial u') / finrank ℝ E := by
  have hV' : volume.real Λ ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hV, hΛ.measure_lt_top.ne⟩
  set V0 := volume.real Λ with hV0
  set d := finrank ℝ E with hd'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hs : HasDerivAt (fun V : ℝ => (V / V0) ^ ((d : ℝ)⁻¹)) ((d : ℝ)⁻¹ / V0) V0 := by
    refine (((hasDerivAt_id V0).div_const V0).rpow_const (Or.inl ?_)).congr_deriv ?_
    · simp [hV']
    · simp only [id, div_self hV', one_rpow, mul_one]
      ring
  have h1 : (V0 / V0) ^ ((d : ℝ)⁻¹) = 1 := by rw [div_self hV', one_rpow]
  have h2 := hasDerivAt_log_configIntegral_smul (N := N) (β := T⁻¹) hu hu' hΛ hV
  rw [← h1] at h2
  have h3 := (h2.comp V0 hs).const_mul T
  refine ⟨_, h3, ?_⟩
  rw [← hd']
  field_simp

end PhysicsMath.StatisticalMechanics.Fluids
