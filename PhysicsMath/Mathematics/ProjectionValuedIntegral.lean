module

public import Mathlib.MeasureTheory.Function.L2Space
public import PhysicsMath.Mathematics.ProjectionValuedMeasure
public import PhysicsMath.Mathematics.Stone

/-!
# Integrals of unbounded functions against a projection-valued measure

For a measurable `f` the operator `∫ f dE` has the domain `{ψ | ∫ ‖f‖² dμ_ψ < ∞}`; there
`(∫ f dE) ψ` is the limit of the integrals of the truncations of `f`. For a real `f` it is
self-adjoint. Pure mathematics; no physical assumption is used.

## Main definitions
- `ProjectionValuedMeasure.integralPMap f hf`: the operator `∫ f dE`

## Main results
- `norm_sq_integralPMap`: `‖(∫f dE) ψ‖² = ∫ ‖f‖² dμ_ψ`
- `inner_integralPMap_self`: `⟪ψ, (∫f dE) ψ⟫ = ∫ f dμ_ψ`
- `integralPMap_integral`: `(∫f dE)(∫g dE) = ∫ fg dE` for bounded `g` and `fg`
- `isSelfAdjoint_integralPMap`: **self-adjointness for real `f`**
- `integralPMap_map`, `integralPMap_unitaryConj`: substitution and unitary transport

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.Mathematics.ProjectionValuedMeasure

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (E : ProjectionValuedMeasure α H) {f g : α → ℂ}

/-- The truncation of `f` to the set where `‖f‖ ≤ n`. -/
noncomputable def cut (f : α → ℂ) (n : ℕ) : α → ℂ := {x | ‖f x‖ ≤ n}.indicator f

/-- The set of the truncation is measurable. -/
theorem measurableSet_cut (hf : Measurable f) (n : ℕ) : MeasurableSet {x | ‖f x‖ ≤ n} :=
  measurableSet_le hf.norm measurable_const

/-- Truncations are bounded and measurable. -/
theorem isBddMeasurable_cut (hf : Measurable f) (n : ℕ) : IsBddMeasurable (cut f n) := by
  refine ⟨hf.indicator (measurableSet_cut hf n), n, fun x => ?_⟩
  rw [cut]
  by_cases hx : x ∈ {x | ‖f x‖ ≤ (n : ℝ)}
  · rw [indicator_of_mem hx]
    exact hx
  · rw [indicator_of_notMem hx, norm_zero]
    exact Nat.cast_nonneg n

omit [MeasurableSpace α] in
/-- A truncation is not larger than the function. -/
theorem norm_cut_le (n : ℕ) (x : α) : ‖cut f n x‖ ≤ ‖f x‖ := norm_indicator_le_norm_self _ _

omit [MeasurableSpace α] in
/-- The truncations converge to the function; they are eventually equal to it. -/
theorem eventually_cut_eq (x : α) : ∀ᶠ n in atTop, cut f n x = f x := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖f x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  exact indicator_of_mem (s := {x | ‖f x‖ ≤ (n : ℝ)}) (hN.trans (Nat.cast_le.mpr hn)) f

/-- Dominated convergence of squared norms. -/
theorem tendsto_integral_norm_sq {μ : Measure α} {F : ℕ → α → ℂ} {G : α → ℂ} {b : α → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hb : Integrable (fun x => b x ^ 2) μ)
    (hle : ∀ n x, ‖F n x‖ ≤ b x) (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖G x‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => b x ^ 2)
    (fun n => (hF n).norm.pow 2) hb (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (hlim x).norm.pow 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hle n x) 2

/-- `μ_(a ψ) = |a|² μ_ψ`. -/
theorem measure_smul (a : ℂ) (ψ : H) : E.measure (a • ψ) = ‖a‖ₑ ^ 2 • E.measure ψ := by
  refine Measure.ext fun s hs => ?_
  rw [smul_apply, E.measure_apply _ hs, E.measure_apply _ hs, map_smul, eNorm_smul,
    mul_pow, smul_eq_mul]

/-- `μ_0 = 0`. -/
theorem measure_zero_vec : E.measure (0 : H) = 0 := by
  have := E.measure_smul 0 (0 : H)
  simpa using this

/-- `μ_(ψ + φ) ≤ 2 (μ_ψ + μ_φ)`. -/
theorem measure_add_le (ψ φ : H) :
    E.measure (ψ + φ) ≤ (2 : ℝ≥0∞) • (E.measure ψ + E.measure φ) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have key : (E.measure (ψ + φ)).real s
      ≤ 2 * ((E.measure ψ).real s + (E.measure φ).real s) := by
    rw [E.real_measure _ hs, E.real_measure _ hs, E.real_measure _ hs, map_add]
    have h1 := norm_add_le (E.proj s ψ) (E.proj s φ)
    nlinarith [norm_nonneg (E.proj s ψ + E.proj s φ), sq_nonneg (‖E.proj s ψ‖ - ‖E.proj s φ‖)]
  rw [smul_apply, add_apply, smul_eq_mul, ← ofReal_measureReal,
    ← ofReal_measureReal (μ := E.measure ψ), ← ofReal_measureReal (μ := E.measure φ),
    ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal key

/-- The domain of `∫ f dE`: the vectors with `∫ ‖f‖² dμ_ψ < ∞`. -/
def domain (f : α → ℂ) : Submodule ℂ H where
  carrier := {ψ | MemLp f 2 (E.measure ψ)}
  zero_mem' := by
    change MemLp f 2 (E.measure 0)
    rw [E.measure_zero_vec]
    simp
  add_mem' {ψ φ} hψ hφ := by
    change MemLp f 2 _
    exact ((hψ.add_measure hφ).smul_measure ENNReal.ofNat_ne_top).mono_measure
      (E.measure_add_le ψ φ)
  smul_mem' a ψ hψ := by
    change MemLp f 2 _
    rw [E.measure_smul]
    exact MemLp.smul_measure hψ (ENNReal.pow_ne_top eNorm_ne_top)

/-- Membership of the domain. -/
theorem mem_domain_iff {ψ : H} : ψ ∈ E.domain f ↔ MemLp f 2 (E.measure ψ) := Iff.rfl

/-- Membership of the domain in terms of `∫ ‖f‖² dμ_ψ`. -/
theorem mem_domain_iff_integrable (hf : Measurable f) {ψ : H} :
    ψ ∈ E.domain f ↔ Integrable (fun x => ‖f x‖ ^ 2) (E.measure ψ) :=
  memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable

/-- The squared distance of two integrals of bounded functions. -/
theorem norm_sq_integral_sub (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) (ψ : H) :
    ‖E.integral f ψ - E.integral g ψ‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂E.measure ψ := by
  rw [← sub_apply, ← E.integral_sub hf hg, E.norm_sq_integral (hf.sub hg)]
  rfl

/-- The integrals of bounded functions, which converge pointwise and are dominated in `L²(μ_ψ)`,
converge if their limit is bounded. -/
theorem tendsto_integral_apply {F : ℕ → α → ℂ} {b : α → ℝ} {ψ : H}
    (hF : ∀ n, IsBddMeasurable (F n)) (hg : IsBddMeasurable g)
    (hb : MemLp b 2 (E.measure ψ)) (hle : ∀ n x, ‖F n x‖ ≤ b x)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => E.integral (F n) ψ) atTop (𝓝 (E.integral g ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n => ∫ x, ‖F n x - g x‖ ^ 2 ∂E.measure ψ) atTop
      (𝓝 (∫ x, ‖(0 : α → ℂ) x‖ ^ 2 ∂E.measure ψ)) := by
    obtain ⟨C, hC⟩ := hg.bound
    refine tendsto_integral_norm_sq (b := fun x => b x + C)
      (fun n => ((hF n).sub hg).measurable.aestronglyMeasurable)
      (hb.add (memLp_const C)).integrable_sq
      (fun n x => (norm_sub_le _ _).trans (add_le_add (hle n x) (hC x))) fun x => ?_
    simpa using (hlim x).sub_const (g x)
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h
  have h2 := h.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  rw [← E.norm_sq_integral_sub (hF n) hg, Real.sqrt_sq (norm_nonneg _)]

/-- The integrals of the truncations converge on the domain. -/
theorem cauchySeq_integral_cut (hf : Measurable f) {ψ : H} (hψ : ψ ∈ E.domain f) :
    CauchySeq fun n => E.integral (cut f n) ψ := by
  have hint := (E.mem_domain_iff_integrable hf).mp hψ
  set t : ℕ → α → ℂ := fun N => f - cut f N with ht
  have htm : ∀ N, Measurable (t N) := fun N => hf.sub (isBddMeasurable_cut hf N).measurable
  have htle : ∀ N x, ‖t N x‖ ≤ ‖f x‖ := by
    intro N x
    simp only [ht, Pi.sub_apply, cut]
    by_cases hx : x ∈ {x | ‖f x‖ ≤ (N : ℝ)}
    · rw [indicator_of_mem hx, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [indicator_of_notMem hx, sub_zero]
  have hb : Tendsto (fun N => ∫ x, ‖t N x‖ ^ 2 ∂E.measure ψ) atTop
      (𝓝 (∫ x, ‖(0 : α → ℂ) x‖ ^ 2 ∂E.measure ψ)) := by
    refine tendsto_integral_norm_sq (b := fun x => ‖f x‖)
      (fun N => (htm N).aestronglyMeasurable) hint htle fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cut_eq (f := f) x] with N hN
    simp [ht, hN]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at hb
  have hb' := hb.sqrt
  rw [Real.sqrt_zero] at hb'
  refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) hb'
  rw [dist_eq_norm]
  refine Real.le_sqrt_of_sq_le ?_
  rw [E.norm_sq_integral_sub (isBddMeasurable_cut hf n) (isBddMeasurable_cut hf m)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ?_
    (Eventually.of_forall fun x => ?_)
  · refine hint.mono' ((htm N).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (htle N x) 2
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [ht, Pi.sub_apply, cut]
    by_cases hx : x ∈ {x | ‖f x‖ ≤ (N : ℝ)}
    · have hx' : ‖f x‖ ≤ (N : ℝ) := hx
      have h1 : x ∈ {x | ‖f x‖ ≤ (n : ℝ)} := by
        change ‖f x‖ ≤ (n : ℝ)
        exact hx'.trans (Nat.cast_le.mpr hn)
      have h2 : x ∈ {x | ‖f x‖ ≤ (m : ℝ)} := by
        change ‖f x‖ ≤ (m : ℝ)
        exact hx'.trans (Nat.cast_le.mpr hm)
      rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, sub_zero]
      have hx' : (N : ℝ) < ‖f x‖ := not_le.mp hx
      by_cases h1 : x ∈ {x | ‖f x‖ ≤ (n : ℝ)} <;> by_cases h2 : x ∈ {x | ‖f x‖ ≤ (m : ℝ)} <;>
        simp [indicator_of_mem, indicator_of_notMem, h1, h2]

/-- The limit of the integrals of the truncations. -/
theorem tendsto_integral_cut_limUnder (hf : Measurable f) {ψ : H} (hψ : ψ ∈ E.domain f) :
    Tendsto (fun n => E.integral (cut f n) ψ) atTop
      (𝓝 (limUnder atTop fun n => E.integral (cut f n) ψ)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (E.cauchySeq_integral_cut hf hψ))

/-- The operator `∫ f dE` with the domain `{ψ | ∫ ‖f‖² dμ_ψ < ∞}`. -/
noncomputable def integralPMap (f : α → ℂ) (hf : Measurable f) : H →ₗ.[ℂ] H where
  domain := E.domain f
  toFun :=
    { toFun := fun ψ => limUnder atTop fun n => E.integral (cut f n) ψ.1
      map_add' := fun x y => by
        refine tendsto_nhds_unique (E.tendsto_integral_cut_limUnder hf (x + y).2) ?_
        simpa only [Submodule.coe_add, map_add] using
          (E.tendsto_integral_cut_limUnder hf x.2).add (E.tendsto_integral_cut_limUnder hf y.2)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (E.tendsto_integral_cut_limUnder hf (a • x).2) ?_
        simpa only [Submodule.coe_smul, map_smul, RingHom.id_apply] using
          (E.tendsto_integral_cut_limUnder hf x.2).const_smul a }

/-- The domain of `∫ f dE`. -/
theorem integralPMap_domain (hf : Measurable f) : (E.integralPMap f hf).domain = E.domain f := rfl

/-- `(∫ f dE) ψ` is the limit of the integrals of the truncations. -/
theorem tendsto_integralPMap (hf : Measurable f) (ψ : (E.integralPMap f hf).domain) :
    Tendsto (fun n => E.integral (cut f n) ψ) atTop (𝓝 (E.integralPMap f hf ψ)) :=
  E.tendsto_integral_cut_limUnder hf ψ.2

/-- `‖(∫ f dE) ψ‖² = ∫ ‖f‖² dμ_ψ`. -/
theorem norm_sq_integralPMap (hf : Measurable f) (ψ : (E.integralPMap f hf).domain) :
    ‖E.integralPMap f hf ψ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂E.measure ψ := by
  refine tendsto_nhds_unique ((E.tendsto_integralPMap hf ψ).norm.pow 2) ?_
  have h := tendsto_integral_norm_sq (μ := E.measure (ψ : H)) (F := cut f) (G := f)
    (b := fun x => ‖f x‖)
    (fun n => (isBddMeasurable_cut hf n).measurable.aestronglyMeasurable)
    ((E.mem_domain_iff_integrable hf).mp ψ.2) norm_cut_le
    (fun x => tendsto_const_nhds.congr' ((eventually_cut_eq x).mono fun _ h => h.symm))
  exact h.congr fun n => (E.norm_sq_integral (isBddMeasurable_cut hf n) _).symm

/-- `‖(∫F dE) ψ - (∫f dE) ψ‖² = ∫ ‖F - f‖² dμ_ψ` for a bounded `F`. -/
theorem norm_sq_integral_sub_integralPMap {F : α → ℂ} (hF : IsBddMeasurable F)
    (hf : Measurable f) (ψ : (E.integralPMap f hf).domain) :
    ‖E.integral F ψ - E.integralPMap f hf ψ‖ ^ 2 = ∫ x, ‖F x - f x‖ ^ 2 ∂E.measure ψ := by
  refine tendsto_nhds_unique
    (((tendsto_const_nhds (x := E.integral F (ψ : H))).sub
      (E.tendsto_integralPMap hf ψ)).norm.pow 2)
    ?_
  obtain ⟨C, hC⟩ := hF.bound
  have hfm : MemLp f 2 (E.measure (ψ : H)) := ψ.2
  have h := tendsto_integral_norm_sq (μ := E.measure (ψ : H)) (F := fun n => F - cut f n)
    (G := F - f) (b := fun x => C + ‖f x‖)
    (fun n => (hF.measurable.sub (isBddMeasurable_cut hf n).measurable).aestronglyMeasurable)
    ((memLp_const C).add hfm.norm).integrable_sq
    (fun n x => (norm_sub_le _ _).trans (add_le_add (hC x) (norm_cut_le n x)))
    (fun x => tendsto_const_nhds.sub
      (tendsto_const_nhds.congr' ((eventually_cut_eq x).mono fun _ h => h.symm)))
  exact h.congr fun n => (E.norm_sq_integral_sub hF (isBddMeasurable_cut hf n) _).symm

/-- The integrals of bounded functions, which converge pointwise to `f` and are dominated by a
multiple of `‖f‖`, converge to `(∫f dE) ψ` on its domain. -/
theorem tendsto_integral_integralPMap {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → α → ℂ} (hF : ∀ i, IsBddMeasurable (F i)) (hf : Measurable f) {C : ℝ}
    (hle : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C * ‖f x‖)
    (hlim : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (ψ : (E.integralPMap f hf).domain) :
    Tendsto (fun i => E.integral (F i) ψ) l (𝓝 (E.integralPMap f hf ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hfm : MemLp f 2 (E.measure (ψ : H)) := ψ.2
  have h : Tendsto (fun i => ∫ x, ‖F i x - f x‖ ^ 2 ∂E.measure ψ) l
      (𝓝 (∫ _, (0 : ℝ) ∂E.measure (ψ : H))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ((|C| + 1) * ‖f x‖) ^ 2)
      (Eventually.of_forall fun i =>
        (((hF i).measurable.sub hf).norm.pow_const 2).aestronglyMeasurable)
      (hle.mono fun i hi => Eventually.of_forall fun x => ?_)
      (hfm.norm.const_mul (|C| + 1)).integrable_sq (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul, one_mul]
      exact add_le_add ((hi x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
        le_rfl
    · have := ((hlim x).sub_const (f x)).norm.pow 2
      simpa using this
  rw [integral_zero] at h
  have h2 := h.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun i => ?_
  rw [← E.norm_sq_integral_sub_integralPMap (hF i) hf, Real.sqrt_sq (norm_nonneg _)]

/-- **The quadratic form**: `⟪ψ, (∫ f dE) ψ⟫ = ∫ f dμ_ψ`. -/
theorem inner_integralPMap_self (hf : Measurable f) (ψ : (E.integralPMap f hf).domain) :
    ⟪(ψ : H), E.integralPMap f hf ψ⟫_ℂ = ∫ x, f x ∂E.measure ψ := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := (ψ : H))).inner
    (E.tendsto_integralPMap hf ψ)) ?_
  have h : Tendsto (fun n => ∫ x, cut f n x ∂E.measure ψ) atTop (𝓝 (∫ x, f x ∂E.measure ψ)) :=
    tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (isBddMeasurable_cut hf n).measurable.aestronglyMeasurable)
      ((MemLp.integrable (by norm_num) ψ.2).norm)
      (fun n => Eventually.of_forall (norm_cut_le n))
      (Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' ((eventually_cut_eq x).mono fun _ h => h.symm))
  exact h.congr fun n => (E.inner_integral_self (isBddMeasurable_cut hf n) _).symm

/-- **Composition**: for bounded `g` with `f g` bounded, `(∫ g dE) χ` is in the domain of
`∫ f dE`, and `(∫ f dE)(∫ g dE) χ = (∫ f g dE) χ`. -/
theorem integralPMap_integral (hf : Measurable f) (hg : IsBddMeasurable g)
    (hfg : IsBddMeasurable (f * g)) (χ : H) :
    ∃ h : E.integral g χ ∈ (E.integralPMap f hf).domain,
      E.integralPMap f hf ⟨E.integral g χ, h⟩ = E.integral (f * g) χ := by
  have h : E.integral g χ ∈ E.domain f := by
    rw [E.mem_domain_iff_integrable hf, E.measure_integral_apply hg,
      integrable_withDensity_iff (hg.measurable.eNorm.pow_const 2)
        (Eventually.of_forall fun x => ENNReal.pow_lt_top eNorm_lt_top)]
    have := ((memLp_two_iff_integrable_sq_norm hfg.measurable.aestronglyMeasurable).mp
      (MemLp.of_bound (μ := E.measure χ) hfg.measurable.aestronglyMeasurable
        hfg.bound.choose (Eventually.of_forall hfg.bound.choose_spec)))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, norm_mul, mul_pow, ENNReal.toReal_pow, toReal_eNorm]
  refine ⟨h, tendsto_nhds_unique (E.tendsto_integralPMap hf ⟨_, h⟩) ?_⟩
  have e : ∀ n, E.integral (cut f n) (E.integral g χ) = E.integral (cut f n * g) χ := fun n => by
    rw [E.integral_mul (isBddMeasurable_cut hf n) hg]
    rfl
  refine Tendsto.congr (fun n => (e n).symm) ?_
  refine E.tendsto_integral_apply (b := fun x => ‖(f * g) x‖)
    (fun n => (isBddMeasurable_cut hf n).mul hg) hfg ?_ (fun n x => ?_) fun x => ?_
  · exact (MemLp.of_bound (μ := E.measure χ) hfg.measurable.aestronglyMeasurable
      hfg.bound.choose (Eventually.of_forall hfg.bound.choose_spec)).norm
  · rw [Pi.mul_apply, Pi.mul_apply, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cut_le n x) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ((eventually_cut_eq (f := f) x).mono fun n hn => ?_)
    simp only [Pi.mul_apply, hn]

/-- For a bounded `f` the domain is everything and `∫ f dE` is the bounded integral. -/
theorem integralPMap_of_bounded (hf : IsBddMeasurable f) (ψ : H) :
    ∃ h : ψ ∈ (E.integralPMap f hf.measurable).domain,
      E.integralPMap f hf.measurable ⟨ψ, h⟩ = E.integral f ψ := by
  have h1 : IsBddMeasurable (f * 1) := by rwa [mul_one]
  obtain ⟨h, e⟩ := E.integralPMap_integral hf.measurable IsBddMeasurable.one h1 ψ
  have e1 : E.integral (1 : α → ℂ) ψ = ψ := by rw [E.integral_one, one_apply_eq_self]
  have hψ : ψ ∈ (E.integralPMap f hf.measurable).domain := e1 ▸ h
  refine ⟨hψ, ?_⟩
  rw [mul_one] at e
  rw [← e]
  congr 1
  exact Subtype.ext e1.symm

/-- The integrals of bounded functions commute with `∫ f dE`. -/
theorem integralPMap_commute (hf : Measurable f) (hg : IsBddMeasurable g)
    (ψ : (E.integralPMap f hf).domain) :
    ∃ h : E.integral g ψ ∈ (E.integralPMap f hf).domain,
      E.integralPMap f hf ⟨E.integral g ψ, h⟩ = E.integral g (E.integralPMap f hf ψ) := by
  have h : E.integral g ψ ∈ E.domain f := by
    refine MemLp.of_measure_le_smul (μ := E.measure (ψ : H))
      (c := ‖(hg.exists_nonneg_bound.choose : ℝ)‖ₑ ^ 2) (ENNReal.pow_ne_top eNorm_ne_top)
      ?_ ψ.2
    obtain ⟨hC0, hC⟩ := hg.exists_nonneg_bound.choose_spec
    rw [E.measure_integral_apply hg, ← withDensity_const]
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hC0]
    exact ENNReal.ofReal_le_ofReal (hC x)
  refine ⟨h, tendsto_nhds_unique (E.tendsto_integralPMap hf ⟨_, h⟩) ?_⟩
  have e : ∀ n, E.integral (cut f n) (E.integral g ψ) = E.integral g (E.integral (cut f n) ψ) := by
    intro n
    exact DFunLike.congr_fun (E.commute_integral (isBddMeasurable_cut hf n) hg).eq ψ.1
  exact Tendsto.congr (fun n => (e n).symm)
    (((E.integral g).continuous.tendsto _).comp (E.tendsto_integralPMap hf ψ))

/-- For a real `f` the operator `∫ f dE` is symmetric. -/
theorem isFormalAdjoint_integralPMap (hf : Measurable f) (hreal : ∀ x, conj (f x) = f x) :
    (E.integralPMap f hf).IsFormalAdjoint (E.integralPMap f hf) := by
  intro x y
  have e : ∀ n, ⟪E.integral (cut f n) x, (y : H)⟫_ℂ = ⟪(x : H), E.integral (cut f n) y⟫_ℂ := by
    intro n
    have hr : (fun z => conj (cut f n z)) = cut f n := by
      funext z
      by_cases hz : z ∈ {x | ‖f x‖ ≤ (n : ℝ)} <;> simp [cut, hz, hreal]
    rw [← ContinuousLinearMap.adjoint_inner_right,
      E.adjoint_integral (isBddMeasurable_cut hf n), hr]
  exact tendsto_nhds_unique
    (((E.tendsto_integralPMap hf x).inner tendsto_const_nhds).congr e)
    (tendsto_const_nhds.inner (E.tendsto_integralPMap hf y))

/-- **For a real `f` the operator `∫ f dE` is self-adjoint**. -/
theorem isSelfAdjoint_integralPMap (hf : Measurable f) (hreal : ∀ x, conj (f x) = f x) :
    IsSelfAdjoint (E.integralPMap f hf) := by
  -- `(∫ f dE - z) ψ = χ` is solved by `ψ = ∫ (f - z)⁻¹ dE χ`.
  have key : ∀ z : ℂ, z.re = 0 → ‖z‖ = 1 → ∀ χ : H, ∃ ψ : (E.integralPMap f hf).domain,
      E.integralPMap f hf ψ - z • (ψ : H) = χ := by
    intro z hz hz1 χ
    set r : α → ℂ := fun x => (f x - z)⁻¹ with hr
    have hne : ∀ x, f x - z ≠ 0 := by
      intro x h
      have him : (f x).im = 0 := Complex.conj_eq_iff_im.mp (hreal x)
      have : z = f x := (sub_eq_zero.mp h).symm
      rw [this] at hz hz1
      have : f x = 0 := Complex.ext hz him
      rw [this, norm_zero] at hz1
      exact zero_ne_one hz1
    have hle : ∀ x, ‖r x‖ ≤ 1 := by
      intro x
      rw [hr, norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have him : (f x).im = 0 := Complex.conj_eq_iff_im.mp (hreal x)
      have h2 : |(f x - z).im| = 1 := by
        rw [Complex.sub_im, him, zero_sub, abs_neg, Complex.abs_im_eq_norm.mpr hz, hz1]
      exact h2 ▸ Complex.abs_im_le_norm _
    have hrm : IsBddMeasurable r := ⟨(hf.sub measurable_const).inv, 1, hle⟩
    have hfr : f * r = 1 + z • r := by
      funext x
      simp only [hr, Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      have := hne x
      field_simp
      ring
    have hfr' : IsBddMeasurable (f * r) := hfr ▸ IsBddMeasurable.one.add (hrm.smul z)
    obtain ⟨h, e⟩ := E.integralPMap_integral hf hrm hfr' χ
    refine ⟨⟨_, h⟩, ?_⟩
    rw [e, hfr, E.integral_add IsBddMeasurable.one (hrm.smul z), E.integral_smul z hrm,
      E.integral_one, add_apply, one_apply_eq_self, FunLike.coe_smul, Pi.smul_apply]
    exact add_sub_cancel_right _ _
  refine isSelfAdjoint_of_symmetric_of_surjective (E.isFormalAdjoint_integralPMap hf hreal)
    (key Complex.I Complex.I_re Complex.norm_I) fun χ => ?_
  obtain ⟨ψ, hψ⟩ := key (-Complex.I) (by simp) (by simp) χ
  exact ⟨ψ, by rwa [neg_smul, sub_neg_eq_add] at hψ⟩

/-- `∫ f d(g_* E) = ∫ f ∘ g dE`. -/
theorem integralPMap_map {β : Type*} [MeasurableSpace β] {g : α → β} (hg : Measurable g)
    {f : β → ℂ} (hf : Measurable f) :
    (E.map g hg).integralPMap f hf = E.integralPMap (f ∘ g) (hf.comp hg) := by
  refine LinearPMap.ext ?_ fun z hz hz' => ?_
  · ext ψ
    change MemLp f 2 ((E.map g hg).measure ψ) ↔ MemLp (f ∘ g) 2 (E.measure ψ)
    rw [E.measure_map hg]
    exact memLp_map_measure_iff hf.aestronglyMeasurable hg.aemeasurable
  · have hx := (E.map g hg).tendsto_integralPMap hf ⟨z, hz⟩
    have hy := E.tendsto_integralPMap (hf.comp hg) ⟨z, hz'⟩
    refine tendsto_nhds_unique hx (hy.congr fun n => ?_)
    rw [E.integral_map hg (isBddMeasurable_cut hf n)]
    rfl

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The domain of `∫ f d(W E W⁻¹)` is `W` applied to the domain of `∫ f dE`. -/
theorem mem_domain_unitaryConj (W : H ≃ₗᵢ[ℂ] K) {ψ : K} :
    ψ ∈ (E.unitaryConj W).domain f ↔ W.symm ψ ∈ E.domain f := by
  rw [mem_domain_iff, mem_domain_iff, E.measure_unitaryConj]

/-- `(∫ f d(W E W⁻¹)) ψ = W (∫ f dE) W⁻¹ ψ`. -/
theorem integralPMap_unitaryConj (W : H ≃ₗᵢ[ℂ] K) (hf : Measurable f)
    (ψ : ((E.unitaryConj W).integralPMap f hf).domain) :
    (E.unitaryConj W).integralPMap f hf ψ
      = W (E.integralPMap f hf ⟨W.symm ψ, (E.mem_domain_unitaryConj W).mp ψ.2⟩) := by
  refine tendsto_nhds_unique ((E.unitaryConj W).tendsto_integralPMap hf ψ) ?_
  refine Tendsto.congr (fun n => (E.integral_unitaryConj_apply W (isBddMeasurable_cut hf n) _).symm)
    ((W.continuous.tendsto _).comp (E.tendsto_integralPMap hf ⟨W.symm ψ, _⟩))

end PhysicsMath.Mathematics.ProjectionValuedMeasure
