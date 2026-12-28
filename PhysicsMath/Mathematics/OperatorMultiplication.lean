module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import PhysicsMath.Mathematics.PositiveSpectrum

/-!
# Multiplication of vector-valued `L²` functions by bounded families of operators

For a continuous and bounded family `x ↦ A(x)` of operators of a Hilbert space `E`,
`(A u)(x) = A(x) u(x)` defines a bounded operator of `L²(E)`. For the family of phases
`e^{isθ(x)}` it is differentiable in `s` on the functions with `θ u ∈ L²`, and for `θ ≥ 0` the
function `s ↦ ⟪u, e^{isθ} u⟫` has nonnegative frequencies. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsBddContinuous A`, `mulFamily A`
- `phaseFamily θ s`: the family `e^{isθ(x)}`
- `conjL2`: complex conjugation on `L²(α; ℂⁿ)`, an antiunitary operator

## Main results
- `mulFamily_ae`, `mulFamily_mul`, `inner_mulFamily_left`, `continuous_mulFamily_apply`
- `hasDerivAt_mulFamily_phaseFamily`
- `isNonnegativeFrequency_inner_mulFamily_phaseFamily`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.Mathematics

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [SecondCountableTopology α] {ν : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A continuous and bounded family of operators. -/
structure IsBddContinuous (A : α → E →L[ℂ] E) : Prop where
  /-- The family is continuous. -/
  continuous : Continuous A
  /-- The family is bounded. -/
  bounded : ∃ C, ∀ x, ‖A x‖ ≤ C

namespace IsBddContinuous

omit [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]

variable {A B : α → E →L[ℂ] E}

theorem const (T : E →L[ℂ] E) : IsBddContinuous fun _ : α => T :=
  ⟨continuous_const, ‖T‖, fun _ => le_rfl⟩

theorem mul (hA : IsBddContinuous A) (hB : IsBddContinuous B) :
    IsBddContinuous fun x => A x * B x := by
  obtain ⟨C, hC⟩ := hA.bounded
  obtain ⟨D, hD⟩ := hB.bounded
  exact ⟨hA.continuous.mul hB.continuous, C * D, fun x => (norm_mul_le _ _).trans
    (mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x)))⟩

theorem add (hA : IsBddContinuous A) (hB : IsBddContinuous B) :
    IsBddContinuous fun x => A x + B x := by
  obtain ⟨C, hC⟩ := hA.bounded
  obtain ⟨D, hD⟩ := hB.bounded
  exact ⟨hA.continuous.add hB.continuous, C + D, fun x => (norm_add_le _ _).trans
    (add_le_add (hC x) (hD x))⟩

theorem star [CompleteSpace E] (hA : IsBddContinuous A) :
    IsBddContinuous fun x => Star.star (A x) := by
  obtain ⟨C, hC⟩ := hA.bounded
  exact ⟨continuous_star.comp hA.continuous, C, fun x => (norm_star _).trans_le (hC x)⟩

end IsBddContinuous

variable {A B : α → E →L[ℂ] E}

theorem memLp_bddContinuous_apply (hA : IsBddContinuous A) (u : Lp E 2 ν) :
    MemLp (fun x => A x (u x)) 2 ν := by
  obtain ⟨C, hC⟩ := hA.bounded
  refine MemLp.of_le_mul (c := C) (Lp.memLp u)
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hA.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u)))
    (ae_of_all _ fun x => ?_)
  exact (A x).le_of_opNorm_le (hC x) _

open Classical in
/-- Multiplication by the family `A` on `L²`. It is zero if `A` is not bounded and continuous. -/
noncomputable def mulFamily (A : α → E →L[ℂ] E) : Lp E 2 ν →L[ℂ] Lp E 2 ν :=
  if hA : IsBddContinuous A then
    LinearMap.mkContinuous
      { toFun := fun u => (memLp_bddContinuous_apply hA u).toLp _
        map_add' := fun u v => by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add u v] with x hx
          rw [hx, Pi.add_apply, Pi.add_apply, map_add]
        map_smul' := fun c u => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c u] with x hx
          rw [hx, Pi.smul_apply, Pi.smul_apply, map_smul] }
      hA.bounded.choose fun u => by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_bddContinuous_apply hA u)] with x hx
        change ‖(memLp_bddContinuous_apply hA u).toLp _ x‖ ≤ _
        rw [hx]
        exact (A x).le_of_opNorm_le (hA.bounded.choose_spec x) _
  else 0

/-- `(A u)(x) = A(x) u(x)` almost everywhere. -/
theorem mulFamily_ae (hA : IsBddContinuous A) (u : Lp E 2 ν) :
    mulFamily A u =ᵐ[ν] fun x => A x (u x) := by
  rw [mulFamily, dite_eq_left_of_eq_true (eq_true hA)]
  exact MemLp.coeFn_toLp (memLp_bddContinuous_apply hA u)

theorem mulFamily_mul (hA : IsBddContinuous A) (hB : IsBddContinuous B) :
    mulFamily (ν := ν) (fun x => A x * B x) = mulFamily A * mulFamily B := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  rw [mul_apply_eq_comp]
  filter_upwards [mulFamily_ae (hA.mul hB) u, mulFamily_ae hA (mulFamily B u),
    mulFamily_ae hB u] with x h1 h2 h3
  rw [h1, h2, h3, mul_apply_eq_comp]

theorem mulFamily_add (hA : IsBddContinuous A) (hB : IsBddContinuous B) :
    mulFamily (ν := ν) (fun x => A x + B x) = mulFamily A + mulFamily B := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  rw [_root_.add_apply]
  filter_upwards [mulFamily_ae (hA.add hB) u, Lp.coeFn_add (mulFamily A u) (mulFamily B u),
    mulFamily_ae hA u, mulFamily_ae hB u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, _root_.add_apply]

theorem mulFamily_one : mulFamily (ν := ν) (fun _ : α => (1 : E →L[ℂ] E)) = 1 := by
  refine ContinuousLinearMap.ext fun u => Lp.ext ?_
  filter_upwards [mulFamily_ae (IsBddContinuous.const (1 : E →L[ℂ] E)) u] with x h
  rw [h, one_apply_eq_self, one_apply_eq_self]

/-- `⟪A u, v⟫ = ∫ ⟪A(x) u(x), v(x)⟫`. -/
theorem inner_mulFamily_left (hA : IsBddContinuous A) (u v : Lp E 2 ν) :
    ⟪mulFamily A u, v⟫_ℂ = ∫ x, ⟪A x (u x), v x⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulFamily_ae hA u] with x h
  rw [h]

theorem star_mulFamily [CompleteSpace E] (hA : IsBddContinuous A) :
    star (mulFamily (ν := ν) A) = mulFamily fun x => star (A x) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  rw [inner_mulFamily_left hA.star, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulFamily_ae hA v] with x h
  rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A uniformly bounded family of multiplication operators that depends continuously on a
parameter at every point is strongly continuous. -/
theorem continuous_mulFamily_apply {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {A : T → α → E →L[ℂ] E} (hA : ∀ t, IsBddContinuous (A t)) {C : ℝ} (hC : ∀ t x, ‖A t x‖ ≤ C)
    (hc : ∀ x v, Continuous fun t => A t x v) (u : Lp E 2 ν) :
    Continuous fun t => mulFamily (A t) u := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hnorm : ∀ t, ‖mulFamily (A t) u - mulFamily (A b) u‖
      = √(∫ x, ‖A t x (u x) - A b x (u x)‖ ^ 2 ∂ν) := by
    intro t
    rw [@norm_eq_sqrt_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulFamily (A t) u) (mulFamily (A b) u),
      mulFamily_ae (hA t) u, mulFamily_ae (hA b) u] with x h1 h2 h3
    rw [← norm_sq_eq_re_inner, h1, Pi.sub_apply, h2, h3]
  simp only [hnorm]
  suffices Tendsto (fun t => ∫ x, ‖A t x (u x) - A b x (u x)‖ ^ 2 ∂ν) (𝓝 b)
      (𝓝 (∫ _, (0 : ℝ) ∂ν)) by
    rw [integral_zero] at this
    simpa using this.sqrt
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 * C) ^ 2 * ‖u x‖ ^ 2)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ae_of_all _ fun x => ?_)
    (((Lp.memLp u).integrable_norm_pow two_ne_zero).const_mul _) (ae_of_all _ fun x => ?_)
  · exact ((memLp_bddContinuous_apply (hA t) u).aestronglyMeasurable.sub
      (memLp_bddContinuous_apply (hA b) u).aestronglyMeasurable).norm.pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    rw [two_mul, add_mul]
    exact add_le_add ((A t x).le_of_opNorm_le (hC t x) _) ((A b x).le_of_opNorm_le (hC b x) _)
  · have h := (((hc x (u x)).tendsto b).sub_const (A b x (u x))).norm.pow 2
    rwa [sub_self, norm_zero, zero_pow two_ne_zero] at h

/-! ### Phases -/

/-- The family of the phases `e^{isθ(x)}`. -/
noncomputable def phaseFamily (θ : α → ℝ) (s : ℝ) (x : α) : E →L[ℂ] E :=
  Complex.exp (((s * θ x : ℝ) : ℂ) * Complex.I) • 1

omit [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] in
theorem isBddContinuous_phaseFamily {θ : α → ℝ} (hθ : Continuous θ) (s : ℝ) :
    IsBddContinuous (phaseFamily (E := E) θ s) := by
  have h : Continuous fun x => Complex.exp (((s * θ x : ℝ) : ℂ) * Complex.I) := by fun_prop
  refine ⟨h.smul continuous_const, 1, fun x => ?_⟩
  rw [phaseFamily, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ContinuousLinearMap.norm_id_le

theorem mulFamily_phaseFamily_ae {θ : α → ℝ} (hθ : Continuous θ) (s : ℝ) (u : Lp E 2 ν) :
    mulFamily (phaseFamily θ s) u
      =ᵐ[ν] fun x => Complex.exp (((s * θ x : ℝ) : ℂ) * Complex.I) • u x := by
  filter_upwards [mulFamily_ae (isBddContinuous_phaseFamily hθ s) u] with x h
  rw [h, phaseFamily, _root_.smul_apply, one_apply_eq_self]

/-- **The derivative of `e^{isθ} u`** is `e^{isθ} v` with `v = iθ u`, in the norm of `L²`. -/
theorem hasDerivAt_mulFamily_phaseFamily {θ : α → ℝ} (hθ : Continuous θ) {u v : Lp E 2 ν}
    (hv : v =ᵐ[ν] fun x => ((θ x : ℂ) * Complex.I) • u x) (s : ℝ) :
    HasDerivAt (fun s => mulFamily (phaseFamily θ s) u) (mulFamily (phaseFamily θ s) v) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨e, he⟩ : ∃ e : ℝ → α → ℂ,
      e = fun s x => Complex.exp (((s * θ x : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → α → E, F = fun h x =>
      (h⁻¹ • (e (s + h) x - e s x) - e s x * ((θ x : ℂ) * Complex.I)) • u x := ⟨_, rfl⟩
  have hnorm : ∀ h : ℝ, ‖h⁻¹ • (mulFamily (phaseFamily θ (s + h)) u
        - mulFamily (phaseFamily θ s) u) - mulFamily (phaseFamily θ s) v‖
      = √(∫ x, ‖F h x‖ ^ 2 ∂ν) := by
    intro h
    set w := h⁻¹ • (mulFamily (phaseFamily θ (s + h)) u - mulFamily (phaseFamily θ s) u)
      - mulFamily (phaseFamily θ s) v with hw
    rw [@norm_eq_sqrt_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (h⁻¹ • (mulFamily (phaseFamily θ (s + h)) u - mulFamily (phaseFamily θ s) u))
        (mulFamily (phaseFamily θ s) v),
      Lp.coeFn_smul h⁻¹ (mulFamily (phaseFamily θ (s + h)) u - mulFamily (phaseFamily θ s) u),
      Lp.coeFn_sub (mulFamily (phaseFamily θ (s + h)) u) (mulFamily (phaseFamily θ s) u),
      mulFamily_phaseFamily_ae hθ (s + h) u, mulFamily_phaseFamily_ae hθ s u,
      mulFamily_phaseFamily_ae hθ s v, hv] with x h1 h2 h3 h4 h5 h6 h7
    have hx : w x = F h x := by
      rw [hw, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7, hF]
      simp only [he, sub_smul, smul_sub, mul_smul, smul_assoc]
    rw [← norm_sq_eq_re_inner, hx]
  simp only [hnorm]
  suffices Tendsto (fun h => ∫ x, ‖F h x‖ ^ 2 ∂ν) (𝓝[≠] 0) (𝓝 (∫ _, (0 : ℝ) ∂ν)) by
    rw [integral_zero] at this
    simpa using this.sqrt
  have hderiv : ∀ x, HasDerivAt (fun s => e s x) (e s x * ((θ x : ℂ) * Complex.I)) s := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => ((s * θ x : ℝ) : ℂ) * Complex.I)
        ((θ x : ℂ) * Complex.I) s := by
      simpa using (((hasDerivAt_id s).mul_const (θ x)).ofReal_comp).mul_const Complex.I
    rw [he]
    exact h1.cexp
  have hbound : ∀ (h : ℝ) (x : α), ‖F h x‖ ≤ 2 * ‖v x‖ → ‖‖F h x‖ ^ 2‖ ≤ 4 * ‖v x‖ ^ 2 := by
    intro h x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans_eq (by ring)
  have hdiff : ∀ (h : ℝ) (x : α), ‖e (s + h) x - e s x‖ ≤ |h| * |θ x| := by
    intro h x
    have h1 : e (s + h) x - e s x
        = e s x * (Complex.exp (Complex.I * ((h * θ x : ℝ) : ℂ)) - 1) := by
      simp only [he]
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h1, norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (by rw [Real.norm_eq_abs, abs_mul])
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖v x‖ ^ 2)
    (Eventually.of_forall fun h => ?_) ?_
    (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul 4) ?_
  · have hc : ∀ s, Continuous (e s) := fun s => by
      simp only [he]
      fun_prop
    have hi : Continuous fun x => (θ x : ℂ) * Complex.I := by fun_prop
    have : Continuous fun x => h⁻¹ • (e (s + h) x - e s x) - e s x * ((θ x : ℂ) * Complex.I) :=
      (((hc (s + h)).sub (hc s)).const_smul h⁻¹).sub ((hc s).mul hi)
    rw [hF]
    exact ((this.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)).norm.pow 2)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [hv] with x hx
    refine hbound h x ?_
    rw [hF]
    have h1 : ‖v x‖ = |θ x| * ‖u x‖ := by
      rw [hx, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, norm_smul, ← mul_assoc 2]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hh)]
      exact hdiff h x
    · rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  · refine ae_of_all _ fun x => ?_
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (hderiv x)
    have h2 := ((h1.sub_const (e s x * ((θ x : ℂ) * Complex.I))).smul_const (u x)).norm.pow 2
    rw [sub_self, zero_smul, norm_zero, zero_pow two_ne_zero] at h2
    rw [hF]
    exact h2

/-- For `θ ≥ 0` the function `s ↦ ⟪u, e^{isθ} u⟫` is the Fourier transform of a finite measure on
`[0, ∞)`: the distribution of `θ` with respect to `‖u‖² ν`. -/
theorem isNonnegativeFrequency_inner_mulFamily_phaseFamily {θ : α → ℝ} (hθ : Continuous θ)
    (h0 : ∀ x, 0 ≤ θ x) (u : Lp E 2 ν) :
    IsNonnegativeFrequency fun s => ⟪u, mulFamily (phaseFamily θ s) u⟫_ℂ := by
  set μ := ν.withDensity fun x => ‖u x‖ₑ ^ 2 with hμ
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (μ := ν) (f := u)
      two_ne_zero ENNReal.ofNat_ne_top (Lp.eLpNorm_lt_top u)
    simpa using h
  refine ⟨μ.map θ, inferInstance, ?_, fun s => ?_⟩
  · have h : θ ⁻¹' Iio 0 = ∅ := eq_empty_of_forall_notMem fun x hx => not_lt.2 (h0 x) hx
    rw [Measure.map_apply hθ.measurable measurableSet_Iio, h, measure_empty]
  · beta_reduce
    rw [charFun_apply_real, integral_map hθ.aemeasurable (by fun_prop), hμ,
      integral_withDensity_eq_integral_toReal_smul₀
        ((Lp.aestronglyMeasurable u).eNorm.pow_const 2)
        (Eventually.of_forall fun _ => ENNReal.pow_lt_top eNorm_lt_top), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mulFamily_phaseFamily_ae hθ s u] with x hx
    rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K, ENNReal.toReal_pow, toReal_eNorm,
      Complex.real_smul, Complex.ofReal_pow, mul_comm, Complex.ofReal_mul]
    rfl

/-! ### Complex conjugation -/

section Conjugation

variable {ι : Type*} [Fintype ι]

/-- Complex conjugation of the components of a vector of `ℂⁿ`. -/
noncomputable def conjVector : EuclideanSpace ℂ ι ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ ι where
  toFun v := WithLp.toLp 2 fun i => conj (v i)
  invFun v := WithLp.toLp 2 fun i => conj (v i)
  map_add' v w := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp
  left_inv v := by
    ext i
    simp
  right_inv v := by
    ext i
    simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp)

theorem conjVector_conjVector (v : EuclideanSpace ℂ ι) : conjVector (conjVector v) = v := by
  ext i
  exact Complex.conj_conj _

variable {β : Type*} [MeasurableSpace β] {μ : Measure β}

theorem memLp_conjVector (u : Lp (EuclideanSpace ℂ ι) 2 μ) :
    MemLp (fun x => conjVector (u x)) 2 μ :=
  (Lp.memLp u).of_le
    (conjVector.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (ae_of_all _ fun _ => (conjVector.norm_map _).le)

/-- Complex conjugation on `L²(μ; ℂⁿ)`, an antiunitary operator. -/
noncomputable def conjL2 :
    Lp (EuclideanSpace ℂ ι) 2 μ ≃ₗᵢ⋆[ℂ] Lp (EuclideanSpace ℂ ι) 2 μ :=
  have inv : ∀ u : Lp (EuclideanSpace ℂ ι) 2 μ,
      (memLp_conjVector ((memLp_conjVector u).toLp _)).toLp _ = u := by
    intro u
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_conjVector ((memLp_conjVector u).toLp _)),
      MemLp.coeFn_toLp (memLp_conjVector u)] with x h1 h2
    rw [h1, h2, conjVector_conjVector]
  { toFun := fun u => (memLp_conjVector u).toLp _
    invFun := fun u => (memLp_conjVector u).toLp _
    map_add' := fun u v => by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_add u v] with x hx
      rw [hx, Pi.add_apply, Pi.add_apply, map_add]
    map_smul' := fun c u => by
      rw [← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ ?_
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx, Pi.smul_apply, Pi.smul_apply, LinearIsometryEquiv.map_smulₛₗ]
    left_inv := inv
    right_inv := inv
    norm_map' := fun u => by
      change ‖(memLp_conjVector u).toLp _‖ = ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg _ (eLpNorm_congr_norm_ae (memLp_conjVector u).aestronglyMeasurable
        (Lp.aestronglyMeasurable u) (ae_of_all _ fun x => conjVector.norm_map _)) }

end Conjugation

end PhysicsMath.Mathematics
