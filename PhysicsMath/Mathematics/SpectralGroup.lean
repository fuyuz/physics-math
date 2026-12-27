module

public import PhysicsMath.Mathematics.SpectralTheorem

/-!
# The unitary group and the eigenvectors of a self-adjoint operator

The unitary group of a self-adjoint operator `A` consists of the functions `e^{-itA}` of `A`: the
group of Stone's theorem (`Mathematics/Stone.lean`) is `t ↦ ∫ e^{-itx} dE(x)`. A bounded operator
that commutes with the group commutes with the spectral measure. Pure mathematics; no physical
assumption is used.

## Main definitions
- `phase t`: the function `x ↦ e^{-itx}`
- `ProjectionValuedMeasure.unitaryGroup`: `t ↦ ∫ e^{-itx} dE(x)`

## Main results
- `generator_unitaryGroup`: its generator is `∫ x dE(x)`
- `unitaryGroup_eq_integral`: a group with generator `A` is `t ↦ ∫ e^{-itx} dE(x)`
- `integral_eigenvector`, `measure_eigenvector`: `f(A) v = f(λ) v` for `A v = λ v`
- `commute_spectralMeasure`: operators commuting with `e^{-itA}` commute with `E`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3–4
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H}

/-- The function `x ↦ e^{-itx}`. -/
noncomputable def phase (t x : ℝ) : ℂ := Complex.exp (((-(t * x) : ℝ) : ℂ) * Complex.I)

/-- `|e^{-itx}| = 1`. -/
theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `x ↦ e^{-itx}` is bounded and measurable. -/
theorem isBddMeasurable_phase (t : ℝ) : IsBddMeasurable (phase t) :=
  ⟨by unfold phase; fun_prop, 1, fun x => (norm_phase t x).le⟩

/-- `e^{-i(s+t)x} = e^{-isx} e^{-itx}`. -/
theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  funext x
  rw [Pi.mul_apply, phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e^0 = 1`. -/
theorem phase_zero : phase 0 = 1 := by
  funext x
  simp [phase]

/-- `t ↦ e^{-itx}` has the derivative `-ix` at zero. -/
theorem hasDerivAt_phase (x : ℝ) : HasDerivAt (fun t => phase t x) (-Complex.I * x) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const x).neg.ofReal_comp.mul_const Complex.I).cexp
  simp only [Pi.neg_apply, id, one_mul, zero_mul, neg_zero, Complex.ofReal_zero,
    Complex.exp_zero, Complex.ofReal_neg] at h
  rw [neg_mul_comm, mul_comm] at h
  simpa only [phase, Complex.ofReal_neg, neg_mul] using h

/-- `|e^{-itx} - 1| ≤ |t x|`. -/
theorem norm_phase_sub_one_le (t x : ℝ) : ‖phase t x - 1‖ ≤ |t| * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * x))
  rwa [mul_comm Complex.I, norm_neg, Real.norm_eq_abs, abs_mul] at h

namespace ProjectionValuedMeasure

variable (E : ProjectionValuedMeasure ℝ H)

/-- `∫ e^{-itx} dE` as a unitary operator. -/
noncomputable def phaseEquiv (t : ℝ) : H ≃ₗᵢ[ℂ] H := by
  have key : ∀ (s t : ℝ) (ψ : H),
      E.integral (phase s) (E.integral (phase t) ψ) = E.integral (phase (s + t)) ψ := by
    intro s t ψ
    rw [phase_add, E.integral_mul (isBddMeasurable_phase s) (isBddMeasurable_phase t),
      mul_apply_eq_comp]
  have h0 : ∀ ψ : H, E.integral (phase 0) ψ = ψ := fun ψ => by
    rw [phase_zero, E.integral_one, one_apply_eq_self]
  exact
  { toFun := E.integral (phase t)
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := E.integral (phase (-t))
    left_inv := fun ψ => by rw [key, neg_add_cancel, h0]
    right_inv := fun ψ => by rw [key, add_neg_cancel, h0]
    norm_map' := fun ψ => by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖E.integral (phase t) ψ‖ ^ 2 = _
      rw [E.norm_sq_integral (isBddMeasurable_phase t), ← E.real_measure_univ]
      simp [norm_phase] }

/-- **The unitary group** `t ↦ ∫ e^{-itx} dE(x)`. -/
noncomputable def unitaryGroup : UnitaryGroup H where
  U := E.phaseEquiv
  add_apply s t ψ := by
    change E.integral (phase (s + t)) ψ = E.integral (phase s) (E.integral (phase t) ψ)
    rw [phase_add, E.integral_mul (isBddMeasurable_phase s) (isBddMeasurable_phase t),
      mul_apply_eq_comp]
  continuous_apply ψ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    change Tendsto (fun s => E.integral (phase s) ψ) (𝓝 t) (𝓝 (E.integral (phase t) ψ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h : Tendsto (fun s => ∫ x, ‖phase s x - phase t x‖ ^ 2 ∂E.measure ψ) (𝓝 t)
        (𝓝 (∫ _, (0 : ℝ) ∂E.measure ψ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ) ^ 2)
        (Eventually.of_forall fun s => ((((isBddMeasurable_phase s).measurable.sub
          (isBddMeasurable_phase t).measurable).norm.pow_const 2).aestronglyMeasurable))
        (Eventually.of_forall fun s => Eventually.of_forall fun x => ?_)
        (integrable_const _) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans_eq ?_) 2
        rw [norm_phase, norm_phase]
        norm_num
      · have hc : Continuous fun s => phase s x := by unfold phase; fun_prop
        simpa using (((hc.tendsto t).sub_const (phase t x)).norm.pow 2)
    rw [integral_zero] at h
    have h2 := h.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun s => ?_
    rw [← E.norm_sq_integral_sub (isBddMeasurable_phase s) (isBddMeasurable_phase t),
      Real.sqrt_sq (norm_nonneg _)]

/-- `U(t) = ∫ e^{-itx} dE(x)`. -/
theorem unitaryGroup_apply (t : ℝ) (ψ : H) : E.unitaryGroup.U t ψ = E.integral (phase t) ψ := rfl

/-- `d/dt (∫ e^{-itx} dE) ψ = -i (∫ x dE) ψ` at `t = 0`. -/
theorem hasDerivAt_integral_phase (ψ : (positionIntegral E).domain) :
    HasDerivAt (fun t => E.integral (phase t) ψ) (-Complex.I • positionIntegral E ψ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set F : ℝ → ℝ → ℂ := fun t x => (Complex.I * (t : ℂ)⁻¹) * (phase t x - 1) with hF
  have hFm : ∀ t, IsBddMeasurable (F t) := fun t =>
    ((isBddMeasurable_phase t).sub IsBddMeasurable.one).smul (Complex.I * (t : ℂ)⁻¹)
  have h := E.tendsto_integral_integralPMap (l := 𝓝[≠] (0 : ℝ)) (F := F)
    (f := fun x : ℝ => (x : ℂ)) hFm Complex.measurable_ofReal (C := 1) ?_ ?_ ψ
  · have h' := h.const_smul (-Complex.I)
    refine h'.congr fun t => ?_
    have e : F t = (Complex.I * (t : ℂ)⁻¹) • (phase t - 1) := rfl
    rw [e, E.integral_smul _ ((isBddMeasurable_phase t).sub IsBddMeasurable.one),
      E.integral_sub (isBddMeasurable_phase t) IsBddMeasurable.one, E.integral_one,
      FunLike.coe_smul, Pi.smul_apply, sub_apply, one_apply_eq_self, smul_smul, zero_add,
      phase_zero, E.integral_one, one_apply_eq_self, ← Complex.coe_smul, Complex.ofReal_inv,
      ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0) x
    rw [hF]
    simp only [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ (abs_pos.mpr ht)]
    exact norm_phase_sub_one_le t x
  · intro x
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_phase x)).const_smul Complex.I
    have e : Complex.I • (-Complex.I * (x : ℂ)) = x := by
      rw [smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [e] at h
    refine h.congr fun t => ?_
    rw [zero_add, phase_zero, Pi.one_apply, ← Complex.coe_smul, Complex.ofReal_inv, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]

/-- **The generator** of `t ↦ ∫ e^{-itx} dE` is `∫ x dE`. -/
theorem generator_unitaryGroup : E.unitaryGroup.generator = positionIntegral E := by
  have key : ∀ ψ : (positionIntegral E).domain,
      ∃ h : (ψ : H) ∈ E.unitaryGroup.generator.domain,
        E.unitaryGroup.generator ⟨ψ, h⟩ = positionIntegral E ψ := by
    intro ψ
    obtain ⟨h, e⟩ := E.unitaryGroup.mem_domain_of_hasDerivAt (E.hasDerivAt_integral_phase ψ)
    exact ⟨h, by rw [e, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]⟩
  refine (eq_of_le_of_isSelfAdjoint (isSelfAdjoint_positionIntegral E)
    E.unitaryGroup.isSelfAdjoint_generator
    ⟨fun ψ hψ => (key ⟨ψ, hψ⟩).1, fun x y hxy => ?_⟩).symm
  obtain ⟨h, e⟩ := key x
  rw [← e]
  exact congrArg _ (Subtype.ext hxy)

end ProjectionValuedMeasure

/-- **The group of Stone's theorem** of a self-adjoint `A` is `t ↦ ∫ e^{-itx} dE(x)`. -/
theorem unitaryGroup_eq_integral (hA : IsSelfAdjoint A) {G : UnitaryGroup H}
    (hG : G.generator = A) (t : ℝ) (ψ : H) :
    G.U t ψ = (spectralMeasure hA).integral (phase t) ψ := by
  have h : G.generator = (spectralMeasure hA).unitaryGroup.generator := by
    rw [hG, ProjectionValuedMeasure.generator_unitaryGroup, positionIntegral_spectralMeasure]
  rw [UnitaryGroup.eq_of_generator_eq h]
  rfl

/-! ### Eigenvectors -/

/-- The spectral measure of an eigenvector is concentrated at the eigenvalue. -/
theorem ae_eq_eigenvalue (hA : IsSelfAdjoint A) (v : A.domain) {l : ℝ}
    (h : A v = (l : ℂ) • (v : H)) : ∀ᵐ x ∂(spectralMeasure hA).measure v, x = l := by
  set E := spectralMeasure hA with hE
  have hres : E.integral resolventFun v = resolventFun l • (v : H) := by
    have h1 := resolventI_add hA v
    rw [h, ← add_smul, map_smul] at h1
    rw [integral_resolventFun_spectralMeasure hA, resolventFun]
    conv_rhs => rw [← h1, smul_smul, inv_mul_cancel₀ (ofReal_add_I_ne_zero l), one_smul]
  have hr := isBddMeasurable_resolventFun
  have hc : IsBddMeasurable (resolventFun l • (1 : ℝ → ℂ)) := IsBddMeasurable.one.smul _
  have h0 : ∫ x, ‖resolventFun x - resolventFun l‖ ^ 2 ∂E.measure v = 0 := by
    have := E.norm_sq_integral_sub hr hc v
    rw [E.integral_smul _ IsBddMeasurable.one, E.integral_one, FunLike.coe_smul, Pi.smul_apply,
      one_apply_eq_self, hres, sub_self, norm_zero, zero_pow two_ne_zero] at this
    simpa using this.symm
  have hint : Integrable (fun x => ‖resolventFun x - resolventFun l‖ ^ 2) (E.measure v) := by
    have hb := hr.sub (IsBddMeasurable.const (α := ℝ) (resolventFun l))
    obtain ⟨C, hC0, hC⟩ := hb.exists_nonneg_bound
    refine Integrable.of_bound (hb.measurable.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp h0
  filter_upwards [this] with x hx
  rw [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hx
  exact Complex.ofReal_injective (add_right_cancel (inv_injective hx))

/-- `f(A) v = f(λ) v` for an eigenvector `v` with the eigenvalue `λ`. -/
theorem integral_eigenvector (hA : IsSelfAdjoint A) (v : A.domain) {l : ℝ}
    (h : A v = (l : ℂ) • (v : H)) {f : ℝ → ℂ} (hf : IsBddMeasurable f) :
    (spectralMeasure hA).integral f v = f l • (v : H) := by
  set E := spectralMeasure hA with hE
  have hc : IsBddMeasurable (f l • (1 : ℝ → ℂ)) := IsBddMeasurable.one.smul _
  have h0 := E.norm_sq_integral_sub hf hc v
  have h1 : ∫ x, ‖f x - (f l • (1 : ℝ → ℂ)) x‖ ^ 2 ∂E.measure v = 0 := by
    refine integral_eq_zero_of_ae ((ae_eq_eigenvalue hA v h).mono fun x hx => ?_)
    simp [hx]
  rw [h1, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  rw [h0, E.integral_smul _ IsBddMeasurable.one, E.integral_one]
  rfl

/-- The spectral measure of an eigenvector `v` is `‖v‖² δ_λ`. -/
theorem measure_eigenvector (hA : IsSelfAdjoint A) (v : A.domain) {l : ℝ}
    (h : A v = (l : ℂ) • (v : H)) :
    (spectralMeasure hA).measure v = ‖(v : H)‖ₑ ^ 2 • Measure.dirac l := by
  refine Measure.ext fun s hs => ?_
  have hi : (spectralMeasure hA).proj s v = s.indicator (1 : ℝ → ℂ) l • (v : H) := by
    rw [← (spectralMeasure hA).integral_indicator hs]
    exact integral_eigenvector hA v h (IsBddMeasurable.indicator hs)
  rw [(spectralMeasure hA).measure_apply _ hs, hi, smul_apply, Measure.dirac_apply' _ hs]
  by_cases hl : l ∈ s <;> simp [hl]

/-! ### Commuting operators -/

omit [CompleteSpace H] in
/-- An operator that commutes with the unitary group commutes with the generator. -/
theorem commute_generator (G : UnitaryGroup H) {B : H →L[ℂ] H}
    (hB : ∀ t ψ, B (G.U t ψ) = G.U t (B ψ)) (ψ : G.generator.domain) :
    ∃ h : B ψ ∈ G.generator.domain, G.generator ⟨B ψ, h⟩ = B (G.generator ψ) := by
  have h1 := ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (G.hasDerivAt_zero ψ))
  have h2 : HasDerivAt (fun t => G.U t (B ψ)) (B ((-Complex.I) • G.generator ψ)) 0 := by
    have e : (B.restrictScalars ℝ) ∘ (fun t => G.U t ψ) = fun t => G.U t (B ψ) := by
      funext t
      exact hB t ψ
    rwa [e] at h1
  obtain ⟨h, hK⟩ := G.mem_domain_of_hasDerivAt h2
  refine ⟨h, ?_⟩
  rw [hK, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- An operator that commutes with the unitary group of `A` commutes with `(A - ia)⁻¹`. -/
theorem commute_resolventCLM_of_commute (hA : IsSelfAdjoint A) {G : UnitaryGroup H}
    (hG : G.generator = A) {B : H →L[ℂ] H} (hB : ∀ t ψ, B (G.U t ψ) = G.U t (B ψ)) {a : ℝ}
    (ha : a ≠ 0) : Commute (resolventCLM hA ha) B := by
  subst hG
  refine ContinuousLinearMap.ext fun χ => ?_
  obtain ⟨h, e⟩ := commute_generator G hB (resolventPreimage hA ha χ)
  change resolventCLM hA ha (B χ) = B (resolventPreimage hA ha χ : H)
  refine congrArg Subtype.val (resolventPreimage_eq hA ha (x := ⟨_, h⟩) ?_)
  rw [e]
  change B (G.generator _) - (Complex.I * a) • B _ = B χ
  rw [← map_smul, ← map_sub, resolventPreimage_spec]

/-- **Commuting operators**: a bounded operator that commutes with `e^{-itA}` for all `t` commutes
with every spectral projection of `A`. -/
theorem commute_spectralMeasure (hA : IsSelfAdjoint A) {G : UnitaryGroup H}
    (hG : G.generator = A) {B : H →L[ℂ] H} (hB : ∀ t ψ, B (G.U t ψ) = G.U t (B ψ))
    (s : Set ℝ) : Commute ((spectralMeasure hA).proj s) B := by
  by_cases hs : MeasurableSet s
  swap
  · rw [(spectralMeasure hA).proj_of_not_measurable s hs]
    exact Commute.zero_left B
  set V := SpectralConstruction.cayley hA with hV
  have h1 : Commute V B := by
    refine (Commute.one_left B).sub_left (Commute.smul_left ?_ _)
    exact commute_resolventCLM_of_commute hA hG hB _
  have h2 : Commute (star V) B := by
    have e : star V = 1 + (2 * Complex.I) • resolventCLM hA (one_ne_zero (α := ℝ)) := by
      rw [hV, SpectralConstruction.cayley, star_sub, star_one, star_smul]
      have e1 : star (resolventI hA) = resolventCLM hA (one_ne_zero (α := ℝ)) := by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun u v => ?_) |>.symm
        rw [resolventI]
        have h := inner_resolventCLM hA (one_ne_zero (α := ℝ)) u v
        exact h
      have e2 : star (2 * Complex.I) = -(2 * Complex.I) := by
        rw [Complex.star_def, map_mul, Complex.conj_I, map_ofNat, mul_neg]
      rw [e1, e2, neg_smul, sub_neg_eq_add]
    rw [e]
    exact (Commute.one_left B).add_left
      (Commute.smul_left (commute_resolventCLM_of_commute hA hG hB _) _)
  set μ := SpectralConstruction.quadraticMeasures hA with hμ
  have hg : ∀ g : ℝ → ℂ, Continuous g → HasCompactSupport g → Commute (μ.op g) B := by
    intro g hg hgs
    obtain ⟨K, hK⟩ := SpectralConstruction.exists_continuousMap_comp hA hg hgs
    have hgb : IsBddMeasurable g := ⟨hg.measurable, hgs.exists_bound_of_continuous hg⟩
    have e : μ.op g = SpectralConstruction.calculus hA K := by
      refine clm_ext_inner_self fun ψ => ?_
      rw [μ.inner_op_self hgb]
      exact SpectralConstruction.integral_lineMeasure hA hg.measurable hK ψ
    rw [e]
    exact h1.cfcHom (SpectralConstruction.isStarNormal_cayley hA) h2 K
  change Commute ((spectralMeasure hA).proj s) B
  rw [spectralMeasure, SpectralConstruction.pvm, μ.toPVM_proj _ hs]
  refine ContinuousLinearMap.ext fun ψ => ext_inner_left ℂ fun φ => ?_
  set ω := ContinuousLinearMap.adjoint B φ with hω
  set χ := B ψ with hχ
  have hS := IsBddMeasurable.indicator (α := ℝ) hs
  have e1 : ⟪φ, (μ.op (s.indicator 1) * B) ψ⟫_ℂ = μ.polar (s.indicator 1) φ χ := by
    rw [mul_apply_eq_comp, ← hχ, μ.inner_op hS]
  have e2 : ⟪φ, (B * μ.op (s.indicator 1)) ψ⟫_ℂ = μ.polar (s.indicator 1) ω ψ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, ← hω, μ.inner_op hS]
  rw [e1, e2]
  have key := sum_integral_indicator_eq_zero_of_compactSupport
    (fun j => μ.measure (![φ + χ, φ - χ, φ + Complex.I • χ, φ - Complex.I • χ,
      ω + ψ, ω - ψ, ω + Complex.I • ψ, ω - Complex.I • ψ] j))
    ![1, -1, -Complex.I, Complex.I, -1, 1, Complex.I, -Complex.I] (fun _ => 1)
    (fun _ => IsBddMeasurable.one) (fun g hgc hgs => by
      have hgb : IsBddMeasurable g := ⟨hgc.measurable, hgs.exists_bound_of_continuous hgc⟩
      have e := congrArg (fun T : H →L[ℂ] H => ⟪φ, T ψ⟫_ℂ) (hg g hgc hgs).eq
      simp only [mul_apply_eq_comp, ← hχ] at e
      rw [μ.inner_op hgb, ← ContinuousLinearMap.adjoint_inner_left, ← hω, μ.inner_op hgb] at e
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Pi.one_apply, mul_one]
      unfold QuadraticMeasures.polar QuadraticMeasures.quad at e
      linear_combination 4 * e) hs
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Pi.one_apply, mul_one] at key
  unfold QuadraticMeasures.polar QuadraticMeasures.quad
  linear_combination key / 4

end PhysicsMath.Mathematics
