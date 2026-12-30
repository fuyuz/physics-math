module

public import PhysicsMath.Mathematics.ComplexSphereMoments
public import PhysicsMath.Mathematics.GaussianIsometry
public import PhysicsMath.Mathematics.UnitaryMoments

/-!
# The random unit vector is unique, and a normalized Gaussian vector is one

On the unit sphere of `ℂ^N` only one probability measure is invariant under all unitary matrices.
The vector of `N` independent complex Gaussian variables, divided by its length, therefore has
this distribution. Pure mathematics; no physical assumption is used.

## Main definitions
- `gaussianUnitVector g`: the normalized vector with the real and imaginary parts `g`

## Main results
- `IsInvariantSphereMeasure.unique`
- `isInvariantSphereMeasure_gaussianUnitVector`
- `IsInvariantSphereMeasure.map`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix as a linear isometry of `ℂ^N`. -/
noncomputable def unitaryIsometry (U : unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  Unitary.linearIsometryEquiv
    ⟨toEuclideanCLM (n := ι) (𝕜 := ℂ) U, Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := ℂ)) U.2⟩

theorem unitaryIsometry_apply (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryIsometry U ψ = toLp 2 ((U : Matrix ι ι ℂ) *ᵥ ofLp ψ) := rfl

/-- Every linear isometry of `ℂ^N` is a unitary matrix. -/
theorem exists_unitaryIsometry_eq (W : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    ∃ U : unitaryGroup ι ℂ, unitaryIsometry U = W := by
  set T := Unitary.linearIsometryEquiv.symm W
  refine ⟨⟨(toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T,
    Unitary.map_mem (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T.2⟩, ?_⟩
  refine LinearIsometryEquiv.ext fun ψ => ?_
  have h : toEuclideanCLM (n := ι) (𝕜 := ℂ)
      ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm T.1) = T.1 := StarAlgEquiv.apply_symm_apply _ _
  exact DFunLike.congr_fun h ψ

/-- Unit vectors can be rotated into each other. -/
private theorem exists_unitaryIsometry_apply [Nonempty ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : ∃ U : unitaryGroup ι ℂ, unitaryIsometry U ψ = φ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∃ b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), b i₀ = x := by
    intro x hx
    have hv : Orthonormal ℂ (({i₀} : Set ι).domRestrict fun _ => x) :=
      ⟨fun _ => hx, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
    exact ⟨b, hb i₀ rfl⟩
  obtain ⟨b, hb⟩ := h ψ hψ
  obtain ⟨c, hc⟩ := h φ hφ
  obtain ⟨U, hU⟩ := exists_unitaryIsometry_eq (b.equiv c (Equiv.refl ι))
  refine ⟨U, ?_⟩
  rw [hU, ← hb, b.equiv_apply_basis, Equiv.refl_apply, hc]

/-- The average over the sphere as an average over the unitary group, at any unit vector. -/
private theorem integral_eq_integral_haar {μ : Measure (EuclideanSpace ℂ ι)}
    (hμ : IsInvariantSphereMeasure μ) (f : BoundedContinuousFunction (EuclideanSpace ℂ ι) ℝ)
    {e : EuclideanSpace ℂ ι} (he : ‖e‖ = 1) :
    ∫ ψ, f ψ ∂μ = ∫ U, f (unitaryIsometry U e) ∂haarProb (unitaryGroup ι ℂ) := by
  have := hμ.isProbabilityMeasure
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Subsingleton.elim e 0, norm_zero] at he
    exact zero_ne_one he
  set ν := haarProb (unitaryGroup ι ℂ)
  have hc : Continuous fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι =>
      unitaryIsometry p.1 p.2 := by
    simp only [unitaryIsometry_apply]
    refine (PiLp.continuous_toLp 2 _).comp ?_
    exact Continuous.matrix_mulVec (continuous_subtypeVal.comp continuous_fst)
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hint : Integrable (fun p : unitaryGroup ι ℂ × EuclideanSpace ℂ ι =>
      f (unitaryIsometry p.1 p.2)) (ν.prod μ) :=
    Integrable.of_bound (f.continuous.comp hc).aestronglyMeasurable ‖f‖
      (.of_forall fun _ => f.norm_coe_le_norm _)
  have h1 : ∫ ψ, f ψ ∂μ = ∫ U, ∫ ψ, f (unitaryIsometry U ψ) ∂μ ∂ν := by
    have h : ∀ U : unitaryGroup ι ℂ, ∫ ψ, f (unitaryIsometry U ψ) ∂μ = ∫ ψ, f ψ ∂μ :=
      fun U => (hμ.measurePreserving (unitaryIsometry U)).integral_comp
        (unitaryIsometry U).toHomeomorph.measurableEmbedding f
    simp only [h, integral_const, probReal_univ, one_smul]
  have h2 : ∀ᵐ ψ ∂μ, ∫ U, f (unitaryIsometry U ψ) ∂ν = ∫ U, f (unitaryIsometry U e) ∂ν := by
    filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
    obtain ⟨V, hV⟩ := exists_unitaryIsometry_apply he hψ
    have h : ∀ U : unitaryGroup ι ℂ,
        unitaryIsometry U ψ = unitaryIsometry (U * V) e := fun U => by
      rw [← hV]
      simp only [unitaryIsometry_apply, UnitaryGroup.mul_val, mulVec_mulVec]
    simp only [h]
    exact integral_mul_right_eq_self (μ := ν) (fun U => f (unitaryIsometry U e)) V
  rw [h1, integral_integral_swap (f := fun U ψ => f (unitaryIsometry U ψ)) hint,
    integral_congr_ae h2, integral_const, probReal_univ, one_smul]

/-- **There is only one random unit vector**: two probability measures on the unit sphere that no
unitary operator changes are equal. -/
theorem IsInvariantSphereMeasure.unique {μ ν : Measure (EuclideanSpace ℂ ι)}
    (hμ : IsInvariantSphereMeasure μ) (hν : IsInvariantSphereMeasure ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  obtain ⟨e, he⟩ := hμ.ae_norm_eq_one.exists
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    rw [integral_eq_integral_haar hμ f he, integral_eq_integral_haar hν f he]

/-- A linear isometry carries the random unit vector of one space to that of another one. -/
theorem IsInvariantSphereMeasure.map {K K' : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [MeasurableSpace K'] [BorelSpace K'] {μ : Measure K}
    (hμ : IsInvariantSphereMeasure μ) (e : K ≃ₗᵢ[ℂ] K') :
    IsInvariantSphereMeasure (μ.map e) := by
  have := hμ.isProbabilityMeasure
  have hm : Measurable e := e.continuous.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this, ?_, fun W =>
    ⟨W.continuous.measurable, ?_⟩⟩
  · have hS : MeasurableSet {x : K' | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    refine (ae_map_iff hm.aemeasurable hS).2 ?_
    filter_upwards [hμ.ae_norm_eq_one] with ψ hψ
    rw [e.norm_map, hψ]
  · set V : K ≃ₗᵢ[ℂ] K := (e.trans W).trans e.symm with hV
    have h : W ∘ e = e ∘ V := by
      funext ψ
      simp [hV]
    rw [Measure.map_map W.continuous.measurable hm, h,
      ← Measure.map_map hm V.continuous.measurable, (hμ.measurePreserving V).map_eq]

/-- The vector with the real and imaginary parts `g`, divided by its length. -/
noncomputable def gaussianUnitVector (g : ι × Fin 2 → ℝ) : EuclideanSpace ℂ ι :=
  ‖toLp 2 (complexVector g)‖⁻¹ • toLp 2 (complexVector g)

omit [DecidableEq ι] in
theorem measurable_gaussianUnitVector : Measurable (gaussianUnitVector (ι := ι)) := by
  have h : Continuous fun g : ι × Fin 2 → ℝ => toLp 2 (complexVector g) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    unfold complexVector
    fun_prop
  exact h.measurable.norm.inv.smul h.measurable

omit [DecidableEq ι] in
/-- A Gaussian vector does not vanish. -/
theorem ae_toLp_complexVector_ne_zero [Nonempty ι] :
    ∀ᵐ g ∂stdGaussianPi (ι × Fin 2), toLp 2 (complexVector g) ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [ae_iff]
    simp
  have h : ∀ᵐ g ∂stdGaussianPi (ι × Fin 2), g (i₀, 0) ≠ 0 :=
    (measurePreserving_eval (fun _ : ι × Fin 2 => gaussianReal 0 1)
      (i₀, 0)).quasiMeasurePreserving.ae h0
  filter_upwards [h] with g hg h0
  apply hg
  have := congrArg (fun z : EuclideanSpace ℂ ι => (z i₀).re) h0
  simpa [complexVector] using this

/-- **A normalized complex Gaussian vector is a random unit vector.** -/
theorem isInvariantSphereMeasure_gaussianUnitVector [Nonempty ι] :
    IsInvariantSphereMeasure ((stdGaussianPi (ι × Fin 2)).map gaussianUnitVector) := by
  have hm := measurable_gaussianUnitVector (ι := ι)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_,
    fun W => ⟨W.continuous.measurable, ?_⟩⟩
  · have hS : MeasurableSet {x : EuclideanSpace ℂ ι | ‖x‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    refine (ae_map_iff hm.aemeasurable hS).2 ?_
    filter_upwards [ae_toLp_complexVector_ne_zero (ι := ι)] with g hg
    rw [gaussianUnitVector, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]
  · obtain ⟨U, rfl⟩ := exists_unitaryIsometry_eq W
    set A := realifyMatrix (U : Matrix ι ι ℂ) with hA
    have hAA : A * Aᵀ = 1 := realifyMatrix_mul_transpose (mem_unitaryGroup_iff.1 U.2)
    have e : unitaryIsometry U ∘ gaussianUnitVector
        = gaussianUnitVector ∘ fun g => A *ᵥ g := by
      funext g
      have h : unitaryIsometry U (toLp 2 (complexVector g))
          = toLp 2 (complexVector (A *ᵥ g)) := by
        rw [unitaryIsometry_apply, hA, complexVector_realifyMatrix_mulVec]
      rw [Function.comp_apply, Function.comp_apply, gaussianUnitVector, gaussianUnitVector,
        ← h, LinearIsometryEquiv.norm_map]
      exact ((unitaryIsometry U).toLinearEquiv.restrictScalars ℝ).map_smul _ _
    have hAm : Measurable fun g : ι × Fin 2 → ℝ => A *ᵥ g :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
    rw [Measure.map_map (unitaryIsometry U).continuous.measurable hm, e,
      ← Measure.map_map hm hAm, map_mulVec_stdGaussianPi hAA]

end PhysicsMath.Mathematics
