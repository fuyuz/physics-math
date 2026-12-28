module

public import PhysicsMath.Mathematics.L2NormIntegral
public import PhysicsMath.Mathematics.LowerBound
public import PhysicsMath.Mathematics.ZeroWeakGradient
public import PhysicsMath.QuantumMechanics.Hydrogen.RadialEigenfunctions
public import PhysicsMath.QuantumMechanics.Spectral.BornRule
public import PhysicsMath.QuantumMechanics.Hydrogen.Stability

/-!
# The ground state of the hydrogen atom

For `κ > 0` the bound `E₁` of `Stability.lean` is attained exactly by the multiples of
`ψ₁ = e^{-‖x‖/a₀}`, with the Bohr radius `a₀ = ħ²/(m κ)`: the atom has a ground state, and it is
unique up to a factor. The assumptions are those of `Hamiltonian.lean`.

## Main definitions
- `HydrogenAtom.groundState`: `ψ₁ = e^{-‖x‖/a₀}`, not normalized

## Main results
- `HydrogenAtom.hamiltonian_groundState`: `H ψ₁ = E₁ ψ₁`
- `HydrogenAtom.eq_smul_groundState`: **the ground state is unique up to a factor**

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Set LineDeriv Laplacian PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded Spectral

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-! ### The ground state -/

private theorem isDecayingProfile_exp {α : ℝ} (hα : 0 < α) :
    IsDecayingProfile (fun r => Real.exp (-α * r)) (fun r => -α * Real.exp (-α * r))
      (fun r => α ^ 2 * Real.exp (-α * r)) (1 + α + α ^ 2) α := by
  have h : ∀ r, HasDerivAt (fun r => Real.exp (-α * r)) (-α * Real.exp (-α * r)) r := by
    intro r
    have := ((hasDerivAt_id r).const_mul (-α)).exp
    simpa [mul_comm] using this
  have h1 : (1 : ℝ) ≤ 1 + α + α ^ 2 := by nlinarith
  refine ⟨hα, h, fun r => ?_, by fun_prop, fun r _ => ?_, fun r _ => ?_, fun r _ => ?_⟩
  · refine ((h r).const_mul (-α)).congr_deriv ?_
    ring
  · rw [abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  · rw [abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

theorem inverseRadius_pos (hκ : 0 < o.coupling) : 0 < o.inverseRadius := by
  rw [inverseRadius_eq_inv]
  exact inv_pos.mpr (o.bohrRadius_pos hκ)

theorem memLp_groundState (hκ : 0 < o.coupling) :
    MemLp (fun x : ℝ³ => (Real.exp (-‖x‖ / o.bohrRadius) : ℂ)) 2 := by
  have h := memLp_radialFun isSolidHarmonic_one.isHomogeneous
    (isDecayingProfile_exp (o.inverseRadius_pos hκ))
  refine h.ae_eq (Eventually.of_forall fun x => ?_)
  simp only [radialFun, polyFun, map_one, one_mul, inverseRadius_eq_inv]
  rw [neg_mul, inv_mul_eq_div, neg_div]

/-- **The ground state** `ψ₁(x) = e^{-‖x‖/a₀}` of an attractive Coulomb potential, not
normalized. -/
noncomputable def groundState (hκ : 0 < o.coupling) : L²(ℝ³) := (o.memLp_groundState hκ).toLp _

theorem groundState_ae (hκ : 0 < o.coupling) :
    o.groundState hκ =ᵐ[volume] fun x => (Real.exp (-‖x‖ / o.bohrRadius) : ℂ) :=
  (o.memLp_groundState hκ).coeFn_toLp

theorem groundState_ne_zero (hκ : 0 < o.coupling) : o.groundState hκ ≠ 0 := by
  intro h
  have h1 := (Lp.eq_zero_iff_ae_eq_zero).mp h
  have h2 : ∀ᵐ _ : ℝ³, False := by
    filter_upwards [h1, o.groundState_ae hκ] with x hx hx'
    rw [hx'] at hx
    exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp hx)
  obtain ⟨_, h3⟩ := h2.exists
  exact h3

/-- **`H ψ₁ = E₁ ψ₁`**: the ground state is in the domain and has the energy `E₁`. -/
theorem hamiltonian_groundState (hκ : 0 < o.coupling) :
    ∃ h : o.groundState hκ ∈ o.hamiltonian.1.domain,
      o.hamiltonian.1 ⟨_, h⟩ = (o.groundStateEnergy : ℂ) • o.groundState hκ := by
  have hg := isDecayingProfile_exp (o.inverseRadius_pos hκ)
  have key := o.hamiltonian_radial isSolidHarmonic_one hg (E := o.groundStateEnergy) fun r hr => by
    have h1 := o.kineticCoeff_mul_inverseRadius_sq
    have h2 := o.kineticCoeff_mul_inverseRadius
    have e : o.groundStateEnergy = -(o.kineticCoeff * o.inverseRadius ^ 2) := by
      rw [h1, neg_neg]
    rw [e, ← h2]
    push_cast
    field_simp
    ring
  have e : (memLp_radialFun isSolidHarmonic_one.isHomogeneous hg).toLp _ = o.groundState hκ := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [radialFun, polyFun, map_one, one_mul, inverseRadius_eq_inv]
    rw [neg_mul, inv_mul_eq_div, neg_div]
  rwa [e] at key

/-- `E₁` is an eigenvalue of the Hamiltonian, the lowest point of its spectrum. -/
theorem isEigenvalue_groundStateEnergy (hκ : 0 < o.coupling) :
    IsEigenvalue o.hamiltonian.1 o.groundStateEnergy := by
  obtain ⟨h, hv⟩ := o.hamiltonian_groundState hκ
  exact ⟨⟨_, h⟩, o.groundState_ne_zero hκ, hv⟩

/-! ### Uniqueness of the ground state -/

/-- An eigenvector with the energy `E₁` satisfies `∂ᵢψ = -α (xᵢ/‖x‖) ψ` weakly. -/
private theorem integral_lineDerivOp_mul_of_eigen (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) (h : 𝓢(ℝ³, ℂ))
    (hreal : ∀ x, conj (h x) = h x) (i : Fin 3) :
    ∫ x, (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x * (ψ : L²(ℝ³)) x
      = o.inverseRadius * ∫ x, h x * (radialUnit i x * (ψ : L²(ℝ³)) x) := by
  obtain ⟨f, h1, h2⟩ := o.exists_tendsto_shifted ψ
  have h0 : expectation o.hamiltonian.1 ψ - o.groundStateEnergy * ‖(ψ : L²(ℝ³))‖ ^ 2 = 0 := by
    rw [expectation, hψ, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← Complex.coe_algebraMap, ← map_mul, Complex.coe_algebraMap, Complex.ofReal_re, sub_self]
  rw [h0] at h2
  have h3 : Tendsto (fun n => ‖o.shifted (f n) i‖) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ‖o.shifted (f n) i‖ ^ 2) atTop (𝓝 0) := by
      have h5 := h2.const_mul o.kineticCoeff⁻¹
      rw [mul_zero] at h5
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) h5
      rw [inv_mul_cancel_left₀ o.kineticCoeff_pos.ne']
      exact Finset.single_le_sum (f := fun j => ‖o.shifted (f n) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h6 := h4.sqrt
    rw [Real.sqrt_zero] at h6
    exact h6.congr fun n => Real.sqrt_sq (norm_nonneg _)
  -- the derivatives converge
  have hd : Tendsto (fun n => (∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).toLp 2 volume) atTop
      (𝓝 (0 - (o.inverseRadius : ℂ) • mulCLM (radialUnit i) (ψ : L²(ℝ³)))) := by
    have h4 := (tendsto_zero_iff_norm_tendsto_zero.mpr h3).sub
      ((((mulCLM (radialUnit i)).continuous.tendsto _).comp h1).const_smul
        (o.inverseRadius : ℂ))
    refine h4.congr fun n => ?_
    exact add_sub_cancel_right _ _
  have hint : ∀ (g : 𝓢(ℝ³, ℂ)), (∀ x, conj (g x) = g x) → ∀ (F : L²(ℝ³)) (u : ℝ³ → ℂ),
      F =ᵐ[volume] u → ⟪g.toLp 2 volume, F⟫_ℂ = ∫ x, g x * u x := by
    intro g hg F u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp two_ne_zero volume, hu] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, hg, mul_comm]
  have hreal' : ∀ x, conj ((∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x)
      = (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x := by
    intro x
    have h1 := (h.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (unitVec i)
    rw [HasLineDerivAt] at h1
    have h2 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    have h3 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun t : ℝ => h (x + t • unitVec i))
        = fun t : ℝ => h (x + t • unitVec i) := funext fun t => hreal _
    rw [h3] at h2
    rw [lineDerivOp_apply_eq_fderiv]
    exact h2.unique h1
  have hibp : ∀ n, ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume, (f n).toLp 2 volume⟫_ℂ
      = -⟪h.toLp 2 volume, (∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).toLp 2 volume⟫_ℂ := by
    intro n
    rw [hint _ hreal' _ _ ((f n).coeFn_toLp two_ne_zero volume),
      hint _ hreal _ _ ((∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).coeFn_toLp two_ne_zero volume)]
    have e := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) h (f n)
      (ContinuousLinearMap.mul ℝ ℂ) (unitVec i)
    simp only [ContinuousLinearMap.mul_apply'] at e
    rw [e, neg_neg]
  have hL : Tendsto (fun n => ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume,
      (f n).toLp 2 volume⟫_ℂ) atTop
      (𝓝 ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume, (ψ : L²(ℝ³))⟫_ℂ) :=
    tendsto_const_nhds.inner h1
  have hR := ((tendsto_const_nhds (x := h.toLp 2 volume)).inner (𝕜 := ℂ) hd).neg
  have e := tendsto_nhds_unique hL (hR.congr fun n => (hibp n).symm)
  rw [zero_sub, inner_neg_right, neg_neg, inner_smul_right,
    hint _ hreal' _ _ (EventuallyEq.refl _ _),
    hint _ hreal _ _ (mulCLM_ae (isBddMeasurable_radialUnit i) _)] at e
  exact e

/-- `e^{α‖x‖} ψ` has a vanishing weak gradient if `ψ` is an eigenvector with the energy `E₁`. -/
private theorem integral_fderiv_exp_mul_of_eigen (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) {φ : ℝ³ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) (i : Fin 3) :
    ∫ x, fderiv ℝ φ x (unitVec i)
      • ((Real.exp (o.inverseRadius * ‖x‖) : ℂ) * (ψ : L²(ℝ³)) x) = 0 := by
  set α := o.inverseRadius with hα
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set w : ℝ³ → ℂ := fun x => (ψ : L²(ℝ³)) x with hw
  have hwl : LocallyIntegrable w := (Lp.memLp (ψ : L²(ℝ³))).locallyIntegrable one_le_two
  have hdφc : Continuous fun x => fderiv ℝ φ x (unitVec i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport fun x => fderiv ℝ φ x (unitVec i) := hφs.fderiv_apply ℝ _
  set F : ℕ → ℝ³ → ℂ := fun n x =>
    ((Real.exp (α * softRadius (ε n) x) * (fderiv ℝ φ x (unitVec i)
      + φ x * α * (x i / softRadius (ε n) x - x i / ‖x‖)) : ℝ) : ℂ) * w x with hF
  -- the identity for the smooth radius
  have hzero : ∀ n, ∫ x, F n x = 0 := by
    intro n
    have hρp := softRadius_pos (hε n)
    have hρcd : ContDiff ℝ ∞ (softRadius (ε n)) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => by
        have := hε n
        positivity
    set χ : ℝ³ → ℝ := fun x => φ x * Real.exp (α * softRadius (ε n) x) with hχ
    have hχcd : ContDiff ℝ ∞ χ := hφ.mul (contDiff_const.mul hρcd).exp
    have hχs : HasCompactSupport χ := hφs.mul_right
    have hχs' : HasCompactSupport fun x => (χ x : ℂ) := hχs.comp_left Complex.ofReal_zero
    set h : 𝓢(ℝ³, ℂ) := hχs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχcd)
    have hh : ∀ x, h x = (χ x : ℂ) := fun _ => rfl
    have hdh : ∀ x, (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x
        = ((Real.exp (α * softRadius (ε n) x) * (fderiv ℝ φ x (unitVec i)
          + φ x * α * (x i / softRadius (ε n) x)) : ℝ) : ℂ) := by
      intro x
      have h0 : x + (0 : ℝ) • unitVec i = x := by simp
      have hρ := hasLineDerivAt_softRadius (hε n) x i
      have hφd := (hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (unitVec i)
      rw [HasLineDerivAt] at hρ hφd
      have h1 := (hφd.mul (hρ.const_mul α).exp).ofReal_comp
      simp only [h0] at h1
      rw [lineDerivOp_apply]
      refine HasLineDerivAt.lineDeriv ?_
      rw [HasLineDerivAt]
      refine h1.congr_deriv ?_
      congr 1
      ring
    have key := o.integral_lineDerivOp_mul_of_eigen ψ hψ h
      (fun x => by rw [hh, Complex.conj_ofReal]) i
    have hi1 : Integrable fun x => (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x * w x := by
      have h2 := hwl.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ)
        (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).continuous (by
          refine HasCompactSupport.intro hχs'.isCompact fun x hx => ?_
          rw [lineDerivOp_apply_eq_fderiv]
          have h3 : x ∉ tsupport (h : ℝ³ → ℂ) := hx
          rw [fderiv_of_notMem_tsupport ℝ h3, zero_apply])
      exact h2
    have hi2 : Integrable fun x => h x * (radialUnit i x * w x) := by
      have h2 := (hwl.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ) h.continuous
        hχs').bdd_mul (isBddMeasurable_radialUnit i).measurable.aestronglyMeasurable
          (Eventually.of_forall (isBddMeasurable_radialUnit i).bound.choose_spec)
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [← hα, ← integral_const_mul, ← sub_eq_zero,
      ← integral_sub hi1 (hi2.const_mul _)] at key
    rw [← key]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF]
    rw [hdh, hh, hχ, radialUnit]
    push_cast
    ring
  -- the limit
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (unitVec i) • ((Real.exp (α * ‖x‖) : ℂ) * w x))) := by
    set B : ℝ³ → ℝ := fun x => Real.exp (|α| * (‖x‖ + 1))
      * (‖fderiv ℝ φ x (unitVec i)‖ + 2 * |α| * ‖φ x‖) with hB
    have hBc : Continuous B :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.add
        continuous_const))).mul (hdφc.norm.add (continuous_const.mul hφ.continuous.norm))
    have hBs : HasCompactSupport B :=
      (hdφs.norm.add (hφs.norm.mul_left (f := fun _ : ℝ³ => 2 * |α|))).mul_left
    refine tendsto_integral_of_dominated_convergence (fun x => B x * ‖w x‖) (fun n => ?_) ?_
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · have hu : Measurable fun x : ℝ³ => x i / ‖x‖ :=
        (PiLp.continuous_apply 2 _ i).measurable.div measurable_norm
      have hρm := (continuous_softRadius (ε n)).measurable
      refine AEStronglyMeasurable.mul (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
        (Lp.aestronglyMeasurable _)
      exact (Real.measurable_exp.comp (hρm.const_mul α)).mul (hdφc.measurable.add
        ((hφ.continuous.measurable.mul_const α).mul
          (((PiLp.continuous_apply 2 _ i).measurable.div hρm).sub hu)))
    · have hwn : LocallyIntegrable fun x => ‖w x‖ :=
        (Lp.memLp (ψ : L²(ℝ³))).norm.locallyIntegrable one_le_two
      exact hwn.integrable_smul_left_of_hasCompactSupport hBc hBs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le)
        (norm_nonneg _)
      · refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ softRadius (ε n) x from Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : ε n ≤ 1 := by
          simp only [ε]
          rw [div_le_one (by positivity)]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        have h2 : (0 : ℝ) ≤ ε n := by positivity
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg x]
      · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have h1 : |x i / softRadius (ε n) x - x i / ‖x‖| ≤ 2 := by
          refine (abs_sub _ _).trans ?_
          have h2 := abs_coord_div_softRadius_le (ε n) x i
          have h3 : |x i / ‖x‖| ≤ 1 := by
            rw [abs_div, abs_norm]
            exact div_le_one_of_le₀ (abs_coord_le_norm x i) (norm_nonneg _)
          linarith
        rw [abs_mul, abs_mul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
        ring
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hρ := tendsto_softRadius hε0 x
      have h1 : Tendsto (fun n => Real.exp (α * softRadius (ε n) x)
          * (fderiv ℝ φ x (unitVec i) + φ x * α * (x i / softRadius (ε n) x - x i / ‖x‖)))
          atTop (𝓝 (Real.exp (α * ‖x‖) * fderiv ℝ φ x (unitVec i))) := by
        have h2 := ((tendsto_const_nhds (x := x i)).div hρ hr).sub
          (tendsto_const_nhds (x := x i / ‖x‖))
        rw [sub_self] at h2
        have h3 := ((Real.continuous_exp.tendsto _).comp (hρ.const_mul α)).mul
          ((tendsto_const_nhds (x := fderiv ℝ φ x (unitVec i))).add
            (h2.const_mul (φ x * α)))
        rwa [mul_zero, add_zero] at h3
      have h4 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul
        (tendsto_const_nhds (x := w x))
      have e : ((Real.exp (α * ‖x‖) * fderiv ℝ φ x (unitVec i) : ℝ) : ℂ) * w x
          = fderiv ℝ φ x (unitVec i) • ((Real.exp (α * ‖x‖) : ℂ) * w x) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rwa [e] at h4
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero n).symm)

/-- **The ground state is unique up to a factor**: every `ψ` with `H ψ = E₁ ψ` is a multiple of
`e^{-‖x‖/a₀}`. -/
theorem eq_smul_groundState (hκ : 0 < o.coupling) (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) :
    ∃ a : ℂ, (ψ : L²(ℝ³)) = a • o.groundState hκ := by
  set α := o.inverseRadius with hα
  set v : ℝ³ → ℂ := fun x => (Real.exp (α * ‖x‖) : ℂ) * (ψ : L²(ℝ³)) x with hv
  have hec : Continuous fun x : ℝ³ => (Real.exp (α * ‖x‖) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
  have hvl : LocallyIntegrable v := by
    have h1 : LocallyIntegrable (fun x => (ψ : L²(ℝ³)) x) :=
      (Lp.memLp (ψ : L²(ℝ³))).locallyIntegrable one_le_two
    rw [← locallyIntegrableOn_univ] at h1 ⊢
    exact h1.continuousOn_mul hec.continuousOn isOpen_univ.isLocallyClosed
  obtain ⟨a, ha⟩ := ae_eq_const_of_forall_integral_fderiv_smul_eq_zero (μ := volume) hvl
    fun φ hφ hφs y => by
      have hy : y = ∑ i, y i • unitVec i := by
        have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
        simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
        exact h.symm
      have hsum : ∀ x, fderiv ℝ φ x y • v x
          = ∑ i, y i • (fderiv ℝ φ x (unitVec i) • v x) := by
        intro x
        conv_lhs => rw [hy]
        simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
      have hint : ∀ i, Integrable fun x => fderiv ℝ φ x (unitVec i) • v x := fun i =>
        hvl.integrable_smul_left_of_hasCompactSupport
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hφs.fderiv_apply ℝ _)
      simp_rw [hsum]
      rw [integral_finsetSum _ fun i _ => by exact (hint i).smul (y i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_smul, o.integral_fderiv_exp_mul_of_eigen ψ hψ hφ hφs i, smul_zero]
  refine ⟨a, Lp.ext ?_⟩
  filter_upwards [ha, Lp.coeFn_smul a (o.groundState hκ), o.groundState_ae hκ] with x h1 h2 h3
  rw [h2, Pi.smul_apply, h3, smul_eq_mul, ← h1, hv, hα, inverseRadius_eq_inv, neg_div,
    Real.exp_neg]
  push_cast
  have : Complex.exp ((‖x‖ : ℂ) / (o.bohrRadius : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
