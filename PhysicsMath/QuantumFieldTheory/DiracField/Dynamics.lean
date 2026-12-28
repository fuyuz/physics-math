module

public import PhysicsMath.QuantumFieldTheory.DiracField.Field

/-!
# The Dirac equation for the field

The field `ψ(t, f)` is differentiable in time, in the norm of operators, and

`i ∂ₜψ(t, f) = ψ(t, H f)`, `H f = -i α·∇f + β M f`.

As `ψ(t, f) = ∫ f† ψ(t, x) dx` and `H` is symmetric, this is the Dirac equation
`i ∂ₜψ = H ψ` tested with `f`. At equal times `{ψ(t, f), ψ(t, g)†} = ∫ f† g dx`, the canonical
anticommutation relation of the field.

## Physical assumptions
- The free Dirac field as defined in `Field.lean`.

## Main definitions
- `diracOp α β M f`: the test function `H f`

## Main results
- `testState_diracOp`: `(H f)^ = h f̂`
- `hasDerivAt_diracField`, `dirac_equation_diracField`: **the Dirac equation**
- `anticomm_diracField_star_equalTime`: **the equal-time anticommutation relation**

## Not covered
Smearing with test functions of space and time.

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A **117**, 610 (1928)
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
-/

@[expose] public noncomputable section

open MeasureTheory Set Matrix SchwartzMap FourierTransform TopologicalSpace
open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.DiracEquation
open PhysicsMath.QuantumFieldTheory.FermionicFock PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real ContDiff Distributions LineDeriv

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]
  {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-- The unit vector in the `i`-th direction of space. -/
abbrev unit (i : Fin 3) : Space 3 := EuclideanSpace.single i 1

/-- The **Dirac operator** `H f = -i α·∇f + β M f` on spinor test functions. -/
def diracOp (α : Fin 3 → Matrix m m ℂ) (β : Matrix m m ℂ) (M : ℝ) (f : SpinorTest m) :
    SpinorTest m :=
  ⟨fun x => -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i) (fderiv ℝ f x (unit i))
      + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β (f x), by
    have hd : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ f x (unit i) := fun i =>
      (f.contDiff.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    exact ((ContDiff.sum fun i _ => ((toEuclideanCLM (𝕜 := ℂ) (α i)).restrictScalars
        ℝ).contDiff.comp (hd i)).const_smul (-Complex.I)).add
      ((((toEuclideanCLM (𝕜 := ℂ) β).restrictScalars ℝ).contDiff.comp f.contDiff).const_smul
        (M : ℂ)), by
    refine HasCompactSupport.intro f.hasCompactSupport fun x hx => ?_
    simp [fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx],
    subset_univ _⟩

theorem diracOp_apply (f : SpinorTest m) (x : Space 3) :
    diracOp α β M f x = -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i) (fderiv ℝ f x (unit i))
      + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β (f x) := rfl

/-- The Fourier transform turns `H` into the multiplication by `h(ξ)`. -/
theorem fourier_diracOp (f : SpinorTest m) (ξ : Space 3) :
    𝓕 (spinorSchwartz (diracOp α β M f)) ξ = hamil α β M ξ (𝓕 (spinorSchwartz f) ξ) := by
  set e : Space 3 → ℂ := fun x => (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) with he
  have hec : Continuous e := continuous_subtypeVal.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hF : ∀ g : 𝓢(Space 3, Spinor m), 𝓕 g ξ = ∫ x, e x • g x := by
    intro g
    rw [fourier_coe, Real.fourier_eq]
    rfl
  have hi : ∀ g : 𝓢(Space 3, Spinor m), Integrable fun x => e x • g x := fun g =>
    g.integrable.bdd_smul (1 : ℝ) hec.aestronglyMeasurable
      (ae_of_all _ fun x => (Circle.norm_coe _).le)
  have hd : ∀ i, ∫ x, e x • fderiv ℝ f x (unit i)
      = (2 * π * Complex.I * (ξ i : ℂ)) • 𝓕 (spinorSchwartz f) ξ := by
    intro i
    have h1 := congrArg (fun g : 𝓢(Space 3, Spinor m) => g ξ)
      (fourier_lineDerivOp_eq (spinorSchwartz f) (unit i))
    have h2 : (fun x : Space 3 => inner ℝ x (unit i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (unit i)).hasTemperateGrowth
    simp only [_root_.smul_apply, smulLeftCLM_apply_apply h2] at h1
    have h3 : inner ℝ ξ (unit i) = ξ i := by
      simp [unit, EuclideanSpace.inner_single_right]
    rw [hF, h3] at h1
    rw [mul_smul]
    exact h1
  have hdi : ∀ i, Integrable fun x => e x • fderiv ℝ f x (unit i) := fun i =>
    hi (∂_{unit i} (spinorSchwartz f))
  have h0 : Integrable fun x => e x • f x := hi (spinorSchwartz f)
  have e1 : ∀ x, e x • spinorSchwartz (diracOp α β M f) x
      = -Complex.I • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i) (e x • fderiv ℝ f x (unit i))
        + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β (e x • f x) := by
    intro x
    rw [spinorSchwartz_apply, diracOp_apply]
    simp only [map_smul, smul_add, Finset.smul_sum, smul_comm (e x)]
  have hA : ∀ i, Integrable fun x =>
      toEuclideanCLM (𝕜 := ℂ) (α i) (e x • fderiv ℝ f x (unit i)) := fun i =>
    ContinuousLinearMap.integrable_comp _ (hdi i)
  have hs : Integrable fun x => -Complex.I
      • ∑ i, toEuclideanCLM (𝕜 := ℂ) (α i) (e x • fderiv ℝ f x (unit i)) :=
    (integrable_finsetSum _ fun i _ => hA i).smul (-Complex.I)
  have hB : Integrable fun x => (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β (e x • f x) :=
    (ContinuousLinearMap.integrable_comp _ h0).smul (M : ℂ)
  have h4 : ∫ x, e x • f x = 𝓕 (spinorSchwartz f) ξ := (hF (spinorSchwartz f)).symm
  rw [hF, integral_congr_ae (ae_of_all _ e1), integral_add hs hB, integral_smul, integral_smul,
    integral_finsetSum _ fun i _ => hA i, ContinuousLinearMap.integral_comp_comm _ h0, h4]
  rw [Finset.sum_congr rfl fun i _ =>
    (toEuclideanCLM (𝕜 := ℂ) (α i)).integral_comp_comm (hdi i)]
  simp only [hd, map_smul]
  have h5 : hamil α β M ξ = (∑ i, ((2 * π * ξ i : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (α i))
      + (M : ℂ) • toEuclideanCLM (𝕜 := ℂ) β := by
    simp only [hamil, diracMatrix, map_add, map_sum, map_smul]
  rw [h5, _root_.add_apply, _root_.sum_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, smul_smul]
  congr 1
  push_cast
  linear_combination (-(2 * (π : ℂ) * (ξ i : ℂ))) * Complex.I_mul_I

/-- `(H f)^ = h f̂`, as elements of `L²`. -/
theorem testState_diracOp_ae (f : SpinorTest m) :
    testState (diracOp α β M f) =ᵐ[volume] fun ξ => hamil α β M ξ (testState f ξ) := by
  filter_upwards [testState_ae (diracOp α β M f), testState_ae f] with ξ h1 h2
  rw [h1, h2, fourier_diracOp]

/-- The evolution of a test state is differentiable in `L²`:
`d/dt e^{iht} f̂ = i e^{iht} (H f)^`. -/
theorem hasDerivAt_evolution_testState (h : IsHermitianDirac α β) (hM : 0 < M)
    (f : SpinorTest m) (t : ℝ) :
    HasDerivAt (fun s => mulFamily (evolution α β M s) (testState f))
      (mulFamily (evolution α β M t) (Complex.I • testState (diracOp α β M f))) t := by
  have hP := isBddContinuous_energyProj h hM
  have hQ : IsBddContinuous fun ξ => 1 - energyProj α β M ξ := by
    obtain ⟨C, hC⟩ := hP.bounded
    exact ⟨continuous_const.sub hP.continuous, 1 + C, fun ξ => (norm_sub_le _ _).trans
      (add_le_add ContinuousLinearMap.norm_id_le (hC ξ))⟩
  have hω := continuous_freq (d := 3) M
  have hω' : Continuous fun ξ : Space 3 => -freq M ξ := hω.neg
  have hsplit : ∀ (s : ℝ) (u : Solutions m), mulFamily (evolution α β M s) u
      = mulFamily (phaseFamily (freq M) s) (mulFamily (energyProj α β M) u)
        + mulFamily (phaseFamily (fun ξ => -freq M ξ) s)
          (mulFamily (fun ξ => 1 - energyProj α β M ξ) u) := by
    intro s u
    have h1 := isBddContinuous_phaseFamily (E := Spinor m) hω s
    have h2 := isBddContinuous_phaseFamily (E := Spinor m) hω' s
    have e : evolution α β M s = fun ξ => phaseFamily (freq M) s ξ * energyProj α β M ξ
        + phaseFamily (fun ξ => -freq M ξ) s ξ * (1 - energyProj α β M ξ) := by
      funext ξ
      simp only [evolution, phaseFamily, smul_one_mul, freqPhase, mul_comm s, neg_mul, mul_neg]
    rw [e, mulFamily_add (h1.mul hP) (h2.mul hQ), mulFamily_mul h1 hP, mulFamily_mul h2 hQ]
    rfl
  set w := Complex.I • testState (diracOp α β M f) with hw
  have hPh : ∀ ξ, energyProj α β M ξ * hamil α β M ξ = (freq M ξ : ℂ) • energyProj α β M ξ
      ∧ (1 - energyProj α β M ξ) * hamil α β M ξ
        = (-(freq M ξ : ℂ)) • (1 - energyProj α β M ξ) := by
    intro ξ
    have h0 : (freq M ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hM ξ).ne'
    have hh : hamil α β M ξ = (freq M ξ : ℂ) • energySign α β M ξ := by
      rw [energySign, smul_smul, mul_inv_cancel₀ h0, one_smul]
    have hc : energyProj α β M ξ * energySign α β M ξ
        = energySign α β M ξ * energyProj α β M ξ := by
      simp only [energyProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
    have h1 : energyProj α β M ξ * energySign α β M ξ = energyProj α β M ξ :=
      hc.trans (energySign_mul_energyProj h hM ξ)
    have h2 : (1 - energyProj α β M ξ) * energySign α β M ξ = -(1 - energyProj α β M ξ) := by
      rw [sub_mul, one_mul, h1, energyProj]
      module
    constructor
    · rw [hh, mul_smul_comm, h1]
    · rw [hh, mul_smul_comm, h2, smul_neg]
      exact (neg_smul _ _).symm
  have hv : ∀ (A : Space 3 → Spinor m →L[ℂ] Spinor m), IsBddContinuous A → ∀ θ : Space 3 → ℝ,
      (∀ ξ, A ξ * hamil α β M ξ = (θ ξ : ℂ) • A ξ) →
      mulFamily A w =ᵐ[volume] fun ξ => ((θ ξ : ℂ) * Complex.I) • mulFamily A (testState f) ξ := by
    intro A hA θ hθ
    filter_upwards [mulFamily_ae hA w, mulFamily_ae hA (testState f),
      Lp.coeFn_smul Complex.I (testState (diracOp α β M f)),
      testState_diracOp_ae (α := α) (β := β) (M := M) f] with ξ h1 h2 h3 h4
    rw [h1, h2, hw, h3, Pi.smul_apply, h4, map_smul, ← mul_apply_eq_comp, hθ, _root_.smul_apply,
      smul_smul, mul_comm]
  have h1 := hasDerivAt_mulFamily_phaseFamily hω (hv _ hP _ fun ξ => (hPh ξ).1) t
  have h2 := hasDerivAt_mulFamily_phaseFamily hω'
    (hv _ hQ (fun ξ => -freq M ξ) fun ξ => by rw [(hPh ξ).2, Complex.ofReal_neg]) t
  rw [hsplit t w, funext fun s => hsplit s (testState f)]
  exact h1.add h2

/-- **The Dirac equation for the field**: `ψ(t, f)` is differentiable in the norm of operators,
with `∂ₜψ(t, f) = -i ψ(t, H f)`. -/
theorem hasDerivAt_diracField (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m) (h : IsHermitianDirac α β)
    (hM : 0 < M) (f : SpinorTest m) (t : ℝ) :
    HasDerivAt (fun s => diracField κ α β M s f)
      (-Complex.I • diracField κ α β M t (diracOp α β M f)) t := by
  have hc := isCAR_field κ (positiveSubspace α β M)
  set F : Solutions m →L[ℝ]
      (States κ α β M →L[ℂ] States κ α β M) := LinearMap.mkContinuous
    { toFun := field κ (positiveSubspace α β M)
      map_add' := hc.map_add
      map_smul' := fun r u => by
        change field κ (positiveSubspace α β M) (r • u)
          = r • field κ (positiveSubspace α β M) u
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, hc.map_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ) r (field κ (positiveSubspace α β M) u),
          RCLike.conj_ofReal] } 1 (fun u => by rw [one_mul]; exact hc.norm_le u) with hF
  have h1 := F.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_evolution_testState h hM f t)
  refine h1.congr_deriv ?_
  change field κ (positiveSubspace α β M)
      (mulFamily (evolution α β M t) (Complex.I • testState (diracOp α β M f))) = _
  rw [map_smul, hc.map_smul, Complex.conj_I]
  rfl

/-- **The Dirac equation for the field**: `i ∂ₜψ(t, f) = ψ(t, -i α·∇f + β M f)`. -/
theorem dirac_equation_diracField (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) (f : SpinorTest m) (t : ℝ) :
    Complex.I • deriv (fun s => diracField κ α β M s f) t
      = diracField κ α β M t (diracOp α β M f) := by
  rw [(hasDerivAt_diracField κ h hM f t).deriv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul]

omit [DecidableEq m] in
/-- `⟪f̂, ĝ⟫ = ∫ f† g dx`. -/
theorem inner_testState (f g : SpinorTest m) :
    ⟪testState f, testState g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ := by
  have h := SchwartzMap.integral_inner_fourier_fourier (spinorSchwartz f) (spinorSchwartz g)
  simp only [spinorSchwartz_apply] at h
  rw [← h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testState_ae f, testState_ae g] with ξ h1 h2
  rw [h1, h2]

/-- **The canonical anticommutation relation** at equal times:
`{ψ(t, f), ψ(t, g)†} = ∫ f† g dx`. -/
theorem anticomm_diracField_star_equalTime (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) (t : ℝ) (f g : SpinorTest m) :
    diracField κ α β M t f * star (diracField κ α β M t g)
      + star (diracField κ α β M t g) * diracField κ α β M t f
      = (∫ x, ⟪f x, g x⟫_ℂ) • 1 := by
  rw [anticomm_diracField_star, ← inner_testState, ← evolutionEquiv_apply h hM,
    ← evolutionEquiv_apply h hM, LinearIsometryEquiv.inner_map_map]

end PhysicsMath.QuantumFieldTheory.DiracField
