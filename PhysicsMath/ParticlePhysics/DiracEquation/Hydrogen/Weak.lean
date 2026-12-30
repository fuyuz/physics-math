module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import PhysicsMath.Mathematics.OriginCutoff
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.Reduction

/-!
# The weak form of the stationary Dirac equation of the hydrogen atom

A solution of `H u = E u` for `x ≠ 0` with `|u|/r` locally integrable near the nucleus satisfies

`∫ ⟨(α·p + β M - ζ/r) φ, u⟩ = E ∫ ⟨φ, u⟩`

for every continuously differentiable `φ : ℝ³ → ℂ⁴` with compact support, also if it does not
vanish at the nucleus: there is no term at the origin.

## Physical assumptions
Dirac's equation in the field of a point charge (`Reduction.lean`).

## Main results
- `weak_eigenfunction`

## References
- P. A. M. Dirac, *The quantum theory of the electron*, Proc. R. Soc. Lond. A 117, 610 (1928)
-/

@[expose] public section

open MeasureTheory Set Complex Matrix Filter
open scoped Topology ContDiff

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {M ζ E : ℝ}

/-! ### The symmetry of the Hamiltonian -/

private theorem isHermitian_alpha (i : Fin 3) : (diracGamma 0 * spatialGamma i)ᴴ
    = diracGamma 0 * spatialGamma i :=
  isGammaFamily_diracGamma.conjTranspose_zero_mul i.succ

private theorem star_mulVec_dotProduct {A : Matrix SpinorIndex SpinorIndex ℂ} (hA : Aᴴ = A)
    (v w : SpinorIndex → ℂ) : star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (A *ᵥ w) := by
  rw [star_mulVec, hA, dotProduct_mulVec]

private theorem partialDeriv_star_dotProduct {ψ v : Space → SpinorIndex → ℂ} {y : Space}
    (hψ : DifferentiableAt ℝ ψ y) (hv : DifferentiableAt ℝ v y) (i : Fin 3) :
    partialDeriv i (fun z => star (ψ z) ⬝ᵥ v z) y
      = star (partialDeriv i ψ y) ⬝ᵥ v y + star (ψ y) ⬝ᵥ partialDeriv i v y := by
  have h : ∀ a, HasFDerivAt (fun z => star (ψ z a) * v z a)
      (star (ψ y a) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinorIndex => ℂ) a
          ∘L fderiv ℝ v y)
        + v y a • (conjCLE.toContinuousLinearMap ∘L
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinorIndex => ℂ) a
            ∘L fderiv ℝ ψ y))) y := by
    intro a
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinorIndex => ℂ) a
      ).hasFDerivAt.comp y hψ.hasFDerivAt)
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SpinorIndex => ℂ) a
      ).hasFDerivAt.comp y hv.hasFDerivAt)
    exact (conjCLE.toContinuousLinearMap.hasFDerivAt.comp y h1).mul h2
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => h a
  rw [partialDeriv, show (fun z => star (ψ z) ⬝ᵥ v z) = fun z => ∑ a, star (ψ z a) * v z a
    from rfl, hs.fderiv]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, dotProduct, Pi.star_apply, partialDeriv]
  rw [add_comm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => mul_comm _ _) rfl

/-- `⟨H ψ, u⟩ - ⟨ψ, H u⟩ = i ∑ ∂ᵢ ⟨ψ, αᵢ u⟩`. -/
private theorem hamiltonian_symm_pointwise {ψ u : Space → SpinorIndex → ℂ} {y : Space}
    (hψ : DifferentiableAt ℝ ψ y) (hu : DifferentiableAt ℝ u y) :
    star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y
        - star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y
      = I * ∑ i, partialDeriv i
          (fun z => star (ψ z) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ u z)) y := by
  have hβ : (diracGamma 0)ᴴ = diracGamma 0 := isGammaFamily_diracGamma.conjTranspose_gamma_zero
  have hd : ∀ i : Fin 3, partialDeriv i
      (fun z => star (ψ z) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ u z)) y
      = star (partialDeriv i ψ y) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ u y)
        + star (ψ y) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ partialDeriv i u y) := by
    intro i
    rw [partialDeriv_star_dotProduct hψ (differentiableAt_mulVec_const _ hu),
      partialDeriv_mulVec_const _ hu]
  have h1 : ∀ i : Fin 3, star ((diracGamma 0 * spatialGamma i) *ᵥ ((-I) • partialDeriv i ψ y))
      ⬝ᵥ u y = I * (star (partialDeriv i ψ y) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ u y)) := by
    intro i
    rw [star_mulVec_dotProduct (isHermitian_alpha i), star_smul, smul_dotProduct, smul_eq_mul,
      star_neg, Complex.star_def, conj_I, neg_neg]
  have h2 : ∀ i : Fin 3, star (ψ y) ⬝ᵥ ((diracGamma 0 * spatialGamma i)
      *ᵥ ((-I) • partialDeriv i u y))
      = -I * (star (ψ y) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ partialDeriv i u y)) := by
    intro i
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h3 : star ((M : ℂ) • (diracGamma 0 *ᵥ ψ y)) ⬝ᵥ u y
      = star (ψ y) ⬝ᵥ ((M : ℂ) • (diracGamma 0 *ᵥ u y)) := by
    rw [star_smul, smul_dotProduct, star_mulVec_dotProduct hβ, dotProduct_smul, Complex.star_def,
      conj_ofReal]
  have h4 : star (((ζ / radius y : ℝ) : ℂ) • ψ y) ⬝ᵥ u y
      = star (ψ y) ⬝ᵥ (((ζ / radius y : ℝ) : ℂ) • u y) := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def, conj_ofReal]
  simp only [diracCoulombHamiltonian, star_add, star_sub, star_sum, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, sum_dotProduct, dotProduct_sum, hd, h1, h2,
    h3, h4]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The integral of a partial derivative of a `C¹` function with compact support vanishes. -/
private theorem integral_partialDeriv_complex_eq_zero {f : Space → ℂ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (i : Fin 3) : ∫ y, partialDeriv i f y = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun _ => (1 : ℂ)) (g := f) (v := Pi.single i 1)
    (by simp)
    (by simpa using ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
      ).integrable_of_hasCompactSupport (μ := volume) (hs.fderiv_apply ℝ _))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (fun _ _ => differentiableAt_const _) (fun y _ => hf.differentiable one_ne_zero y)
  simp at h
  exact h

/-- **The symmetry of `H`** on functions `ψ` with compact support away from the nucleus. -/
private theorem integral_hamiltonian_symm {ψ u : Space → SpinorIndex → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hs : HasCompactSupport ψ) (h0 : ψ =ᶠ[𝓝 0] 0) (hu : ContDiffOn ℝ 1 u {0}ᶜ)
    (hi : Integrable fun y => star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y)
    (hi' : Integrable fun y => star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y) :
    ∫ y, star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y
      = ∫ y, star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y := by
  set J : Fin 3 → Space → ℂ := fun i z =>
    star (ψ z) ⬝ᵥ ((diracGamma 0 * spatialGamma i) *ᵥ u z) with hJ
  have hJ1 : ∀ i, ContDiff ℝ 1 (J i) := by
    intro i
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      simp [hJ, hz]
    have hu' : ContDiffAt ℝ 1 u y := hu.contDiffAt (isOpen_ne.mem_nhds hy)
    have h1 : ∀ a, ContDiffAt ℝ 1 (fun z => star (ψ z a)) y := fun a =>
      conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp y
        (contDiffAt_pi.1 hψ.contDiffAt a)
    have h2 : ∀ a, ContDiffAt ℝ 1
        (fun z => ((diracGamma 0 * spatialGamma i) *ᵥ u z) a) y := fun a => by
      change ContDiffAt ℝ 1 (fun z => ∑ b, (diracGamma 0 * spatialGamma i) a b * u z b) y
      exact ContDiffAt.sum fun b _ => contDiffAt_const.mul (contDiffAt_pi.1 hu' b)
    exact ContDiffAt.sum fun a _ => (h1 a).mul (h2 a)
  have hJs : ∀ i, HasCompactSupport (J i) := fun i =>
    hs.mono fun y hy hψ0 => hy (by simp [hJ, hψ0])
  have hJi : ∀ i, Integrable (partialDeriv i (J i)) := fun i =>
    ((hJ1 i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hJs i).fderiv_apply ℝ _)
  have hae : ∀ᵐ y : Space, star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y
      - star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y = I * ∑ i, partialDeriv i (J i) y := by
    filter_upwards [volume.ae_ne (0 : Space)] with y hy
    exact hamiltonian_symm_pointwise (hψ.differentiable one_ne_zero y)
      ((hu.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt one_ne_zero)
  rw [← sub_eq_zero, ← integral_sub hi hi', integral_congr_ae hae, integral_const_mul,
    integral_finsetSum _ fun i _ => hJi i,
    Finset.sum_eq_zero fun i _ => integral_partialDeriv_complex_eq_zero (hJ1 i) (hJs i) i, mul_zero]

/-! ### The weak equation -/

/-- `⟨v, u⟩` is integrable if `|v| ≤ B/r`, `v` vanishes for `r > R` and `|u|/r` is integrable for
`r ≤ R`. -/
private theorem integrable_star_dotProduct {u v : Space → SpinorIndex → ℂ} {B R : ℝ}
    (hu : ContinuousOn u {0}ᶜ) (hv : ContinuousOn v {0}ᶜ)
    (hloc : IntegrableOn (fun y => ‖u y‖ / radius y) {y | radius y ≤ R})
    (hb : ∀ y, y ≠ 0 → ‖v y‖ ≤ B / radius y) (h0 : ∀ y, R < radius y → v y = 0) :
    Integrable fun y => star (v y) ⬝ᵥ u y := by
  have hm : AEStronglyMeasurable (fun y => star (v y) ⬝ᵥ u y) volume := by
    have h : ContinuousOn (fun y => star (v y) ⬝ᵥ u y) {0}ᶜ :=
      continuousOn_finsetSum _ fun a _ =>
        (continuous_star.comp_continuousOn ((continuous_apply a).comp_continuousOn hv)).mul
          ((continuous_apply a).comp_continuousOn hu)
    have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [restrict_compl_singleton] at h'
  have hS : MeasurableSet {y : Space | radius y ≤ R} :=
    (isClosed_le continuous_radius continuous_const).measurableSet
  refine (((integrable_indicator_iff hS).2 hloc).const_mul (4 * B)).mono' hm ?_
  filter_upwards [volume.ae_ne (0 : Space)] with y hy
  by_cases h : radius y ≤ R
  · rw [indicator_of_mem (show y ∈ {y : Space | radius y ≤ R} from h)]
    have hB : 0 ≤ B / radius y := (norm_nonneg _).trans (hb y hy)
    calc ‖star (v y) ⬝ᵥ u y‖ ≤ ∑ a : SpinorIndex, ‖star (v y a) * u y a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : SpinorIndex, B / radius y * ‖u y‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [norm_mul, norm_star]
          exact mul_le_mul ((norm_le_pi_norm (v y) a).trans (hb y hy))
            (norm_le_pi_norm (u y) a) (norm_nonneg _) hB
      _ = 4 * B * (‖u y‖ / radius y) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  · rw [h0 y (not_le.1 h), indicator_of_notMem (show y ∉ {y : Space | radius y ≤ R} from h),
      star_zero, zero_dotProduct, norm_zero, mul_zero]

private theorem hamiltonian_originCutoff_smul {φ : Space → SpinorIndex → ℂ} {χ : Space → ℝ}
    {y : Space}
    (hχ : DifferentiableAt ℝ χ y) (hφ : DifferentiableAt ℝ φ y) :
    diracCoulombHamiltonian M ζ (fun z => (χ z : ℂ) • φ z) y
      = (χ y : ℂ) • diracCoulombHamiltonian M ζ φ y
        + ∑ i, (-I * (partialDeriv i χ y : ℝ)) • ((diracGamma 0 * spatialGamma i) *ᵥ φ y) := by
  have hd : ∀ i, partialDeriv i (fun z => (χ z : ℂ) • φ z) y
      = (χ y : ℂ) • partialDeriv i φ y + ((partialDeriv i χ y : ℝ) : ℂ) • φ y := by
    intro i
    have h1 : HasFDerivAt (fun z => (χ z : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ χ y) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y hχ.hasFDerivAt
    rw [partialDeriv, (h1.fun_smul hφ.hasFDerivAt).fderiv]
    simp [partialDeriv]
  simp only [diracCoulombHamiltonian, hd, smul_add, smul_sub, mulVec_add, Finset.sum_add_distrib,
    Finset.smul_sum, mulVec_smul, smul_smul, smul_comm _ (χ y : ℂ)]
  module

/-- **The weak eigenvalue equation**: let `u` be continuously differentiable with `H u = E u` for
`x ≠ 0`, and `|u|/r` integrable near the nucleus. Then `∫ ⟨H φ, u⟩ = E ∫ ⟨φ, u⟩` for every
continuously differentiable `φ` with compact support on the whole space, and both integrals
converge. -/
theorem weak_eigenfunction {u φ : Space → SpinorIndex → ℂ} (hu : ContDiffOn ℝ 1 u {0}ᶜ)
    (heq : ∀ y, y ≠ 0 → diracCoulombHamiltonian M ζ u y = (E : ℂ) • u y)
    (hloc : ∀ R, IntegrableOn (fun y => ‖u y‖ / radius y) {y | radius y ≤ R})
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y) ∧
      Integrable (fun y => star (φ y) ⬝ᵥ u y) ∧
      ∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y
        = (E : ℂ) * ∫ y, star (φ y) ⬝ᵥ u y := by
  have huc := hu.continuousOn
  -- `φ` and its derivative vanish for `r > R`.
  obtain ⟨R, hR⟩ : ∃ R, ∀ y : Space, R < radius y → φ =ᶠ[𝓝 y] 0 := by
    obtain ⟨ρ, hρ⟩ := hs.isCompact.isBounded.subset_closedBall 0
    refine ⟨√3 * ρ, fun y hy => notMem_tsupport_iff_eventuallyEq.1 fun h => ?_⟩
    have h1 := hρ h
    rw [mem_closedBall_zero_iff] at h1
    have h2 := (radius_le_mul_norm y).trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    exact absurd hy (not_lt.2 h2)
  -- The bounds for `φ` and `H φ`.
  have hdφ : ∀ i, Continuous (partialDeriv i φ) := fun i => continuous_partialDeriv hφ
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hφ.continuous
  have hbdd : ∀ A' : Matrix SpinorIndex SpinorIndex ℂ, ∀ f : Space → SpinorIndex → ℂ,
      Continuous f → HasCompactSupport f → ∃ B, ∀ y, ‖A' *ᵥ f y‖ ≤ B := fun A' f hf hfs =>
    (hfs.comp_left (g := fun v => A' *ᵥ v) (mulVec_zero A')).exists_bound_of_continuous
      ((continuous_const.matrix_mulVec continuous_id).comp hf)
  have hfree : Continuous fun y => (∑ i, (diracGamma 0 * spatialGamma i)
      *ᵥ ((-I) • partialDeriv i φ y)) + (M : ℂ) • (diracGamma 0 *ᵥ φ y) := by
    have h : ∀ (A' : Matrix SpinorIndex SpinorIndex ℂ) (f : Space → SpinorIndex → ℂ),
        Continuous f → Continuous fun y => A' *ᵥ f y := fun A' f hf =>
      (continuous_const (y := A')).matrix_mulVec hf
    exact (continuous_finsetSum _ fun i _ => h _ _ ((hdφ i).const_smul (-I))).add
      ((h _ _ hφ.continuous).const_smul (M : ℂ))
  have hfree0 : ∀ y : Space, R < radius y → (∑ i, (diracGamma 0 * spatialGamma i)
      *ᵥ ((-I) • partialDeriv i φ y)) + (M : ℂ) • (diracGamma 0 *ᵥ φ y) = 0 := by
    intro y hy
    have h1 : ∀ i, partialDeriv i φ y = 0 := fun i => by
      rw [partialDeriv_congr_of_eventuallyEq (hR y hy)]
      exact partialDeriv_const i 0 y
    simp [h1, (hR y hy).self_of_nhds]
  obtain ⟨B, hB⟩ : ∃ B, ∀ y : Space, ‖(∑ i, (diracGamma 0 * spatialGamma i)
      *ᵥ ((-I) • partialDeriv i φ y)) + (M : ℂ) • (diracGamma 0 *ᵥ φ y)‖ ≤ B := by
    refine HasCompactSupport.exists_bound_of_continuous ?_ hfree
    refine HasCompactSupport.of_support_subset_isCompact (K := {y : Space | radius y ≤ R}) ?_
      fun y hy => not_lt.1 fun h => hy (hfree0 y h)
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_radius continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨R, fun y hy => (norm_le_radius y).trans hy⟩)
  have hHb : ∀ y : Space, y ≠ 0 →
      ‖diracCoulombHamiltonian M ζ φ y‖ ≤ (max B 0 * max R 0 + |ζ| * A) / radius y := by
    intro y hy
    have hr := radius_pos hy
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA y)
    by_cases h : radius y ≤ R
    · rw [diracCoulombHamiltonian, add_div]
      refine (norm_sub_le _ _).trans (add_le_add ((hB y).trans ?_) ?_)
      · rw [le_div_iff₀ hr]
        exact mul_le_mul (le_max_left _ _) (h.trans (le_max_left _ _)) hr.le (le_max_right _ _)
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hr,
          div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hA y) (abs_nonneg _)) hr.le
    · have h1 : diracCoulombHamiltonian M ζ φ y = 0 := by
        rw [diracCoulombHamiltonian, hfree0 y (not_le.1 h), (hR y (not_le.1 h)).self_of_nhds,
          Pi.zero_apply, smul_zero, sub_zero]
      rw [h1, norm_zero]
      positivity
  have hH0 : ∀ y : Space, R < radius y → diracCoulombHamiltonian M ζ φ y = 0 := fun y hy => by
    rw [diracCoulombHamiltonian, hfree0 y hy, (hR y hy).self_of_nhds, Pi.zero_apply, smul_zero,
      sub_zero]
  have hHc : ContinuousOn (diracCoulombHamiltonian M ζ φ) {0}ᶜ := by
    have h : ContinuousOn (fun y : Space => ζ / radius y) {0}ᶜ :=
      continuousOn_const.div continuous_radius.continuousOn fun y hy => (radius_pos hy).ne'
    exact hfree.continuousOn.sub (h.smul hφ.continuous.continuousOn)
  have hφb : ∀ y : Space, y ≠ 0 → ‖φ y‖ ≤ A * max R 0 / radius y := by
    intro y hy
    have hr := radius_pos hy
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA y)
    by_cases h : radius y ≤ R
    · rw [le_div_iff₀ hr]
      exact mul_le_mul (hA y) (h.trans (le_max_left _ _)) hr.le hA0
    · rw [(hR y (not_le.1 h)).self_of_nhds, Pi.zero_apply, norm_zero]
      positivity
  have hi1 := integrable_star_dotProduct huc hHc (hloc R) hHb hH0
  have hi2 := integrable_star_dotProduct huc hφ.continuous.continuousOn (hloc R) hφb
    fun y hy => (hR y hy).self_of_nhds
  refine ⟨hi1, hi2, ?_⟩
  -- The equation with the cut-off.
  set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set c : Fin 3 → Space → ℂ := fun i y =>
    star ((diracGamma 0 * spatialGamma i) *ᵥ φ y) ⬝ᵥ u y with hc
  have hci : ∀ i, Integrable fun y => ‖c i y‖ / radius y := by
    intro i
    obtain ⟨D, hD⟩ := hbdd (diracGamma 0 * spatialGamma i) φ hφ.continuous hs
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have hS : MeasurableSet {y : Space | radius y ≤ R} :=
      (isClosed_le continuous_radius continuous_const).measurableSet
    have hm : AEStronglyMeasurable (fun y => ‖c i y‖ / radius y) volume := by
      have h : ContinuousOn (fun y => ‖c i y‖ / radius y) {0}ᶜ := by
        refine ContinuousOn.div (continuous_norm.comp_continuousOn ?_)
          continuous_radius.continuousOn fun y hy => (radius_pos hy).ne'
        exact continuousOn_finsetSum _ fun a _ => (continuous_star.comp_continuousOn
          ((continuous_apply a).comp_continuousOn (((continuous_const.matrix_mulVec
            continuous_id).comp hφ.continuous).continuousOn))).mul
          ((continuous_apply a).comp_continuousOn huc)
      have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
      rwa [restrict_compl_singleton] at h'
    refine (((integrable_indicator_iff hS).2 (hloc R)).const_mul (4 * D)).mono' hm
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (radius_nonneg _))]
    by_cases h : radius y ≤ R
    · rw [indicator_of_mem (show y ∈ {y : Space | radius y ≤ R} from h), ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (radius_nonneg _)
      calc ‖c i y‖ ≤ ∑ a : SpinorIndex,
            ‖star (((diracGamma 0 * spatialGamma i) *ᵥ φ y) a) * u y a‖ := norm_sum_le _ _
        _ ≤ ∑ _a : SpinorIndex, D * ‖u y‖ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul, norm_star]
            exact mul_le_mul ((norm_le_pi_norm _ a).trans (hD y)) (norm_le_pi_norm (u y) a)
              (norm_nonneg _) hD0
        _ = 4 * D * ‖u y‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
    · have h1 : c i y = 0 := by
        simp [hc, (hR y (not_le.1 h)).self_of_nhds]
      rw [h1, norm_zero, zero_div, indicator_of_notMem
        (show y ∉ {y : Space | radius y ≤ R} from h), mul_zero]
  obtain ⟨C, hC0, hC⟩ := exists_abs_partialDeriv_originCutoff_le
  have hcut : ∀ n, ∫ y, ((originCutoff (ε n) y : ℂ)
          * (star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y)
        + ∑ i, I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y)
      = ∫ y, (E : ℂ) * ((originCutoff (ε n) y : ℂ) * (star (φ y) ⬝ᵥ u y)) := by
    intro n
    set χ := originCutoff (ε n) with hχ
    have hχ1 : ContDiff ℝ 1 χ := contDiff_originCutoff (hε0 n)
    set ψ : Space → SpinorIndex → ℂ := fun z => (χ z : ℂ) • φ z with hψ
    have hψ1 : ContDiff ℝ 1 ψ := (Complex.ofRealCLM.contDiff.comp hχ1).smul hφ
    have hψs : HasCompactSupport ψ := hs.mono fun y hy h => hy (by simp [hψ, h])
    have hψ0 : ψ =ᶠ[𝓝 0] 0 := by
      filter_upwards [originCutoff_eventuallyEq_zero (hε0 n)] with z hz
      simp [hψ, hχ, hz]
    have hae1 : ∀ᵐ y : Space, star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y
        = (χ y : ℂ) * (star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y)
          + ∑ i, I * (partialDeriv i χ y : ℝ) * c i y := by
      refine Eventually.of_forall fun y => ?_
      rw [hψ, hamiltonian_originCutoff_smul (hχ1.differentiable one_ne_zero y)
        (hφ.differentiable one_ne_zero y), star_add, add_dotProduct, star_sum, sum_dotProduct,
        star_smul, smul_dotProduct, Complex.star_def, conj_ofReal, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, map_mul, map_neg, conj_I,
        neg_neg, conj_ofReal]
    have hae2 : ∀ᵐ y : Space, star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y
        = (E : ℂ) * ((χ y : ℂ) * (star (φ y) ⬝ᵥ u y)) := by
      filter_upwards [volume.ae_ne (0 : Space)] with y hy
      rw [heq y hy, dotProduct_smul, hψ, star_smul, smul_dotProduct, Complex.star_def,
        conj_ofReal, smul_eq_mul, smul_eq_mul]
    have hχc : ∀ y, ‖(χ y : ℂ)‖ ≤ 1 := fun y => by
      have h1 : 0 ≤ χ y := Real.smoothTransition.nonneg _
      rw [Complex.norm_real, Real.norm_of_nonneg h1]
      exact Real.smoothTransition.le_one _
    have hχm : AEStronglyMeasurable (fun y => (χ y : ℂ)) volume :=
      (continuous_ofReal.comp hχ1.continuous).aestronglyMeasurable
    have hsum : Integrable fun y => ∑ i, I * (partialDeriv i χ y : ℝ) * c i y := by
      refine integrable_finsetSum _ fun i _ => ?_
      have hm : AEStronglyMeasurable (fun y => I * (partialDeriv i χ y : ℝ) * c i y) volume := by
        have h : ContinuousOn (fun y => I * (partialDeriv i χ y : ℝ) * c i y) {0}ᶜ := by
          refine (continuousOn_const.mul (continuous_ofReal.comp
            (continuous_partialDeriv hχ1)).continuousOn).mul ?_
          exact continuousOn_finsetSum _ fun a _ => (continuous_star.comp_continuousOn
            ((continuous_apply a).comp_continuousOn (((continuous_const.matrix_mulVec
              continuous_id).comp hφ.continuous).continuousOn))).mul
            ((continuous_apply a).comp_continuousOn huc)
        have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
        rwa [restrict_compl_singleton] at h'
      refine ((hci i).const_mul C).mono' hm ?_
      filter_upwards [volume.ae_ne (0 : Space)] with y hy
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hC _ (hε0 n) y hy i) (norm_nonneg _)).trans_eq ?_
      ring
    have hI1 : Integrable fun y => star (diracCoulombHamiltonian M ζ ψ y) ⬝ᵥ u y :=
      ((hi1.bdd_mul hχm (Eventually.of_forall hχc)).add hsum).congr
        (hae1.mono fun _ h => h.symm)
    have hI2 : Integrable fun y => star (ψ y) ⬝ᵥ diracCoulombHamiltonian M ζ u y :=
      ((hi2.bdd_mul hχm (Eventually.of_forall hχc)).const_mul (E : ℂ)).congr
        (hae2.mono fun _ h => h.symm)
    rw [← integral_congr_ae hae1, ← integral_congr_ae hae2]
    exact integral_hamiltonian_symm hψ1 hψs hψ0 hu hI1 hI2
  -- The limit `ε → 0`.
  have hlim : ∀ f : Space → ℂ, Integrable f →
      Tendsto (fun n => ∫ y, (originCutoff (ε n) y : ℂ) * f y) atTop (𝓝 (∫ y, f y)) := by
    intro f hf
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖) (fun n => ?_) hf.norm
      (fun n => Eventually.of_forall fun y => ?_) ?_
    · exact (continuous_ofReal.comp (contDiff_originCutoff (hε0 n)).continuous
        ).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · have h1 : 0 ≤ originCutoff (ε n) y := Real.smoothTransition.nonneg _
      have h2 : originCutoff (ε n) y ≤ 1 := Real.smoothTransition.le_one _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
      exact mul_le_of_le_one_left (norm_nonneg _) h2
    · filter_upwards [volume.ae_ne (0 : Space)] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_originCutoff hε0 hεt hy] with n hn
      rw [hn.1, ofReal_one, one_mul]
  have hcomm : ∀ i, Tendsto (fun n => ∫ y, I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y)
      atTop (𝓝 0) ∧ ∀ n, Integrable
        (fun y => I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y) := by
    intro i
    have hm : ∀ n, AEStronglyMeasurable
        (fun y => I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y) volume := by
      intro n
      have h : ContinuousOn (fun y => I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y)
          {0}ᶜ := by
        refine (continuousOn_const.mul (continuous_ofReal.comp
          (continuous_partialDeriv (contDiff_originCutoff (hε0 n)))).continuousOn).mul ?_
        exact continuousOn_finsetSum _ fun a _ => (continuous_star.comp_continuousOn
          ((continuous_apply a).comp_continuousOn (((continuous_const.matrix_mulVec
            continuous_id).comp hφ.continuous).continuousOn))).mul
          ((continuous_apply a).comp_continuousOn huc)
      have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
      rwa [restrict_compl_singleton] at h'
    have hb : ∀ n, ∀ᵐ y : Space, ‖I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y‖
        ≤ C * (‖c i y‖ / radius y) := by
      intro n
      filter_upwards [volume.ae_ne (0 : Space)] with y hy
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right (hC _ (hε0 n) y hy i) (norm_nonneg _)).trans_eq ?_
      ring
    refine ⟨?_, fun n => ((hci i).const_mul C).mono' (hm n) (hb n)⟩
    have h := tendsto_integral_of_dominated_convergence _ (f := fun _ => (0 : ℂ)) hm
      ((hci i).const_mul C) hb (by
        filter_upwards [volume.ae_ne (0 : Space)] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_originCutoff hε0 hεt hy] with n hn
        rw [hn.2 i, ofReal_zero, mul_zero, zero_mul])
    rwa [integral_zero] at h
  have hL : Tendsto (fun n => ∫ y, ((originCutoff (ε n) y : ℂ)
        * (star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y)
        + ∑ i, I * (partialDeriv i (originCutoff (ε n)) y : ℝ) * c i y)) atTop
      (𝓝 (∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ u y)) := by
    have h := (hlim _ hi1).add (tendsto_finsetSum Finset.univ fun i _ => (hcomm i).1)
    rw [Finset.sum_const_zero, add_zero] at h
    refine h.congr fun n => ?_
    rw [integral_add _ (integrable_finsetSum _ fun i _ => (hcomm i).2 n),
      integral_finsetSum _ fun i _ => (hcomm i).2 n]
    refine hi1.bdd_mul (c := 1) (continuous_ofReal.comp
      (contDiff_originCutoff (hε0 n)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have h1 : 0 ≤ originCutoff (ε n) y := Real.smoothTransition.nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg h1]
    exact Real.smoothTransition.le_one _
  have hR' := (hlim _ hi2).const_mul (E : ℂ)
  exact tendsto_nhds_unique (hL.congr fun n => (hcut n).trans (integral_const_mul _ _)) hR'

end PhysicsMath.ParticlePhysics.DiracEquation
