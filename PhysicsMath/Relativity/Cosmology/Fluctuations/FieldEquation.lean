module

public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SpacetimeOperators
public import PhysicsMath.Relativity.Cosmology.Fluctuations.ConformalMetric
public import PhysicsMath.Relativity.Cosmology.Inflation.ScalarField

/-!
# The equation of a free scalar field in an expanding universe

A real scalar field `φ` in the metric `a(η)² diag(1, -1, -1, -1)` with the action

`S = ∫ √|det g| (½ g^cd ∂_c φ ∂_d φ - ½ μ(η) φ²) d⁴x = ∫ (½ a² (φ'² - |∇φ|²) - ½ a⁴ μ φ²)`.

The function `μ` is the square of a mass which may depend on the time: `μ = m²` for a free field
of mass `m`, and `μ = m² - ξ R` for a coupling `½ ξ R φ²` to the curvature (`ModeEquation.lean`,
`CurvatureCoupling.lean`). Units `ħ = c = 1`.

## Inputs
The action of a free field in a given spacetime. The expansion is given: the reaction of the field
on the metric is neglected, which is an approximation. For this action the results are exact.

## Main definitions
- `fieldLagrangian`, `fieldActionChange`
- `fieldOperator`: `E(φ) = (a² φ')' - a² Δφ + a⁴ μ φ`

## Main results
- `volumeDensity_mul_scalarLagrangian`: `√|det g| ℒ = ½ a² (φ'² - |∇φ|²) - ½ a⁴ μ φ²`
- `hasDerivAt_fieldActionChange`: the first variation is `-∫ ψ E(φ)`
- `isStationaryField_iff`: the action is stationary exactly if `E(φ) = 0`
- `fieldOperator_eq_zero_iff`: `E(φ) = 0 ↔ φ'' + 2 ℋ φ' - Δφ + a² μ φ = 0`
- `fieldOperator_homogeneous_iff`: a homogeneous field solves `f̈ + 3 H ḟ + m² f = 0` in cosmic
  time, the equation of `scalarField_equation`

## Not covered
Interacting fields, the reaction of the field on the expansion.

## References
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (μ : ℝ → ℝ)

/-- The Lagrangian density `√|det g| (½ g^cd ∂_c φ ∂_d φ - ½ μ φ²)` of a scalar field. -/
noncomputable def fieldLagrangian (φ : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (conformalMetric a).volumeDensity y
    * scalarLagrangian (conformalMetric a) (fun s => μ (y 0) * s ^ 2 / 2) φ y

/-- The change `S[φ + ε ψ] - S[φ]` of the action of a scalar field. -/
noncomputable def fieldActionChange (φ ψ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  ∫ y, (fieldLagrangian a μ (fun z => φ z + ε * ψ z) y - fieldLagrangian a μ φ y)

/-- The action is **stationary** in the field: its derivative vanishes for every smooth variation
with compact support in the domain of the metric. -/
def IsStationaryField (φ : (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ ψ : (Fin 4 → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ conformalDomain a →
    HasDerivAt (fieldActionChange a μ φ ψ) 0 0

/-- The field operator `E(φ) = (a² φ')' - a² Δφ + a⁴ μ φ`. -/
noncomputable def fieldOperator (φ : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  partialDeriv 0 (fun z => a.toFun (z 0) ^ 2 * partialDeriv 0 φ z) y
    - a.toFun (y 0) ^ 2 * spatialLaplacian (n := 3) φ y
    + a.toFun (y 0) ^ 4 * μ (y 0) * φ y

variable {a μ} {φ ψ : (Fin 4 → ℝ) → ℝ} {y : Fin 4 → ℝ}

/-- **The action in conformal time**: `√|det g| ℒ = ½ a² (φ'² - |∇φ|²) - ½ a⁴ μ φ²`. -/
theorem volumeDensity_mul_scalarLagrangian (hy : y ∈ conformalDomain a) :
    fieldLagrangian a μ φ y
      = a.toFun (y 0) ^ 2 * (partialDeriv 0 φ y ^ 2 - ∑ i : Fin 3, partialDeriv i.succ φ y ^ 2) / 2
        - a.toFun (y 0) ^ 4 * μ (y 0) * φ y ^ 2 / 2 := by
  have hinv : (conformalMetric a).inverse y
      = Matrix.diagonal fun i => (conformalDiagonal a i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have h0 := a.ne_zero hy
  rw [fieldLagrangian, volumeDensity_conformalMetric, scalarLagrangian, hinv]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ (n := 3), conformalDiagonal,
    ↓reduceIte, Fin.succ_ne_zero]
  simp only [Fin.sum_univ_three]
  field_simp
  ring

/-- The part of the change of the Lagrangian density that is linear in the variation. -/
private noncomputable def linearPart (a : ScaleFactor) (μ : ℝ → ℝ) (φ ψ : (Fin 4 → ℝ) → ℝ)
    (y : Fin 4 → ℝ) : ℝ :=
  a.toFun (y 0) ^ 2 * (partialDeriv 0 φ y * partialDeriv 0 ψ y
      - ∑ i : Fin 3, partialDeriv i.succ φ y * partialDeriv i.succ ψ y)
    - a.toFun (y 0) ^ 4 * μ (y 0) * φ y * ψ y

private noncomputable def quadraticPart (a : ScaleFactor) (μ : ℝ → ℝ) (ψ : (Fin 4 → ℝ) → ℝ)
    (y : Fin 4 → ℝ) : ℝ :=
  a.toFun (y 0) ^ 2 * (partialDeriv 0 ψ y ^ 2 - ∑ i : Fin 3, partialDeriv i.succ ψ y ^ 2) / 2
    - a.toFun (y 0) ^ 4 * μ (y 0) * ψ y ^ 2 / 2

private theorem smooth_at (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a)) (hy : y ∈ conformalDomain a) :
    ContDiffAt ℝ ∞ φ y :=
  hφ.contDiffAt ((isOpen_conformalDomain a).mem_nhds hy)

private theorem smooth_partial (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (partialDeriv i φ) (conformalDomain a) := fun _ hy =>
  (((smooth_at hφ hy).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).contDiffWithinAt

private theorem eventuallyEq_zero_of_notMem (hy : y ∉ tsupport ψ) : ψ =ᶠ[𝓝 y] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 hy

private theorem partialDeriv_zero_of_notMem (hy : y ∉ tsupport ψ) (i : Fin 4) :
    partialDeriv i ψ y = 0 := by
  have h : ψ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := eventuallyEq_zero_of_notMem hy
  rw [partialDeriv, h.fderiv_eq, fderiv_fun_const]
  rfl

private theorem fieldLagrangian_change (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ ⊆ conformalDomain a) (ε : ℝ) (y : Fin 4 → ℝ) :
    fieldLagrangian a μ (fun z => φ z + ε * ψ z) y - fieldLagrangian a μ φ y
      = ε * linearPart a μ φ ψ y + ε ^ 2 * quadraticPart a μ ψ y := by
  by_cases hy : y ∈ tsupport ψ
  · have hd := hsupp hy
    have hφd : DifferentiableAt ℝ φ y := (smooth_at hφ hd).differentiableAt (by simp)
    have hψd : DifferentiableAt ℝ ψ y := hψ.differentiable (by simp) y
    have hp : ∀ i, partialDeriv i (fun z => φ z + ε * ψ z) y
        = partialDeriv i φ y + ε * partialDeriv i ψ y := fun i => by
      rw [partialDeriv_add hφd (hψd.const_mul ε), partialDeriv_const_mul ε hψd]
    simp only [volumeDensity_mul_scalarLagrangian hd, hp, linearPart, quadraticPart,
      Fin.sum_univ_three]
    ring
  · have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hp := partialDeriv_zero_of_notMem hy
    have he : (fun z => φ z + ε * ψ z) =ᶠ[𝓝 y] φ := by
      filter_upwards [eventuallyEq_zero_of_notMem hy] with z hz
      rw [hz, Pi.zero_apply, mul_zero, add_zero]
    have hL : fieldLagrangian a μ (fun z => φ z + ε * ψ z) y = fieldLagrangian a μ φ y := by
      have hpd : (fun i => partialDeriv i (fun z => φ z + ε * ψ z) y)
          = fun i => partialDeriv i φ y := funext fun i => partialDeriv_congr he
      simp only [fieldLagrangian, scalarLagrangian, hpd, he.self_of_nhds]
    rw [hL, sub_self]
    simp [linearPart, quadraticPart, h0, hp]

/-- A function that is continuous on the domain and vanishes outside the support of `ψ` is
integrable. -/
private theorem integrable_of_support {F : (Fin 4 → ℝ) → ℝ}
    (hF : ContinuousOn F (conformalDomain a))
    (h0 : ∀ y ∉ tsupport ψ, F y = 0) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ conformalDomain a) : Integrable F := by
  have hsub : tsupport F ⊆ tsupport ψ :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (h0 y h)) (isClosed_tsupport ψ)
  exact (hF.continuous_of_tsupport_subset (isOpen_conformalDomain a)
    (hsub.trans hsupp)).integrable_of_hasCompactSupport
    (hc.isCompact.of_isClosed_subset (isClosed_tsupport F) hsub)

private theorem continuousOn_coefficient (hμ : ContinuousOn μ a.times) :
    ContinuousOn (fun y : Fin 4 → ℝ => a.toFun (y 0)) (conformalDomain a) ∧
      ContinuousOn (fun y : Fin 4 → ℝ => μ (y 0)) (conformalDomain a) :=
  ⟨(contDiffOn_scaleFactor_time a).continuousOn,
    hμ.comp (continuous_apply 0).continuousOn fun _ hy => hy⟩

/-- `∫ (∂_i ψ) F = -∫ ψ ∂_i F` for `F` that is smooth on the domain. -/
private theorem integral_partialDeriv_mul_eq {F : (Fin 4 → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F (conformalDomain a)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ conformalDomain a) (i : Fin 4) :
    Integrable (fun y => partialDeriv i ψ y * F y) ∧
      Integrable (fun y => ψ y * partialDeriv i F y) ∧
      ∫ y, partialDeriv i ψ y * F y = -∫ y, ψ y * partialDeriv i F y := by
  have h1 : Integrable fun y => partialDeriv i ψ y * F y :=
    integrable_of_support
      (((contDiff_partialDeriv (n := 0) (hψ.of_le (by simp))).continuous.continuousOn).mul
        hF.continuousOn)
      (fun y hy => by rw [partialDeriv_zero_of_notMem hy, zero_mul]) hc hsupp
  have h2 : Integrable fun y => ψ y * partialDeriv i F y :=
    integrable_of_support (hψ.continuous.continuousOn.mul (smooth_partial hF i).continuousOn)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]) hc hsupp
  refine ⟨h1, h2, ?_⟩
  have hsm : ContDiff ℝ 1 fun y => ψ y * F y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · exact ((hψ.of_le (by simp)).contDiffAt).mul ((smooth_at hF (hsupp hy)).of_le (by simp))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventuallyEq_zero_of_notMem hy] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  have htot := integral_partialDeriv_eq_zero hsm hc.mul_right i
  have hpt : ∀ y, partialDeriv i (fun z => ψ z * F z) y
      = partialDeriv i ψ y * F y + ψ y * partialDeriv i F y := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hψd : DifferentiableAt ℝ ψ y := hψ.differentiable (by simp) y
      have hFd : DifferentiableAt ℝ F y := (smooth_at hF (hsupp hy)).differentiableAt (by simp)
      exact partialDeriv_mul hψd hFd
    · have h : y ∉ tsupport fun z => ψ z * F z := fun h => hy (tsupport_mul_subset_left h)
      rw [partialDeriv_zero_of_notMem h, partialDeriv_zero_of_notMem hy,
        image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul, add_zero]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add h1 h2] at htot
  exact eq_neg_of_add_eq_zero_left htot

private theorem contDiffOn_fieldOperator_left (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a)) :
    ContDiffOn ℝ ∞ (fun z => a.toFun (z 0) ^ 2 * partialDeriv 0 φ z) (conformalDomain a) :=
  ((contDiffOn_scaleFactor_time a).pow 2).mul (smooth_partial hφ 0)

/-- The field operator of a smooth field is continuous on the domain. -/
theorem continuousOn_fieldOperator (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hμ : ContinuousOn μ a.times) : ContinuousOn (fieldOperator a μ φ) (conformalDomain a) := by
  obtain ⟨ha, hm⟩ := continuousOn_coefficient hμ
  refine (((smooth_partial (contDiffOn_fieldOperator_left hφ) 0).continuousOn).sub
    ((ha.pow 2).mul ?_)).add (((ha.pow 4).mul hm).mul hφ.continuousOn)
  exact continuousOn_finsetSum _ fun i _ =>
    (smooth_partial (smooth_partial hφ i.succ) i.succ).continuousOn

private theorem integral_linearPart (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hμ : ContinuousOn μ a.times) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ conformalDomain a) :
    Integrable (linearPart a μ φ ψ) ∧
      ∫ y, linearPart a μ φ ψ y = -∫ y, ψ y * fieldOperator a μ φ y := by
  obtain ⟨ha, hm⟩ := continuousOn_coefficient hμ
  set F0 : (Fin 4 → ℝ) → ℝ := fun z => a.toFun (z 0) ^ 2 * partialDeriv 0 φ z with hF0
  set F : Fin 3 → (Fin 4 → ℝ) → ℝ :=
    fun i z => a.toFun (z 0) ^ 2 * partialDeriv i.succ φ z with hF
  set M : (Fin 4 → ℝ) → ℝ := fun z => a.toFun (z 0) ^ 4 * μ (z 0) * φ z * ψ z with hM
  have s0 := contDiffOn_fieldOperator_left hφ
  have s : ∀ i, ContDiffOn ℝ ∞ (F i) (conformalDomain a) := fun i =>
    ((contDiffOn_scaleFactor_time a).pow 2).mul (smooth_partial hφ i.succ)
  have i0 := integral_partialDeriv_mul_eq s0 hψ hc hsupp 0
  have i1 := fun i : Fin 3 => integral_partialDeriv_mul_eq (s i) hψ hc hsupp i.succ
  have iM : Integrable M := integrable_of_support
    ((((ha.pow 4).mul hm).mul hφ.continuousOn).mul hψ.continuous.continuousOn)
    (fun y hy => by rw [hM]; simp [image_eq_zero_of_notMem_tsupport hy]) hc hsupp
  have hsum : Integrable fun y => ∑ i : Fin 3, partialDeriv i.succ ψ y * F i y :=
    integrable_finsetSum _ fun i _ => (i1 i).1
  have hL : linearPart a μ φ ψ = fun y => partialDeriv 0 ψ y * F0 y
      - (∑ i : Fin 3, partialDeriv i.succ ψ y * F i y) - M y := by
    funext y
    simp only [linearPart, hF0, hF, hM, Fin.sum_univ_three]
    ring
  have hE : ∀ y, ψ y * fieldOperator a μ φ y = ψ y * partialDeriv 0 F0 y
      - (∑ i : Fin 3, ψ y * partialDeriv i.succ (F i) y) + M y := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hd := hsupp hy
      have hsp : ∀ i : Fin 3, partialDeriv i.succ (F i) y
          = a.toFun (y 0) ^ 2 * partialDeriv i.succ (partialDeriv i.succ φ) y := by
        intro i
        have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y :=
          ((smooth_at (contDiffOn_scaleFactor_time a) hd).differentiableAt (by simp)).pow 2
        have h2 : DifferentiableAt ℝ (partialDeriv i.succ φ) y :=
          (smooth_at (smooth_partial hφ i.succ) hd).differentiableAt (by simp)
        have h3 : partialDeriv i.succ (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y = 0 := by
          rw [partialDeriv_coord (F := fun t => a.toFun t ^ 2) ((a.hasDerivAt hd).pow 2),
            ite_eq_right (Fin.succ_ne_zero i)]
        have h4 : partialDeriv i.succ (F i) y
            = partialDeriv i.succ (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y
                * partialDeriv i.succ φ y
              + a.toFun (y 0) ^ 2 * partialDeriv i.succ (partialDeriv i.succ φ) y := by
          exact partialDeriv_mul h1 h2
        rw [h4, h3, zero_mul, zero_add]
      simp only [fieldOperator, spatialLaplacian, hsp, Fin.sum_univ_three, ← hF0, hM]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hy, hM]
  have hsum' : Integrable fun y => ∑ i : Fin 3, ψ y * partialDeriv i.succ (F i) y :=
    integrable_finsetSum _ fun i _ => (i1 i).2.1
  have i01 : Integrable fun y => partialDeriv 0 ψ y * F0 y
      - ∑ i : Fin 3, partialDeriv i.succ ψ y * F i y := i0.1.sub hsum
  have i02 : Integrable fun y => ψ y * partialDeriv 0 F0 y
      - ∑ i : Fin 3, ψ y * partialDeriv i.succ (F i) y := i0.2.1.sub hsum'
  refine ⟨hL ▸ i01.sub iM, ?_⟩
  rw [hL, integral_sub i01 iM, integral_sub i0.1 hsum,
    integral_finsetSum _ fun i _ => (i1 i).1, integral_congr_ae (Eventually.of_forall hE),
    integral_add i02 iM, integral_sub i0.2.1 hsum',
    integral_finsetSum _ fun i _ => (i1 i).2.1, i0.2.2,
    Finset.sum_congr rfl fun i _ => (i1 i).2.2, Finset.sum_neg_distrib]
  ring

/-- **The first variation of the action** of a scalar field is `-∫ ψ E(φ)`. -/
theorem hasDerivAt_fieldActionChange (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hμ : ContinuousOn μ a.times) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ conformalDomain a) :
    HasDerivAt (fieldActionChange a μ φ ψ) (-∫ y, ψ y * fieldOperator a μ φ y) 0 := by
  obtain ⟨ha, hm⟩ := continuousOn_coefficient hμ
  obtain ⟨hL, hI⟩ := integral_linearPart hφ hμ hψ hc hsupp
  have hd : ∀ i : Fin 4, ContinuousOn (partialDeriv i ψ) (conformalDomain a) := fun i =>
    (contDiff_partialDeriv (n := 0) (hψ.of_le (by simp))).continuous.continuousOn
  have hQ : Integrable (quadraticPart a μ ψ) := by
    refine integrable_of_support ?_ (fun y hy => ?_) hc hsupp
    · refine (((ha.pow 2).mul (((hd 0).pow 2).sub
        (continuousOn_finsetSum _ fun i _ => (hd i.succ).pow 2))).div_const 2).sub
        ((((ha.pow 4).mul hm).mul (hψ.continuous.continuousOn.pow 2)).div_const 2)
    · simp [quadraticPart, partialDeriv_zero_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]
  have h : fieldActionChange a μ φ ψ = fun ε =>
      ε * (∫ y, linearPart a μ φ ψ y) + ε ^ 2 * ∫ y, quadraticPart a μ ψ y := by
    funext ε
    rw [fieldActionChange, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hL.const_mul _) (hQ.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall (fieldLagrangian_change hφ hψ hsupp ε))
  rw [h, ← hI]
  refine (((hasDerivAt_id (0 : ℝ)).mul_const _).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
  simp

/-- **The action of a scalar field is stationary exactly if `E(φ) = 0`.** -/
theorem isStationaryField_iff (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hμ : ContinuousOn μ a.times) :
    IsStationaryField a μ φ ↔ ∀ y ∈ conformalDomain a, fieldOperator a μ φ y = 0 := by
  have hcont := continuousOn_fieldOperator hφ hμ
  constructor
  · intro h
    have hae : ∀ᵐ y, y ∈ conformalDomain a → fieldOperator a μ φ y = 0 := by
      refine (isOpen_conformalDomain a).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hcont.locallyIntegrableOn (isOpen_conformalDomain a).measurableSet)
        fun ψ hψ hc hsupp => ?_
      have h1 := hasDerivAt_fieldActionChange hφ hμ hψ hc hsupp
      have := h1.unique (h ψ hψ hc hsupp)
      simpa only [smul_eq_mul, neg_eq_zero] using this
    exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' (isOpen_conformalDomain a).measurableSet).2
      hae) (isOpen_conformalDomain a) hcont continuousOn_const
  · intro h ψ hψ hc hsupp
    refine (hasDerivAt_fieldActionChange hφ hμ hψ hc hsupp).congr_deriv ?_
    rw [neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport ψ
    · simp [h y (hsupp hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]

/-- `E(φ) = a² (φ'' + 2 ℋ φ' - Δφ + a² μ φ)`. -/
theorem fieldOperator_eq (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hy : y ∈ conformalDomain a) :
    fieldOperator a μ φ y = a.toFun (y 0) ^ 2
      * (partialDeriv 0 (partialDeriv 0 φ) y
        + 2 * hubbleRate a (y 0) * partialDeriv 0 φ y - spatialLaplacian (n := 3) φ y
        + a.toFun (y 0) ^ 2 * μ (y 0) * φ y) := by
  have h1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y :=
    ((smooth_at (contDiffOn_scaleFactor_time a) hy).differentiableAt (by simp)).pow 2
  have h2 : DifferentiableAt ℝ (partialDeriv 0 φ) y :=
    (smooth_at (smooth_partial hφ 0) hy).differentiableAt (by simp)
  have h3 : partialDeriv 0 (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y
      = 2 * a.toFun (y 0) * deriv a.toFun (y 0) := by
    rw [partialDeriv_coord (F := fun t => a.toFun t ^ 2) ((a.hasDerivAt hy).pow 2),
      ite_eq_left rfl]
    push_cast
    ring
  have h4 : partialDeriv 0 (fun z => a.toFun (z 0) ^ 2 * partialDeriv 0 φ z) y
      = partialDeriv 0 (fun z : Fin 4 → ℝ => a.toFun (z 0) ^ 2) y * partialDeriv 0 φ y
        + a.toFun (y 0) ^ 2 * partialDeriv 0 (partialDeriv 0 φ) y :=
    partialDeriv_mul h1 h2
  have h0 := a.ne_zero hy
  rw [fieldOperator, h4, h3, hubbleRate]
  field_simp
  ring

/-- **The field equation** `φ'' + 2 ℋ φ' - Δφ + a² μ φ = 0`. -/
theorem fieldOperator_eq_zero_iff (hφ : ContDiffOn ℝ ∞ φ (conformalDomain a))
    (hy : y ∈ conformalDomain a) :
    fieldOperator a μ φ y = 0 ↔
      partialDeriv 0 (partialDeriv 0 φ) y + 2 * hubbleRate a (y 0) * partialDeriv 0 φ y
        - spatialLaplacian (n := 3) φ y + a.toFun (y 0) ^ 2 * μ (y 0) * φ y = 0 := by
  rw [fieldOperator_eq hφ hy, mul_eq_zero, or_iff_right (pow_ne_zero 2 (a.ne_zero hy))]

/-- A function of the time alone has the partial derivative `f'` in the time and none in space. -/
private theorem partialDeriv_time {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f t) (hy : y 0 ∈ s) (i : Fin 4) :
    partialDeriv i (fun z : Fin 4 → ℝ => f (z 0)) y = if i = 0 then deriv f (y 0) else 0 :=
  partialDeriv_coord (hf _ hy).hasDerivAt i

/-- **A homogeneous field** of mass `m` obeys `f̈ + 3 H ḟ + m² f = 0` in cosmic time
`x⁰ = τ(η)`, `dτ/dη = a`, where `a(η) = b(τ(η))`: the equation of `scalarField_equation` with
`V = m² f²/2`. -/
theorem fieldOperator_homogeneous_iff {b : ScaleFactor} {τ f : ℝ → ℝ} {m : ℝ}
    (hτ : ∀ s ∈ a.times, HasDerivAt τ (a.toFun s) s) (hb : ∀ s ∈ a.times, τ s ∈ b.times)
    (hab : ∀ s ∈ a.times, a.toFun s = b.toFun (τ s)) (hf : ContDiffOn ℝ ∞ f b.times)
    (hy : y ∈ conformalDomain a) :
    fieldOperator a (fun _ => m ^ 2) (fun z => f (τ (z 0))) y = 0 ↔
      deriv (deriv f) (τ (y 0)) + 3 * hubbleRate b (τ (y 0)) * deriv f (τ (y 0))
        + m ^ 2 * f (τ (y 0)) = 0 := by
  have hτs : ContDiffOn ℝ ∞ τ a.times := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen a.isOpen_times).2
      ⟨fun s hs => (hτ s hs).differentiableAt.differentiableWithinAt, ?_⟩
    exact a.smooth.congr fun s hs => (hτ s hs).deriv
  have hu : ContDiffOn ℝ ∞ (f ∘ τ) a.times := hf.comp hτs hb
  have hud : ∀ s ∈ a.times, DifferentiableAt ℝ (f ∘ τ) s := fun s hs =>
    (hu.contDiffAt (a.isOpen_times.mem_nhds hs)).differentiableAt (by simp)
  have hud' : ∀ s ∈ a.times, DifferentiableAt ℝ (deriv (f ∘ τ)) s := fun s hs =>
    ((hu.deriv_of_isOpen (m := ∞) a.isOpen_times (by simp)).contDiffAt
      (a.isOpen_times.mem_nhds hs)).differentiableAt (by simp)
  have hφ : ContDiffOn ℝ ∞ (fun z : Fin 4 → ℝ => f (τ (z 0))) (conformalDomain a) :=
    hu.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffOn fun _ hz => hz
  have p1 : ∀ z ∈ conformalDomain a, ∀ i, partialDeriv i (fun w => f (τ (w 0))) z
      = if i = 0 then deriv (f ∘ τ) (z 0) else 0 := fun z hz i =>
    partialDeriv_time (f := f ∘ τ) hud hz i
  have p2 : ∀ i, partialDeriv i (partialDeriv i fun w => f (τ (w 0))) y
      = if i = 0 then deriv (deriv (f ∘ τ)) (y 0) else 0 := by
    intro i
    have h : partialDeriv i (fun w => f (τ (w 0)))
        =ᶠ[𝓝 y] fun z => if i = 0 then deriv (f ∘ τ) (z 0) else 0 :=
      Filter.eventuallyEq_of_mem ((isOpen_conformalDomain a).mem_nhds hy) fun z hz => p1 z hz i
    rw [partialDeriv_congr h]
    split
    · next hi =>
      rw [partialDeriv_time hud' hy, ite_eq_left hi]
    · exact partialDeriv_const _ _ _
  have hL : spatialLaplacian (n := 3) (fun w => f (τ (w 0))) y = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [p2, ite_eq_right (Fin.succ_ne_zero i)]
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hc := conformalEquation_of_cosmicTime hτ hb hab (hf.of_le h2) hy
  rw [fieldOperator_eq_zero_iff hφ hy, p2, p1 y hy, hL, ite_eq_left rfl, ite_eq_left rfl,
    sub_zero, hc, show f (τ (y 0)) = (f ∘ τ) (y 0) from rfl, Function.comp_apply,
    mul_assoc (a.toFun (y 0) ^ 2) (m ^ 2), ← mul_add, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (a.ne_zero hy))]

end PhysicsMath.Relativity.Cosmology
