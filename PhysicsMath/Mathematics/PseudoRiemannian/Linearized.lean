module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Curvature

/-!
# Curvature to first order around a constant metric

For a constant symmetric invertible matrix `η`, of any signature and in any dimension, and a smooth
field `h` of symmetric matrices on an open set, `η + ε h` is a metric where it is invertible. The
derivatives of its curvature at `ε = 0` are linear in the second derivatives of `h`. Pure geometry;
no physical assumption is used.

## Conventions
`H a b = ∂_a ∂_b h`, so `H a b c d = ∂_a ∂_b h_cd`. The linearized tensors are algebraic functions
of `H`; the signs are those of `Curvature.lean` and `Ricci.lean`.

## Main definitions
- `linRiemannLower H`:
  `R_abcd = ½ (∂_b ∂_c h_ad + ∂_a ∂_d h_bc - ∂_a ∂_c h_bd - ∂_b ∂_d h_ac)`
- `linRiemann η H`, `linRicci η H`, `linScalar η H`, `linEinstein η H`
- `FlatPerturbation`, `FlatPerturbation.metric ε`: the metric `η + ε h`

## Main results
- `FlatPerturbation.hasEntryDerivAt_riemann`, `hasDerivAt_riemannLower`,
  `hasEntryDerivAt_ricci`, `hasDerivAt_scalarCurvature`, `hasEntryDerivAt_einstein`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §92, §107
- R. M. Wald, *General Relativity*, §4.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

variable {n : ℕ}

/-! ### The linearized tensors as functions of the second derivatives -/

/-- The linearized Riemann tensor with all indices down,
`R_abcd = ½ (H_bcad + H_adbc - H_acbd - H_bdac)`, where `H_abcd = ∂_a ∂_b h_cd`. -/
noncomputable def linRiemannLower (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a b c d : Fin n) : ℝ :=
  (H b c a d + H a d b c - H a c b d - H b d a c) / 2

/-- The linearized Riemann tensor `R^a_{bcd} = η^ae R_ebcd`, as a matrix in `(a, b)`. -/
noncomputable def linRiemann (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (c d : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  η⁻¹ * Matrix.of fun a b => linRiemannLower H a b c d

/-- The linearized Ricci tensor `R_bd = R^a_{bad}`. -/
noncomputable def linRicci (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun b d => ∑ a, linRiemann η H a d a b

/-- The linearized scalar curvature `η^ab R_ba`. -/
noncomputable def linScalar (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) : ℝ := (η⁻¹ * linRicci η H).trace

/-- The linearized Einstein tensor `R_ab - R η_ab / 2`. -/
noncomputable def linEinstein (η : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  linRicci η H - (linScalar η H / 2) • η

/-- The second derivatives `∂_a ∂_b h` of a matrix field. -/
noncomputable def secondDeriv (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv a (matrixDeriv b h) x

theorem secondDeriv_apply (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a b c d : Fin n) :
    secondDeriv h x a b c d = partialDeriv a (partialDeriv b fun y => h y c d) x := rfl

/-! ### Metrics close to a constant one -/

/-- A smooth symmetric perturbation `h` of a constant metric `η` on an open set. -/
structure FlatPerturbation (n : ℕ) where
  /-- The constant metric `η_ab`. -/
  background : Matrix (Fin n) (Fin n) ℝ
  background_isSymm : background.IsSymm
  background_det_ne_zero : background.det ≠ 0
  /-- The open set on which the perturbation is defined. -/
  domain : Set (Fin n → ℝ)
  isOpen_domain : IsOpen domain
  /-- The components `h_ab(x)`. Their values outside `domain` have no meaning. -/
  toFun : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  smooth : ∀ x ∈ domain, SmoothMatrixAt toFun x
  isSymm : ∀ x ∈ domain, (toFun x).IsSymm

namespace FlatPerturbation

variable (p : FlatPerturbation n) {x : Fin n → ℝ}

/-- The metric `η + ε h`, on the part of the domain where it is invertible. -/
noncomputable def metric (ε : ℝ) : ChartMetric n where
  domain := p.domain ∩ (fun x => (p.background + ε • p.toFun x).det) ⁻¹' {0}ᶜ
  isOpen_domain := by
    refine ContinuousOn.isOpen_inter_preimage (fun x hx => ?_) p.isOpen_domain
      isOpen_compl_singleton
    refine (contDiffAt_det fun a b => ?_).continuousAt.continuousWithinAt
    exact contDiffAt_const.add (contDiffAt_const.mul (p.smooth x hx a b))
  toFun x := p.background + ε • p.toFun x
  isSymm x hx := p.background_isSymm.add ((p.isSymm x hx.1).smul ε)
  det_ne_zero x hx := hx.2
  smooth x hx a b := contDiffAt_const.add (contDiffAt_const.mul (p.smooth x hx.1 a b))

theorem metric_toFun (ε : ℝ) :
    (p.metric ε).toFun = fun x => p.background + ε • p.toFun x := rfl

theorem mem_metric_domain {ε : ℝ} :
    x ∈ (p.metric ε).domain ↔ x ∈ p.domain ∧ (p.background + ε • p.toFun x).det ≠ 0 := Iff.rfl

theorem mem_metric_zero_domain (hx : x ∈ p.domain) : x ∈ (p.metric 0).domain :=
  ⟨hx, by simpa using p.background_det_ne_zero⟩

private theorem continuousAt_det (x : Fin n → ℝ) :
    ContinuousAt (fun ε : ℝ => (p.background + ε • p.toFun x).det) 0 := by
  have h : Continuous (fun ε : ℝ => p.background + ε • p.toFun x) := by fun_prop
  exact h.matrix_det.continuousAt

/-- At a point of the domain, `η + ε h` is a metric for all small `ε`. -/
theorem eventually_mem_domain (hx : x ∈ p.domain) :
    ∀ᶠ ε : ℝ in 𝓝 0, x ∈ (p.metric ε).domain :=
  ((p.continuousAt_det x).eventually_ne
    (by simpa using p.background_det_ne_zero)).mono fun _ h => ⟨hx, h⟩

/-! ### The unperturbed metric -/

private theorem metric_zero_toFun : (p.metric 0).toFun = fun _ => p.background := by
  funext y
  simp [metric_toFun]

theorem christoffel_metric_zero (y : Fin n → ℝ) (c : Fin n) :
    (p.metric 0).christoffel y c = 0 := by
  have h : (p.metric 0).christoffelLower y c = 0 := by
    ext a b
    simp [ChartMetric.christoffelLower, metric_zero_toFun]
  rw [ChartMetric.christoffel, h, Matrix.mul_zero]

theorem inverse_metric_zero (y : Fin n → ℝ) : (p.metric 0).inverse y = p.background⁻¹ := by
  simp [ChartMetric.inverse, metric_zero_toFun]

theorem riemann_metric_zero (x : Fin n → ℝ) (c d : Fin n) : (p.metric 0).riemann x c d = 0 := by
  simp [ChartMetric.riemann, christoffel_metric_zero]

theorem ricci_metric_zero (x : Fin n → ℝ) : (p.metric 0).ricci x = 0 := by
  ext a b
  simp [ChartMetric.ricci, riemann_metric_zero]

theorem scalarCurvature_metric_zero (x : Fin n → ℝ) : (p.metric 0).scalarCurvature x = 0 := by
  simp [ChartMetric.scalarCurvature, ricci_metric_zero]

theorem einstein_metric_zero (x : Fin n → ℝ) : (p.metric 0).einstein x = 0 := by
  simp [ChartMetric.einstein, ricci_metric_zero, scalarCurvature_metric_zero]

/-! ### Derivatives of the second derivatives -/

theorem smooth_at (hx : x ∈ p.domain) : SmoothMatrixAt p.toFun x := p.smooth x hx

private theorem differentiableAt_matrixDeriv (hx : x ∈ p.domain) (a c d : Fin n) :
    DifferentiableAt ℝ (partialDeriv a fun y => p.toFun y c d) x :=
  differentiableAt_of_smooth (contDiffAt_partialDeriv (p.smooth x hx c d))

/-- `∂_a ∂_b h = ∂_b ∂_a h`. -/
theorem secondDeriv_comm (hx : x ∈ p.domain) (a b : Fin n) :
    secondDeriv p.toFun x a b = secondDeriv p.toFun x b a :=
  matrixDeriv_comm (p.smooth x hx) a b

/-- `∂_a ∂_b h_cd = ∂_a ∂_b h_dc`. -/
theorem secondDeriv_apply_comm (hx : x ∈ p.domain) (a b c d : Fin n) :
    secondDeriv p.toFun x a b c d = secondDeriv p.toFun x a b d c := by
  have h : ∀ y ∈ p.domain, partialDeriv b (fun z => p.toFun z c d) y
      = partialDeriv b (fun z => p.toFun z d c) y := fun y hy => by
    refine partialDeriv_congr ?_
    filter_upwards [p.isOpen_domain.mem_nhds hy] with z hz
    exact (p.isSymm z hz).apply d c
  rw [secondDeriv_apply, secondDeriv_apply]
  exact partialDeriv_congr (Filter.eventually_of_mem (p.isOpen_domain.mem_nhds hx) h)

/-! ### The derivative of the curvature -/

/-- `½ (∂_c h_ab + ∂_b h_ac - ∂_a h_cb)`, the linearized `Γ_{a,cb}`. -/
private noncomputable def lowerSymbols (y : Fin n → ℝ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (matrixDeriv c p.toFun y a b + matrixDeriv b p.toFun y a c
    - matrixDeriv a p.toFun y c b) / 2

private theorem smooth_lowerSymbols (hx : x ∈ p.domain) (c : Fin n) :
    SmoothMatrixAt (fun y => p.lowerSymbols y c) x := fun a b => by
  have h : ∀ e a b : Fin n, ContDiffAt ℝ ∞ (partialDeriv e fun y => p.toFun y a b) x :=
    fun e a b => contDiffAt_partialDeriv (p.smooth x hx a b)
  exact (((h c a b).add (h b a c)).sub (h a c b)).div_const 2

private theorem matrixDeriv_lowerSymbols (hx : x ∈ p.domain) (e c : Fin n) :
    matrixDeriv e (fun y => p.lowerSymbols y c) x
      = Matrix.of fun a b => (secondDeriv p.toFun x e c a b + secondDeriv p.toFun x e b a c
          - secondDeriv p.toFun x e a c b) / 2 := by
  ext a b
  have d := p.differentiableAt_matrixDeriv hx
  have h : (fun y => p.lowerSymbols y c a b)
      = fun y => 2⁻¹ * (partialDeriv c (fun z => p.toFun z a b) y
        + partialDeriv b (fun z => p.toFun z a c) y
        - partialDeriv a (fun z => p.toFun z c b) y) := by
    funext y
    simp only [lowerSymbols, Matrix.of_apply, matrixDeriv_apply]
    ring
  have d₁ := d c a b
  have d₂ := d b a c
  have d₃ := d a c b
  rw [matrixDeriv_apply, h, partialDeriv_const_mul _ ((d₁.fun_add d₂).fun_sub d₃),
    partialDeriv_sub (d₁.fun_add d₂) d₃, partialDeriv_add d₁ d₂]
  simp only [Matrix.of_apply, secondDeriv_apply]
  ring

/-- **The linearized Riemann tensor**: `∂_ε R^a_{bcd}` of `η + ε h` at `ε = 0`. -/
theorem hasEntryDerivAt_riemann (hx : x ∈ p.domain) (c d : Fin n) :
    HasEntryDerivAt (fun ε => (p.metric ε).riemann x c d)
      (linRiemann p.background (secondDeriv p.toFun x) c d) 0 := by
  -- cut `h` off near `x`, to have a variation with compact support
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump x, Metric.closedBall x χ.rOut ⊆ p.domain := by
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (p.isOpen_domain.mem_nhds hx)
    exact ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, hsub⟩
  have hsupp : tsupport (fun y => χ y • p.toFun y) ⊆ Metric.closedBall x χ.rOut :=
    (tsupport_smul_subset_left _ _).trans χ.tsupport_eq.subset
  have hsm : ∀ a b, ContDiff ℝ ∞ fun y => (χ y • p.toFun y) a b := fun a b => by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiff.contDiffAt.mul (p.smooth y (hχ hy) a b)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  let v : (p.metric 0).Variation :=
    { toFun := fun y => χ y • p.toFun y
      smooth := hsm
      isSymm := fun y => by
        by_cases hy : y ∈ p.domain
        · exact (p.isSymm y hy).smul _
        · have h0 : χ y = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun h => hy (hχ ?_)
            rwa [χ.tsupport_eq] at h
          simp [h0]
      hasCompactSupport :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x χ.rOut)
          ((subset_tsupport _).trans hsupp)
      tsupport_subset := fun y hy => p.mem_metric_zero_domain (hχ (hsupp hy)) }
  have hv : v.toFun =ᶠ[𝓝 x] p.toFun := by
    filter_upwards [χ.eventuallyEq_one] with y hy
    change χ y • p.toFun y = p.toFun y
    rw [hy, Pi.one_apply, one_smul]
  have h := (p.metric 0).hasEntryDerivAt_riemann v (p.mem_metric_zero_domain hx) c d
  have hcongr : (fun ε => (p.metric ε).riemann x c d)
      =ᶠ[𝓝 0] fun ε => ((p.metric 0).perturb v ε).riemann x c d := by
    filter_upwards [(p.metric 0).eventually_perturb_toFun v] with ε hε
    refine congrFun (congrFun (ChartMetric.riemann_congr ?_) c) d
    rw [hε]
    filter_upwards [hv] with y hy
    simp [metric_toFun, hy]
  suffices hfinal : (p.metric 0).deltaRiemann v.toFun x c d
      = linRiemann p.background (secondDeriv p.toFun x) c d by
    rw [← hfinal]
    exact h.congr_of_eventuallyEq hcongr
  -- the variation of the connection near `x`
  have hΓ : ∀ e, (fun y => (p.metric 0).deltaChristoffel v.toFun y e)
      =ᶠ[𝓝 x] fun y => p.background⁻¹ * p.lowerSymbols y e := fun e => by
    filter_upwards [hv.eventuallyEq_nhds] with y hy
    have hm : ∀ i, matrixDeriv i v.toFun y = matrixDeriv i p.toFun y :=
      fun i => matrixDeriv_congr hy
    rw [ChartMetric.deltaChristoffel, inverse_metric_zero]
    simp only [ChartMetric.covDerivLower, christoffel_metric_zero, Matrix.transpose_zero,
      Matrix.zero_mul, Matrix.mul_zero, sub_zero, hm, lowerSymbols]
  have hd : ∀ i e, matrixDeriv i (fun y => (p.metric 0).deltaChristoffel v.toFun y e) x
      = p.background⁻¹ * matrixDeriv i (fun y => p.lowerSymbols y e) x := fun i e => by
    rw [matrixDeriv_congr (hΓ e), matrixDeriv_mul (SmoothMatrixAt.const _)
      (p.smooth_lowerSymbols hx e), matrixDeriv_const, Matrix.zero_mul, zero_add]
  simp only [ChartMetric.deltaRiemann, ChartMetric.covDerivConnection, christoffel_metric_zero,
    Matrix.zero_apply, Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero, zero_smul,
    Finset.sum_const_zero, hd]
  rw [linRiemann, ← Matrix.mul_sub, p.matrixDeriv_lowerSymbols hx,
    p.matrixDeriv_lowerSymbols hx]
  congr 1
  ext a b
  simp only [Matrix.sub_apply, Matrix.of_apply, linRiemannLower]
  rw [p.secondDeriv_comm hx c b, p.secondDeriv_comm hx c a, p.secondDeriv_comm hx d b,
    p.secondDeriv_comm hx d a, p.secondDeriv_comm hx d c,
    p.secondDeriv_apply_comm hx a d c b, p.secondDeriv_apply_comm hx a c d b]
  ring

/-- **The linearized Riemann tensor with all indices down.** -/
theorem hasDerivAt_riemannLower (hx : x ∈ p.domain) (a b c d : Fin n) :
    HasDerivAt (fun ε => (p.metric ε).riemannLower x a b c d)
      (linRiemannLower (secondDeriv p.toFun x) a b c d) 0 := by
  have hg : HasEntryDerivAt (fun ε : ℝ => p.background + ε • p.toFun x) (p.toFun x) 0 :=
    fun i j => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p.toFun x i j)).const_add
        (p.background i j)
  have h := hg.mul (p.hasEntryDerivAt_riemann hx c d)
  refine (h a b).congr_deriv ?_
  rw [riemann_metric_zero, Matrix.mul_zero, zero_add, zero_smul, add_zero, linRiemann,
    Matrix.mul_nonsing_inv_cancel_left _ _ p.background_det_ne_zero.isUnit, Matrix.of_apply]

/-- **The linearized Ricci tensor.** -/
theorem hasEntryDerivAt_ricci (hx : x ∈ p.domain) :
    HasEntryDerivAt (fun ε => (p.metric ε).ricci x)
      (linRicci p.background (secondDeriv p.toFun x)) 0 := fun b d => by
  simp only [ChartMetric.ricci, linRicci, Matrix.of_apply]
  exact HasDerivAt.fun_sum fun a _ => p.hasEntryDerivAt_riemann hx a d a b

/-- **The linearized scalar curvature.** -/
theorem hasDerivAt_scalarCurvature (hx : x ∈ p.domain) :
    HasDerivAt (fun ε => (p.metric ε).scalarCurvature x)
      (linScalar p.background (secondDeriv p.toFun x)) 0 := by
  have hdet : (p.background + (0 : ℝ) • p.toFun x).det ≠ 0 := by
    simpa using p.background_det_ne_zero
  have hi : HasEntryDerivAt (fun ε => (p.metric ε).inverse x)
      (Matrix.of fun a b => deriv (fun ε => (p.metric ε).inverse x a b) 0) 0 := fun a b => by
    refine DifferentiableAt.hasDerivAt ?_
    exact (contDiffAt_inv_of_entries (n := 1)
      (M := fun ε : ℝ => p.background + ε • p.toFun x) (fun i j =>
        contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)) hdet a b).differentiableAt
      one_ne_zero
  have h := (hi.mul (p.hasEntryDerivAt_ricci hx)).trace
  refine h.congr_deriv ?_
  rw [ricci_metric_zero, Matrix.mul_zero, zero_add, inverse_metric_zero, linScalar]

/-- **The linearized Einstein tensor**: `∂_ε G_ab` of `η + ε h` at `ε = 0`. -/
theorem hasEntryDerivAt_einstein (hx : x ∈ p.domain) :
    HasEntryDerivAt (fun ε => (p.metric ε).einstein x)
      (linEinstein p.background (secondDeriv p.toFun x)) 0 := fun a b => by
  have hg : HasDerivAt (fun ε : ℝ => p.background a b + ε * p.toFun x a b) (p.toFun x a b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (p.toFun x a b)).const_add (p.background a b)
  have h := (p.hasEntryDerivAt_ricci hx a b).fun_sub
    (((p.hasDerivAt_scalarCurvature hx).div_const 2).fun_mul hg)
  refine h.congr_deriv ?_
  rw [scalarCurvature_metric_zero, linEinstein, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, zero_mul, add_zero, zero_div, zero_mul, add_zero]

end FlatPerturbation

end PhysicsMath.Mathematics.PseudoRiemannian
