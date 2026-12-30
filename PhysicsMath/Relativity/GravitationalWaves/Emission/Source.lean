module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.RetardedPotential
public import PhysicsMath.Relativity.GravitationalWaves.Linearized

/-!
# The weak gravitational field of a given source

A conserved source `T^μν` of bounded extent produces the perturbation `h_μν` of the Minkowski
metric whose trace reversal is the retarded integral
`h̄_μν(x) = -2κ ∫ T_μν(x⁰ - |z|, x - z)/(4π|z|) dz`.
It is in the Lorenz gauge and solves Einstein's equation to first order with this source.

## Physical assumptions
- Einstein's equation to first order in `ε`, with the source `ε T_μν` (through
  `firstOrder_einsteinEquation_iff_wave`).
- **The source is an input**: a smooth symmetric `T^μν` with `∂_μ T^μν = 0` that vanishes for
  `|x| > R` at all times. This flat conservation law means that the gravitational field does not
  act back on the source. A source that is bound by its own gravity does not satisfy it.
- The signature is `(+,-,-,-)`, so the space components `h_ij` have the sign opposite to that of
  textbooks with the signature `(-,+,+,+)`.

## Main definitions
- `ConservedSource R`, `ConservedSource.ofStresses`, `ConservedSource.oscillating` (an example)
- `ConservedSource.barField κ` (`h̄`), `ConservedSource.perturbation κ` (`h`)

## Main results
- `lorenzVector_perturbation`: the Lorenz gauge
- `solves_einstein_perturbation`: Einstein's equation to first order
- `perturbation_congr`, `perturbation_eq_zero_of_lt`: causality

## Not covered
That solutions of Einstein's equation exist near these linear ones. Other solutions, which contain
incoming waves.

## References
- A. Einstein, *Über Gravitationswellen*, Sitzungsber. K. Preuss. Akad. Wiss. (1918), 154
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski
open scoped Topology ContDiff Real Matrix

namespace PhysicsMath.Relativity.GravitationalWaves

/-- A **conserved source** of bounded extent: the stress-energy tensor `T^μν(x)` of matter inside
the cylinder `|x| ≤ R`, with `x⁰ = c t`. -/
structure ConservedSource (R : ℝ) where
  /-- The components `T^μν(x)` with upper indices. -/
  stress : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  smooth : ∀ μ ν, ContDiff ℝ ∞ fun x => stress x μ ν
  symm : ∀ x, (stress x).IsSymm
  /-- The matter stays inside the ball of radius `R`. -/
  supported : ∀ x, R < radius (Fin.tail x : Fin 3 → ℝ) → stress x = 0
  /-- Conservation of energy and momentum, `∂_μ T^μν = 0`. -/
  conserved : ∀ x ν, ∑ μ, partialDeriv μ (fun y => stress y μ ν) x = 0

namespace ConservedSource

variable {R : ℝ} (T : ConservedSource R)

theorem smooth_of_two (μ ν : Fin 4) : ContDiff ℝ 2 fun x => T.stress x μ ν :=
  contDiff_infty.1 (T.smooth μ ν) 2

theorem spatiallySupported (μ ν : Fin 4) : SpatiallySupported (fun x => T.stress x μ ν) R :=
  fun x hx => by simp [T.supported x hx]

/-- The components `T_μν = η_μα η_νβ T^αβ` with lower indices. -/
noncomputable def lower (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => metricSign μ * metricSign ν * T.stress x μ ν

theorem lower_isSymm (x : Fin 4 → ℝ) : (T.lower x).IsSymm :=
  Matrix.IsSymm.ext fun μ ν => by
    simp only [lower, Matrix.of_apply, (T.symm x).apply μ ν]
    ring

/-- The retarded potential of `T_μν` is that of `T^μν` with the signs of the lowered indices. -/
theorem retardedPotential_lower (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    retardedPotential (fun y => T.lower y μ ν) x
      = metricSign μ * metricSign ν * retardedPotential (fun y => T.stress y μ ν) x := by
  simp only [retardedPotential, lower, Matrix.of_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- The trace-reversed field `h̄_μν = -2κ φ[T_μν]` with the retarded potential `φ`. -/
noncomputable def barField (κ : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => -2 * κ * retardedPotential (fun y => T.lower y μ ν) x

theorem barField_apply (κ : ℝ) (μ ν : Fin 4) :
    (fun x => T.barField κ x μ ν) = fun x =>
      -2 * κ * (metricSign μ * metricSign ν)
        * retardedPotential (fun y => T.stress y μ ν) x := by
  funext x
  rw [barField, Matrix.of_apply, T.retardedPotential_lower]
  ring

theorem contDiff_retarded_stress (μ ν : Fin 4) :
    ContDiff ℝ ∞ (retardedPotential fun y => T.stress y μ ν) :=
  contDiff_infty.2 fun n => contDiff_retardedPotential n
    (contDiff_infty.1 (T.smooth μ ν) n) (T.spatiallySupported μ ν)

theorem contDiff_barField (κ : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ ∞ fun x => T.barField κ x μ ν := by
  rw [T.barField_apply]
  exact contDiff_const.mul (T.contDiff_retarded_stress μ ν)

theorem barField_isSymm (κ : ℝ) (x : Fin 4 → ℝ) : (T.barField κ x).IsSymm :=
  Matrix.IsSymm.ext fun μ ν => by
    have h : ∀ y, T.lower y ν μ = T.lower y μ ν := fun y => (T.lower_isSymm y).apply μ ν
    simp only [barField, Matrix.of_apply, h]

/-- **The field of the source**: the perturbation `h` of the Minkowski metric whose trace reversal
is `h̄ = -2κ φ[T]`. -/
noncomputable def perturbation (κ : ℝ) : FlatPerturbation 4 where
  background := minkowskiMatrix
  background_isSymm := minkowskiMatrix_isSymm
  background_det_ne_zero := minkowskiMatrix_det_ne_zero
  domain := Set.univ
  isOpen_domain := isOpen_univ
  toFun x := traceReverse minkowskiMatrix (T.barField κ x)
  smooth x _ μ ν := by
    have h : ∀ μ ν, ContDiffAt ℝ ∞ (fun x => T.barField κ x μ ν) x :=
      fun μ ν => (T.contDiff_barField κ μ ν).contDiffAt
    simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag, Matrix.mul_apply]
    exact (h μ ν).sub (((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      contDiffAt_const.mul (h j i)).div_const 2).mul contDiffAt_const)
  isSymm x _ := (T.barField_isSymm κ x).sub (minkowskiMatrix_isSymm.smul _)

theorem traceReverse_perturbation (κ : ℝ) (x : Fin 4 → ℝ) :
    traceReverse minkowskiMatrix ((T.perturbation κ).toFun x) = T.barField κ x :=
  traceReverse_traceReverse minkowskiMatrix_det_ne_zero _

/-- The divergence of the retarded potentials vanishes, because the source is conserved. -/
private theorem sum_partialDeriv_retarded (ν : Fin 4) (x : Fin 4 → ℝ) :
    ∑ μ, partialDeriv μ (retardedPotential fun y => T.stress y μ ν) x = 0 := by
  have h1 : ∀ μ, ContDiff ℝ 1 fun y => T.stress y μ ν := fun μ =>
    (T.smooth_of_two μ ν).of_le one_le_two
  have hi : ∀ μ, Integrable fun z => newtonKernel z
      • partialDeriv μ (fun y => T.stress y μ ν) (x - lightShift z) := fun μ =>
    integrable_retarded (continuous_partialDeriv (h1 μ))
      ((T.spatiallySupported μ ν).partialDeriv μ) x
  simp only [partialDeriv_retardedPotential (h1 _) (T.spatiallySupported _ ν), retardedPotential]
  rw [← integral_finsetSum _ fun μ _ => hi μ]
  simp only [← Finset.smul_sum, T.conserved, smul_zero, integral_zero]

/-- **The Lorenz gauge** `∂^μ h̄_μν = 0`. -/
theorem lorenzVector_perturbation (κ : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    (T.perturbation κ).lorenzVector x ν = 0 := by
  have hbg : (T.perturbation κ).background = minkowskiMatrix := rfl
  have h : ∀ c d, partialDeriv d (fun y => traceReverse (T.perturbation κ).background
        ((T.perturbation κ).toFun y) c ν) x
      = -2 * κ * (metricSign c * metricSign ν)
        * partialDeriv d (retardedPotential fun y => T.stress y c ν) x := fun c d => by
    have e : (fun y => traceReverse (T.perturbation κ).background
          ((T.perturbation κ).toFun y) c ν) = fun y => T.barField κ y c ν := by
      funext y
      rw [hbg, T.traceReverse_perturbation]
    rw [e, T.barField_apply, partialDeriv_const_mul _
      ((T.contDiff_retarded_stress c ν).differentiable (by simp) x)]
  have hsum : (T.perturbation κ).lorenzVector x ν
      = -2 * κ * metricSign ν
        * ∑ μ, partialDeriv μ (retardedPotential fun y => T.stress y μ ν) x := by
    simp only [FlatPerturbation.lorenzVector, h]
    simp only [hbg, minkowskiMatrix_inv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c (fun d _ hd => by
      rw [minkowskiMatrix, Matrix.diagonal_apply_ne _ hd.symm, zero_mul])
      (fun hc => absurd (Finset.mem_univ c) hc), minkowskiMatrix, Matrix.diagonal_apply_eq]
    linear_combination (-2 * κ * metricSign ν
      * partialDeriv c (retardedPotential fun y => T.stress y c ν) x) * metricSign_mul_self c
  rw [hsum, T.sum_partialDeriv_retarded, mul_zero]

/-- The wave equation of the trace-reversed field, `□ h̄_μν = -2κ T_μν`. -/
theorem wave_barField (κ : ℝ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    partialDeriv 0 (partialDeriv 0 fun y => T.barField κ y μ ν) x
      - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ fun y => T.barField κ y μ ν) x
      = -2 * κ * T.lower x μ ν := by
  have hφ := T.contDiff_retarded_stress μ ν
  have h2 : ∀ a : Fin 4, partialDeriv a (partialDeriv a fun y => T.barField κ y μ ν) x
      = -2 * κ * (metricSign μ * metricSign ν)
        * partialDeriv a (partialDeriv a (retardedPotential fun y => T.stress y μ ν)) x := by
    intro a
    have h : (partialDeriv a fun y => T.barField κ y μ ν) = fun y =>
        -2 * κ * (metricSign μ * metricSign ν)
          * partialDeriv a (retardedPotential fun y => T.stress y μ ν) y := by
      funext y
      rw [T.barField_apply, partialDeriv_const_mul _ (hφ.differentiable (by simp) y)]
    have hd : ContDiff ℝ ∞ (partialDeriv a (retardedPotential fun y => T.stress y μ ν)) :=
      contDiff_partialDeriv (n := ∞) hφ
    rw [h, partialDeriv_const_mul _ (hd.differentiable (by simp) x)]
  have hwave := wave_retardedPotential (T.smooth_of_two μ ν) (T.spatiallySupported μ ν) x
  simp only [h2, ← Finset.mul_sum, ← mul_sub, hwave, lower, Matrix.of_apply]
  ring

/-- Trace reversal commutes with the derivatives of a smooth field. -/
private theorem matrixDeriv_traceReverse {A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ μ ν, ContDiff ℝ ∞ fun x => A x μ ν) (η : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4)
    (x : Fin 4 → ℝ) :
    matrixDeriv i (fun y => traceReverse η (A y)) x = traceReverse η (matrixDeriv i A x) := by
  have d : ∀ μ ν, DifferentiableAt ℝ (fun y => A y μ ν) x :=
    fun μ ν => (hA μ ν).differentiable (by simp) x
  have dtr : DifferentiableAt ℝ (fun y => ∑ a, ∑ b, η⁻¹ a b * A y b a) x :=
    DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => (d b a).const_mul _
  ext μ ν
  have e : (fun y => traceReverse η (A y) μ ν)
      = fun y => A y μ ν - (η μ ν / 2) * ∑ a, ∑ b, η⁻¹ a b * A y b a := by
    funext y
    simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
      Matrix.diag, Matrix.mul_apply]
    ring
  have htr : partialDeriv i (fun y => ∑ a, ∑ b, η⁻¹ a b * A y b a) x
      = ∑ a, ∑ b, η⁻¹ a b * partialDeriv i (fun y => A y b a) x := by
    rw [partialDeriv_sum (f := fun a y => ∑ b, η⁻¹ a b * A y b a) fun a _ =>
      DifferentiableAt.fun_sum fun b _ => (d b a).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_sum (f := fun b y => η⁻¹ a b * A y b a) fun b _ => (d b a).const_mul _]
    exact Finset.sum_congr rfl fun b _ => partialDeriv_const_mul _ (d b a)
  rw [matrixDeriv_apply, e, partialDeriv_sub (d μ ν) (dtr.const_mul _),
    partialDeriv_const_mul _ dtr, htr]
  simp only [traceReverse, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, matrixDeriv_apply]
  ring

private theorem secondDeriv_perturbation (κ : ℝ) (x : Fin 4 → ℝ) (a b : Fin 4) :
    secondDeriv (T.perturbation κ).toFun x a b
      = traceReverse minkowskiMatrix (secondDeriv (T.barField κ) x a b) := by
  have h : matrixDeriv b (T.perturbation κ).toFun
      = fun y => traceReverse minkowskiMatrix (matrixDeriv b (T.barField κ) y) :=
    funext fun y => matrixDeriv_traceReverse (T.contDiff_barField κ) _ b y
  have hd : ∀ μ ν, ContDiff ℝ ∞ fun y => matrixDeriv b (T.barField κ) y μ ν := fun μ ν =>
    contDiff_partialDeriv (n := ∞) (T.contDiff_barField κ μ ν)
  rw [secondDeriv, h, matrixDeriv_traceReverse hd, secondDeriv]

/-- **The field of a source solves Einstein's equation to first order**: the derivative of
`G_μν - κ ε T_μν` of the metric `η + ε h` at `ε = 0` vanishes at every point. -/
theorem solves_einstein_perturbation (κ : ℝ) (x : Fin 4 → ℝ) :
    HasEntryDerivAt
      (fun ε => ((T.perturbation κ).metric ε).einstein x - κ • ε • T.lower x) 0 0 := by
  refine (firstOrder_einsteinEquation_iff_wave (p := T.perturbation κ) (Set.mem_univ x)
    (Eventually.of_forall fun y ν => T.lorenzVector_perturbation κ y ν) κ (T.lower x)).2 ?_
  have hbg : (T.perturbation κ).background = minkowskiMatrix := rfl
  set H := secondDeriv (T.barField κ) x with hH
  have htr : traceReverse minkowskiMatrix
        (waveOfSecondDeriv minkowskiMatrix (secondDeriv (T.perturbation κ).toFun x))
      = waveOfSecondDeriv minkowskiMatrix H := by
    have hsum : ∀ f : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
        traceReverse minkowskiMatrix (∑ c, ∑ d, f c d)
          = ∑ c, ∑ d, traceReverse minkowskiMatrix (f c d) := fun f => by
      let L : Matrix (Fin 4) (Fin 4) ℝ →+ Matrix (Fin 4) (Fin 4) ℝ :=
        AddMonoidHom.mk' (traceReverse minkowskiMatrix) (traceReverse_add _)
      change L (∑ c, ∑ d, f c d) = ∑ c, ∑ d, L (f c d)
      simp only [map_sum]
    simp only [waveOfSecondDeriv, hsum, traceReverse_smul, T.secondDeriv_perturbation,
      traceReverse_traceReverse minkowskiMatrix_det_ne_zero, ← hH]
  rw [hbg, htr]
  ext μ ν
  have hw := T.wave_barField κ x μ ν
  have hentry : ∀ a, H a a μ ν
      = partialDeriv a (partialDeriv a fun y => T.barField κ y μ ν) x := fun a => by
    rw [hH, secondDeriv_apply]
  have hdiag : waveOfSecondDeriv minkowskiMatrix H μ ν = ∑ a, metricSign a * H a a μ ν := by
    simp only [waveOfSecondDeriv, minkowskiMatrix_inv, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun d _ hd => by
      rw [minkowskiMatrix, Matrix.diagonal_apply_ne _ hd.symm, zero_mul])
      (fun ha => absurd (Finset.mem_univ a) ha), minkowskiMatrix, Matrix.diagonal_apply_eq]
  have s0 : metricSign 0 = 1 := by simp [metricSign]
  have s1 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  rw [hdiag, Matrix.smul_apply, smul_eq_mul, ← hw, Fin.sum_univ_succ]
  simp only [s0, s1, hentry, one_mul, neg_one_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]

/-- **Causality**: the field at the event `x` depends only on the source on the past light cone
`x - (|z|, z)` of `x`. -/
theorem perturbation_congr {T' : ConservedSource R} (κ : ℝ) {x : Fin 4 → ℝ}
    (h : ∀ z : Fin 3 → ℝ, T.stress (x - lightShift z) = T'.stress (x - lightShift z)) :
    (T.perturbation κ).toFun x = (T'.perturbation κ).toFun x := by
  have hb : T.barField κ x = T'.barField κ x := by
    ext μ ν
    simp only [barField, Matrix.of_apply]
    rw [retardedPotential_congr (f := fun y => T.lower y μ ν) (f' := fun y => T'.lower y μ ν)
      fun z => by simp only [lower, Matrix.of_apply, h z]]
  exact congrArg (traceReverse minkowskiMatrix) hb

/-- Before the source is switched on there is no field. -/
theorem perturbation_eq_zero_of_lt (κ : ℝ) {t₀ : ℝ}
    (hT : ∀ y : Fin 4 → ℝ, y 0 < t₀ → T.stress y = 0) {x : Fin 4 → ℝ} (hx : x 0 < t₀) :
    (T.perturbation κ).toFun x = 0 := by
  have hb : T.barField κ x = 0 := by
    ext μ ν
    rw [barField, Matrix.of_apply, retardedPotential_eq_zero_of_lt (t₀ := t₀)
      (fun y hy => by simp [lower, hT y hy]) hx, mul_zero, Matrix.zero_apply]
  change traceReverse minkowskiMatrix (T.barField κ x) = 0
  simp [hb, traceReverse]

/-! ### Sources from stresses -/

/-- The source with `T^ij = ∂₀² S^ij`, `T^0i = -∂₀ ∂_j S^ij` and `T^00 = ∂_i ∂_j S^ij`, for a
symmetric smooth field `S^ij` of bounded extent. It is conserved identically. -/
noncomputable def ofStresses (S : Fin 3 → Fin 3 → (Fin 4 → ℝ) → ℝ)
    (hS : ∀ i j, ContDiff ℝ ∞ (S i j)) (hsymm : ∀ i j, S i j = S j i)
    (hsupp : ∀ i j, SpatiallySupported (S i j) R) : ConservedSource R where
  stress x := Matrix.of <| Fin.cons
    (Fin.cons (∑ i : Fin 3, ∑ j : Fin 3, partialDeriv i.succ (partialDeriv j.succ (S i j)) x)
      fun i => -∑ j : Fin 3, partialDeriv 0 (partialDeriv j.succ (S i j)) x)
    fun i => Fin.cons (-∑ j : Fin 3, partialDeriv 0 (partialDeriv j.succ (S i j)) x)
      fun j => partialDeriv 0 (partialDeriv 0 (S i j)) x
  smooth μ ν := by
    have d : ∀ i j a b, ContDiff ℝ ∞ (partialDeriv a (partialDeriv b (S i j))) := fun i j a b =>
      contDiff_partialDeriv (n := ∞) (contDiff_partialDeriv (n := ∞) (hS i j))
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    · exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => d _ _ _ _
    · exact (ContDiff.sum fun k _ => d _ _ _ _).neg
    · exact (ContDiff.sum fun k _ => d _ _ _ _).neg
    · exact d _ _ _ _
  symm x := Matrix.IsSymm.ext fun μ ν => by
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [hsymm]
  supported x hx := by
    have d : ∀ i j a b, partialDeriv a (partialDeriv b (S i j)) x = 0 := fun i j a b =>
      ((hsupp i j).partialDeriv b).partialDeriv a x hx
    ext μ ν
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
      simp [d]
  conserved x ν := by
    have d : ∀ i j b, ContDiff ℝ ∞ (partialDeriv b (S i j)) := fun i j b =>
      contDiff_partialDeriv (n := ∞) (hS i j)
    have dd : ∀ i j a b, ContDiff ℝ ∞ (partialDeriv a (partialDeriv b (S i j))) :=
      fun i j a b => contDiff_partialDeriv (n := ∞) (d i j b)
    have diff : ∀ i j a b, DifferentiableAt ℝ (partialDeriv a (partialDeriv b (S i j))) x :=
      fun i j a b => (dd i j a b).differentiable (by simp) x
    -- derivatives commute
    have comm : ∀ (f : (Fin 4 → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ a b,
        partialDeriv a (partialDeriv b f) = partialDeriv b (partialDeriv a f) :=
      fun f hf a b => funext fun y =>
        partialDeriv_comm (contDiff_infty.1 hf 2) a b y
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) ν <;>
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    · have h : ∀ i : Fin 3, partialDeriv i.succ
            (fun y => -∑ j : Fin 3, partialDeriv 0 (partialDeriv j.succ (S i j)) y) x
          = -∑ j : Fin 3, partialDeriv 0 (partialDeriv i.succ (partialDeriv j.succ (S i j))) x := by
        intro i
        rw [partialDeriv_neg, partialDeriv_sum (f := fun j : Fin 3 =>
          partialDeriv 0 (partialDeriv j.succ (S i j))) fun j _ => diff _ _ _ _]
        exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [comm _ (d _ _ _)])
      have h0 : partialDeriv 0 (fun y => ∑ i : Fin 3, ∑ j : Fin 3,
            partialDeriv i.succ (partialDeriv j.succ (S i j)) y) x
          = ∑ i : Fin 3, ∑ j : Fin 3,
              partialDeriv 0 (partialDeriv i.succ (partialDeriv j.succ (S i j))) x := by
        rw [partialDeriv_sum (f := fun i y => ∑ j : Fin 3,
          partialDeriv i.succ (partialDeriv j.succ (S i j)) y) fun i _ =>
            DifferentiableAt.fun_sum fun j _ => diff _ _ _ _]
        exact Finset.sum_congr rfl fun i _ => partialDeriv_sum fun j _ => diff _ _ _ _
      rw [h0]
      simp only [h, Finset.sum_neg_distrib, add_neg_cancel]
    · have h : ∀ i : Fin 3, partialDeriv i.succ
            (fun y => partialDeriv 0 (partialDeriv 0 (S i k)) y) x
          = partialDeriv 0 (partialDeriv 0 (partialDeriv i.succ (S k i))) x := by
        intro i
        rw [comm _ (d _ _ _), comm _ (hS i k), hsymm]
      have h0 : partialDeriv 0
            (fun y => -∑ j : Fin 3, partialDeriv 0 (partialDeriv j.succ (S k j)) y) x
          = -∑ j : Fin 3, partialDeriv 0 (partialDeriv 0 (partialDeriv j.succ (S k j))) x := by
        rw [partialDeriv_neg]
        exact congrArg _ (partialDeriv_sum fun j _ => diff _ _ _ _)
      rw [h0]
      simp only [h, neg_add_cancel]

end ConservedSource

/-! ### An example -/

/-- A smooth bump in space, equal to `1` near the origin. -/
noncomputable def spaceBump : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The stresses `S^ij = δ^i_1 δ^j_1 χ(x) cos x⁰` with a bump `χ`. -/
noncomputable def oscillatingStresses (i j : Fin 3) (x : Fin 4 → ℝ) : ℝ :=
  (if i = 0 ∧ j = 0 then 1 else 0) * (spaceBump (Fin.tail x) * Real.cos (x 0))

theorem contDiff_oscillatingStresses (i j : Fin 3) :
    ContDiff ℝ ∞ (oscillatingStresses i j) := by
  have ht : ContDiff ℝ ∞ fun x : Fin 4 → ℝ => (Fin.tail x : Fin 3 → ℝ) :=
    contDiff_pi.2 fun k => contDiff_pi.1 contDiff_id k.succ
  exact contDiff_const.mul ((spaceBump.contDiff.comp ht).mul
    (Real.contDiff_cos.comp (contDiff_pi.1 contDiff_id (0 : Fin 4))))

/-- **An example of a conserved source**: an oscillating distribution of stresses inside the ball of
radius `4`. -/
noncomputable def ConservedSource.oscillating : ConservedSource 4 :=
  .ofStresses oscillatingStresses contDiff_oscillatingStresses
    (fun i j => by
      funext x
      simp only [oscillatingStresses, and_comm])
    (fun i j x hx => by
      have h : spaceBump (Fin.tail x : Fin 3 → ℝ) = 0 := by
        refine spaceBump.zero_of_le_dist ?_
        rw [dist_zero_right]
        change (2 : ℝ) ≤ ‖(Fin.tail x : Fin 3 → ℝ)‖
        by_contra hc
        have h3 := radius_le_mul_norm (Fin.tail x : Fin 3 → ℝ)
        have h4 : √((3 : ℕ) : ℝ) ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h5 := mul_le_mul h4 (not_le.1 hc).le (norm_nonneg _) (by norm_num)
        linarith
      rw [oscillatingStresses, h, zero_mul, mul_zero])

/-- The example is not zero: `T^11 = -1` at the origin of space at time `0`. -/
theorem ConservedSource.oscillating_stress_ne_zero :
    ConservedSource.oscillating.stress 0 1 1 = -1 := by
  have h1 : ∀ x : Fin 4 → ℝ, ‖(Fin.tail x : Fin 3 → ℝ)‖ < 1 →
      partialDeriv 0 (partialDeriv 0 (oscillatingStresses 0 0)) x = -Real.cos (x 0) := by
    intro x hx
    have ho : IsOpen {y : Fin 4 → ℝ | ‖(Fin.tail y : Fin 3 → ℝ)‖ < 1} :=
      isOpen_lt continuous_tail.norm continuous_const
    have hb : ∀ y : Fin 4 → ℝ, ‖(Fin.tail y : Fin 3 → ℝ)‖ < 1 →
        spaceBump (Fin.tail y : Fin 3 → ℝ) = 1 := fun y hy =>
      spaceBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.le)
    have hd : ∀ y : Fin 4 → ℝ, ‖(Fin.tail y : Fin 3 → ℝ)‖ < 1 →
        partialDeriv 0 (oscillatingStresses 0 0) y = -Real.sin (y 0) := by
      intro y hy
      have e : oscillatingStresses 0 0 =ᶠ[𝓝 y] fun w => Real.cos (w 0) := by
        filter_upwards [ho.mem_nhds hy] with w hw
        rw [oscillatingStresses, hb w hw]
        simp
      have h : HasFDerivAt (fun w : Fin 4 → ℝ => Real.cos (w 0))
          (-Real.sin (y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
        (Real.hasDerivAt_cos (y 0)).comp_hasFDerivAt (f := fun w : Fin 4 → ℝ => w 0) y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
      rw [partialDeriv_congr_of_eventuallyEq e, partialDeriv, h.fderiv]
      simp
    have e : partialDeriv 0 (oscillatingStresses 0 0) =ᶠ[𝓝 x] fun w => -Real.sin (w 0) := by
      filter_upwards [ho.mem_nhds hx] with w hw
      exact hd w hw
    have h : HasFDerivAt (fun w : Fin 4 → ℝ => -Real.sin (w 0))
        (-(Real.cos (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) x :=
      ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt (f := fun w : Fin 4 → ℝ => w 0) x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt).neg
    rw [partialDeriv_congr_of_eventuallyEq e, partialDeriv, h.fderiv]
    simp
  have h := h1 0 (by
    have e : (Fin.tail (0 : Fin 4 → ℝ) : Fin 3 → ℝ) = 0 := rfl
    rw [e, norm_zero]
    exact one_pos)
  rw [Pi.zero_apply, Real.cos_zero] at h
  exact h

end PhysicsMath.Relativity.GravitationalWaves
