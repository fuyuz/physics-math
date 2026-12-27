module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# De Sitter spacetime

In the flat slicing, the metric

`g = diag(1, -e^(2 H x⁰), -e^(2 H x⁰), -e^(2 H x⁰))`

on all of `ℝ⁴` has the Einstein tensor `G = 3 H² g`, so it solves the vacuum Einstein equation
`G - Λ g = 0` exactly for `Λ = 3 H²`. An expanding solution of this form therefore needs `Λ ≥ 0`.

For `H ≠ 0` this is an example of a metric, in the sense of `ChartMetric`, that does not satisfy
Einstein's vacuum equation with `Λ = 0`.

These coordinates cover only half of the full de Sitter spacetime, which is not described here.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Main results
- `einstein_deSitterMetric`: `G = 3 H² g`
- `satisfiesEinsteinEquation_deSitterMetric_iff`: the vacuum equation holds iff `Λ = 3 H²`
- `not_satisfiesEinsteinEquation_deSitterMetric`: for `H ≠ 0` it fails with `Λ = 0`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §95
- R. M. Wald, *General Relativity*, §5.2
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

/-- The diagonal entries `1, -e^(2 H x⁰), -e^(2 H x⁰), -e^(2 H x⁰)`. -/
noncomputable def deSitterDiagonal (H : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ => 1, fun y => -Real.exp (2 * H * y 0), fun y => -Real.exp (2 * H * y 0),
    fun y => -Real.exp (2 * H * y 0)]

theorem contDiffOn_deSitterDiagonal (H : ℝ) (a : Fin 4) :
    ContDiffOn ℝ ∞ (deSitterDiagonal H a) Set.univ := by
  have h : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => -Real.exp (2 * H * y 0) :=
    (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).exp.neg
  fin_cases a
  · exact contDiffOn_const
  · exact h.contDiffOn
  · exact h.contDiffOn
  · exact h.contDiffOn

theorem deSitterDiagonal_ne_zero (H : ℝ) (y : Fin 4 → ℝ) (a : Fin 4) :
    deSitterDiagonal H a y ≠ 0 := by
  fin_cases a
  · exact one_ne_zero
  all_goals exact neg_ne_zero.2 (Real.exp_ne_zero _)

/-- The **de Sitter metric** in the flat slicing, with the expansion rate `H`. -/
noncomputable def deSitterMetric (H : ℝ) : ChartMetric 4 :=
  ChartMetric.ofDiagonal Set.univ isOpen_univ (deSitterDiagonal H)
    (contDiffOn_deSitterDiagonal H) (fun y _ => deSitterDiagonal_ne_zero H y)

variable {H : ℝ} {y : Fin 4 → ℝ}

/-- `∂_c f(x⁰)` vanishes unless `c = 0`. -/
private theorem partialDeriv_time {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (y 0))
    (c : Fin 4) : partialDeriv c (fun z => F (z 0)) y = if c = 0 then F' else 0 := by
  have h : HasFDerivAt (fun z : Fin 4 → ℝ => F (z 0))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
    hF.comp_hasFDerivAt y (hasFDerivAt_apply 0 y)
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, eq_comm]

private theorem hasDerivAt_exp_time (H s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (2 * H * t)) (2 * H * Real.exp (2 * H * s)) s := by
  refine ((hasDerivAt_id s).const_mul (2 * H)).exp.congr_deriv ?_
  simp [mul_comm]

/-- The derivatives `∂_c h_a` of the diagonal entries, as the entry `(c, a)`. -/
private noncomputable def diagonalDeriv (H : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := -(2 * H * Real.exp (2 * H * y 0))
  !![0, d, d, d;
    0, 0, 0, 0;
    0, 0, 0, 0;
    0, 0, 0, 0]

private theorem partialDeriv_diagonal (c a : Fin 4) :
    partialDeriv c (deSitterDiagonal H a) y = diagonalDeriv H y c a := by
  have h := partialDeriv_time (y := y) (F := fun t => -Real.exp (2 * H * t))
    (hasDerivAt_exp_time H (y 0)).neg c
  fin_cases a
  · change partialDeriv c (fun _ => (1 : ℝ)) y = _
    rw [partialDeriv_const]
    fin_cases c <;> rfl
  all_goals
    change partialDeriv c (fun z => -Real.exp (2 * H * z 0)) y = _
    rw [h]
    fin_cases c <;> rfl

/-- The Christoffel symbols `(Γ_c)^a_b` of the de Sitter metric. -/
private noncomputable def symbols (H : ℝ) (y : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let e := H * Real.exp (2 * H * y 0)
  ![!![0, 0, 0, 0; 0, H, 0, 0; 0, 0, H, 0; 0, 0, 0, H],
    !![0, e, 0, 0; H, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, e, 0; 0, 0, 0, 0; H, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, e; 0, 0, 0, 0; 0, 0, 0, 0; H, 0, 0, 0]]

private theorem christoffel_deSitter (c : Fin 4) :
    (deSitterMetric H).christoffel y c = symbols H y c := by
  have he := Real.exp_ne_zero (2 * H * y 0)
  ext a b
  rw [deSitterMetric, ChartMetric.christoffel_ofDiagonal (Set.mem_univ y)]
  simp only [partialDeriv_diagonal]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [diagonalDeriv, symbols, deSitterDiagonal] <;> field_simp

/-- `∂_c Γ_d`: only the time derivatives of the spatial `Γ_d` are nonzero. -/
private noncomputable def symbolsDeriv (H : ℝ) (y : Fin 4 → ℝ) (c d : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let e := 2 * H ^ 2 * Real.exp (2 * H * y 0)
  if c = 0 then
    ![0,
      !![0, e, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, e, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, e; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]] d
  else 0

private theorem matrixDeriv_symbols (c d : Fin 4) :
    matrixDeriv c (fun z => symbols H z d) y = symbolsDeriv H y c d := by
  have he : partialDeriv c (fun z => H * Real.exp (2 * H * z 0)) y
      = if c = 0 then 2 * H ^ 2 * Real.exp (2 * H * y 0) else 0 := by
    rw [partialDeriv_time (F := fun t => H * Real.exp (2 * H * t))
      ((hasDerivAt_exp_time H (y 0)).const_mul H) c]
    ring_nf
  ext a b
  rw [matrixDeriv_apply]
  fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [symbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, partialDeriv_const, he] <;>
    fin_cases c <;> simp [symbolsDeriv]

private theorem riemann_deSitter (c d : Fin 4) :
    (deSitterMetric H).riemann y c d
      = symbolsDeriv H y c d - symbolsDeriv H y d c + symbols H y c * symbols H y d
        - symbols H y d * symbols H y c := by
  have h : ∀ d, (fun z => (deSitterMetric H).christoffel z d) = fun z => symbols H z d :=
    fun d => funext fun z => christoffel_deSitter d
  rw [ChartMetric.riemann, h, h, matrixDeriv_symbols, matrixDeriv_symbols, christoffel_deSitter,
    christoffel_deSitter]

/-- The Ricci tensor of the de Sitter metric is `R_ab = -3 H² g_ab`. -/
theorem ricci_deSitterMetric (H : ℝ) (y : Fin 4 → ℝ) :
    (deSitterMetric H).ricci y = -(3 * H ^ 2) • (deSitterMetric H).toFun y := by
  have hg : (deSitterMetric H).toFun y = Matrix.diagonal fun a => deSitterDiagonal H a y := rfl
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_deSitter, hg, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, symbols, symbolsDeriv, deSitterDiagonal, Matrix.mul_apply]
  all_goals ring

/-- **The Einstein tensor of de Sitter spacetime** is `G_ab = 3 H² g_ab`. -/
theorem einstein_deSitterMetric (H : ℝ) (y : Fin 4 → ℝ) :
    (deSitterMetric H).einstein y = (3 * H ^ 2) • (deSitterMetric H).toFun y := by
  have hR : (deSitterMetric H).scalarCurvature y = -(12 * H ^ 2) := by
    rw [ChartMetric.scalarCurvature, ricci_deSitterMetric, Matrix.mul_smul, Matrix.trace_smul,
      (deSitterMetric H).inverse_mul (Set.mem_univ y), Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
    push_cast
    ring
  rw [ChartMetric.einstein, hR, ricci_deSitterMetric, ← sub_smul]
  congr 1
  ring

/-- **The cosmological constant of de Sitter spacetime**: the metric solves the vacuum Einstein
equation exactly when `Λ = 3 H²`. -/
theorem satisfiesEinsteinEquation_deSitterMetric_iff (H Λ κ : ℝ) :
    SatisfiesEinsteinEquation (deSitterMetric H) Λ κ (fun _ => 0) ↔ Λ = 3 * H ^ 2 := by
  have h : ∀ y : Fin 4 → ℝ, (deSitterMetric H).einstein y - Λ • (deSitterMetric H).toFun y
      = (3 * H ^ 2 - Λ) • (deSitterMetric H).toFun y := fun y => by
    rw [einstein_deSitterMetric, sub_smul]
  constructor
  · intro hE
    have h00 := congrFun (congrFun (hE 0 (Set.mem_univ _)) 0) 0
    have hg : (deSitterMetric H).toFun 0 0 0 = 1 := rfl
    rw [h, smul_zero, Matrix.smul_apply, hg, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
    linarith
  · intro hΛ y _
    rw [h, hΛ, sub_self, zero_smul, smul_zero]

/-- For `H ≠ 0` the de Sitter metric does not solve the vacuum equation with `Λ = 0`. -/
theorem not_satisfiesEinsteinEquation_deSitterMetric (hH : H ≠ 0) (κ : ℝ) :
    ¬SatisfiesEinsteinEquation (deSitterMetric H) 0 κ (fun _ => 0) := by
  rw [satisfiesEinsteinEquation_deSitterMetric_iff]
  exact (mul_ne_zero three_ne_zero (pow_ne_zero 2 hH)).symm

end PhysicsMath.Relativity.General
