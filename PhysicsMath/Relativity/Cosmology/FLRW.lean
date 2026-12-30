module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci
public import PhysicsMath.Relativity.General.Basic

/-!
# The Friedmann–Lemaître–Robertson–Walker metric

In the coordinates `(x⁰, r, θ, φ)`, where `x⁰ = c · time`, the metric

`g = diag(1, -a²/(1 - k r²), -a² r², -a² r² sin² θ)`

with the scale factor `a(x⁰) > 0` and the constant spatial curvature `k`. It is the input that
describes a homogeneous and isotropic universe; neither homogeneity nor isotropy is derived here or
assumed as a law.

The chart is `x⁰ ∈ a.times`, `r > 0`, `1 - k r² > 0`, `0 < θ < π`. The origin, the axis, the other
half of a closed universe and the topology of space are not covered. This file is pure geometry.

## Main definitions
- `ScaleFactor`: a smooth positive function on an open set of times
- `flrwMetric a k`

## Main results
- `dotProduct_flrwMetric_mulVec_self`: the line element
- `geodesicTerm_flrwMetric`: the geodesic equation
- `ricci_flrwMetric`
- `einstein_flrwMetric`: `G_00 = 3 (a'² + k)/a²`, `G_ij = (2 a''/a + (a'² + k)/a²) g_ij`, and the
  other components vanish

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §111, §112
- R. M. Wald, *General Relativity*, §5.1, §5.2
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- A **scale factor** `a(x⁰)`: a smooth positive function on an open set of values of `x⁰`. -/
structure ScaleFactor where
  /-- The values of `x⁰ = c · time` for which the model is defined. -/
  times : Set ℝ
  isOpen_times : IsOpen times
  /-- The scale factor `a(x⁰)`. Its values outside `times` have no meaning. -/
  toFun : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ toFun times
  pos : ∀ t ∈ times, 0 < toFun t

namespace ScaleFactor

variable (a : ScaleFactor) {t : ℝ}

theorem ne_zero (ht : t ∈ a.times) : a.toFun t ≠ 0 := (a.pos t ht).ne'

theorem hasDerivAt (ht : t ∈ a.times) : HasDerivAt a.toFun (deriv a.toFun t) t :=
  ((a.smooth.contDiffAt (a.isOpen_times.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt

theorem contDiffOn_deriv : ContDiffOn ℝ ∞ (deriv a.toFun) a.times :=
  a.smooth.deriv_of_isOpen a.isOpen_times (by simp)

theorem hasDerivAt_deriv (ht : t ∈ a.times) :
    HasDerivAt (deriv a.toFun) (deriv (deriv a.toFun) t) t :=
  ((a.contDiffOn_deriv.contDiffAt (a.isOpen_times.mem_nhds ht)).differentiableAt
    (by simp)).hasDerivAt

/-- `a'` does not increase where `a'' ≤ 0`. -/
theorem antitoneOn_deriv {s : Set ℝ} (hs : Convex ℝ s) (hsa : s ⊆ a.times)
    (h : ∀ t ∈ s, deriv (deriv a.toFun) t ≤ 0) : AntitoneOn (deriv a.toFun) s :=
  antitoneOn_of_hasDerivWithinAt_nonpos hs (a.contDiffOn_deriv.continuousOn.mono hsa)
    (fun _ ht => (a.hasDerivAt_deriv (hsa (interior_subset ht))).hasDerivWithinAt)
    fun t ht => h t (interior_subset ht)

/-- `a'` does not decrease where `a'' ≥ 0`. -/
theorem monotoneOn_deriv {s : Set ℝ} (hs : Convex ℝ s) (hsa : s ⊆ a.times)
    (h : ∀ t ∈ s, 0 ≤ deriv (deriv a.toFun) t) : MonotoneOn (deriv a.toFun) s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs (a.contDiffOn_deriv.continuousOn.mono hsa)
    (fun _ ht => (a.hasDerivAt_deriv (hsa (interior_subset ht))).hasDerivWithinAt)
    fun t ht => h t (interior_subset ht)

end ScaleFactor

/-- The region `x⁰ ∈ a.times`, `r > 0`, `1 - k r² > 0`, `0 < θ < π` of the coordinates
`(x⁰, r, θ, φ)`. -/
def flrwDomain (a : ScaleFactor) (k : ℝ) : Set (Fin 4 → ℝ) :=
  {y | y 0 ∈ a.times ∧ 0 < y 1 ∧ 0 < 1 - k * y 1 ^ 2 ∧ 0 < y 2 ∧ y 2 < Real.pi}

theorem isOpen_flrwDomain (a : ScaleFactor) (k : ℝ) : IsOpen (flrwDomain a k) :=
  (a.isOpen_times.preimage (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt continuous_const (continuous_const.sub
          (continuous_const.mul ((continuous_apply 1).pow 2)))).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter
          (isOpen_lt (continuous_apply 2) continuous_const))))

/-- The chart is not empty at any time of the model. -/
theorem exists_mem_flrwDomain (a : ScaleFactor) (k : ℝ) {t : ℝ} (ht : t ∈ a.times) :
    ∃ y ∈ flrwDomain a k, y 0 = t := by
  set r : ℝ := (|k| + 1)⁻¹ with hr
  have hk : 0 < |k| + 1 := by positivity
  have hr0 : 0 < r := inv_pos.2 hk
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg k])
  have hkr : k * r ^ 2 < 1 := by
    have h1 : |k| * r < 1 := by
      rw [hr, ← div_eq_mul_inv, div_lt_one hk]
      linarith
    calc k * r ^ 2 ≤ |k| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg r)
      _ = |k| * r * r := by ring
      _ ≤ |k| * r * 1 := mul_le_mul_of_nonneg_left hr1 (mul_nonneg (abs_nonneg k) hr0.le)
      _ < 1 := by rwa [mul_one]
  refine ⟨![t, r, Real.pi / 2, 0], ⟨ht, hr0, ?_, ?_, ?_⟩, rfl⟩
  · exact sub_pos.2 hkr
  · exact div_pos Real.pi_pos two_pos
  · exact half_lt_self Real.pi_pos

/-- The diagonal entries `1, -a²/(1 - k r²), -a² r², -a² r² sin² θ`. -/
noncomputable def flrwDiagonal (a : ScaleFactor) (k : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ => 1, fun y => -a.toFun (y 0) ^ 2 * (1 - k * y 1 ^ 2)⁻¹,
    fun y => -a.toFun (y 0) ^ 2 * y 1 ^ 2,
    fun y => -a.toFun (y 0) ^ 2 * y 1 ^ 2 * Real.sin (y 2) ^ 2]

variable {a : ScaleFactor} {k : ℝ} {y : Fin 4 → ℝ}

private theorem facts (hy : y ∈ flrwDomain a k) :
    a.toFun (y 0) ≠ 0 ∧ y 1 ≠ 0 ∧ 1 - k * y 1 ^ 2 ≠ 0 ∧ Real.sin (y 2) ≠ 0 :=
  ⟨a.ne_zero hy.1, hy.2.1.ne', hy.2.2.1.ne',
    (Real.sin_pos_of_pos_of_lt_pi hy.2.2.2.1 hy.2.2.2.2).ne'⟩

theorem contDiffOn_flrwDiagonal (i : Fin 4) :
    ContDiffOn ℝ ∞ (flrwDiagonal a k i) (flrwDomain a k) := by
  intro y hy
  obtain ⟨-, -, hw, -⟩ := facts hy
  have h0 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 0) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 1) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 2) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => a.toFun (z 0)) y :=
    (a.smooth.contDiffAt (a.isOpen_times.mem_nhds hy.1)).comp y h0
  refine ContDiffAt.contDiffWithinAt ?_
  fin_cases i
  · exact contDiffAt_const
  · exact (ha.pow 2).neg.mul ((contDiffAt_const.sub (contDiffAt_const.mul (hr.pow 2))).inv hw)
  · exact (ha.pow 2).neg.mul (hr.pow 2)
  · exact ((ha.pow 2).neg.mul (hr.pow 2)).mul (hθ.sin.pow 2)

theorem flrwDiagonal_ne_zero (hy : y ∈ flrwDomain a k) (i : Fin 4) :
    flrwDiagonal a k i y ≠ 0 := by
  obtain ⟨ha, hr, hw, hs⟩ := facts hy
  have h2 : -a.toFun (y 0) ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 ha)
  fin_cases i
  · exact one_ne_zero
  · exact mul_ne_zero h2 (inv_ne_zero hw)
  · exact mul_ne_zero h2 (pow_ne_zero 2 hr)
  · exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hr)) (pow_ne_zero 2 hs)

/-- The **Friedmann–Lemaître–Robertson–Walker metric** with the scale factor `a` and the spatial
curvature `k`. -/
noncomputable def flrwMetric (a : ScaleFactor) (k : ℝ) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (flrwDomain a k) (isOpen_flrwDomain a k) (flrwDiagonal a k)
    contDiffOn_flrwDiagonal (fun _ hy => flrwDiagonal_ne_zero hy)

theorem flrwMetric_toFun (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) :
    (flrwMetric a k).toFun y = Matrix.diagonal fun i => flrwDiagonal a k i y := rfl

@[simp] theorem flrwDiagonal_zero (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) :
    flrwDiagonal a k 0 y = 1 := rfl

/-- The line element: `g(v, v) = (v⁰)² - a² (v_r²/(1 - k r²) + r² v_θ² + r² sin² θ v_φ²)`. -/
theorem dotProduct_flrwMetric_mulVec_self (a : ScaleFactor) (k : ℝ) (y v : Fin 4 → ℝ) :
    v ⬝ᵥ ((flrwMetric a k).toFun y *ᵥ v)
      = v 0 ^ 2 - a.toFun (y 0) ^ 2 * (v 1 ^ 2 / (1 - k * y 1 ^ 2) + y 1 ^ 2 * v 2 ^ 2
        + y 1 ^ 2 * Real.sin (y 2) ^ 2 * v 3 ^ 2) := by
  simp only [flrwMetric_toFun, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, flrwDiagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### Christoffel symbols -/

/-- The derivatives `∂_c h_i` of the diagonal entries, as the entry `(c, i)`. -/
private noncomputable def diagonalDeriv (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let A := a.toFun (y 0)
  let A1 := deriv a.toFun (y 0)
  let r := y 1
  let w := 1 - k * r ^ 2
  let s := Real.sin (y 2)
  let q := Real.cos (y 2)
  !![0, -(2 * A * A1) / w, -(2 * A * A1) * r ^ 2, -(2 * A * A1) * r ^ 2 * s ^ 2;
    0, -A ^ 2 * (2 * k * r) / w ^ 2, -A ^ 2 * (2 * r), -A ^ 2 * (2 * r) * s ^ 2;
    0, 0, 0, -A ^ 2 * r ^ 2 * (2 * s * q);
    0, 0, 0, 0]

private theorem hasDerivAt_w (k r : ℝ) :
    HasDerivAt (fun s => 1 - k * s ^ 2) (-(2 * k * r)) r := by
  refine (((hasDerivAt_pow 2 r).const_mul k).const_sub 1).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun s => Real.sin s ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  refine ((Real.hasDerivAt_sin θ).fun_pow 2).congr_deriv ?_
  push_cast
  ring

private theorem partialDeriv_diagonal (hy : y ∈ flrwDomain a k) (c i : Fin 4) :
    partialDeriv c (flrwDiagonal a k i) y = diagonalDeriv a k y c i := by
  obtain ⟨-, -, hw, -⟩ := facts hy
  have hA : HasDerivAt (fun t => -a.toFun t ^ 2) (-(2 * a.toFun (y 0) * deriv a.toFun (y 0)))
      (y 0) := by
    refine ((a.hasDerivAt hy.1).fun_pow 2).neg.congr_deriv ?_
    push_cast
    ring
  have hr : HasDerivAt (fun r : ℝ => r ^ 2) (2 * y 1) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).congr_deriv ?_
    push_cast
    ring
  have hiw : HasDerivAt (fun r => (1 - k * r ^ 2)⁻¹) (2 * k * y 1 / (1 - k * y 1 ^ 2) ^ 2)
      (y 1) := by
    refine ((hasDerivAt_w k (y 1)).fun_inv hw).congr_deriv ?_
    rw [neg_neg]
  fin_cases i
  · change partialDeriv c (fun _ => (1 : ℝ)) y = _
    rw [partialDeriv_const]
    fin_cases c <;> rfl
  · change partialDeriv c (fun z => -a.toFun (z 0) ^ 2 * (1 - k * z 1 ^ 2)⁻¹) y = _
    rw [partialDeriv_coord_mul (F := fun t => -a.toFun t ^ 2) (G := fun r => (1 - k * r ^ 2)⁻¹)
      hA hiw]
    fin_cases c <;> simp [diagonalDeriv] <;> ring
  · change partialDeriv c (fun z => -a.toFun (z 0) ^ 2 * z 1 ^ 2) y = _
    rw [partialDeriv_coord_mul (F := fun t => -a.toFun t ^ 2) (G := fun r => r ^ 2) hA hr]
    fin_cases c <;> simp [diagonalDeriv]
  · change partialDeriv c (fun z => -a.toFun (z 0) ^ 2 * z 1 ^ 2 * Real.sin (z 2) ^ 2) y = _
    rw [partialDeriv_coord_mul₃ (F := fun t => -a.toFun t ^ 2) (G := fun r => r ^ 2)
      (K := fun θ => Real.sin θ ^ 2) hA hr (hasDerivAt_sin_sq _)]
    fin_cases c <;> simp [diagonalDeriv]

/-- The Christoffel symbols of the metric, `(Γ_c)^a_b`. -/
private noncomputable def symbols (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let H := deriv a.toFun (y 0) / a.toFun (y 0)
  let P := a.toFun (y 0) * deriv a.toFun (y 0)
  let r := y 1
  let s := Real.sin (y 2)
  let q := Real.cos (y 2)
  ![!![0, 0, 0, 0; 0, H, 0, 0; 0, 0, H, 0; 0, 0, 0, H],
    !![0, P * (1 - k * r ^ 2)⁻¹, 0, 0; H, k * r * (1 - k * r ^ 2)⁻¹, 0, 0;
      0, 0, r⁻¹, 0; 0, 0, 0, r⁻¹],
    !![0, 0, P * r ^ 2, 0; 0, 0, -(r * (1 - k * r ^ 2)), 0; H, r⁻¹, 0, 0; 0, 0, 0, q / s],
    !![0, 0, 0, P * r ^ 2 * s ^ 2; 0, 0, 0, -(r * (1 - k * r ^ 2)) * s ^ 2;
      0, 0, 0, -(s * q); H, r⁻¹, q / s, 0]]

private theorem christoffel_flrw (hy : y ∈ flrwDomain a k) (c : Fin 4) :
    (flrwMetric a k).christoffel y c = symbols a k y c := by
  obtain ⟨ha, hr, hw, hs⟩ := facts hy
  ext i j
  rw [flrwMetric, ChartMetric.christoffel_ofDiagonal hy]
  simp only [partialDeriv_diagonal hy]
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [diagonalDeriv, symbols, flrwDiagonal] <;> field_simp

/-- The term `Γ^μ_{αβ} v^α v^β` of the geodesic equation. -/
theorem geodesicTerm_flrwMetric (hy : y ∈ flrwDomain a k) (v : Fin 4 → ℝ) :
    geodesicTerm (flrwMetric a k) y v
      = ![a.toFun (y 0) * deriv a.toFun (y 0) * (v 1 ^ 2 / (1 - k * y 1 ^ 2)
            + y 1 ^ 2 * v 2 ^ 2 + y 1 ^ 2 * Real.sin (y 2) ^ 2 * v 3 ^ 2),
          2 * (deriv a.toFun (y 0) / a.toFun (y 0)) * v 0 * v 1
            + k * y 1 / (1 - k * y 1 ^ 2) * v 1 ^ 2
            - y 1 * (1 - k * y 1 ^ 2) * (v 2 ^ 2 + Real.sin (y 2) ^ 2 * v 3 ^ 2),
          2 * (deriv a.toFun (y 0) / a.toFun (y 0)) * v 0 * v 2 + 2 / y 1 * v 1 * v 2
            - Real.sin (y 2) * Real.cos (y 2) * v 3 ^ 2,
          2 * (deriv a.toFun (y 0) / a.toFun (y 0)) * v 0 * v 3 + 2 / y 1 * v 1 * v 3
            + 2 * (Real.cos (y 2) / Real.sin (y 2)) * v 2 * v 3] := by
  obtain ⟨ha, hr, hw, hs⟩ := facts hy
  simp only [geodesicTerm, christoffel_flrw hy]
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_four, symbols, Matrix.mulVec, dotProduct] <;> ring

/-! ### Curvature -/

/-- `∂_c Γ_d`: the symbols depend on `x⁰`, `r` and `θ`. -/
private noncomputable def symbolsDeriv (a : ScaleFactor) (k : ℝ) (y : Fin 4 → ℝ) (c d : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let A := a.toFun (y 0)
  let A1 := deriv a.toFun (y 0)
  let A2 := deriv (deriv a.toFun) (y 0)
  let H1 := A2 / A - A1 ^ 2 / A ^ 2
  let P := A * A1
  let P1 := A1 ^ 2 + A * A2
  let r := y 1
  let w := 1 - k * r ^ 2
  let s := Real.sin (y 2)
  let q := Real.cos (y 2)
  if c = 0 then
    ![!![0, 0, 0, 0; 0, H1, 0, 0; 0, 0, H1, 0; 0, 0, 0, H1],
      !![0, P1 * w⁻¹, 0, 0; H1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, P1 * r ^ 2, 0; 0, 0, 0, 0; H1, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, P1 * r ^ 2 * s ^ 2; 0, 0, 0, 0; 0, 0, 0, 0; H1, 0, 0, 0]] d
  else if c = 1 then
    ![0,
      !![0, P * (2 * k * r / w ^ 2), 0, 0; 0, k * (1 + k * r ^ 2) / w ^ 2, 0, 0;
        0, 0, -(r ^ 2)⁻¹, 0; 0, 0, 0, -(r ^ 2)⁻¹],
      !![0, 0, P * (2 * r), 0; 0, 0, -(1 - 3 * k * r ^ 2), 0; 0, -(r ^ 2)⁻¹, 0, 0;
        0, 0, 0, 0],
      !![0, 0, 0, P * (2 * r) * s ^ 2; 0, 0, 0, -(1 - 3 * k * r ^ 2) * s ^ 2; 0, 0, 0, 0;
        0, -(r ^ 2)⁻¹, 0, 0]] d
  else if c = 2 then
    ![0, 0,
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(s ^ 2)⁻¹],
      !![0, 0, 0, P * r ^ 2 * (2 * s * q); 0, 0, 0, -(r * w) * (2 * s * q);
        0, 0, 0, s ^ 2 - q ^ 2; 0, 0, -(s ^ 2)⁻¹, 0]] d
  else 0

private theorem matrixDeriv_symbols (hy : y ∈ flrwDomain a k) (c d : Fin 4) :
    matrixDeriv c (fun z => symbols a k z d) y = symbolsDeriv a k y c d := by
  obtain ⟨ha, hr, hw, hs⟩ := facts hy
  have hA := a.hasDerivAt hy.1
  have hA1 := a.hasDerivAt_deriv hy.1
  have hH : HasDerivAt (fun t => deriv a.toFun t / a.toFun t)
      (deriv (deriv a.toFun) (y 0) / a.toFun (y 0)
        - deriv a.toFun (y 0) ^ 2 / a.toFun (y 0) ^ 2) (y 0) := by
    refine (hA1.fun_div hA ha).congr_deriv ?_
    field_simp
  have hP : HasDerivAt (fun t => a.toFun t * deriv a.toFun t)
      (deriv a.toFun (y 0) ^ 2 + a.toFun (y 0) * deriv (deriv a.toFun) (y 0)) (y 0) := by
    refine (hA.fun_mul hA1).congr_deriv ?_
    ring
  have hid := hasDerivAt_id (y 1)
  have hw' := hasDerivAt_w k (y 1)
  have hiw : HasDerivAt (fun r => (1 - k * r ^ 2)⁻¹) (2 * k * y 1 / (1 - k * y 1 ^ 2) ^ 2)
      (y 1) := by
    refine (hw'.fun_inv hw).congr_deriv ?_
    rw [neg_neg]
  have hkr : HasDerivAt (fun r => k * r * (1 - k * r ^ 2)⁻¹)
      (k * (1 + k * y 1 ^ 2) / (1 - k * y 1 ^ 2) ^ 2) (y 1) := by
    refine ((hid.const_mul k).fun_mul hiw).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hrinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(y 1 ^ 2)⁻¹) (y 1) := hasDerivAt_inv hr
  have hr2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * y 1) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).congr_deriv ?_
    push_cast
    ring
  have hrw : HasDerivAt (fun r => -(r * (1 - k * r ^ 2))) (-(1 - 3 * k * y 1 ^ 2)) (y 1) := by
    refine (hid.fun_mul hw').neg.congr_deriv ?_
    simp only [id_eq]
    ring
  have hsin := Real.hasDerivAt_sin (y 2)
  have hcos := Real.hasDerivAt_cos (y 2)
  have hcot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(Real.sin (y 2) ^ 2)⁻¹) (y 2) := by
    refine (hcos.fun_div hsin hs).congr_deriv ?_
    field_simp
    linear_combination -Real.sin_sq_add_cos_sq (y 2)
  have hsc : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      (Real.sin (y 2) ^ 2 - Real.cos (y 2) ^ 2) (y 2) := by
    refine (hsin.fun_mul hcos).neg.congr_deriv ?_
    ring
  have hs2 := hasDerivAt_sin_sq (y 2)
  have eH : partialDeriv c (fun z => deriv a.toFun (z 0) / a.toFun (z 0)) y = _ :=
    partialDeriv_coord (F := fun t => deriv a.toFun t / a.toFun t) hH c
  have ePw : partialDeriv c
      (fun z => a.toFun (z 0) * deriv a.toFun (z 0) * (1 - k * z 1 ^ 2)⁻¹) y = _ :=
    partialDeriv_coord_mul (F := fun t => a.toFun t * deriv a.toFun t)
      (G := fun r => (1 - k * r ^ 2)⁻¹) hP hiw c
  have ekr : partialDeriv c (fun z => k * z 1 * (1 - k * z 1 ^ 2)⁻¹) y = _ :=
    partialDeriv_coord (F := fun r => k * r * (1 - k * r ^ 2)⁻¹) hkr c
  have erinv : partialDeriv c (fun z => (z 1)⁻¹) y = _ :=
    partialDeriv_coord (F := fun r => r⁻¹) hrinv c
  have ePr : partialDeriv c (fun z => a.toFun (z 0) * deriv a.toFun (z 0) * z 1 ^ 2) y = _ :=
    partialDeriv_coord_mul (F := fun t => a.toFun t * deriv a.toFun t) (G := fun r => r ^ 2)
      hP hr2 c
  have erw : partialDeriv c (fun z => -(z 1 * (1 - k * z 1 ^ 2))) y = _ :=
    partialDeriv_coord (F := fun r => -(r * (1 - k * r ^ 2))) hrw c
  have ecot : partialDeriv c (fun z => Real.cos (z 2) / Real.sin (z 2)) y = _ :=
    partialDeriv_coord (F := fun θ => Real.cos θ / Real.sin θ) hcot c
  have ePrs : partialDeriv c
      (fun z => a.toFun (z 0) * deriv a.toFun (z 0) * z 1 ^ 2 * Real.sin (z 2) ^ 2) y = _ :=
    partialDeriv_coord_mul₃ (F := fun t => a.toFun t * deriv a.toFun t) (G := fun r => r ^ 2)
      (K := fun θ => Real.sin θ ^ 2) hP hr2 hs2 c
  have erws : partialDeriv c
      (fun z => -(z 1 * (1 - k * z 1 ^ 2)) * Real.sin (z 2) ^ 2) y = _ :=
    partialDeriv_coord_mul (F := fun r => -(r * (1 - k * r ^ 2))) (G := fun θ => Real.sin θ ^ 2)
      hrw hs2 c
  have esc : partialDeriv c (fun z => -(Real.sin (z 2) * Real.cos (z 2))) y = _ :=
    partialDeriv_coord (F := fun θ => -(Real.sin θ * Real.cos θ)) hsc c
  ext i j
  rw [matrixDeriv_apply]
  fin_cases d <;> fin_cases i <;> fin_cases j <;>
    simp only [symbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, partialDeriv_const, eH, ePw, ekr, erinv, ePr, erw, ecot, ePrs,
      erws, esc] <;>
    fin_cases c <;> simp [symbolsDeriv]

private theorem riemann_flrw (hy : y ∈ flrwDomain a k) (c d : Fin 4) :
    (flrwMetric a k).riemann y c d
      = symbolsDeriv a k y c d - symbolsDeriv a k y d c + symbols a k y c * symbols a k y d
        - symbols a k y d * symbols a k y c := by
  have h : ∀ d, (fun z => (flrwMetric a k).christoffel z d)
      =ᶠ[𝓝 y] fun z => symbols a k z d := fun d =>
    Filter.eventually_of_mem ((isOpen_flrwDomain a k).mem_nhds hy)
      fun z hz => christoffel_flrw hz d
  rw [ChartMetric.riemann, matrixDeriv_congr (h d), matrixDeriv_congr (h c),
    matrixDeriv_symbols hy, matrixDeriv_symbols hy, christoffel_flrw hy, christoffel_flrw hy]

/-- The **Ricci tensor**: `R_00 = -3 a''/a` and `R_ij = -(a''/a + 2 (a'² + k)/a²) g_ij`. -/
theorem ricci_flrwMetric (hy : y ∈ flrwDomain a k) :
    (flrwMetric a k).ricci y = Matrix.diagonal fun i =>
      if i = 0 then -3 * deriv (deriv a.toFun) (y 0) / a.toFun (y 0)
      else -(deriv (deriv a.toFun) (y 0) / a.toFun (y 0)
          + 2 * (deriv a.toFun (y 0) ^ 2 + k) / a.toFun (y 0) ^ 2) * flrwDiagonal a k i y := by
  obtain ⟨ha, hr, hw, hs⟩ := facts hy
  have hpyth := Real.sin_sq_add_cos_sq (y 2)
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_flrw hy]
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, symbols, symbolsDeriv, flrwDiagonal, Matrix.mul_apply]
  all_goals field_simp
  all_goals try
    rw [mul_div_cancel_right₀ k (show 1 - y 1 ^ 2 * k ≠ 0 by rwa [mul_comm])]
  all_goals first
    | ring1
    | linear_combination (-1 : ℝ) * hpyth

/-- **The Einstein tensor**: `G_00 = 3 (a'² + k)/a²`,
`G_ij = (2 a''/a + (a'² + k)/a²) g_ij`, and the other components vanish. -/
theorem einstein_flrwMetric (hy : y ∈ flrwDomain a k) :
    (flrwMetric a k).einstein y = Matrix.diagonal fun i =>
      if i = 0 then 3 * (deriv a.toFun (y 0) ^ 2 + k) / a.toFun (y 0) ^ 2
      else (2 * deriv (deriv a.toFun) (y 0) / a.toFun (y 0)
          + (deriv a.toFun (y 0) ^ 2 + k) / a.toFun (y 0) ^ 2) * flrwDiagonal a k i y := by
  have hinv : (flrwMetric a k).inverse y
      = Matrix.diagonal fun i => (flrwDiagonal a k i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have hR : (flrwMetric a k).scalarCurvature y
      = -6 * (deriv (deriv a.toFun) (y 0) / a.toFun (y 0)
        + (deriv a.toFun (y 0) ^ 2 + k) / a.toFun (y 0) ^ 2) := by
    have h : ∀ i : Fin 4, i ≠ 0 → ∀ q : ℝ,
        (flrwDiagonal a k i y)⁻¹ * (q * flrwDiagonal a k i y) = q := fun i _ q => by
      have := flrwDiagonal_ne_zero hy i
      field_simp
    rw [ChartMetric.scalarCurvature, hinv, ricci_flrwMetric hy, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_four]
    simp only [Fin.reduceEq, ↓reduceIte, flrwDiagonal_zero,
      h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    ring
  rw [ChartMetric.einstein, hR, ricci_flrwMetric hy, flrwMetric_toFun, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  refine congrArg _ (funext fun i => ?_)
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, flrwDiagonal_zero]
    ring
  · simp only [ite_eq_right hi, Pi.smul_apply, smul_eq_mul]
    ring

end PhysicsMath.Relativity.Cosmology
