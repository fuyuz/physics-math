module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# The Schwarzschild metric

In the coordinates `(t, r, θ, φ)`, where `x⁰ = t = c · time`, the metric

`g = diag(1 - r_s/r, -(1 - r_s/r)⁻¹, -r², -r² sin² θ)`

solves the vacuum Einstein equation on `r > r_s ≥ 0`, `0 < θ < π`. For `r_s = 0` it is flat space in
spherical coordinates.

Only this exterior region of one chart is described. The horizon `r = r_s`, the interior, the axis
`sin θ = 0`, the singularity and the maximal extension are not covered. For the uniqueness see
`BlackHoles/Birkhoff.lean`, for the relation of `r_s` to a mass `BlackHoles/Mass.lean`.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Main results
- `ricci_schwarzschildMetric`: the Ricci tensor vanishes
- `satisfiesEinsteinEquation_schwarzschildMetric`: it solves the vacuum equation with `Λ = 0`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
- R. M. Wald, *General Relativity*, §6.1
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

/-- The exterior region `r > r_s`, `0 < θ < π` of the coordinates `(t, r, θ, φ)`. -/
def schwarzschildDomain (rs : ℝ) : Set (Fin 4 → ℝ) :=
  {y | rs < y 1 ∧ 0 < y 2 ∧ y 2 < Real.pi}

theorem isOpen_schwarzschildDomain (rs : ℝ) : IsOpen (schwarzschildDomain rs) :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const))

/-- The diagonal entries of the Schwarzschild metric. -/
noncomputable def schwarzschildDiagonal (rs : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun y => 1 - rs / y 1, fun y => -(1 - rs / y 1)⁻¹, fun y => -(y 1) ^ 2,
    fun y => -(y 1) ^ 2 * Real.sin (y 2) ^ 2]

variable {rs : ℝ} {y : Fin 4 → ℝ}

/-- `1 - r_s/r` is positive for `r > r_s`, `r > 0`. -/
theorem one_sub_div_pos_of_lt {r : ℝ} (h0 : 0 < r) (h : rs < r) : 0 < 1 - rs / r :=
  sub_pos.2 ((div_lt_one h0).2 h)

/-- In the exterior region `r`, `r - r_s`, `1 - r_s/r` and `sin θ` do not vanish. -/
theorem ne_zero_of_mem (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) :
    y 1 ≠ 0 ∧ y 1 - rs ≠ 0 ∧ 1 - rs / y 1 ≠ 0 ∧ Real.sin (y 2) ≠ 0 := by
  have h1 : 0 < y 1 := lt_of_le_of_lt hrs hy.1
  have h2 : y 1 - rs ≠ 0 := (sub_pos.2 hy.1).ne'
  refine ⟨h1.ne', h2, ?_, (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'⟩
  rw [one_sub_div h1.ne']
  exact div_ne_zero h2 h1.ne'

theorem contDiffOn_schwarzschildDiagonal (hrs : 0 ≤ rs) (a : Fin 4) :
    ContDiffOn ℝ ∞ (schwarzschildDiagonal rs a) (schwarzschildDomain rs) := by
  intro y hy
  obtain ⟨h1, -, h3, -⟩ := ne_zero_of_mem hrs hy
  have hr : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 1) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 2) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => 1 - rs / z 1) y :=
    contDiffAt_const.sub (contDiffAt_const.div hr h1)
  refine ContDiffAt.contDiffWithinAt ?_
  fin_cases a
  · exact hf
  · exact (hf.inv h3).neg
  · exact (hr.pow 2).neg
  · exact (hr.pow 2).neg.mul (hθ.sin.pow 2)

theorem schwarzschildDiagonal_ne_zero (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) (a : Fin 4) :
    schwarzschildDiagonal rs a y ≠ 0 := by
  obtain ⟨h1, -, h3, h4⟩ := ne_zero_of_mem hrs hy
  fin_cases a
  · exact h3
  · exact neg_ne_zero.2 (inv_ne_zero h3)
  · exact neg_ne_zero.2 (pow_ne_zero 2 h1)
  · exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 h1)) (pow_ne_zero 2 h4)

/-- The **Schwarzschild metric** with the Schwarzschild radius `r_s ≥ 0`. -/
noncomputable def schwarzschildMetric (rs : ℝ) (hrs : 0 ≤ rs) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (schwarzschildDomain rs) (isOpen_schwarzschildDomain rs)
    (schwarzschildDiagonal rs) (contDiffOn_schwarzschildDiagonal hrs)
    (fun _ hy => schwarzschildDiagonal_ne_zero hrs hy)

/-- The partial derivative of a function of a single coordinate. -/
private theorem partialDeriv_comp_coord {F : ℝ → ℝ} {F' : ℝ} {k : Fin 4}
    (hF : HasDerivAt F F' (y k)) (c : Fin 4) :
    partialDeriv c (fun z => F (z k)) y = if c = k then F' else 0 := by
  have h : HasFDerivAt (fun z : Fin 4 → ℝ => F (z k))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) y :=
    hF.comp_hasFDerivAt y (hasFDerivAt_apply k y)
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- The derivatives `∂_c h_a` of the diagonal entries, as the entry `(c, a)`. -/
private noncomputable def diagonalDeriv (rs : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
    rs / y 1 ^ 2, rs / (y 1 - rs) ^ 2, -(2 * y 1), -(2 * y 1) * Real.sin (y 2) ^ 2;
    0, 0, 0, -(y 1) ^ 2 * (2 * Real.sin (y 2) * Real.cos (y 2));
    0, 0, 0, 0]

private theorem partialDeriv_diagonal (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs)
    (c a : Fin 4) :
    partialDeriv c (schwarzschildDiagonal rs a) y = diagonalDeriv rs y c a := by
  obtain ⟨h1, h2, h3, -⟩ := ne_zero_of_mem hrs hy
  have hf : HasDerivAt (fun r : ℝ => 1 - rs / r) (rs / y 1 ^ 2) (y 1) := by
    refine (((hasDerivAt_inv h1).const_mul rs).const_sub 1).congr_deriv ?_
    field_simp
  have hf' : HasDerivAt (fun r : ℝ => -(1 - rs / r)⁻¹) (rs / (y 1 - rs) ^ 2) (y 1) := by
    refine (hf.inv h3).neg.congr_deriv ?_
    field_simp
  have hr : HasDerivAt (fun r : ℝ => -r ^ 2) (-(2 * y 1)) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).neg.congr_deriv ?_
    ring
  have hs : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine ((Real.hasDerivAt_sin (y 2)).pow 2).congr_deriv ?_
    ring
  have hmix : partialDeriv c (fun z => -(z 1) ^ 2 * Real.sin (z 2) ^ 2) y
      = (if c = 1 then -(2 * y 1) else 0) * Real.sin (y 2) ^ 2
        + -(y 1) ^ 2 * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0) := by
    have d1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => -(z 1) ^ 2) y := by fun_prop
    have d2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sin (z 2) ^ 2) y := by fun_prop
    rw [partialDeriv_mul d1 d2, partialDeriv_comp_coord (F := fun r => -r ^ 2) hr,
      partialDeriv_comp_coord (F := fun θ => Real.sin θ ^ 2) hs]
  fin_cases a
  · change partialDeriv c (fun z => 1 - rs / z 1) y = _
    rw [partialDeriv_comp_coord (F := fun r => 1 - rs / r) hf]
    fin_cases c <;> rfl
  · change partialDeriv c (fun z => -(1 - rs / z 1)⁻¹) y = _
    rw [partialDeriv_comp_coord (F := fun r => -(1 - rs / r)⁻¹) hf']
    fin_cases c <;> rfl
  · change partialDeriv c (fun z => -(z 1) ^ 2) y = _
    rw [partialDeriv_comp_coord (F := fun r => -r ^ 2) hr]
    fin_cases c <;> rfl
  · change partialDeriv c (fun z => -(z 1) ^ 2 * Real.sin (z 2) ^ 2) y = _
    rw [hmix]
    fin_cases c <;> simp [diagonalDeriv]

/-- The Christoffel symbols of the Schwarzschild metric, `(Γ_c)^a_b`. -/
private noncomputable def symbols (rs : ℝ) (y : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, rs / (2 * y 1 * (y 1 - rs)), 0, 0;
      rs * (y 1 - rs) / (2 * y 1 ^ 3), 0, 0, 0;
      0, 0, 0, 0;
      0, 0, 0, 0],
    !![rs / (2 * y 1 * (y 1 - rs)), 0, 0, 0;
      0, -(rs / (2 * y 1 * (y 1 - rs))), 0, 0;
      0, 0, (y 1)⁻¹, 0;
      0, 0, 0, (y 1)⁻¹],
    !![0, 0, 0, 0;
      0, 0, -(y 1 - rs), 0;
      0, (y 1)⁻¹, 0, 0;
      0, 0, 0, Real.cos (y 2) / Real.sin (y 2)],
    !![0, 0, 0, 0;
      0, 0, 0, -(y 1 - rs) * Real.sin (y 2) ^ 2;
      0, 0, 0, -(Real.sin (y 2) * Real.cos (y 2));
      0, (y 1)⁻¹, Real.cos (y 2) / Real.sin (y 2), 0]]

private theorem christoffel_schwarzschild (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs)
    (c : Fin 4) : (schwarzschildMetric rs hrs).christoffel y c = symbols rs y c := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_zero_of_mem hrs hy
  ext a b
  rw [schwarzschildMetric, ChartMetric.christoffel_ofDiagonal hy]
  simp only [partialDeriv_diagonal hrs hy]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [diagonalDeriv, symbols, schwarzschildDiagonal] <;> field_simp <;> ring

/-- `∂_c Γ_d`: only the derivatives in `r` and `θ` are nonzero. -/
private noncomputable def symbolsDeriv (rs : ℝ) (y : Fin 4 → ℝ) (c d : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let dA := -(rs * (2 * y 1 - rs)) / (2 * y 1 ^ 2 * (y 1 - rs) ^ 2)
  let dB := rs * (3 * rs - 2 * y 1) / (2 * y 1 ^ 4)
  let s := Real.sin (y 2)
  let k := Real.cos (y 2)
  if c = 1 then
    ![!![0, dA, 0, 0; dB, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![dA, 0, 0, 0; 0, -dA, 0, 0; 0, 0, -(y 1 ^ 2)⁻¹, 0; 0, 0, 0, -(y 1 ^ 2)⁻¹],
      !![0, 0, 0, 0; 0, 0, -1, 0; 0, -(y 1 ^ 2)⁻¹, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, 0, -s ^ 2; 0, 0, 0, 0; 0, -(y 1 ^ 2)⁻¹, 0, 0]] d
  else if c = 2 then
    ![0, 0,
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(s ^ 2)⁻¹],
      !![0, 0, 0, 0; 0, 0, 0, -(y 1 - rs) * (2 * s * k); 0, 0, 0, s ^ 2 - k ^ 2;
        0, 0, -(s ^ 2)⁻¹, 0]] d
  else 0

private theorem matrixDeriv_symbols (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs)
    (c d : Fin 4) :
    matrixDeriv c (fun z => symbols rs z d) y = symbolsDeriv rs y c d := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_zero_of_mem hrs hy
  have coordR : ∀ {F : ℝ → ℝ} {F' : ℝ}, HasDerivAt F F' (y 1) →
      partialDeriv c (fun z => F (z 1)) y = if c = 1 then F' else 0 :=
    fun h => partialDeriv_comp_coord h c
  have coordθ : ∀ {F : ℝ → ℝ} {F' : ℝ}, HasDerivAt F F' (y 2) →
      partialDeriv c (fun z => F (z 2)) y = if c = 2 then F' else 0 :=
    fun h => partialDeriv_comp_coord h c
  have hr := hasDerivAt_id (y 1)
  have hsub : HasDerivAt (fun r : ℝ => r - rs) 1 (y 1) := hr.sub_const rs
  have hA : HasDerivAt (fun r : ℝ => rs / (2 * r * (r - rs)))
      (-(rs * (2 * y 1 - rs)) / (2 * y 1 ^ 2 * (y 1 - rs) ^ 2)) (y 1) := by
    refine ((hasDerivAt_const (y 1) rs).fun_div ((hr.const_mul 2).fun_mul hsub)
      (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hB : HasDerivAt (fun r : ℝ => rs * (r - rs) / (2 * r ^ 3))
      (rs * (3 * rs - 2 * y 1) / (2 * y 1 ^ 4)) (y 1) := by
    refine ((hsub.const_mul rs).fun_div ((hasDerivAt_pow 3 (y 1)).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 h1))).congr_deriv ?_
    push_cast
    field_simp
    ring
  have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(y 1 ^ 2)⁻¹) (y 1) := hasDerivAt_inv h1
  have hsin := Real.hasDerivAt_sin (y 2)
  have hcos := Real.hasDerivAt_cos (y 2)
  have hcot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(Real.sin (y 2) ^ 2)⁻¹) (y 2) := by
    refine (hcos.fun_div hsin h4).congr_deriv ?_
    field_simp
    linear_combination -Real.sin_sq_add_cos_sq (y 2)
  have hsc : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      (Real.sin (y 2) ^ 2 - Real.cos (y 2) ^ 2) (y 2) := by
    refine (hsin.fun_mul hcos).neg.congr_deriv ?_
    ring
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine (hsin.pow 2).congr_deriv ?_
    ring
  have hmix : partialDeriv c (fun z => -(z 1 - rs) * Real.sin (z 2) ^ 2) y
      = (if c = 1 then -1 else 0) * Real.sin (y 2) ^ 2
        + -(y 1 - rs) * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0) := by
    have d1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => -(z 1 - rs)) y := by fun_prop
    have d2 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sin (z 2) ^ 2) y := by fun_prop
    rw [partialDeriv_mul d1 d2, coordR (F := fun r => -(r - rs)) hsub.neg, coordθ hs2]
  have eA := coordR hA
  have eB := coordR hB
  have eI := coordR hinv
  have eS : partialDeriv c (fun z => -(z 1 - rs)) y = if c = 1 then -1 else 0 :=
    coordR (F := fun r => -(r - rs)) hsub.neg
  have eNA : partialDeriv c (fun z => -(rs / (2 * z 1 * (z 1 - rs)))) y
      = if c = 1 then -(-(rs * (2 * y 1 - rs)) / (2 * y 1 ^ 2 * (y 1 - rs) ^ 2)) else 0 :=
    coordR (F := fun r => -(rs / (2 * r * (r - rs)))) hA.neg
  have eC := coordθ hcot
  have eSC := coordθ hsc
  ext a b
  rw [matrixDeriv_apply]
  fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [symbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, partialDeriv_const, eA, eB, eI, eS, eNA, eC, eSC, hmix] <;>
    fin_cases c <;> simp [symbolsDeriv]

private theorem riemann_schwarzschild (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs)
    (c d : Fin 4) :
    (schwarzschildMetric rs hrs).riemann y c d
      = symbolsDeriv rs y c d - symbolsDeriv rs y d c + symbols rs y c * symbols rs y d
        - symbols rs y d * symbols rs y c := by
  have h : ∀ d, (fun z => (schwarzschildMetric rs hrs).christoffel z d)
      =ᶠ[𝓝 y] fun z => symbols rs z d := fun d =>
    Filter.eventually_of_mem ((isOpen_schwarzschildDomain rs).mem_nhds hy)
      fun z hz => christoffel_schwarzschild hrs hz d
  rw [ChartMetric.riemann, matrixDeriv_congr (h d), matrixDeriv_congr (h c),
    matrixDeriv_symbols hrs hy, matrixDeriv_symbols hrs hy, christoffel_schwarzschild hrs hy,
    christoffel_schwarzschild hrs hy]

/-- The Ricci tensor of the Schwarzschild metric vanishes. -/
theorem ricci_schwarzschildMetric (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) :
    (schwarzschildMetric rs hrs).ricci y = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_zero_of_mem hrs hy
  have hpyth := Real.sin_sq_add_cos_sq (y 2)
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_schwarzschild hrs hy,
    Matrix.zero_apply]
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, symbols, symbolsDeriv, Matrix.mul_apply]
  all_goals field_simp
  all_goals first
    | ring1
    | linear_combination (-y 1) * hpyth

/-- **The Schwarzschild metric solves the vacuum Einstein equation.** -/
theorem satisfiesEinsteinEquation_schwarzschildMetric (hrs : 0 ≤ rs) (κ : ℝ) :
    SatisfiesEinsteinEquation (schwarzschildMetric rs hrs) 0 κ (fun _ => 0) :=
  (satisfiesEinsteinEquation_vacuum_iff κ).2 fun _ hy => ricci_schwarzschildMetric hrs hy

end PhysicsMath.Relativity.General
