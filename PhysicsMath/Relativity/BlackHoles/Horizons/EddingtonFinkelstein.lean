module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci

/-!
# Eddington–Finkelstein coordinates

In the coordinates `(v, r, θ, φ)` the metric

`ds² = f(r) dv² - 2 dv dr - r² (dθ² + sin² θ dφ²)`

is regular on all of `r > 0`, `0 < θ < π`, for any smooth function `f`, also where `f` vanishes or
is negative. Pure geometry; no physical assumption is used.

## Main definitions
- `eddingtonMetric`

## Main results
- `christoffel_eddingtonMetric_radial`
- `ricci_eddingtonMetric`
- `einstein_eddingtonMetric`

## References
- D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*,
  Phys. Rev. 110, 965 (1958)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

/-- The region `r > 0`, `0 < θ < π` of the coordinates `(v, r, θ, φ)`. -/
def eddingtonDomain : Set (Fin 4 → ℝ) := {y | 0 < y 1 ∧ 0 < y 2 ∧ y 2 < Real.pi}

theorem isOpen_eddingtonDomain : IsOpen eddingtonDomain :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const))

/-- The components of the metric. -/
noncomputable def eddingtonMatrix (f : ℝ → ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![f (y 1), -1, 0, 0; -1, 0, 0, 0; 0, 0, -(y 1) ^ 2, 0;
    0, 0, 0, -(y 1) ^ 2 * Real.sin (y 2) ^ 2]

/-- The inverse metric: `g^vv = 0`, `g^vr = -1`, `g^rr = -f`. -/
noncomputable def eddingtonInverse (f : ℝ → ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; -1, -f (y 1), 0, 0; 0, 0, -((y 1) ^ 2)⁻¹, 0;
    0, 0, 0, -((y 1) ^ 2 * Real.sin (y 2) ^ 2)⁻¹]

variable {f : ℝ → ℝ} {y : Fin 4 → ℝ}

private theorem facts (hy : y ∈ eddingtonDomain) : y 1 ≠ 0 ∧ Real.sin (y 2) ≠ 0 :=
  ⟨hy.1.ne', (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'⟩

private theorem eddingtonMatrix_mul_inverse (hy : y ∈ eddingtonDomain) :
    eddingtonMatrix f y * eddingtonInverse f y = 1 := by
  obtain ⟨h1, h2⟩ := facts hy
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp [eddingtonMatrix, eddingtonInverse] <;> field_simp

/-- The **Eddington–Finkelstein metric** `f(r) dv² - 2 dv dr - r² dΩ²`, for a function `f` that is
smooth on `r > 0`. -/
noncomputable def eddingtonMetric (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ChartMetric 4 where
  domain := eddingtonDomain
  isOpen_domain := isOpen_eddingtonDomain
  toFun := eddingtonMatrix f
  isSymm y _ := by
    refine Matrix.IsSymm.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [eddingtonMatrix]
  det_ne_zero y hy := by
    have h : (eddingtonMatrix f y).det * (eddingtonInverse f y).det = 1 := by
      rw [← Matrix.det_mul, eddingtonMatrix_mul_inverse hy, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one h
  smooth y hy a b := by
    have hr : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 1) y :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
    have hθ : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 2) y :=
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffAt
    have hF : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => f (z 1)) y :=
      (hf.contDiffAt (isOpen_Ioi.mem_nhds hy.1)).comp y hr
    fin_cases a <;> fin_cases b <;> simp [eddingtonMatrix] <;>
      first
        | exact contDiffAt_const
        | exact hF
        | exact (hr.pow 2).neg
        | exact ((hr.pow 2).mul (hθ.sin.pow 2)).neg

theorem eddingtonMetric_inverse (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hy : y ∈ eddingtonDomain) :
    (eddingtonMetric f hf).inverse y = eddingtonInverse f y :=
  Matrix.inv_eq_right_inv (eddingtonMatrix_mul_inverse hy)

/-! ### The Christoffel symbols -/

/-- The Christoffel symbols `(Γ_c)^a_b`, for `F = f(r)` and `p = f'(r)`. -/
private noncomputable def symbols (y : Fin 4 → ℝ) (F p : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![p / 2, 0, 0, 0; F * p / 2, -(p / 2), 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; -(p / 2), 0, 0, 0; 0, 0, (y 1)⁻¹, 0; 0, 0, 0, (y 1)⁻¹],
    !![0, 0, -(y 1), 0; 0, 0, -(F * y 1), 0; 0, (y 1)⁻¹, 0, 0;
      0, 0, 0, Real.cos (y 2) / Real.sin (y 2)],
    !![0, 0, 0, -(y 1 * Real.sin (y 2) ^ 2); 0, 0, 0, -(F * y 1 * Real.sin (y 2) ^ 2);
      0, 0, 0, -(Real.sin (y 2) * Real.cos (y 2));
      0, (y 1)⁻¹, Real.cos (y 2) / Real.sin (y 2), 0]]

/-- The derivatives `∂_c g_ab`, for `p = f'(r)`. -/
private noncomputable def metricDeriv (y : Fin 4 → ℝ) (p : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![0,
    !![p, 0, 0, 0; 0, 0, 0, 0; 0, 0, -(2 * y 1), 0; 0, 0, 0, -(2 * y 1) * Real.sin (y 2) ^ 2],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0;
      0, 0, 0, -(y 1) ^ 2 * (2 * Real.sin (y 2) * Real.cos (y 2))],
    0]

private theorem matrixDeriv_eddingtonMatrix {p : ℝ} (hf : HasDerivAt f p (y 1)) (c : Fin 4) :
    matrixDeriv c (eddingtonMatrix f) y = metricDeriv y p c := by
  have hr : HasDerivAt (fun r : ℝ => -r ^ 2) (-(2 * y 1)) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).neg.congr_deriv ?_
    ring
  have hs : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine ((Real.hasDerivAt_sin (y 2)).pow 2).congr_deriv ?_
    ring
  have e00 : (fun z => eddingtonMatrix f z 0 0) = fun z => f (z 1) := by
    funext z
    simp [eddingtonMatrix]
  have e22 : (fun z => eddingtonMatrix f z 2 2) = fun z => -(z 1) ^ 2 := by
    funext z
    simp [eddingtonMatrix]
  have e33 : (fun z => eddingtonMatrix f z 3 3)
      = fun z => -(z 1) ^ 2 * Real.sin (z 2) ^ 2 := by
    funext z
    simp [eddingtonMatrix]
  have econst : ∀ a b : Fin 4, ¬ (a = 0 ∧ b = 0) → ¬ (a = 2 ∧ b = 2) → ¬ (a = 3 ∧ b = 3) →
      partialDeriv c (fun z => eddingtonMatrix f z a b) y = 0 := fun a b h0 h2 h3 => by
    have h : (fun z => eddingtonMatrix f z a b) = fun _ => eddingtonMatrix f y a b := by
      funext z
      fin_cases a <;> fin_cases b <;> simp_all [eddingtonMatrix]
    rw [h, partialDeriv_const]
  ext a b
  rw [matrixDeriv_apply]
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [e00, partialDeriv_coord hf]
    fin_cases c <;> simp [metricDeriv]
  by_cases h2 : a = 2 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h2
    rw [e22, partialDeriv_coord (F := fun r => -r ^ 2) hr]
    fin_cases c <;> simp [metricDeriv]
  by_cases h3 : a = 3 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := h3
    rw [e33, partialDeriv_coord_mul (F := fun r => -r ^ 2) (G := fun θ => Real.sin θ ^ 2) hr hs]
    fin_cases c <;> simp [metricDeriv]
  rw [econst a b h0 h2 h3]
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp_all [metricDeriv]

private theorem christoffel_eddington (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (hy : y ∈ eddingtonDomain) (c : Fin 4) :
    (eddingtonMetric f hf).christoffel y c = symbols y (f (y 1)) (deriv f (y 1)) c := by
  obtain ⟨h1, h2⟩ := facts hy
  have hd : HasDerivAt f (deriv f (y 1)) (y 1) :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt
  have h := (eddingtonMetric f hf).christoffel_unique (x := y) hy
    (symbols y (f (y 1)) (deriv f (y 1))) (fun c a b => by
      fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [symbols]) (fun c => by
      change matrixDeriv c (eddingtonMatrix f) y
        = (symbols y (f (y 1)) (deriv f (y 1)) c)ᵀ * eddingtonMatrix f y
          + eddingtonMatrix f y * symbols y (f (y 1)) (deriv f (y 1)) c
      rw [matrixDeriv_eddingtonMatrix hd]
      ext a b
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Fin.sum_univ_four]
      fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp [metricDeriv, symbols, eddingtonMatrix] <;> field_simp <;> ring)
  rw [← h]

/-- The Christoffel symbols `Γ^a_vc u^c` and `Γ^a_rc u^c` on a radial vector `u = (u^v, u^r, 0, 0)`,
with `p = f'(r)`. -/
theorem christoffel_eddingtonMetric_radial (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (hy : y ∈ eddingtonDomain) (a b : ℝ) :
    (eddingtonMetric f hf).christoffel y 0 *ᵥ ![a, b, 0, 0]
        = ![deriv f (y 1) * a / 2, f (y 1) * deriv f (y 1) * a / 2 - deriv f (y 1) * b / 2, 0, 0]
      ∧ (eddingtonMetric f hf).christoffel y 1 *ᵥ ![a, b, 0, 0]
        = ![0, -(deriv f (y 1) * a / 2), 0, 0] := by
  rw [christoffel_eddington hf hy, christoffel_eddington hf hy]
  constructor <;> ext i <;> fin_cases i <;>
    simp [symbols, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-! ### The curvature -/

/-- `∂_c Γ_d`, for `F = f(r)`, `p = f'(r)` and `q = f''(r)`. -/
private noncomputable def symbolsDeriv (y : Fin 4 → ℝ) (F p q : ℝ) (c d : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sin (y 2)
  let k := Real.cos (y 2)
  if c = 1 then
    ![!![q / 2, 0, 0, 0; (p * p + F * q) / 2, -(q / 2), 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, 0; -(q / 2), 0, 0, 0; 0, 0, -(y 1 ^ 2)⁻¹, 0; 0, 0, 0, -(y 1 ^ 2)⁻¹],
      !![0, 0, -1, 0; 0, 0, -(p * y 1 + F), 0; 0, -(y 1 ^ 2)⁻¹, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, -s ^ 2; 0, 0, 0, -((p * y 1 + F) * s ^ 2); 0, 0, 0, 0;
        0, -(y 1 ^ 2)⁻¹, 0, 0]] d
  else if c = 2 then
    ![0, 0,
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(s ^ 2)⁻¹],
      !![0, 0, 0, -(y 1 * (2 * s * k)); 0, 0, 0, -(F * y 1 * (2 * s * k));
        0, 0, 0, s ^ 2 - k ^ 2; 0, 0, -(s ^ 2)⁻¹, 0]] d
  else 0

private theorem matrixDeriv_symbols (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (hy : y ∈ eddingtonDomain) (c d : Fin 4) :
    matrixDeriv c (fun z => symbols z (f (z 1)) (deriv f (z 1)) d) y
      = symbolsDeriv y (f (y 1)) (deriv f (y 1)) (deriv (deriv f) (y 1)) c d := by
  obtain ⟨h1, h4⟩ := facts hy
  have hf1 : HasDerivAt f (deriv f (y 1)) (y 1) :=
    ((hf.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (deriv (deriv f) (y 1)) (y 1) :=
    ((((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hf).2.differentiableOn
      (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy.1)).hasDerivAt
  set F := f (y 1) with hF
  set p := deriv f (y 1) with hp
  set q := deriv (deriv f) (y 1) with hq
  have coordR : ∀ {G : ℝ → ℝ} {G' : ℝ}, HasDerivAt G G' (y 1) →
      partialDeriv c (fun z => G (z 1)) y = if c = 1 then G' else 0 :=
    fun h => partialDeriv_coord h c
  have coordθ : ∀ {G : ℝ → ℝ} {G' : ℝ}, HasDerivAt G G' (y 2) →
      partialDeriv c (fun z => G (z 2)) y = if c = 2 then G' else 0 :=
    fun h => partialDeriv_coord h c
  have hr := hasDerivAt_id (y 1)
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
  have hFr : HasDerivAt (fun r => f r * r) (p * y 1 + F) (y 1) :=
    (hf1.fun_mul hr).congr_deriv (by simp [hF])
  have eA : partialDeriv c (fun z => deriv f (z 1) / 2) y = if c = 1 then q / 2 else 0 :=
    coordR (G := fun r => deriv f r / 2) (hf2.div_const 2)
  have eNA : partialDeriv c (fun z => -(deriv f (z 1) / 2)) y
      = if c = 1 then -(q / 2) else 0 :=
    coordR (G := fun r => -(deriv f r / 2)) (hf2.div_const 2).neg
  have eB : partialDeriv c (fun z => f (z 1) * deriv f (z 1) / 2) y
      = if c = 1 then (p * p + F * q) / 2 else 0 :=
    coordR (G := fun r => f r * deriv f r / 2) ((hf1.fun_mul hf2).div_const 2)
  have eI : partialDeriv c (fun z : Fin 4 → ℝ => (z 1)⁻¹) y
      = if c = 1 then -(y 1 ^ 2)⁻¹ else 0 := coordR (G := fun r => r⁻¹) (hasDerivAt_inv h1)
  have er : partialDeriv c (fun z : Fin 4 → ℝ => -(z 1)) y = if c = 1 then -1 else 0 :=
    coordR (G := fun r => -r) hr.neg
  have eFr : partialDeriv c (fun z => -(f (z 1) * z 1)) y
      = if c = 1 then -(p * y 1 + F) else 0 := coordR (G := fun r => -(f r * r)) hFr.neg
  have ers : partialDeriv c (fun z => -(z 1 * Real.sin (z 2) ^ 2)) y
      = -((if c = 1 then 1 else 0) * Real.sin (y 2) ^ 2
        + y 1 * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0)) := by
    rw [partialDeriv_neg, partialDeriv_coord_mul (F := fun r => r) (G := fun θ => Real.sin θ ^ 2)
      hr hs2]
  have eFrs : partialDeriv c (fun z => -(f (z 1) * z 1 * Real.sin (z 2) ^ 2)) y
      = -((if c = 1 then p * y 1 + F else 0) * Real.sin (y 2) ^ 2
        + F * y 1 * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0)) := by
    rw [partialDeriv_neg, partialDeriv_coord_mul (F := fun r => f r * r)
      (G := fun θ => Real.sin θ ^ 2) hFr hs2]
  have eC := coordθ hcot
  have eSC := coordθ hsc
  ext a b
  rw [matrixDeriv_apply]
  fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [symbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, partialDeriv_const, eA, eNA, eB, eI, er, eFr, ers, eFrs, eC, eSC]
      <;> fin_cases c <;> simp [symbolsDeriv]

private theorem riemann_eddington (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hy : y ∈ eddingtonDomain)
    (c d : Fin 4) :
    (eddingtonMetric f hf).riemann y c d
      = symbolsDeriv y (f (y 1)) (deriv f (y 1)) (deriv (deriv f) (y 1)) c d
        - symbolsDeriv y (f (y 1)) (deriv f (y 1)) (deriv (deriv f) (y 1)) d c
        + symbols y (f (y 1)) (deriv f (y 1)) c * symbols y (f (y 1)) (deriv f (y 1)) d
        - symbols y (f (y 1)) (deriv f (y 1)) d * symbols y (f (y 1)) (deriv f (y 1)) c := by
  have h : ∀ d, (fun z => (eddingtonMetric f hf).christoffel z d)
      =ᶠ[𝓝 y] fun z => symbols z (f (z 1)) (deriv f (z 1)) d := fun d =>
    Filter.eventually_of_mem (isOpen_eddingtonDomain.mem_nhds hy)
      fun z hz => christoffel_eddington hf hz d
  rw [ChartMetric.riemann, matrixDeriv_congr (h d), matrixDeriv_congr (h c),
    matrixDeriv_symbols hf hy, matrixDeriv_symbols hf hy, christoffel_eddington hf hy,
    christoffel_eddington hf hy]

/-- **The Ricci tensor** of the Eddington–Finkelstein metric: with `H = f''/2 + f'/r` and
`T = 1 - f - r f'`, it is `H g` on the `(v, r)` block, `R_θθ = T` and `R_φφ = sin² θ T`. -/
theorem ricci_eddingtonMetric (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hy : y ∈ eddingtonDomain) :
    let H := deriv (deriv f) (y 1) / 2 + deriv f (y 1) / y 1
    let T := 1 - f (y 1) - y 1 * deriv f (y 1)
    (eddingtonMetric f hf).ricci y
      = !![f (y 1) * H, -H, 0, 0; -H, 0, 0, 0; 0, 0, T, 0;
        0, 0, 0, Real.sin (y 2) ^ 2 * T] := by
  intro H T
  obtain ⟨h1, h4⟩ := facts hy
  have hpyth := Real.sin_sq_add_cos_sq (y 2)
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_eddington hf hy, H, T]
  generalize f (y 1) = F
  generalize deriv f (y 1) = p
  generalize deriv (deriv f) (y 1) = q
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, symbols, symbolsDeriv, Matrix.mul_apply] <;> field_simp <;> ring_nf
  linear_combination (-1 : ℝ) * hpyth

/-- **The Einstein tensor** of the Eddington–Finkelstein metric: with `H = f''/2 + f'/r` and
`T = 1 - f - r f'`, it is `(T/r²) g` on the `(v, r)` block and `-H g` on the angles. -/
theorem einstein_eddingtonMetric (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hy : y ∈ eddingtonDomain) :
    let H := deriv (deriv f) (y 1) / 2 + deriv f (y 1) / y 1
    let T := 1 - f (y 1) - y 1 * deriv f (y 1)
    (eddingtonMetric f hf).einstein y
      = !![f (y 1) * T / (y 1) ^ 2, -(T / (y 1) ^ 2), 0, 0;
        -(T / (y 1) ^ 2), 0, 0, 0;
        0, 0, (y 1) ^ 2 * H, 0;
        0, 0, 0, (y 1) ^ 2 * H * Real.sin (y 2) ^ 2] := by
  intro H T
  obtain ⟨h1, h4⟩ := facts hy
  have hg : (eddingtonMetric f hf).toFun y = eddingtonMatrix f y := rfl
  rw [ChartMetric.einstein, ChartMetric.scalarCurvature, eddingtonMetric_inverse hf hy,
    ricci_eddingtonMetric hf hy, hg]
  ext a b
  rw [Matrix.sub_apply, Matrix.smul_apply]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, H, T]
  generalize deriv f (y 1) = p
  generalize deriv (deriv f) (y 1) = q
  fin_cases a <;> fin_cases b <;>
    simp [eddingtonMatrix, eddingtonInverse] <;> field_simp <;> ring

end PhysicsMath.Relativity.BlackHoles
