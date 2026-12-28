module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci

/-!
# Spherically symmetric metrics that depend on time

In the coordinates `(t, r, θ, φ)`, with `t` in units of length,

`ds² = e^{ν(t,r)} dt² - e^{λ(t,r)} dr² - r² (dθ² + sin² θ dφ²)`,

for `t` in an open set `I`, `r` in an open set `J` of positive radii and `0 < θ < π`. This file
computes the Ricci tensor. Pure geometry; no physical assumption is used.

## Main definitions
- `SphericalProfile`: `I`, `J`, `ν` and `λ`
- `sphericalMetric`
- `SphericalProfile.timeExponent`, `radialExponent`: `ν` and `λ` as functions of the four
  coordinates

## Main results
- `ricci_sphericalMetric`: the Ricci tensor in terms of the derivatives of `ν` and `λ`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

/-- The functions of a spherically symmetric metric `e^ν dt² - e^λ dr² - r² dΩ²`. -/
structure SphericalProfile where
  /-- The values of the time coordinate. -/
  times : Set ℝ
  /-- The values of the radial coordinate. -/
  radii : Set ℝ
  isOpen_times : IsOpen times
  isOpen_radii : IsOpen radii
  radii_pos : ∀ r ∈ radii, 0 < r
  /-- `ν(t, r)`, with `g_tt = e^ν`. -/
  nu : ℝ → ℝ → ℝ
  /-- `λ(t, r)`, with `g_rr = -e^λ`. -/
  lam : ℝ → ℝ → ℝ
  smooth_nu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => nu p.1 p.2) (times ×ˢ radii)
  smooth_lam : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => lam p.1 p.2) (times ×ˢ radii)

namespace SphericalProfile

variable (P : SphericalProfile) {y : Fin 4 → ℝ}

/-- The region `t ∈ I`, `r ∈ J`, `0 < θ < π`. -/
def domain : Set (Fin 4 → ℝ) :=
  {y | y 0 ∈ P.times ∧ y 1 ∈ P.radii ∧ 0 < y 2 ∧ y 2 < Real.pi}

theorem isOpen_domain : IsOpen P.domain :=
  (P.isOpen_times.preimage (continuous_apply 0)).inter
    ((P.isOpen_radii.preimage (continuous_apply 1)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const)))

/-- `ν` as a function of the four coordinates. -/
def timeExponent (y : Fin 4 → ℝ) : ℝ := P.nu (y 0) (y 1)

/-- `λ` as a function of the four coordinates. -/
def radialExponent (y : Fin 4 → ℝ) : ℝ := P.lam (y 0) (y 1)

private theorem contDiffAt_coordinates {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (P.times ×ˢ P.radii))
    (hy : y ∈ P.domain) : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => F (z 0) (z 1)) y := by
  have h : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => (z 0, z 1)) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt.prodMk
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  exact (hF.contDiffAt ((P.isOpen_times.prod P.isOpen_radii).mem_nhds
    (Set.mk_mem_prod hy.1 hy.2.1))).comp y h

theorem smooth_timeExponent (hy : y ∈ P.domain) : ContDiffAt ℝ ∞ P.timeExponent y :=
  P.contDiffAt_coordinates P.smooth_nu hy

theorem smooth_radialExponent (hy : y ∈ P.domain) : ContDiffAt ℝ ∞ P.radialExponent y :=
  P.contDiffAt_coordinates P.smooth_lam hy

end SphericalProfile

variable (P : SphericalProfile) {y : Fin 4 → ℝ}

/-- The diagonal entries `e^ν`, `-e^λ`, `-r²`, `-r² sin² θ`. -/
noncomputable def sphericalDiagonal : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun y => Real.exp (P.timeExponent y), fun y => -Real.exp (P.radialExponent y),
    fun y => -(y 1) ^ 2, fun y => -(y 1) ^ 2 * Real.sin (y 2) ^ 2]

private theorem facts (hy : y ∈ P.domain) : y 1 ≠ 0 ∧ Real.sin (y 2) ≠ 0 :=
  ⟨(P.radii_pos _ hy.2.1).ne', (Real.sin_pos_of_pos_of_lt_pi hy.2.2.1 hy.2.2.2).ne'⟩

theorem contDiffOn_sphericalDiagonal (a : Fin 4) :
    ContDiffOn ℝ ∞ (sphericalDiagonal P a) P.domain := by
  intro y hy
  have hr : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 1) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 2) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  fin_cases a
  · exact (P.smooth_timeExponent hy).exp
  · exact (P.smooth_radialExponent hy).exp.neg
  · exact (hr.pow 2).neg
  · exact (hr.pow 2).neg.mul (hθ.sin.pow 2)

theorem sphericalDiagonal_ne_zero (hy : y ∈ P.domain) (a : Fin 4) :
    sphericalDiagonal P a y ≠ 0 := by
  obtain ⟨h1, h2⟩ := facts P hy
  fin_cases a
  · exact (Real.exp_pos _).ne'
  · exact neg_ne_zero.2 (Real.exp_pos _).ne'
  · exact neg_ne_zero.2 (pow_ne_zero 2 h1)
  · exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 h1)) (pow_ne_zero 2 h2)

/-- The metric `e^ν dt² - e^λ dr² - r² (dθ² + sin² θ dφ²)`. -/
noncomputable def sphericalMetric : ChartMetric 4 :=
  ChartMetric.ofDiagonal P.domain P.isOpen_domain (sphericalDiagonal P)
    (contDiffOn_sphericalDiagonal P) (fun _ hy => sphericalDiagonal_ne_zero P hy)

theorem sphericalMetric_toFun (y : Fin 4 → ℝ) :
    (sphericalMetric P).toFun y = Matrix.diagonal fun a => sphericalDiagonal P a y := rfl

/-! ### Derivatives of the exponents -/

/-- A function of `t` and `r` has no derivative in the angles. -/
private theorem partialDeriv_angle {F : ℝ → ℝ → ℝ} {c : Fin 4} (h0 : c ≠ 0) (h1 : c ≠ 1)
    (hF : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => F (z 0) (z 1)) y) :
    partialDeriv c (fun z => F (z 0) (z 1)) y = 0 := by
  have h : HasDerivAt (fun s : ℝ => y + s • Pi.single c 1) (Pi.single c 1 : Fin 4 → ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c 1 : Fin 4 → ℝ)).const_add y
  have h2 : HasFDerivAt (fun z : Fin 4 → ℝ => F (z 0) (z 1))
      (fderiv ℝ (fun z : Fin 4 → ℝ => F (z 0) (z 1)) y) (y + (0 : ℝ) • Pi.single c 1) := by
    rw [zero_smul, add_zero]
    exact hF.hasFDerivAt
  have h3 := h2.comp_hasDerivAt 0 h
  have h4 : ((fun z : Fin 4 → ℝ => F (z 0) (z 1)) ∘ fun s : ℝ => y + s • Pi.single c 1)
      = fun _ => F (y 0) (y 1) := by
    funext s
    simp [h0.symm, h1.symm]
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

theorem partialDeriv_timeExponent_angle (hy : y ∈ P.domain) {c : Fin 4} (h0 : c ≠ 0)
    (h1 : c ≠ 1) : partialDeriv c P.timeExponent y = 0 :=
  partialDeriv_angle h0 h1 (differentiableAt_of_smooth (P.smooth_timeExponent hy))

theorem partialDeriv_radialExponent_angle (hy : y ∈ P.domain) {c : Fin 4} (h0 : c ≠ 0)
    (h1 : c ≠ 1) : partialDeriv c P.radialExponent y = 0 :=
  partialDeriv_angle h0 h1 (differentiableAt_of_smooth (P.smooth_radialExponent hy))

private theorem partialDeriv_exp {f : (Fin 4 → ℝ) → ℝ} (hf : DifferentiableAt ℝ f y)
    (c : Fin 4) :
    partialDeriv c (fun z => Real.exp (f z)) y = Real.exp (f y) * partialDeriv c f y := by
  rw [partialDeriv, hf.hasFDerivAt.exp.fderiv]
  simp [partialDeriv]

/-! ### The Christoffel symbols -/

/-- The derivatives `∂_c h_a` of the diagonal entries, as the entry `(c, a)`, for `p = ∂ν` and
`q = ∂λ`. -/
private noncomputable def diagonalDeriv (y : Fin 4 → ℝ) (E L pt pr qt qr : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![E * pt, -(L * qt), 0, 0;
    E * pr, -(L * qr), -(2 * y 1), -(2 * y 1) * Real.sin (y 2) ^ 2;
    0, 0, 0, -(y 1) ^ 2 * (2 * Real.sin (y 2) * Real.cos (y 2));
    0, 0, 0, 0]

private theorem partialDeriv_diagonal (hy : y ∈ P.domain) (c a : Fin 4) :
    partialDeriv c (sphericalDiagonal P a) y
      = diagonalDeriv y (Real.exp (P.timeExponent y)) (Real.exp (P.radialExponent y))
        (partialDeriv 0 P.timeExponent y) (partialDeriv 1 P.timeExponent y)
        (partialDeriv 0 P.radialExponent y) (partialDeriv 1 P.radialExponent y) c a := by
  have hN := differentiableAt_of_smooth (P.smooth_timeExponent hy)
  have hΛ := differentiableAt_of_smooth (P.smooth_radialExponent hy)
  have hr : HasDerivAt (fun r : ℝ => -r ^ 2) (-(2 * y 1)) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).neg.congr_deriv ?_
    ring
  have hs : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine ((Real.hasDerivAt_sin (y 2)).pow 2).congr_deriv ?_
    ring
  have hN2 := partialDeriv_timeExponent_angle P hy (c := 2) (by decide) (by decide)
  have hN3 := partialDeriv_timeExponent_angle P hy (c := 3) (by decide) (by decide)
  have hΛ2 := partialDeriv_radialExponent_angle P hy (c := 2) (by decide) (by decide)
  have hΛ3 := partialDeriv_radialExponent_angle P hy (c := 3) (by decide) (by decide)
  have e0 : sphericalDiagonal P 0 = fun z => Real.exp (P.timeExponent z) := by
    simp [sphericalDiagonal]
  have e1 : sphericalDiagonal P 1 = fun z => -Real.exp (P.radialExponent z) := by
    simp [sphericalDiagonal]
  have e2 : sphericalDiagonal P 2 = fun z => -(z 1) ^ 2 := by simp [sphericalDiagonal]
  have e3 : sphericalDiagonal P 3 = fun z => -(z 1) ^ 2 * Real.sin (z 2) ^ 2 := by
    simp [sphericalDiagonal]
  fin_cases a
  · simp only [Fin.zero_eta, e0]
    rw [partialDeriv_exp hN]
    fin_cases c <;> simp [diagonalDeriv, hN2, hN3]
  · simp only [Fin.mk_one, e1]
    rw [partialDeriv_neg, partialDeriv_exp hΛ]
    fin_cases c <;> simp [diagonalDeriv, hΛ2, hΛ3]
  · simp only [Fin.reduceFinMk, e2]
    rw [partialDeriv_coord (F := fun r => -r ^ 2) hr]
    fin_cases c <;> simp [diagonalDeriv]
  · simp only [Fin.reduceFinMk, e3]
    rw [partialDeriv_coord_mul (F := fun r => -r ^ 2) (G := fun θ => Real.sin θ ^ 2) hr hs]
    fin_cases c <;> simp [diagonalDeriv]

/-- The Christoffel symbols `(Γ_c)^a_b`, for `p = ∂ν`, `q = ∂λ`, `E = e^{ν-λ}` and
`m = e^{-λ}`. -/
private noncomputable def symbols (y : Fin 4 → ℝ) (E m pt pr qt qr : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![pt / 2, pr / 2, 0, 0; E * pr / 2, qt / 2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![pr / 2, E⁻¹ * qt / 2, 0, 0; qt / 2, qr / 2, 0, 0; 0, 0, (y 1)⁻¹, 0;
      0, 0, 0, (y 1)⁻¹],
    !![0, 0, 0, 0; 0, 0, -(y 1 * m), 0; 0, (y 1)⁻¹, 0, 0;
      0, 0, 0, Real.cos (y 2) / Real.sin (y 2)],
    !![0, 0, 0, 0; 0, 0, 0, -(y 1 * m * Real.sin (y 2) ^ 2);
      0, 0, 0, -(Real.sin (y 2) * Real.cos (y 2));
      0, (y 1)⁻¹, Real.cos (y 2) / Real.sin (y 2), 0]]

private noncomputable def symbolsAt (z : Fin 4 → ℝ) (c : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  symbols z (Real.exp (P.timeExponent z - P.radialExponent z))
    (Real.exp (-P.radialExponent z))
    (partialDeriv 0 P.timeExponent z) (partialDeriv 1 P.timeExponent z)
    (partialDeriv 0 P.radialExponent z) (partialDeriv 1 P.radialExponent z) c

private theorem christoffel_spherical (hy : y ∈ P.domain) (c : Fin 4) :
    (sphericalMetric P).christoffel y c = symbolsAt P y c := by
  obtain ⟨h1, h2⟩ := facts P hy
  have hE := (Real.exp_pos (P.timeExponent y)).ne'
  have hL := (Real.exp_pos (P.radialExponent y)).ne'
  ext a b
  rw [sphericalMetric, ChartMetric.christoffel_ofDiagonal hy]
  simp only [partialDeriv_diagonal P hy, symbolsAt, Real.exp_sub, Real.exp_neg]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [diagonalDeriv, symbols, sphericalDiagonal] <;> field_simp

/-! ### The curvature -/

/-- `∂_c Γ_d`, for the first derivatives `p`, `q` and the second derivatives `ptt`, `ptr`, `prr`,
`qtt`, `qtr`, `qrr` of `ν` and `λ`. -/
private noncomputable def symbolsDeriv (y : Fin 4 → ℝ)
    (E m pt pr qt qr ptt ptr prr qtt qtr qrr : ℝ) (c d : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sin (y 2)
  let k := Real.cos (y 2)
  if c = 0 then
    ![!![ptt / 2, ptr / 2, 0, 0; E * ((pt - qt) * pr + ptr) / 2, qtt / 2, 0, 0; 0, 0, 0, 0;
        0, 0, 0, 0],
      !![ptr / 2, E⁻¹ * ((qt - pt) * qt + qtt) / 2, 0, 0; qtt / 2, qtr / 2, 0, 0; 0, 0, 0, 0;
        0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, y 1 * m * qt, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, 0, y 1 * m * qt * s ^ 2; 0, 0, 0, 0; 0, 0, 0, 0]] d
  else if c = 1 then
    ![!![ptr / 2, prr / 2, 0, 0; E * ((pr - qr) * pr + prr) / 2, qtr / 2, 0, 0; 0, 0, 0, 0;
        0, 0, 0, 0],
      !![prr / 2, E⁻¹ * ((qr - pr) * qt + qtr) / 2, 0, 0; qtr / 2, qrr / 2, 0, 0;
        0, 0, -(y 1 ^ 2)⁻¹, 0; 0, 0, 0, -(y 1 ^ 2)⁻¹],
      !![0, 0, 0, 0; 0, 0, -(m * (1 - y 1 * qr)), 0; 0, -(y 1 ^ 2)⁻¹, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, 0, -(m * (1 - y 1 * qr) * s ^ 2); 0, 0, 0, 0;
        0, -(y 1 ^ 2)⁻¹, 0, 0]] d
  else if c = 2 then
    ![0, 0,
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -(s ^ 2)⁻¹],
      !![0, 0, 0, 0; 0, 0, 0, -(y 1 * m * (2 * s * k)); 0, 0, 0, s ^ 2 - k ^ 2;
        0, 0, -(s ^ 2)⁻¹, 0]] d
  else 0

/-- The second derivative `∂_a ∂_b f`. -/
private noncomputable def hessian (f : (Fin 4 → ℝ) → ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  partialDeriv a (partialDeriv b f) y

/-- `∂_c ∂_d f` for a function `f` of `t` and `r`. -/
private theorem partialDeriv_first {f : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    (hy : y ∈ U) (hf : ContDiffAt ℝ ∞ f y)
    (h2 : ∀ z ∈ U, partialDeriv 2 f z = 0) (h3 : ∀ z ∈ U, partialDeriv 3 f z = 0)
    (c d : Fin 4) (hd : d = 0 ∨ d = 1) :
    partialDeriv c (partialDeriv d f) y
      = ![![hessian f y 0 0, hessian f y 0 1], ![hessian f y 0 1, hessian f y 1 1],
          ![0, 0], ![0, 0]] c (if d = 0 then 0 else 1) := by
  have hang : ∀ e : Fin 4, (e = 2 ∨ e = 3) → ∀ d, partialDeriv e (partialDeriv d f) y = 0 := by
    intro e he d
    rw [partialDeriv_comm_of_contDiffAt hf]
    have h : partialDeriv e f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      rcases he with rfl | rfl
      · exact h2 z hz
      · exact h3 z hz
    rw [partialDeriv_congr h, partialDeriv_const]
  have h10 : partialDeriv 1 (partialDeriv 0 f) y = hessian f y 0 1 :=
    partialDeriv_comm_of_contDiffAt hf 1 0
  rcases hd with rfl | rfl <;> fin_cases c <;>
    simp [hessian, h10, hang 2 (Or.inl rfl), hang 3 (Or.inr rfl)]

private theorem matrixDeriv_symbolsAt (hy : y ∈ P.domain) (c d : Fin 4) :
    matrixDeriv c (fun z => symbolsAt P z d) y
      = symbolsDeriv y (Real.exp (P.timeExponent y - P.radialExponent y))
          (Real.exp (-P.radialExponent y))
          (partialDeriv 0 P.timeExponent y) (partialDeriv 1 P.timeExponent y)
          (partialDeriv 0 P.radialExponent y) (partialDeriv 1 P.radialExponent y)
          (hessian P.timeExponent y 0 0) (hessian P.timeExponent y 0 1)
          (hessian P.timeExponent y 1 1) (hessian P.radialExponent y 0 0)
          (hessian P.radialExponent y 0 1) (hessian P.radialExponent y 1 1) c d := by
  obtain ⟨h1, h4⟩ := facts P hy
  have hsm := P.smooth_timeExponent hy
  have hsm' := P.smooth_radialExponent hy
  have hN := differentiableAt_of_smooth hsm
  have hΛ := differentiableAt_of_smooth hsm'
  have dN : ∀ e, DifferentiableAt ℝ (partialDeriv e P.timeExponent) y :=
    fun e => differentiableAt_of_smooth (contDiffAt_partialDeriv hsm)
  have dΛ : ∀ e, DifferentiableAt ℝ (partialDeriv e P.radialExponent) y :=
    fun e => differentiableAt_of_smooth (contDiffAt_partialDeriv hsm')
  have eN : ∀ e, (e = 0 ∨ e = 1) → partialDeriv c (partialDeriv e P.timeExponent) y = _ :=
    partialDeriv_first P.isOpen_domain hy hsm
      (fun z hz => partialDeriv_timeExponent_angle P hz (by decide) (by decide))
      (fun z hz => partialDeriv_timeExponent_angle P hz (by decide) (by decide)) c
  have eΛ : ∀ e, (e = 0 ∨ e = 1) → partialDeriv c (partialDeriv e P.radialExponent) y = _ :=
    partialDeriv_first P.isOpen_domain hy hsm'
      (fun z hz => partialDeriv_radialExponent_angle P hz (by decide) (by decide))
      (fun z hz => partialDeriv_radialExponent_angle P hz (by decide) (by decide)) c
  have half : ∀ f : (Fin 4 → ℝ) → ℝ, DifferentiableAt ℝ f y →
      partialDeriv c (fun z => f z / 2) y = partialDeriv c f y / 2 := fun f hf => by
    have h : (fun z => f z / 2) = fun z => 2⁻¹ * f z := by
      funext z
      rw [div_eq_inv_mul]
    rw [h, partialDeriv_const_mul _ hf, div_eq_inv_mul]
  -- the derivatives of the exponentials
  set D : (Fin 4 → ℝ) → ℝ := fun z => P.timeExponent z - P.radialExponent z with hD
  have hDd : DifferentiableAt ℝ D y := hN.sub hΛ
  have eD : partialDeriv c D y
      = partialDeriv c P.timeExponent y - partialDeriv c P.radialExponent y :=
    partialDeriv_sub hN hΛ
  have dE : DifferentiableAt ℝ (fun z => Real.exp (D z)) y := hDd.exp
  have eE : partialDeriv c (fun z => Real.exp (D z)) y
      = Real.exp (D y) * partialDeriv c D y := partialDeriv_exp hDd c
  have dI : DifferentiableAt ℝ (fun z => Real.exp (-D z)) y := hDd.fun_neg.exp
  have eI : partialDeriv c (fun z => Real.exp (-D z)) y
      = Real.exp (-D y) * -partialDeriv c D y := by
    rw [partialDeriv_exp hDd.fun_neg, partialDeriv_neg]
  have dm : DifferentiableAt ℝ (fun z => Real.exp (-P.radialExponent z)) y := hΛ.fun_neg.exp
  have em : partialDeriv c (fun z => Real.exp (-P.radialExponent z)) y
      = Real.exp (-P.radialExponent y) * -partialDeriv c P.radialExponent y := by
    rw [partialDeriv_exp hΛ.fun_neg, partialDeriv_neg]
  have dr : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 1) y := by fun_prop
  have er : partialDeriv c (fun z : Fin 4 → ℝ => z 1) y = if c = 1 then 1 else 0 :=
    partialDeriv_coord (F := fun r => r) (hasDerivAt_id (y 1)) c
  have dri : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => (z 1)⁻¹) y := dr.inv h1
  have eri : partialDeriv c (fun z : Fin 4 → ℝ => (z 1)⁻¹) y
      = if c = 1 then -(y 1 ^ 2)⁻¹ else 0 :=
    partialDeriv_coord (F := fun r => r⁻¹) (hasDerivAt_inv h1) c
  have hsin := Real.hasDerivAt_sin (y 2)
  have hcos := Real.hasDerivAt_cos (y 2)
  have hcot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(Real.sin (y 2) ^ 2)⁻¹) (y 2) := by
    refine (hcos.fun_div hsin h4).congr_deriv ?_
    field_simp
    linear_combination -Real.sin_sq_add_cos_sq (y 2)
  have ecot : partialDeriv c (fun z : Fin 4 → ℝ => Real.cos (z 2) / Real.sin (z 2)) y
      = if c = 2 then -(Real.sin (y 2) ^ 2)⁻¹ else 0 :=
    partialDeriv_coord (F := fun θ => Real.cos θ / Real.sin θ) hcot c
  have hsc : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      (Real.sin (y 2) ^ 2 - Real.cos (y 2) ^ 2) (y 2) := by
    refine (hsin.fun_mul hcos).neg.congr_deriv ?_
    ring
  have esc : partialDeriv c (fun z : Fin 4 → ℝ => -(Real.sin (z 2) * Real.cos (z 2))) y
      = if c = 2 then Real.sin (y 2) ^ 2 - Real.cos (y 2) ^ 2 else 0 :=
    partialDeriv_coord (F := fun θ => -(Real.sin θ * Real.cos θ)) hsc c
  have hs2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine (hsin.pow 2).congr_deriv ?_
    ring
  have ds : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sin (z 2) ^ 2) y := by fun_prop
  have es : partialDeriv c (fun z : Fin 4 → ℝ => Real.sin (z 2) ^ 2) y
      = if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0 :=
    partialDeriv_coord (F := fun θ => Real.sin θ ^ 2) hs2 c
  -- the entries that are products
  have e10 : partialDeriv c (fun z => Real.exp (D z) * partialDeriv 1 P.timeExponent z / 2) y
      = Real.exp (D y) * (partialDeriv c D y * partialDeriv 1 P.timeExponent y
          + partialDeriv c (partialDeriv 1 P.timeExponent) y) / 2 := by
    rw [half _ (dE.fun_mul (dN 1)), partialDeriv_mul dE (dN 1), eE]
    ring
  have e01 : partialDeriv c
        (fun z => (Real.exp (D z))⁻¹ * partialDeriv 0 P.radialExponent z / 2) y
      = (Real.exp (D y))⁻¹ * (-partialDeriv c D y * partialDeriv 0 P.radialExponent y
          + partialDeriv c (partialDeriv 0 P.radialExponent) y) / 2 := by
    simp only [← Real.exp_neg]
    rw [half _ (dI.fun_mul (dΛ 0)), partialDeriv_mul dI (dΛ 0), eI]
    ring
  have e12 : partialDeriv c (fun z => -(z 1 * Real.exp (-P.radialExponent z))) y
      = -((if c = 1 then 1 else 0) * Real.exp (-P.radialExponent y)
          + y 1 * (Real.exp (-P.radialExponent y) * -partialDeriv c P.radialExponent y)) := by
    rw [partialDeriv_neg, partialDeriv_mul dr dm, er, em]
  have e13 : partialDeriv c
        (fun z => -(z 1 * Real.exp (-P.radialExponent z) * Real.sin (z 2) ^ 2)) y
      = -(((if c = 1 then 1 else 0) * Real.exp (-P.radialExponent y)
            + y 1 * (Real.exp (-P.radialExponent y) * -partialDeriv c P.radialExponent y))
          * Real.sin (y 2) ^ 2
        + y 1 * Real.exp (-P.radialExponent y)
          * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0)) := by
    rw [partialDeriv_neg, partialDeriv_mul (f := fun z => z 1 * Real.exp (-P.radialExponent z))
      (dr.fun_mul dm) ds, partialDeriv_mul dr dm, er, em, es]
  have hN2 := partialDeriv_timeExponent_angle P hy (c := 2) (by decide) (by decide)
  have hN3 := partialDeriv_timeExponent_angle P hy (c := 3) (by decide) (by decide)
  have hΛ2 := partialDeriv_radialExponent_angle P hy (c := 2) (by decide) (by decide)
  have hΛ3 := partialDeriv_radialExponent_angle P hy (c := 3) (by decide) (by decide)
  have hDz : ∀ z, P.timeExponent z - P.radialExponent z = D z := fun z => by simp only [hD]
  rw [hDz]
  ext a b
  rw [matrixDeriv_apply]
  fin_cases d <;> fin_cases a <;> fin_cases b <;>
    simp only [symbolsAt, symbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, partialDeriv_const, hDz,
      half _ (dN _), half _ (dΛ _), e10, e01, e12, e13, eri, ecot, esc, eD,
      eN 0 (Or.inl rfl), eN 1 (Or.inr rfl), eΛ 0 (Or.inl rfl), eΛ 1 (Or.inr rfl)] <;>
    fin_cases c <;> simp [symbolsDeriv, hN2, hN3, hΛ2, hΛ3] <;>
    ring_nf
  all_goals exact Or.inl trivial

private theorem riemann_spherical (hy : y ∈ P.domain) (c d : Fin 4) :
    (sphericalMetric P).riemann y c d
      = matrixDeriv c (fun z => symbolsAt P z d) y - matrixDeriv d (fun z => symbolsAt P z c) y
        + symbolsAt P y c * symbolsAt P y d - symbolsAt P y d * symbolsAt P y c := by
  have h : ∀ d, (fun z => (sphericalMetric P).christoffel z d)
      =ᶠ[𝓝 y] fun z => symbolsAt P z d := fun d =>
    Filter.eventually_of_mem (P.isOpen_domain.mem_nhds hy)
      fun z hz => christoffel_spherical P hz d
  rw [ChartMetric.riemann, matrixDeriv_congr (h d), matrixDeriv_congr (h c),
    christoffel_spherical P hy, christoffel_spherical P hy]

/-- **The Ricci tensor** of a spherically symmetric metric. With `ν_t = ∂_t ν` and so on:

`R_tr = λ_t / r`,
`R_θθ = 1 + e^{-λ} (r (λ_r - ν_r) / 2 - 1)`, `R_φφ = sin² θ R_θθ`,
`R_tt = e^{ν-λ} A - B`, `R_rr = -A + (ν_r + λ_r) / r + e^{λ-ν} B`,

where `A = ν_rr/2 + ν_r²/4 - ν_r λ_r/4 + ν_r/r` and `B = λ_tt/2 + λ_t²/4 - ν_t λ_t/4`. All other
components vanish. -/
theorem ricci_sphericalMetric (hy : y ∈ P.domain) :
    let pt := partialDeriv 0 P.timeExponent y
    let pr := partialDeriv 1 P.timeExponent y
    let qt := partialDeriv 0 P.radialExponent y
    let qr := partialDeriv 1 P.radialExponent y
    let A := partialDeriv 1 (partialDeriv 1 P.timeExponent) y / 2 + pr ^ 2 / 4 - pr * qr / 4
      + pr / y 1
    let B := partialDeriv 0 (partialDeriv 0 P.radialExponent) y / 2 + qt ^ 2 / 4 - pt * qt / 4
    let T := 1 + Real.exp (-P.radialExponent y) * (y 1 * (qr - pr) / 2 - 1)
    (sphericalMetric P).ricci y
      = !![Real.exp (P.timeExponent y - P.radialExponent y) * A - B, qt / y 1, 0, 0;
        qt / y 1, -A + (pr + qr) / y 1
          + (Real.exp (P.timeExponent y - P.radialExponent y))⁻¹ * B, 0, 0;
        0, 0, T, 0;
        0, 0, 0, Real.sin (y 2) ^ 2 * T] := by
  intro pt pr qt qr A B T
  obtain ⟨h1, h4⟩ := facts P hy
  have hpyth := Real.sin_sq_add_cos_sq (y 2)
  have hE := (Real.exp_pos (P.timeExponent y - P.radialExponent y)).ne'
  ext b d
  simp only [ChartMetric.ricci, Matrix.of_apply, riemann_spherical P hy,
    matrixDeriv_symbolsAt P hy]
  simp only [symbolsAt, hessian, A, B, T, pt, pr, qt, qr]
  generalize Real.exp (P.timeExponent y - P.radialExponent y) = E at hE ⊢
  generalize Real.exp (-P.radialExponent y) = m
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, symbols, symbolsDeriv, Matrix.mul_apply] <;> field_simp
  all_goals ring_nf
  linear_combination (-2 : ℝ) * hpyth

end PhysicsMath.Relativity.BlackHoles
