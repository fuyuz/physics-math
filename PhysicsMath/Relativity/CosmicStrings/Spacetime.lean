module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# The spacetime of a straight cosmic string

Coordinates `(x⁰, ρ, θ, z)`, the metric `diag(1, -1, -b(ρ)², -1)` with `b ≠ 0`, signature
`(+,-,-,-)`. The Einstein tensor has the mixed components `G⁰₀ = G^z_z = -b''/b` and no others. So
the stress of a static string, `T⁰₀ = T^z_z = ε`, whose tension equals its energy per length,
solves Einstein's equation exactly if `b'' = -κ ε b`. If `b` starts like `ρ` and `ε` vanishes for
`ρ ≥ ρ₀`, then outside `b' = 1 - κ μ/(2π)` with the energy per length `μ = ∫ ε 2π b dρ`: the
circles around the string are too short, the **missing angle** is `κ μ`, that is `8πGm/c²` with the
mass per length `m`, whatever the profile is.

## Physical assumptions
Einstein's equation is a postulate of general relativity (`SatisfiesEinsteinEquation`). The metric
ansatz and the stress of the string (see `ClassicalFieldTheory/Vortices/Stress.lean`) describe the
system.

## Main definitions
- `stringMetric b`, `stringStress ε`

## Main results
- `einstein_stringMetric`
- `satisfiesEinsteinEquation_stringMetric_iff`: Einstein's equation is `b'' = -κ ε b`
- `deriv_profile_outside`, `missingAngle_eq`: `2π (1 - b') = κ μ` outside the string
- `uniformString_deficit`: the string of constant density

## Not covered
The solution of the coupled equations of the fields of a vortex and gravity.

## References
- A. Vilenkin, *Gravitational field of vacuum domain walls and strings*, Phys. Rev. D **23**, 852
  (1981), doi 10.1103/PhysRevD.23.852
- J. R. Gott, *Gravitational lensing effects of vacuum strings: exact solutions*, Astrophys. J.
  **288**, 422 (1985), doi 10.1086/162808
- W. A. Hiscock, *Exact gravitational field of a string*, Phys. Rev. D **31**, 3288 (1985),
  doi 10.1103/PhysRevD.31.3288
-/

@[expose] public section

open Set Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
  PhysicsMath.Relativity.General
open scoped ContDiff Topology Matrix

namespace PhysicsMath.Relativity.CosmicStrings

variable {b ε : ℝ → ℝ} {y : Fin 4 → ℝ}

/-- The diagonal entries `1, -1, -b(ρ)², -1`. -/
noncomputable def stringDiagonal (b : ℝ → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ => 1, fun _ => -1, fun y => -b (y 1) ^ 2, fun _ => -1]

/-- The chart: all points at which `b ≠ 0`. -/
def stringDomain (b : ℝ → ℝ) : Set (Fin 4 → ℝ) := {y | b (y 1) ≠ 0}

theorem isOpen_stringDomain (hb : Continuous b) : IsOpen (stringDomain b) :=
  isOpen_ne_fun (hb.comp (continuous_apply 1)) continuous_const

theorem contDiffOn_stringDiagonal (hb : ContDiff ℝ ∞ b) (a : Fin 4) :
    ContDiffOn ℝ ∞ (stringDiagonal b a) (stringDomain b) := by
  have h : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => -b (y 1) ^ 2 :=
    ((hb.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1)).pow 2).neg
  fin_cases a
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact h.contDiffOn
  · exact contDiffOn_const

theorem stringDiagonal_ne_zero (y : Fin 4 → ℝ) (hy : y ∈ stringDomain b) (a : Fin 4) :
    stringDiagonal b a y ≠ 0 := by
  fin_cases a
  · exact one_ne_zero
  · exact neg_ne_zero.2 one_ne_zero
  · exact neg_ne_zero.2 (pow_ne_zero 2 hy)
  · exact neg_ne_zero.2 one_ne_zero

/-- The metric `diag(1, -1, -b(ρ)², -1)` of a straight string. -/
noncomputable def stringMetric (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (stringDomain b) (isOpen_stringDomain hb.continuous) (stringDiagonal b)
    (contDiffOn_stringDiagonal hb) stringDiagonal_ne_zero

theorem stringMetric_toFun (hb : ContDiff ℝ ∞ b) (y : Fin 4 → ℝ) :
    (stringMetric b hb).toFun y = Matrix.diagonal fun a => stringDiagonal b a y := rfl

/-- `∂_c f(ρ)` vanishes unless `c = 1`. -/
private theorem partialDeriv_rho {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' (y 1))
    (c : Fin 4) : partialDeriv c (fun z => F (z 1)) y = if c = 1 then F' else 0 := by
  have h : HasFDerivAt (fun z : Fin 4 → ℝ => F (z 1))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y :=
    hF.comp_hasFDerivAt y (hasFDerivAt_apply 1 y)
  rw [partialDeriv, h.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- The Christoffel symbols `(Γ_c)^a_b`: `Γ^ρ_θθ = -b b'`, `Γ^θ_ρθ = b'/b`. -/
noncomputable def stringSymbols (b : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let q := deriv b (y 1) / b (y 1)
  let m := -(b (y 1) * deriv b (y 1))
  ![0, !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, q, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, m, 0; 0, q, 0, 0; 0, 0, 0, 0], 0]

theorem christoffel_stringMetric (hb : ContDiff ℝ ∞ b) (hy : y ∈ stringDomain b) (c : Fin 4) :
    (stringMetric b hb).christoffel y c = stringSymbols b y c := by
  have hb0 : b (y 1) ≠ 0 := hy
  have hd : ∀ c a : Fin 4, partialDeriv c (stringDiagonal b a) y
      = if c = 1 ∧ a = 2 then -(2 * b (y 1) * deriv b (y 1)) else 0 := by
    intro c a
    have h := partialDeriv_rho (y := y) (F := fun t => -b t ^ 2)
      (((hb.differentiable (by simp) (y 1)).hasDerivAt.fun_pow 2).neg) c
    fin_cases a
    · change partialDeriv c (fun _ => (1 : ℝ)) y = _
      simp
    · change partialDeriv c (fun _ => (-1 : ℝ)) y = _
      simp
    · change partialDeriv c (fun z => -b (z 1) ^ 2) y = _
      rw [h]
      simp
    · change partialDeriv c (fun _ => (-1 : ℝ)) y = _
      simp
  ext a e
  rw [stringMetric, ChartMetric.christoffel_ofDiagonal hy]
  simp only [hd]
  fin_cases c <;> fin_cases a <;> fin_cases e <;>
    simp [stringSymbols, stringDiagonal] <;> field_simp

/-- The only components of the curvature: `R_ρθ`. -/
private noncomputable def curvature (b : ℝ → ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, -(b (y 1) * deriv (deriv b) (y 1)), 0;
    0, deriv (deriv b) (y 1) / b (y 1), 0, 0; 0, 0, 0, 0]

/-- The curvature of the metric of a string: `R_ρθ = -R_θρ` has the components `-b b''` and
`b''/b`, and all others vanish. -/
theorem riemann_stringMetric (hb : ContDiff ℝ ∞ b) (hy : y ∈ stringDomain b) (c d : Fin 4) :
    (stringMetric b hb).riemann y c d
      = (if c = 1 ∧ d = 2 then (1 : ℝ) else if c = 2 ∧ d = 1 then -1 else 0)
        • !![0, 0, 0, 0; 0, 0, -(b (y 1) * deriv (deriv b) (y 1)), 0;
          0, deriv (deriv b) (y 1) / b (y 1), 0, 0; 0, 0, 0, 0] := by
  have hb0 : b (y 1) ≠ 0 := hy
  have h1 : HasDerivAt b (deriv b (y 1)) (y 1) := (hb.differentiable (by simp) (y 1)).hasDerivAt
  have h2 : HasDerivAt (deriv b) (deriv (deriv b) (y 1)) (y 1) :=
    ((contDiff_infty_iff_deriv.1 hb).2.differentiable (by simp) (y 1)).hasDerivAt
  have hΓ : ∀ d, (fun z => (stringMetric b hb).christoffel z d)
      =ᶠ[𝓝 y] fun z => stringSymbols b z d := fun d =>
    Filter.eventuallyEq_of_mem ((isOpen_stringDomain hb.continuous).mem_nhds hy)
      fun z hz => christoffel_stringMetric hb hz d
  -- the derivatives of the two functions that occur
  have hq := partialDeriv_rho (y := y) (F := fun t => deriv b t / b t) (h2.fun_div h1 hb0)
  have hm := partialDeriv_rho (y := y) (F := fun t => -(b t * deriv b t)) ((h1.mul h2).neg)
  set D : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun c d => if c = 1 then
      ![0, !![0, 0, 0, 0; 0, 0, 0, 0;
          0, 0, (deriv (deriv b) (y 1) * b (y 1) - deriv b (y 1) * deriv b (y 1)) / b (y 1) ^ 2,
            0; 0, 0, 0, 0],
        !![0, 0, 0, 0;
          0, 0, -(deriv b (y 1) * deriv b (y 1) + b (y 1) * deriv (deriv b) (y 1)), 0;
          0, (deriv (deriv b) (y 1) * b (y 1) - deriv b (y 1) * deriv b (y 1)) / b (y 1) ^ 2, 0,
            0; 0, 0, 0, 0], 0] d else 0 with hD
  have hdΓ : ∀ c d, matrixDeriv c (fun z => (stringMetric b hb).christoffel z d) y = D c d := by
    intro c d
    ext a e
    rw [matrixDeriv_apply]
    have hev : (fun z => (stringMetric b hb).christoffel z d a e)
        =ᶠ[𝓝 y] fun z => stringSymbols b z d a e :=
      (hΓ d).mono fun z hz => by
        dsimp only at hz ⊢
        rw [hz]
    rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
    fin_cases d <;> fin_cases a <;> fin_cases e <;>
      simp only [stringSymbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.zero_apply, partialDeriv_const, hq, hm,
        hD] <;>
      fin_cases c <;> simp
  rw [ChartMetric.riemann, hdΓ, hdΓ, christoffel_stringMetric hb hy,
    christoffel_stringMetric hb hy]
  ext a e
  simp only [hD, stringSymbols, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases c <;> fin_cases d <;> simp <;> fin_cases a <;> fin_cases e <;> simp <;>
    field_simp <;> ring

/-- **The Einstein tensor of a string**: `G = -(b''/b) diag(1, 0, 0, -1)`, that is
`G⁰₀ = G^z_z = -b''/b`. -/
theorem einstein_stringMetric (hb : ContDiff ℝ ∞ b) (hy : y ∈ stringDomain b) :
    (stringMetric b hb).einstein y
      = -(deriv (deriv b) (y 1) / b (y 1)) • Matrix.diagonal ![1, 0, 0, -1] := by
  have hb0 : b (y 1) ≠ 0 := hy
  have hR : (stringMetric b hb).ricci y = (deriv (deriv b) (y 1) / b (y 1))
      • Matrix.diagonal ![0, -1, -b (y 1) ^ 2, 0] := by
    ext i j
    simp only [ChartMetric.ricci, Matrix.of_apply, riemann_stringMetric hb hy, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp
    field_simp
  have hS : (stringMetric b hb).scalarCurvature y = 2 * (deriv (deriv b) (y 1) / b (y 1)) := by
    have hinv : (stringMetric b hb).inverse y
        = Matrix.diagonal fun a => (stringDiagonal b a y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
    rw [ChartMetric.scalarCurvature, hR, hinv, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_smul, Matrix.trace_diagonal, Fin.sum_univ_four]
    simp [stringDiagonal]
    field_simp
    ring
  rw [ChartMetric.einstein, hS, hR, stringMetric_toFun]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stringDiagonal]

/-- The **stress of a string** with the energy density `ε(ρ)`: `T⁰₀ = T^z_z = ε`, lower indices
`diag(ε, 0, 0, -ε)`. -/
noncomputable def stringStress (ε : ℝ → ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![ε (y 1), 0, 0, -ε (y 1)]

/-- **Einstein's equation for a string** is `b'' = -κ ε b`. -/
theorem satisfiesEinsteinEquation_stringMetric_iff (hb : ContDiff ℝ ∞ b) (κ : ℝ) :
    SatisfiesEinsteinEquation (stringMetric b hb) 0 κ (stringStress ε)
      ↔ ∀ r, b r ≠ 0 → deriv (deriv b) r = -(κ * ε r * b r) := by
  have key : ∀ y ∈ stringDomain b,
      ((stringMetric b hb).einstein y - (0 : ℝ) • (stringMetric b hb).toFun y
          = κ • stringStress ε y
        ↔ deriv (deriv b) (y 1) = -(κ * ε (y 1) * b (y 1))) := by
    intro y hy
    have hb0 : b (y 1) ≠ 0 := hy
    rw [zero_smul, sub_zero, einstein_stringMetric hb hy]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      simp only [stringStress, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        smul_eq_mul, mul_one] at h00
      field_simp at h00
      linear_combination -h00
    · intro h
      ext i j
      rw [h]
      fin_cases i <;> fin_cases j <;> simp [stringStress] <;> field_simp
  constructor
  · intro h r hr
    have hy : (![0, r, 0, 0] : Fin 4 → ℝ) ∈ stringDomain b := hr
    exact (key _ hy).1 (h _ hy)
  · exact fun h y hy => (key y hy).2 (h _ hy)

/-! ### The missing angle -/

/-- The **missing angle** `2π (1 - b'(ρ))`: the circumference of the circle grows by `2π b'` per
unit of the radial distance. -/
noncomputable def missingAngle (b' : ℝ → ℝ) (r : ℝ) : ℝ := 2 * π * (1 - b' r)

/-- **Outside of the string** `b' = 1 - κμ/(2π)`, with the energy per length
`μ = ∫_0^{ρ₀} ε 2π b dρ`, for every profile: `b'` starts at `1`, obeys `b'' = -κ ε b` inside and
`b'' = 0` outside. -/
theorem deriv_profile_outside {b' : ℝ → ℝ} {κ r₀ r : ℝ} (h0 : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hc : ContinuousOn b' (Ici 0)) (hb0 : b' 0 = 1)
    (hin : ∀ s ∈ Ioo 0 r₀, HasDerivAt b' (-(κ * ε s * b s)) s)
    (hout : ∀ s, r₀ < s → HasDerivAt b' 0 s)
    (hint : IntervalIntegrable (fun s => ε s * b s) volume 0 r₀) :
    b' r = 1 - κ * (∫ s in (0)..r₀, ε s * (2 * π * b s)) / (2 * π) := by
  have h1 : ∫ s in (0)..r₀, -(κ * (ε s * b s)) = b' r₀ - b' 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0
      (hc.mono Icc_subset_Ici_self) (fun s hs => ?_) (hint.const_mul κ).neg
    exact (hin s hs).congr_deriv (by ring)
  have h2 : ∫ s in r₀..r, (0 : ℝ) = b' r - b' r₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h0))) (fun s hs => hout s hs.1)
      intervalIntegrable_const
  have h3 : ∫ s in (0)..r₀, ε s * (2 * π * b s) = 2 * π * ∫ s in (0)..r₀, ε s * b s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
  rw [intervalIntegral.integral_zero] at h2
  rw [h3]
  have := pi_pos.ne'
  field_simp
  linear_combination -h1 - h2 + hb0

/-- **The missing angle of a string is `κμ`**, that is `8πGm/c²` with the mass per length `m`. -/
theorem missingAngle_eq {b' : ℝ → ℝ} {κ r₀ r : ℝ} (h0 : 0 ≤ r₀) (hr : r₀ ≤ r)
    (hc : ContinuousOn b' (Ici 0)) (hb0 : b' 0 = 1)
    (hin : ∀ s ∈ Ioo 0 r₀, HasDerivAt b' (-(κ * ε s * b s)) s)
    (hout : ∀ s, r₀ < s → HasDerivAt b' 0 s)
    (hint : IntervalIntegrable (fun s => ε s * b s) volume 0 r₀) :
    missingAngle b' r = κ * ∫ s in (0)..r₀, ε s * (2 * π * b s) := by
  rw [missingAngle, deriv_profile_outside h0 hr hc hb0 hin hout hint]
  have := pi_pos.ne'
  field_simp
  ring

/-! ### The string of constant density -/

theorem contDiff_uniformProfile (k : ℝ) : ContDiff ℝ ∞ fun r => sin (k * r) / k :=
  (contDiff_const.mul contDiff_id).sin.div_const k

/-- **A solution inside the string**: `b = sin(kρ)/k` solves Einstein's equation with the constant
density `ε = k²/κ`. -/
theorem satisfiesEinsteinEquation_uniformString {k κ : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (stringMetric _ (contDiff_uniformProfile k)) 0 κ
      (stringStress fun _ => k ^ 2 / κ) := by
  rw [satisfiesEinsteinEquation_stringMetric_iff]
  intro r _
  have h1 : deriv (fun r => sin (k * r) / k) = fun r => cos (k * r) := funext fun s => by
    refine ((((hasDerivAt_id s).const_mul k).sin.div_const k).congr_deriv ?_).deriv
    simp only [id_eq, mul_one]
    field_simp
  have h2 : deriv (fun r => cos (k * r)) r = -sin (k * r) * k := by
    simpa using ((hasDerivAt_id r).const_mul k).cos.deriv
  rw [h1, h2]
  field_simp

/-- **The string of constant density** up to the radius `ρ₀`, with the flat exterior: the missing
angle is `2π (1 - cos kρ₀)`, and it is `κμ` with `μ = (2π/κ)(1 - cos kρ₀)`. -/
theorem uniformString_deficit {k κ r₀ r : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0)
    (hr : r₀ ≤ r) :
    let b' : ℝ → ℝ := fun s => cos (k * min s r₀)
    missingAngle b' r = 2 * π * (1 - cos (k * r₀)) ∧
      κ * (∫ s in (0)..r₀, k ^ 2 / κ * (2 * π * (sin (k * s) / k)))
        = 2 * π * (1 - cos (k * r₀)) := by
  intro b'
  refine ⟨by simp [missingAngle, b', min_eq_right hr], ?_⟩
  have h : ∫ s in (0)..r₀, sin (k * s) * k = 1 - cos (k * r₀) := by
    have hd : ∀ s ∈ uIcc 0 r₀, HasDerivAt (fun s => -cos (k * s)) (sin (k * s) * k) s :=
      fun s _ => (((hasDerivAt_id s).const_mul k).cos.fun_neg).congr_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  have e : ∫ s in (0)..r₀, k ^ 2 / κ * (2 * π * (sin (k * s) / k))
      = 2 * π / κ * ∫ s in (0)..r₀, sin (k * s) * k := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    field_simp
  rw [e, h]
  field_simp

end PhysicsMath.Relativity.CosmicStrings
