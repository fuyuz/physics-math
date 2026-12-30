module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Optics.Beams.Paraxial

/-!
# Gaussian beams

`A = (q₀/q) e^{ik(x² + y²)/(2q)}` with `q = q₀ + z` solves the paraxial equation. With the time
dependence `e^{-iωt}` it decays across the beam for `Im q₀ < 0`; the waist is at `z = -Re q₀`.
For `q₀ = -i z_R`, `z_R = k w₀²/2 = πw₀²/λ`, the intensity is
`(w₀/w)² e^{-2ρ²/w²}` with `w² = w₀²(1 + z²/z_R²)`.

## Physical assumptions
Those of `Paraxial.lean`.

## Main results
- `isParaxialOn_gaussianBeam`: **Gaussian beams** solve the paraxial equation
- `normSq_gaussianBeam_waist`: the intensity and the width `w(z)`
- `tendsto_beamWidth_div`: **the divergence** `λ/(πw₀)`
- `integral_normSq_gaussianBeam`: the power through each plane is `πw₀²/2`

## References
- H. Kogelnik, T. Li, *Laser Beams and Resonators*, Appl. Opt. 5, 1550 (1966)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory Filter
open scoped Real Topology

namespace PhysicsMath.Optics.Beams

/-- The **Gaussian beam** with the complex beam parameter `q = q₀ + z`. -/
noncomputable def gaussianBeam (k : ℝ) (q₀ : ℂ) (v : Fin 3 → ℝ) : ℂ :=
  q₀ * (q₀ + v 2)⁻¹ * exp (I * k / 2 * ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2) * (q₀ + v 2)⁻¹)

private theorem add_ofReal_ne_zero {q₀ : ℂ} (hq : q₀.im ≠ 0) (z : ℝ) : q₀ + (z : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg im h
  rw [add_im, ofReal_im, add_zero, zero_im] at h'
  exact hq h'

/-- **Gaussian beams solve the paraxial equation**. -/
theorem isParaxialOn_gaussianBeam (k : ℝ) {q₀ : ℂ} (hq : q₀.im ≠ 0) :
    IsParaxialOn k (gaussianBeam k q₀) Set.univ := by
  set Z : (Fin 3 → ℝ) → ℂ := fun v => q₀ + (v 2 : ℂ) with hZ
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 2 fun v : Fin 3 → ℝ => (v i : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
  have hZinv : ContDiff ℝ 2 fun v => (Z v)⁻¹ :=
    (contDiff_const.add (hcoord 2)).inv fun v => add_ofReal_ne_zero hq _
  have hA : ContDiff ℝ 2 (gaussianBeam k q₀) := by
    unfold gaussianBeam
    exact (contDiff_const.mul hZinv).mul
      ((contDiff_const.mul (((hcoord 0).pow 2).add ((hcoord 1).pow 2))).mul hZinv).cexp
  intro v _
  refine ⟨hA.contDiffAt, ?_⟩
  -- the logarithmic derivatives
  set c : Fin 3 → (Fin 3 → ℝ) → ℂ := ![fun w => I * k * (w 0 : ℂ) * (Z w)⁻¹,
    fun w => I * k * (w 1 : ℂ) * (Z w)⁻¹,
    fun w => -(Z w)⁻¹ - I * k / 2 * ((w 0 : ℂ) ^ 2 + (w 1 : ℂ) ^ 2) * (Z w)⁻¹ ^ 2] with hc
  have hproj : ∀ (i : Fin 3) (w : Fin 3 → ℝ), HasFDerivAt (fun u : Fin 3 → ℝ => (u i : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) w :=
    fun i w => (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      i)).hasFDerivAt
  have hinv : ∀ w : Fin 3 → ℝ, HasFDerivAt (fun u => (Z u)⁻¹)
      ((-(Z w)⁻¹ ^ 2) • ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) w := by
    intro w
    have h := ((hasDerivAt_inv (add_ofReal_ne_zero hq (w 2))).hasFDerivAt.restrictScalars ℝ).comp
      w ((hproj 2 w).const_add q₀)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp [hZ, mul_comm, inv_pow]
  have hD : ∀ (i : Fin 3) (w : Fin 3 → ℝ),
      partialDeriv i (gaussianBeam k q₀) w = gaussianBeam k q₀ w * c i w := by
    intro i w
    have h := ((hinv w).const_mul q₀).mul (((((hproj 0 w).pow 2).add ((hproj 1 w).pow 2)).const_mul
      (I * k / 2)).mul (hinv w)).cexp
    have e : gaussianBeam k q₀ = fun u => q₀ * (Z u)⁻¹
        * exp (I * k / 2 * ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) * (Z u)⁻¹) := rfl
    rw [partialDeriv, e, (show HasFDerivAt (fun u => q₀ * (Z u)⁻¹
        * exp (I * k / 2 * ((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) * (Z u)⁻¹)) _ w from h).fderiv]
    fin_cases i <;>
      simp [hc] <;> ring_nf
  have hAd : DifferentiableAt ℝ (gaussianBeam k q₀) v := hA.contDiffAt.differentiableAt two_ne_zero
  have h2 : ∀ (i : Fin 3) (d : ℂ), HasFDerivAt (c i)
      (d • ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
        - (c i v * (Z v)⁻¹) • ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) v →
      partialDeriv i (partialDeriv i (gaussianBeam k q₀)) v
        = gaussianBeam k q₀ v * (c i v ^ 2
          + (d - c i v * (Z v)⁻¹ * if i = 2 then 1 else 0)) := by
    intro i d hd
    have e : partialDeriv i (gaussianBeam k q₀) = fun w => gaussianBeam k q₀ w * c i w :=
      funext (hD i)
    rw [e, partialDeriv_mul hAd hd.differentiableAt, hD]
    have h3 : partialDeriv i (c i) v = d - c i v * (Z v)⁻¹ * if i = 2 then 1 else 0 := by
      rw [partialDeriv, hd.fderiv]
      fin_cases i <;> simp
    rw [h3]
    ring
  have hx : ∀ i : Fin 3, i ≠ 2 → c i = (fun w => I * k * (w i : ℂ) * (Z w)⁻¹) →
      partialDeriv i (partialDeriv i (gaussianBeam k q₀)) v
        = gaussianBeam k q₀ v * (c i v ^ 2 + I * k * (Z v)⁻¹) := by
    intro i hi he
    have hd : HasFDerivAt (c i)
        ((I * k * (Z v)⁻¹) • ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
          - (c i v * (Z v)⁻¹) • ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) v := by
      rw [he]
      refine (((hproj i v).const_mul (I * k)).mul (hinv v)).congr_fderiv
        (ContinuousLinearMap.ext fun u => ?_)
      simp
      ring_nf
    rw [h2 i _ hd, ite_eq_right hi, mul_zero, sub_zero]
  rw [hD 2, hx 0 (by decide) rfl, hx 1 (by decide) rfl]
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination (-(gaussianBeam k q₀ v) * k ^ 2 * (Z v)⁻¹ ^ 2 * 0) * I_sq

/-! ### The waist -/

/-- The radius `w(z) = w₀ √(1 + (z/z_R)²)` of the beam with the waist `w₀`,
`z_R = k w₀²/2`. -/
noncomputable def beamWidth (k w₀ z : ℝ) : ℝ :=
  w₀ * √(1 + (z / (k * w₀ ^ 2 / 2)) ^ 2)

/-- The Gaussian beam with the waist `w₀` at `z = 0`. -/
noncomputable def waistBeam (k w₀ : ℝ) : (Fin 3 → ℝ) → ℂ :=
  gaussianBeam k (-(I * (k * w₀ ^ 2 / 2 : ℝ)))

theorem isParaxialOn_waistBeam {k w₀ : ℝ} (hk : 0 < k) (hw : w₀ ≠ 0) :
    IsParaxialOn k (waistBeam k w₀) Set.univ := by
  refine isParaxialOn_gaussianBeam k ?_
  have : 0 < k * w₀ ^ 2 / 2 := by positivity
  simpa [← ofReal_pow] using this.ne'

/-- **The intensity of a Gaussian beam**: `(w₀/w)² e^{-2ρ²/w²}`. -/
theorem normSq_gaussianBeam_waist {k w₀ : ℝ} (hk : 0 < k) (hw : 0 < w₀) (x y z : ℝ) :
    normSq (waistBeam k w₀ ![x, y, z])
      = (w₀ / beamWidth k w₀ z) ^ 2
        * Real.exp (-(2 * (x ^ 2 + y ^ 2) / beamWidth k w₀ z ^ 2)) := by
  set zR := k * w₀ ^ 2 / 2 with hzR
  have hzR0 : 0 < zR := by positivity
  have hw2 : beamWidth k w₀ z ^ 2 = w₀ ^ 2 * (zR ^ 2 + z ^ 2) / zR ^ 2 := by
    rw [beamWidth, mul_pow, Real.sq_sqrt (by positivity), ← hzR]
    field_simp
  clear_value zR
  set q : ℂ := -(I * (zR : ℝ)) + (z : ℂ) with hq
  have hqn : normSq q = zR ^ 2 + z ^ 2 := by
    rw [hq, normSq_apply]
    simp
    ring
  have hre : (I * k / 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * q⁻¹).re
      = -((x ^ 2 + y ^ 2) * (k * zR / 2) / (zR ^ 2 + z ^ 2)) := by
    have e : I * k / 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)
        = I * ((k / 2 * (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, mul_assoc, I_mul_re, im_ofReal_mul, inv_im, hqn, hq]
    simp
    ring
  have hE : ∀ a : ℂ, normSq (exp a) = Real.exp (2 * a.re) := by
    intro a
    rw [normSq_eq_norm_sq, norm_exp, sq, ← Real.exp_add, two_mul]
  have h0 : waistBeam k w₀ ![x, y, z]
      = -(I * (zR : ℝ)) * q⁻¹ * exp (I * k / 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * q⁻¹) := by
    simp only [waistBeam, gaussianBeam, ← hzR, hq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [h0, normSq_mul, normSq_mul, normSq_inv, hqn, hE, hre, div_pow, hw2]
  have hn : normSq (-(I * (zR : ℝ))) = zR ^ 2 := by
    rw [normSq_neg, normSq_mul, normSq_I, one_mul, normSq_ofReal, ← sq]
  rw [hn]
  have hsum : zR ^ 2 + z ^ 2 ≠ 0 := by positivity
  have e1 : zR ^ 2 * (zR ^ 2 + z ^ 2)⁻¹
      = w₀ ^ 2 / (w₀ ^ 2 * (zR ^ 2 + z ^ 2) / zR ^ 2) := by
    field_simp
  have e2 : 2 * -((x ^ 2 + y ^ 2) * (k * zR / 2) / (zR ^ 2 + z ^ 2))
      = -(2 * (x ^ 2 + y ^ 2) / (w₀ ^ 2 * (zR ^ 2 + z ^ 2) / zR ^ 2)) := by
    rw [hzR]
    field_simp
  rw [e1, e2]

/-- **The divergence** of a Gaussian beam: `w(z)/z → 2/(k w₀) = λ/(πw₀)`. -/
theorem tendsto_beamWidth_div {k w₀ : ℝ} (hk : 0 < k) (hw : 0 < w₀) :
    Tendsto (fun z => beamWidth k w₀ z / z) atTop (𝓝 (2 / (k * w₀))) := by
  set zR := k * w₀ ^ 2 / 2 with hzR
  have hzR0 : 0 < zR := by positivity
  have h : Tendsto (fun z : ℝ => w₀ * √(z⁻¹ ^ 2 + zR⁻¹ ^ 2)) atTop
      (𝓝 (w₀ * √(0 ^ 2 + zR⁻¹ ^ 2))) :=
    (((tendsto_inv_atTop_zero.pow 2).add_const _).sqrt).const_mul _
  have e : w₀ * √(0 ^ 2 + zR⁻¹ ^ 2) = 2 / (k * w₀) := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (inv_nonneg.2 hzR0.le), hzR]
    have := hk.ne'
    have := hw.ne'
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have h1 : z⁻¹ ^ 2 + zR⁻¹ ^ 2 = (1 + (z / zR) ^ 2) / z ^ 2 := by
    have := hz.ne'
    have := hzR0.ne'
    field_simp
  rw [beamWidth, ← hzR, h1, Real.sqrt_div (by positivity), Real.sqrt_sq hz.le, mul_div_assoc]

/-- **The power** through every plane across the beam is `πw₀²/2`. -/
theorem integral_normSq_gaussianBeam {k w₀ : ℝ} (hk : 0 < k) (hw : 0 < w₀) (z : ℝ) :
    ∫ p : Fin 2 → ℝ, normSq (waistBeam k w₀ ![p 0, p 1, z]) = π * w₀ ^ 2 / 2 := by
  set w := beamWidth k w₀ z with hwdef
  have hw0 : 0 < w := by
    rw [hwdef, beamWidth]
    exact mul_pos hw (Real.sqrt_pos.2 (by positivity))
  have e : ∀ p : Fin 2 → ℝ, normSq (waistBeam k w₀ ![p 0, p 1, z])
      = (w₀ / w) ^ 2 * ∏ i, Real.exp (-(2 / w ^ 2) * p i ^ 2) := by
    intro p
    rw [normSq_gaussianBeam_waist hk hw, ← hwdef, Fin.prod_univ_two, ← Real.exp_add]
    congr 2
    ring
  simp only [e]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (ι := Fin 2)
    (fun x : ℝ => Real.exp (-(2 / w ^ 2) * x ^ 2)), Fintype.card_fin, integral_gaussian,
    Real.sq_sqrt (by positivity)]
  have := hw0.ne'
  field_simp

end PhysicsMath.Optics.Beams
