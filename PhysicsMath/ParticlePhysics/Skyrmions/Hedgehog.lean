module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.AxialMatrix
public import PhysicsMath.Mathematics.RadialIntegralThree
public import PhysicsMath.ParticlePhysics.Skyrmions.EnergyBound

/-!
# The hedgehog

The field `U = cos f(r) + i sin f(r) x̂·τ`. Away from the origin the matrix `J` of its current has
the eigenvalue `f'` on the radius and acts across it by `sin f / r` times a rotation. Hence

  `E = 4π ∫₀^∞ (r² f'² + 2 sin² f (1 + f'²) + sin⁴ f / r²) dr`

and `B = (1/π)(f(0) - f(∞)) - (1/2π)(sin 2f(0) - sin 2f(∞))`: one for `f(0) = π`, `f(∞) = 0`.

## Physical assumptions
Those of `Energy.lean`. The form of the field is an ansatz.

The formulas for the densities, the energy and the integral for `B` need `f` to be differentiable
for `r > 0` only; the value of `B` needs in addition that `f` is continuous at `0` from the right
and has a limit at infinity. None of them states that the field is continuous at the origin. For
this a sufficient (not necessary) condition is given: `f` is `C¹` and equals a multiple of `π` near
`0`.

## Main definitions
- `hedgehogField f`
- `skyrmeRadialDensity r f p`: the radial density `r² p² + 2 sin² f (1 + p²) + sin⁴ f / r²`

## Main results
- `skyrmeCurrent_hedgehogField`: the current
- `densities_hedgehogField`
- `isPionField_hedgehogField`
- `skyrmeEnergy_density_hedgehogField`, `baryonNumber_hedgehogField`,
  `baryonNumber_hedgehogField_eq`, `baryonNumber_hedgehogField_int`
- `skyrmeRadialDensity_eq_squares`, `hedgehog_bound`: the bound by completing squares

## References
- T. H. R. Skyrme, *A unified field theory of mesons and baryons*, Nucl. Phys. **31**, 556 (1962)
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {f : ℝ → ℝ} {x : Fin 3 → ℝ}

/-- **The hedgehog** `σ = cos f(r)`, `π = sin f(r) x/r`. -/
noncomputable def hedgehogField (f : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (Real.cos (f (radius x))) ((Real.sin (f (radius x)) / radius x) • x)

private theorem dotProduct_unit (hx : x ≠ 0) :
    ((radius x)⁻¹ • x) ⬝ᵥ ((radius x)⁻¹ • x) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← radiusSq_eq_dotProduct,
    ← radius_sq]
  have := (radius_pos hx).ne'
  field_simp

private theorem hasDerivAt_radius_line (hx : x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => radius (x + s • Pi.single i 1)) (x i / radius x) 0 := by
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin 3 → ℝ) = x := by simp
  have h := (hasDerivAt_radiusSq_line x i 0).sqrt (by rw [h0]; exact (radiusSq_pos hx).ne')
  rw [h0, add_zero, mul_div_mul_left _ _ two_ne_zero] at h
  exact h

private theorem differentiableAt_radius (hx : x ≠ 0) :
    DifferentiableAt ℝ (radius : (Fin 3 → ℝ) → ℝ) x :=
  (contDiff_radiusSq.differentiable (n := 1) one_ne_zero x).sqrt (radiusSq_pos hx).ne'

theorem differentiableAt_hedgehogField (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f (radius x)) : DifferentiableAt ℝ (hedgehogField f) x := by
  have hr := differentiableAt_radius hx
  have hfr : DifferentiableAt ℝ (fun y => f (radius y)) x := hf.comp x hr
  have hs : DifferentiableAt ℝ (fun y => Real.sin (f (radius y)) / radius y) x := by
    simp only [div_eq_mul_inv]
    exact hfr.sin.mul (hr.inv (radius_pos hx).ne')
  refine differentiableAt_pi.2 fun k => ?_
  refine Fin.cases ?_ (fun a => ?_) k
  · exact hfr.cos
  · exact hs.mul (differentiableAt_apply a x)

private theorem partialDeriv_hedgehogField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x))
    (i : Fin 3) :
    let u := (radius x)⁻¹ • x
    let c := Real.cos (f (radius x))
    let s := Real.sin (f (radius x))
    let d := deriv f (radius x)
    partialDeriv i (hedgehogField f) x
      = Fin.cons (-(s * (d * u i))) ((c * (d * u i)) • u
        + (s / radius x) • (Pi.single i 1 - u i • u)) := by
  intro u c s d
  have hr0 := (radius_pos hx).ne'
  have h0 : x + (0 : ℝ) • (Pi.single i 1 : Fin 3 → ℝ) = x := by simp
  have hr := hasDerivAt_radius_line hx i
  have hfr : HasDerivAt (fun t : ℝ => f (radius (x + t • Pi.single i 1)))
      (d * (x i / radius x)) 0 := by
    have hf' : HasDerivAt f d (radius (x + (0 : ℝ) • Pi.single i 1)) := by
      rw [h0]
      exact hf.hasDerivAt
    exact hf'.comp 0 hr
  have h := hasDerivAt_line_partialDeriv_zero (differentiableAt_hedgehogField hx hf) i
  refine h.unique (hasDerivAt_pi.2 fun k => ?_)
  refine Fin.cases ?_ (fun a => ?_) k
  · have := hfr.cos
    rw [h0] at this
    refine this.congr_deriv ?_
    simp only [Fin.cons_zero, u, s, Pi.smul_apply, smul_eq_mul]
    ring
  · have hxa : HasDerivAt (fun t : ℝ => (x + t • Pi.single i 1 : Fin 3 → ℝ) a)
        ((Pi.single i 1 : Fin 3 → ℝ) a) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).mul_const ((Pi.single i 1 : Fin 3 → ℝ) a)).const_add (x a)
      rw [one_mul] at this
      exact this
    have := (hfr.sin.fun_div hr (by rw [h0]; exact hr0)).mul hxa
    rw [h0] at this
    refine this.congr_deriv ?_
    simp only [Fin.cons_succ, u, c, s, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

/-- **The current of the hedgehog** away from the origin: `f'` on the radius, and `sin f / r` times
a rotation by the angle `f` across it. -/
theorem skyrmeCurrent_hedgehogField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x)) :
    skyrmeCurrent (hedgehogField f) x = axialMatrix (deriv f (radius x))
      (Real.cos (f (radius x)) * Real.sin (f (radius x)) / radius x)
      (Real.sin (f (radius x)) ^ 2 / radius x) ((radius x)⁻¹ • x) := by
  rw [← frameCoefficients_polar (Real.cos_sq_add_sin_sq _)]
  have e : hedgehogField f x = Fin.cons (Real.cos (f (radius x)))
      (Real.sin (f (radius x)) • (radius x)⁻¹ • x) := by
    rw [hedgehogField, smul_smul, div_eq_mul_inv]
  rw [skyrmeCurrent, e]
  congr 1
  funext i
  exact partialDeriv_hedgehogField hx hf i

/-- **The densities of the hedgehog**: with `b = sin f / r` one has `‖J‖² = f'² + 2b²`,
`‖cof J‖² = 2 f'² b² + b⁴` and `det J = f' b²`. -/
theorem densities_hedgehogField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x)) :
    let d := deriv f (radius x)
    let b := Real.sin (f (radius x)) / radius x
    quadraticDensity (hedgehogField f) x = d ^ 2 + 2 * b ^ 2
      ∧ quarticDensity (hedgehogField f) x = 2 * d ^ 2 * b ^ 2 + b ^ 4
      ∧ (skyrmeCurrent (hedgehogField f) x).det = d * b ^ 2 := by
  intro d b
  have hu := dotProduct_unit hx
  have hr := (radius_pos hx).ne'
  have hb : (Real.cos (f (radius x)) * Real.sin (f (radius x)) / radius x) ^ 2
      + (Real.sin (f (radius x)) ^ 2 / radius x) ^ 2 = b ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (f (radius x))
    simp only [b]
    field_simp
    linear_combination Real.sin (f (radius x)) ^ 2 * h
  rw [quadraticDensity, quarticDensity, skyrmeCurrent_hedgehogField hx hf,
    matrixSqSum_axialMatrix hu, matrixSqSum_cofactorMatrix_axialMatrix hu, det_axialMatrix hu, hb]
  exact ⟨rfl, by ring, rfl⟩

/-- **The radial density** `r² f'² + 2 sin² f (1 + f'²) + sin⁴ f / r²`. -/
noncomputable def skyrmeRadialDensity (r f p : ℝ) : ℝ :=
  r ^ 2 * p ^ 2 + 2 * Real.sin f ^ 2 * (1 + p ^ 2) + Real.sin f ^ 4 / r ^ 2

theorem skyrmeDensity_hedgehogField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x)) :
    skyrmeDensity (hedgehogField f) x
      = skyrmeRadialDensity (radius x) (f (radius x)) (deriv f (radius x)) / radius x ^ 2 := by
  obtain ⟨h2, h4, -⟩ := densities_hedgehogField hx hf
  have hr := (radius_pos hx).ne'
  rw [skyrmeDensity, h2, h4, skyrmeRadialDensity]
  field_simp
  ring

/-- `∫ g(|x|)/|x|² d³x = 4π ∫₀^∞ g` for a function that agrees with it away from the origin. -/
private theorem integral_eq_radial {F : (Fin 3 → ℝ) → ℝ} {g : ℝ → ℝ}
    (h : ∀ x, x ≠ 0 → F x = g (radius x) / radius x ^ 2) :
    ∫ x, F x = 4 * π * ∫ r in Ioi (0 : ℝ), g r := by
  have h1 : ∫ x, F x = ∫ x : Fin 3 → ℝ, (fun r => g r / r ^ 2) (radius x) :=
    integral_congr_ae ((ae_iff.2 (measure_mono_null (t := {0})
      (fun x hx => not_not.1 fun h0 => hx (h x h0)) (measure_singleton 0))))
  rw [h1]
  refine (integral_comp_radius_fin_three fun r => g r / r ^ 2).trans ?_
  rw [smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [smul_eq_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]

private theorem differentiableAt_of_pos (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hx : x ≠ 0) : DifferentiableAt ℝ f (radius x) :=
  hf _ (radius_pos hx)

/-- **The energy of the hedgehog**: `∫ (‖J‖² + ‖cof J‖²) d³x = 4π ∫₀^∞ ℓ dr`. -/
theorem skyrmeEnergy_density_hedgehogField (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) :
    ∫ x, skyrmeDensity (hedgehogField f) x
      = 4 * π * ∫ r in Ioi (0 : ℝ), skyrmeRadialDensity r (f r) (deriv f r) :=
  integral_eq_radial (g := fun r => skyrmeRadialDensity r (f r) (deriv f r)) fun _ hx =>
    skyrmeDensity_hedgehogField hx (differentiableAt_of_pos hf hx)

/-- The two terms of the energy of the hedgehog. -/
theorem quadraticEnergy_quarticEnergy_hedgehogField
    (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) :
    quadraticEnergy (hedgehogField f)
        = 4 * π * ∫ r in Ioi (0 : ℝ), (r ^ 2 * deriv f r ^ 2 + 2 * Real.sin (f r) ^ 2)
      ∧ quarticEnergy (hedgehogField f)
        = 4 * π * ∫ r in Ioi (0 : ℝ),
          (2 * Real.sin (f r) ^ 2 * deriv f r ^ 2 + Real.sin (f r) ^ 4 / r ^ 2) := by
  constructor
  · refine integral_eq_radial (g := fun r => r ^ 2 * deriv f r ^ 2 + 2 * Real.sin (f r) ^ 2)
      fun x hx => ?_
    have := (radius_pos hx).ne'
    rw [(densities_hedgehogField hx (differentiableAt_of_pos hf hx)).1]
    field_simp
  · refine integral_eq_radial
      (g := fun r => 2 * Real.sin (f r) ^ 2 * deriv f r ^ 2 + Real.sin (f r) ^ 4 / r ^ 2)
      fun x hx => ?_
    have := (radius_pos hx).ne'
    rw [(densities_hedgehogField hx (differentiableAt_of_pos hf hx)).2.1]
    field_simp

/-- **The baryon number of the hedgehog** `B = -(2/π) ∫₀^∞ f' sin² f dr`. -/
theorem baryonNumber_hedgehogField (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) :
    baryonNumber (hedgehogField f)
      = -(2 / π) * ∫ r in Ioi (0 : ℝ), deriv f r * Real.sin (f r) ^ 2 := by
  have h : ∫ x, (skyrmeCurrent (hedgehogField f) x).det
      = 4 * π * ∫ r in Ioi (0 : ℝ), deriv f r * Real.sin (f r) ^ 2 := by
    refine integral_eq_radial (g := fun r => deriv f r * Real.sin (f r) ^ 2) fun x hx => ?_
    rw [(densities_hedgehogField hx (differentiableAt_of_pos hf hx)).2.2, div_pow,
      mul_div_assoc]
  rw [baryonNumber, h]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The value of the baryon number**:
`B = (1/π)(f(0) - f(∞)) - (1/2π)(sin 2f(0) - sin 2f(∞))`. -/
theorem baryonNumber_hedgehogField_eq {finf : ℝ} (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (h0 : ContinuousWithinAt f (Ici 0) 0) (hinf : Tendsto f atTop (𝓝 finf))
    (hi : IntegrableOn (fun r => deriv f r * Real.sin (f r) ^ 2) (Ioi 0)) :
    baryonNumber (hedgehogField f)
      = (f 0 - finf) / π - (Real.sin (2 * f 0) - Real.sin (2 * finf)) / (2 * π) := by
  set F : ℝ → ℝ := fun y => y / 2 - Real.sin (2 * y) / 4 with hF
  have hFd : ∀ y, HasDerivAt F (Real.sin y ^ 2) y := by
    intro y
    have h := ((hasDerivAt_id' y).div_const 2).sub
      ((((hasDerivAt_id' y).const_mul 2).sin).div_const 4)
    refine h.congr_deriv ?_
    rw [Real.sin_sq_eq_half_sub]
    ring
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun y => (hFd y).continuousAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun r => F (f r))
    (f' := fun r => deriv f r * Real.sin (f r) ^ 2) (a := 0) (m := F finf)
    (hFc.continuousAt.comp_continuousWithinAt h0)
    (fun r hr => by
      rw [mul_comm]
      exact (hFd (f r)).comp r (hf r hr).hasDerivAt)
    hi ((hFc.tendsto finf).comp hinf)
  rw [baryonNumber_hedgehogField hf, h]
  have := Real.pi_ne_zero
  simp only [hF]
  field_simp
  ring

/-- **The baryon number is an integer** if the values at the origin and at infinity are multiples of
`π`: `f(0) = mπ`, `f(∞) = nπ` give `B = m - n`. -/
theorem baryonNumber_hedgehogField_int {m n : ℤ} (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (h0 : ContinuousWithinAt f (Ici 0) 0) (hm : f 0 = m * π)
    (hinf : Tendsto f atTop (𝓝 (n * π)))
    (hi : IntegrableOn (fun r => deriv f r * Real.sin (f r) ^ 2) (Ioi 0)) :
    baryonNumber (hedgehogField f) = m - n := by
  have h : ∀ k : ℤ, Real.sin (2 * (k * π)) = 0 := by
    intro k
    rw [← mul_assoc, show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring]
    exact Real.sin_int_mul_pi _
  rw [baryonNumber_hedgehogField_eq hf h0 hinf hi, hm, h, h, sub_zero, zero_div, sub_zero]
  have := Real.pi_ne_zero
  field_simp

/-- A sufficient condition for a smooth hedgehog: `f` is `C¹` and equals a multiple of `π` near the
origin. -/
theorem isPionField_hedgehogField {n : ℤ} {δ : ℝ} (hf : ContDiff ℝ 1 f) (hδ : 0 < δ)
    (h0 : ∀ r < δ, f r = n * π) : IsPionField (hedgehogField f) := by
  have hnear : ∀ y : Fin 3 → ℝ, radius y < δ →
      hedgehogField f y = Fin.cons (Real.cos (n * π)) 0 := by
    intro y hy
    rw [hedgehogField, h0 _ hy, Real.sin_int_mul_pi, zero_div, zero_smul]
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩
  · by_cases hx : radius x < δ
    · have hc : ContDiffAt ℝ 1 (fun _ : Fin 3 → ℝ =>
          (Fin.cons (Real.cos (n * π)) 0 : Fin 4 → ℝ)) x := contDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_radius).mem_nhds hx] with y hy
      exact hnear y hy
    · have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx (by rwa [radius_zero])
      have hr : ContDiffAt ℝ 1 (radius : (Fin 3 → ℝ) → ℝ) x :=
        contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hx0).ne'
      have hfr : ContDiffAt ℝ 1 (fun y => f (radius y)) x := hf.contDiffAt.comp x hr
      refine contDiffAt_pi.2 fun k => ?_
      refine Fin.cases ?_ (fun a => ?_) k
      · exact hfr.cos
      · exact (hfr.sin.div hr (radius_pos hx0).ne').mul (contDiffAt_pi.1 contDiffAt_id _)
  · have h : ∀ (c : ℝ) (v : Fin 3 → ℝ),
        (Fin.cons c v : Fin 4 → ℝ) ⬝ᵥ Fin.cons c v = c ^ 2 + v ⬝ᵥ v := by
      intro c v
      simp [dotProduct, Fin.sum_univ_succ (n := 3), sq]
    by_cases hx : x = 0
    · rw [hnear x (by rw [hx, radius_zero]; exact hδ), h, dotProduct_zero, add_zero,
        Real.cos_int_mul_pi, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
      norm_num
    · have hr := (radius_pos hx).ne'
      have e : (Real.sin (f (radius x)) / radius x) • x
          = Real.sin (f (radius x)) • (radius x)⁻¹ • x := by
        rw [smul_smul, div_eq_mul_inv]
      rw [hedgehogField, h, e, smul_dotProduct, dotProduct_smul, dotProduct_unit hx,
        smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.cos_sq_add_sin_sq]

/-! ### The bound by completing squares -/

/-- `ℓ = (r f' + sin² f / r)² + 2 sin² f (f' + 1)² - 6 f' sin² f`. -/
theorem skyrmeRadialDensity_eq_squares {r : ℝ} (hr : r ≠ 0) (y p : ℝ) :
    skyrmeRadialDensity r y p = (r * p + Real.sin y ^ 2 / r) ^ 2
      + 2 * Real.sin y ^ 2 * (p + 1) ^ 2 - 6 * (p * Real.sin y ^ 2) := by
  rw [skyrmeRadialDensity]
  field_simp
  ring

private theorem six_mul_abs_le_skyrmeRadialDensity {r : ℝ} (hr : r ≠ 0) (y p : ℝ) :
    6 * |p * Real.sin y ^ 2| ≤ skyrmeRadialDensity r y p := by
  have h1 : 0 ≤ skyrmeRadialDensity r y p + 6 * (p * Real.sin y ^ 2) := by
    rw [skyrmeRadialDensity_eq_squares hr, sub_add_cancel]
    positivity
  have h2 : 0 ≤ skyrmeRadialDensity r y p - 6 * (p * Real.sin y ^ 2) := by
    have e : skyrmeRadialDensity r y p - 6 * (p * Real.sin y ^ 2)
        = (r * p - Real.sin y ^ 2 / r) ^ 2 + 2 * Real.sin y ^ 2 * (p - 1) ^ 2 := by
      rw [skyrmeRadialDensity]
      field_simp
      ring
    rw [e]
    positivity
  rcases abs_cases (p * Real.sin y ^ 2) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **The bound for the hedgehog** `12π² |B| ≤ E`, directly from the radial density. -/
theorem hedgehog_bound (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hi : IntegrableOn (fun r => skyrmeRadialDensity r (f r) (deriv f r)) (Ioi 0)) :
    12 * π ^ 2 * |baryonNumber (hedgehogField f)|
      ≤ 4 * π * ∫ r in Ioi (0 : ℝ), skyrmeRadialDensity r (f r) (deriv f r) := by
  have hb : ‖∫ r in Ioi (0 : ℝ), deriv f r * Real.sin (f r) ^ 2‖
      ≤ ∫ r in Ioi (0 : ℝ), skyrmeRadialDensity r (f r) (deriv f r) / 6 := by
    refine norm_integral_le_of_norm_le (hi.div_const 6)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) => ?_))
    have := six_mul_abs_le_skyrmeRadialDensity hr.ne' (f r) (deriv f r)
    rw [Real.norm_eq_abs]
    linarith
  rw [integral_div, Real.norm_eq_abs] at hb
  have hπ := Real.pi_pos
  rw [baryonNumber_hedgehogField hf, abs_mul, abs_neg, abs_of_pos (div_pos two_pos hπ)]
  rw [show 12 * π ^ 2 * (2 / π * |∫ r in Ioi (0 : ℝ), deriv f r * Real.sin (f r) ^ 2|)
    = 24 * π * |∫ r in Ioi (0 : ℝ), deriv f r * Real.sin (f r) ^ 2| by field_simp; ring]
  nlinarith

end PhysicsMath.ParticlePhysics.Skyrmions
