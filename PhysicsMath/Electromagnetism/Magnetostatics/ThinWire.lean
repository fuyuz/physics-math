module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Electromagnetism.Magnetostatics.BiotSavart
public import PhysicsMath.Mathematics.InverseCubeIntegrals

/-!
# The magnetic field of thin wires

A thin wire that carries the current `I` along the curve `γ` has the field

`B(x) = (I/4π) ∫ γ'(t) × (x - γ(t))/|x - γ(t)|³ dt`.

For the infinite straight wire `B = I/(2πr)` around the wire; for a circular loop the field on the
axis is `I a²/(2 (a² + z²)^(3/2))`, and its integral along the whole axis is `I`.

## Physical assumptions
- **The wire is thin**: the current is concentrated on a curve. This is an idealization of the
  current densities of `BiotSavart.lean` and is an input, as is the formula of Biot and Savart for
  it. The wire and its current are given.
- **The force on a current element** is the Lorentz force `I dl × B`.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `wireElement γ x t`, `loopField I γ T x`, `lineField I γ x`
- `zLine`, `coil a h`: the straight wire on the `z`-axis, the loop of radius `a` at height `h`

## Main results
- `lineField_zLine`, `radius_lineField_zLine`: the infinite straight wire
- `curl_zLineField`, `divergence_zLineField`, `circulation_zLineField`
- `loopField_coil_axis`, `integral_loopField_axis`: the circular loop
- `force_parallel_wires`: `I₁I₂/(2πd)` per length, attractive for parallel currents

## References
- J. D. Jackson, *Classical Electrodynamics*, §5.1, §5.2, §5.5
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {I a h z : ℝ} {x : Space}

/-- The integrand `γ'(t) × (x - γ(t))/|x - γ(t)|³` of Biot and Savart for a thin wire. -/
noncomputable def wireElement (γ : ℝ → Space) (x : Space) (t : ℝ) : Space :=
  (radius (x - γ t) ^ 3)⁻¹ • (deriv γ t ⨯₃ (x - γ t))

/-- The field of the current `I` in a closed wire `γ` of period `T`. -/
noncomputable def loopField (I : ℝ) (γ : ℝ → Space) (T : ℝ) (x : Space) : Space :=
  fun i => I / (4 * π) * ∫ t in (0 : ℝ)..T, wireElement γ x t i

/-- The field of the current `I` in an infinitely long wire `γ`. The theorems that use it state
that the integral exists. -/
noncomputable def lineField (I : ℝ) (γ : ℝ → Space) (x : Space) : Space :=
  fun i => I / (4 * π) * ∫ t, wireElement γ x t i

/-! ### The infinite straight wire -/

/-- The straight wire on the `z`-axis, the current flowing upwards. -/
def zLine (t : ℝ) : Space :=
  ![0, 0, t]

theorem deriv_zLine (t : ℝ) : deriv zLine t = ![0, 0, 1] := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_id t

/-- The field `(I/(2π r²)) (-x₂, x₁, 0)`, with the distance `r` from the `z`-axis. -/
noncomputable def zLineField (I : ℝ) (x : Space) : Space :=
  (I / (2 * π * (x 0 ^ 2 + x 1 ^ 2))) • ![-x 1, x 0, 0]

theorem wireElement_zLine (x : Space) (t : ℝ) :
    wireElement zLine x t
      = (√(x 0 ^ 2 + x 1 ^ 2 + (t - x 2) ^ 2))⁻¹ ^ 3 • ![-x 1, x 0, 0] := by
  have hr : radius (x - zLine t) = √(x 0 ^ 2 + x 1 ^ 2 + (t - x 2) ^ 2) := by
    rw [radius, radiusSq, Fin.sum_univ_three]
    congr 1
    simp only [zLine, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc : deriv zLine t ⨯₃ (x - zLine t) = ![-x 1, x 0, 0] := by
    rw [deriv_zLine, cross_apply]
    funext i
    fin_cases i <;> simp [zLine]
  rw [wireElement, hr, hc, inv_pow]

theorem integrable_wireElement_zLine (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (i : Fin 3) :
    Integrable fun t => wireElement zLine x t i := by
  have hc : 0 < x 0 ^ 2 + x 1 ^ 2 := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' hx
  simp only [wireElement_zLine, Pi.smul_apply, smul_eq_mul]
  exact ((integrable_inv_sqrt_add_sq_cube hc).comp_sub_right (x 2)).mul_const _

/-- **The field of an infinite straight wire**, away from the wire. -/
theorem lineField_zLine (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) : lineField I zLine x = zLineField I x := by
  have hc : 0 < x 0 ^ 2 + x 1 ^ 2 := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' hx
  funext i
  simp only [lineField, zLineField, wireElement_zLine, Pi.smul_apply, smul_eq_mul]
  rw [integral_mul_const,
    integral_sub_right_eq_self (fun u => (√(x 0 ^ 2 + x 1 ^ 2 + u ^ 2))⁻¹ ^ 3) (x 2),
    integral_inv_sqrt_add_sq_cube hc]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The strength of the field of a straight wire is `|I|/(2πr)`. -/
theorem radius_lineField_zLine (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    radius (lineField I zLine x) = |I| / (2 * π * √(x 0 ^ 2 + x 1 ^ 2)) := by
  have hc : 0 < x 0 ^ 2 + x 1 ^ 2 := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' hx
  have hv : radius ![-x 1, x 0, 0] = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [radius, radiusSq, Fin.sum_univ_three]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [lineField_zLine hx, zLineField, radius_smul, hv, abs_div,
    abs_of_pos (mul_pos Real.two_pi_pos hc)]
  have hs : √(x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have h2 := Real.sq_sqrt hc.le
  have := Real.pi_ne_zero
  field_simp
  rw [h2]

private theorem hasFDerivAt_zLineFactor (I : ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    HasFDerivAt (fun y : Space => I / (2 * π * (y 0 ^ 2 + y 1 ^ 2)))
      ((-(I / (π * (x 0 ^ 2 + x 1 ^ 2) ^ 2))) •
        (x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
          + x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun y : Space => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x := fun k =>
    hasFDerivAt_apply k x
  have h1 := (((hp 0).pow 2).add ((hp 1).pow 2)).const_mul (2 * π)
  have h2 := (hasDerivAt_inv (mul_ne_zero Real.two_pi_pos.ne' hx)).comp_hasFDerivAt x h1
  refine (h2.const_mul I).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have := Real.pi_ne_zero
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private theorem partialDeriv_zLineField (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (m k : Fin 3) :
    partialDeriv m (fun y => zLineField I y k) x
      = I / (2 * π * (x 0 ^ 2 + x 1 ^ 2))
          * ![-(if m = 1 then 1 else 0), if m = 0 then 1 else 0, 0] k
        - I / (π * (x 0 ^ 2 + x 1 ^ 2) ^ 2)
          * ((if m = 0 then x 0 else 0) + if m = 1 then x 1 else 0) * ![-x 1, x 0, 0] k := by
  have hf := hasFDerivAt_zLineFactor I hx
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Space => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := fun i =>
    hasFDerivAt_apply i x
  have hv : ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (fun y : Space => ![-y 1, y 0, 0] k) L x ∧
      L (Pi.single m 1) = ![-(if m = 1 then 1 else 0), if m = 0 then 1 else 0, 0] k := by
    fin_cases k
    · exact ⟨_, (hp 1).neg, by simp [Pi.single_apply, eq_comm]⟩
    · exact ⟨_, hp 0, by simp [Pi.single_apply, eq_comm]⟩
    · exact ⟨0, hasFDerivAt_const (0 : ℝ) x, by simp⟩
  obtain ⟨L, hL, hLm⟩ := hv
  have h : HasFDerivAt (fun y => zLineField I y k) _ x := hf.mul hL
  rw [partialDeriv, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hLm,
    ContinuousLinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp only [eq_comm (a := (0 : Fin 3)), eq_comm (a := (1 : Fin 3))]
  ring

/-- Away from the wire `∇ × B = 0`. -/
theorem curl_zLineField (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) : curl (zLineField I) x = 0 := by
  have h2 : ∀ m : Fin 3, partialDeriv m (fun y => zLineField I y 2) x = 0 := fun m => by
    rw [partialDeriv_zLineField hx]
    simp
  have hz : ∀ k : Fin 3, partialDeriv 2 (fun y => zLineField I y k) x = 0 := fun k => by
    rw [partialDeriv_zLineField hx]
    fin_cases k <;> simp
  funext i
  fin_cases i <;>
    simp only [curl, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2, hz, sub_self, Pi.zero_apply]
  rw [partialDeriv_zLineField hx, partialDeriv_zLineField hx]
  simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide, zero_add, add_zero]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Away from the wire `∇ · B = 0`. -/
theorem divergence_zLineField (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    divergence (zLineField I) x = 0 := by
  rw [divergence, Fin.sum_univ_three, partialDeriv_zLineField hx, partialDeriv_zLineField hx,
    partialDeriv_zLineField hx]
  simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_add, add_zero]
  ring

/-- **Ampère's law for the straight wire**: the circulation of `B` around a circle about the wire
is the current `I`, for every radius and height. -/
theorem circulation_zLineField {r : ℝ} (hr : r ≠ 0) (h : ℝ) :
    ∫ t in (0 : ℝ)..2 * π,
      zLineField I ![r * Real.cos t, r * Real.sin t, h]
        ⬝ᵥ ![-(r * Real.sin t), r * Real.cos t, 0] = I := by
  have e : ∀ t : ℝ, zLineField I ![r * Real.cos t, r * Real.sin t, h]
      ⬝ᵥ ![-(r * Real.sin t), r * Real.cos t, 0] = I / (2 * π) := by
    intro t
    have h1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    simp only [zLineField, Matrix.cons_val_zero, Matrix.cons_val_one, h1, smul_dotProduct,
      smul_eq_mul]
    have h2 : ![-(r * Real.sin t), r * Real.cos t, (0 : ℝ)]
        ⬝ᵥ ![-(r * Real.sin t), r * Real.cos t, 0] = r ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination h1
    rw [h2]
    have := Real.pi_ne_zero
    field_simp
  simp only [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have := Real.pi_ne_zero
  field_simp

/-! ### The circular loop -/

/-- The loop of radius `a` in the plane `z = h` with its centre on the `z`-axis. -/
noncomputable def coil (a h : ℝ) (t : ℝ) : Space :=
  ![a * Real.cos t, a * Real.sin t, h]

theorem hasDerivAt_coil (a h t : ℝ) :
    HasDerivAt (coil a h) ![-(a * Real.sin t), a * Real.cos t, 0] t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((Real.hasDerivAt_cos t).const_mul a).congr_deriv (by simp)
  · exact (Real.hasDerivAt_sin t).const_mul a
  · exact hasDerivAt_const t h

theorem wireElement_coil_axis (a h z t : ℝ) :
    wireElement (coil a h) ![0, 0, z] t
      = (√(a ^ 2 + (z - h) ^ 2))⁻¹ ^ 3
        • ![a * (z - h) * Real.cos t, a * (z - h) * Real.sin t, a ^ 2] := by
  have hr : radius (![0, 0, z] - coil a h t) = √(a ^ 2 + (z - h) ^ 2) := by
    rw [radius, radiusSq, Fin.sum_univ_three]
    congr 1
    simp only [coil, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination a ^ 2 * Real.cos_sq_add_sin_sq t
  have hc : deriv (coil a h) t ⨯₃ (![0, 0, z] - coil a h t)
      = ![a * (z - h) * Real.cos t, a * (z - h) * Real.sin t, a ^ 2] := by
    rw [(hasDerivAt_coil a h t).deriv, cross_apply]
    funext i
    fin_cases i <;>
      simp only [coil, Pi.sub_apply, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · ring
    · ring
    · linear_combination a ^ 2 * Real.cos_sq_add_sin_sq t
  rw [wireElement, hr, hc, inv_pow]

/-- **The field of a circular loop on its axis**, `I a²/(2 √(a² + (z - h)²)³)` along the axis. -/
theorem loopField_coil_axis (I a h z : ℝ) :
    loopField I (coil a h) (2 * π) ![0, 0, z]
      = ![0, 0, I * a ^ 2 / 2 * (√(a ^ 2 + (z - h) ^ 2))⁻¹ ^ 3] := by
  funext i
  simp only [loopField, wireElement_coil_axis, Pi.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  fin_cases i <;>
    simp only [Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin,
      intervalIntegral.integral_const, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi,
      Real.cos_zero, sub_self, sub_zero, mul_zero, smul_eq_mul]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The integral of the field of a loop along its whole axis is the current: `∫ B dz = I`. -/
theorem integral_loopField_axis (I h : ℝ) (ha : a ≠ 0) :
    ∫ z, loopField I (coil a h) (2 * π) ![0, 0, z] 2 = I := by
  have hc : 0 < a ^ 2 := by positivity
  simp only [loopField_coil_axis, Matrix.cons_val]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u => (√(a ^ 2 + u ^ 2))⁻¹ ^ 3) h,
    integral_inv_sqrt_add_sq_cube hc]
  field_simp

/-! ### Two parallel wires -/

/-- **The force between two parallel wires** at the distance `d`: the force `I₂ dl × B₁` per length
on the second wire, at `(d, 0, s)`, points to the first wire for parallel currents and has the
strength `I₁I₂/(2πd)`. -/
theorem force_parallel_wires (I₁ I₂ s : ℝ) {d : ℝ} (hd : d ≠ 0) :
    I₂ • (![0, 0, 1] ⨯₃ lineField I₁ zLine ![d, 0, s]) = ![-(I₁ * I₂ / (2 * π * d)), 0, 0] := by
  have hx : (![d, 0, s] : Space) 0 ^ 2 + (![d, 0, s] : Space) 1 ^ 2 ≠ 0 := by
    simpa using hd
  rw [lineField_zLine hx, zLineField, cross_apply]
  funext i
  fin_cases i <;>
    simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    ring_nf
  field_simp

end PhysicsMath.Electromagnetism.Magnetostatics
