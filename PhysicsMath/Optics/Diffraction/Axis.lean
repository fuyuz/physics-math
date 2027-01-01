module

public import PhysicsMath.Optics.Diffraction.RoundAperture

/-!
# Babinet's principle, and the exact field on the axis of a round opening or disc

For a round opening of radius `a` in the plane wave `e^{ikz}` the field on the axis is exactly
`e^{ikz} - (z/R) e^{ikR}` with `R = √(a² + z²)`, and behind the opaque disc it is `(z/R) e^{ikR}`:
there is a bright spot in the middle of the shadow.

## Physical assumptions
Those of `RayleighSommerfeld.lean`, with the incident wave `e^{ikz}`.

## Main results
- `isHelmholtzOn_obstacleField`, `tendsto_obstacleField_of_mem_interior`,
  `tendsto_obstacleField_of_notMem_closure`: **Babinet's principle**: the difference of the
  incident wave and the field behind an opening is the field behind the complementary obstacle
- `screenField_disc_axis`: the field on the axis of a round opening
- `screenField_disc_axis_normSq_mem`, `screenField_disc_axis_normSq_zone`: **Fresnel's zones**
- `normSq_obstacleField_disc_axis`: **Poisson's spot**, the intensity `z²/(z² + a²)`

## References
- M. Born, E. Wolf, *Principles of Optics*
- A. Sommerfeld, *Mathematische Theorie der Diffraction*, Math. Ann. 47, 317 (1896)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics MeasureTheory Filter Set
open scoped Topology Real

namespace PhysicsMath.Optics.Diffraction

/-! ### Babinet's principle -/

/-- The field behind the obstacle that has the shape of the opening `Ω`: the incident wave
`e^{ikz}` minus the field behind the opening. -/
noncomputable def obstacleField (k : ℝ) (Ω : Set (Fin 2 → ℝ)) (x : Fin 3 → ℝ) : ℂ :=
  planeWaveZ k x - screenField k (apertureField Ω 1) x

variable {Ω : Set (Fin 2 → ℝ)}

/-- The field behind the obstacle solves the Helmholtz equation for `z > 0`. -/
theorem isHelmholtzOn_obstacleField (k : ℝ) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) : IsHelmholtzOn k (obstacleField k Ω) {x | 0 < x 2} :=
  ((isHelmholtzOn_planeWaveZ k).mono (subset_univ _)).sub
    (isHelmholtzOn_apertureField k hΩ hb continuous_const)

private theorem tendsto_planeWaveZ_axis (k : ℝ) (x₀ : Fin 2 → ℝ) :
    Tendsto (fun z : ℝ => planeWaveZ k ![x₀ 0, x₀ 1, z]) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun z : ℝ => exp (I * k * z) := by fun_prop
  have e : (fun z : ℝ => planeWaveZ k ![x₀ 0, x₀ 1, z]) = fun z : ℝ => exp (I * k * z) := by
    funext z
    simp [planeWaveZ]
  rw [e]
  exact (h.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds

/-- On the obstacle the field vanishes. -/
theorem tendsto_obstacleField_of_mem_interior (k : ℝ) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {x₀ : Fin 2 → ℝ} (hx : x₀ ∈ interior Ω) :
    Tendsto (fun z : ℝ => obstacleField k Ω ![x₀ 0, x₀ 1, z]) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_planeWaveZ_axis k x₀).sub
    (tendsto_apertureField_of_mem_interior k hΩ hb (f := 1) continuous_const hx)
  rw [Pi.one_apply, sub_self] at h
  exact h

/-- Beside the obstacle the field is the incident one. -/
theorem tendsto_obstacleField_of_notMem_closure (k : ℝ) (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {x₀ : Fin 2 → ℝ} (hx : x₀ ∉ closure Ω) :
    Tendsto (fun z : ℝ => obstacleField k Ω ![x₀ 0, x₀ 1, z]) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_planeWaveZ_axis k x₀).sub
    (tendsto_apertureField_of_notMem_closure k hΩ hb (f := 1) continuous_const hx)
  rw [sub_zero] at h
  exact h

/-! ### The axis of a round opening -/

/-- The integral of the kernel over the disc, seen from the point at height `z` on its axis. -/
private theorem integral_diffractionKernel_disc (k a : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ r in (0 : ℝ)..a, ((r * (z / (2 * π * √(r ^ 2 + z ^ 2) ^ 2)) : ℝ) : ℂ)
        * (((√(r ^ 2 + z ^ 2))⁻¹ : ℝ) - I * k) * exp (I * k * √(r ^ 2 + z ^ 2))
      = (2 * π : ℂ)⁻¹ * (exp (I * k * z)
          - (z / √(a ^ 2 + z ^ 2) : ℝ) * exp (I * k * √(a ^ 2 + z ^ 2))) := by
  have hR : ∀ r : ℝ, 0 < √(r ^ 2 + z ^ 2) := fun r => by
    have : 0 < r ^ 2 + z ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)
    positivity
  set F : ℝ → ℂ := fun r => -(2 * π : ℂ)⁻¹
    * (((z / √(r ^ 2 + z ^ 2) : ℝ) : ℂ) * exp (I * k * √(r ^ 2 + z ^ 2))) with hF
  have hd : ∀ r : ℝ, HasDerivAt F (((r * (z / (2 * π * √(r ^ 2 + z ^ 2) ^ 2)) : ℝ) : ℂ)
      * (((√(r ^ 2 + z ^ 2))⁻¹ : ℝ) - I * k) * exp (I * k * √(r ^ 2 + z ^ 2))) r := by
    intro r
    have hsq : 0 < r ^ 2 + z ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)
    have h1 : HasDerivAt (fun r : ℝ => √(r ^ 2 + z ^ 2)) (r / √(r ^ 2 + z ^ 2)) r := by
      refine (((hasDerivAt_pow 2 r).add_const (z ^ 2)).sqrt hsq.ne').congr_deriv ?_
      have := (hR r).ne'
      field_simp
      ring
    have h2 : HasDerivAt (fun r : ℝ => z / √(r ^ 2 + z ^ 2))
        (-(z * r / √(r ^ 2 + z ^ 2) ^ 3)) r := by
      refine ((hasDerivAt_const r z).div h1 (hR r).ne').congr_deriv ?_
      have := (hR r).ne'
      field_simp
      ring
    have h3 := ((h1.ofReal_comp.const_mul (I * k)).cexp)
    refine ((h2.ofReal_comp.mul h3).const_mul (-(2 * π : ℂ)⁻¹)).congr_deriv ?_
    have hr : (√(r ^ 2 + z ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hR r).ne'
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have hc : Continuous fun r : ℝ => ((r * (z / (2 * π * √(r ^ 2 + z ^ 2) ^ 2)) : ℝ) : ℂ)
      * (((√(r ^ 2 + z ^ 2))⁻¹ : ℝ) - I * k) * exp (I * k * √(r ^ 2 + z ^ 2)) := by
    have hs : Continuous fun r : ℝ => √(r ^ 2 + z ^ 2) := by fun_prop
    refine ((continuous_ofReal.comp ?_).mul
      ((continuous_ofReal.comp (hs.inv₀ fun r => (hR r).ne')).sub continuous_const)).mul
      (by fun_prop)
    refine continuous_id.mul (continuous_const.div (by fun_prop) fun r => ?_)
    have := (hR r).ne'
    have := Real.pi_ne_zero
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  have h0 : √((0 : ℝ) ^ 2 + z ^ 2) = z := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hz.le]
  simp only [hF, h0, div_self hz.ne', ofReal_one, one_mul]
  ring

/-- **The exact field on the axis of a round opening** of radius `a` in the plane wave `e^{ikz}`:
`e^{ikz} - (z/R) e^{ikR}` with `R = √(a² + z²)`. -/
theorem screenField_disc_axis (k : ℝ) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    screenField k (apertureField (discOpening a) 1) ![0, 0, z]
      = exp (I * k * z)
        - (z / √(a ^ 2 + z ^ 2) : ℝ) * exp (I * k * √(a ^ 2 + z ^ 2)) := by
  have hrad : ∀ y : Fin 2 → ℝ,
      radius (![0, 0, z] - screenPoint y) = √(radius y ^ 2 + z ^ 2) := by
    intro y
    rw [radius_sq, radius]
    congr 1
    simp [radiusSq, screenPoint, Fin.sum_univ_three, Fin.sum_univ_two]
  set g : ℝ → ℂ := fun r => ((z / (2 * π * √(r ^ 2 + z ^ 2) ^ 2) : ℝ) : ℂ)
    * (((√(r ^ 2 + z ^ 2))⁻¹ : ℝ) - I * k) * exp (I * k * √(r ^ 2 + z ^ 2)) with hg
  have h1 : screenField k (apertureField (discOpening a) 1) ![0, 0, z]
      = ∫ y : Fin 2 → ℝ, (Iic a).indicator g (radius y) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hne : (![0, 0, z] - screenPoint y : Fin 3 → ℝ) ≠ 0 :=
      sub_screenPoint_ne_zero (x := ![0, 0, z]) (by simpa using hz.ne') y
    have h2 : (![0, 0, z] - screenPoint y : Fin 3 → ℝ) 2 = z := by
      rw [sub_screenPoint_apply_two]
      simp
    simp only
    by_cases hy : radius y ≤ a
    · rw [indicator_of_mem (mem_Iic.2 hy), apertureField,
        indicator_of_mem (show y ∈ discOpening a from hy), Pi.one_apply, mul_one,
        diffractionKernel_eq k hne, h2, hrad]
      simp only [hg]
      push_cast
      ring
    · rw [indicator_of_notMem (mt mem_Iic.1 hy), apertureField,
        indicator_of_notMem (show y ∉ discOpening a from hy), mul_zero]
  have h3 : ∫ r in Ioi (0 : ℝ), r • (Iic a).indicator g r
      = ∫ r in (0 : ℝ)..a, ((r * (z / (2 * π * √(r ^ 2 + z ^ 2) ^ 2)) : ℝ) : ℂ)
        * (((√(r ^ 2 + z ^ 2))⁻¹ : ℝ) - I * k) * exp (I * k * √(r ^ 2 + z ^ 2)) := by
    have e : (fun r => r • (Iic a).indicator g r) = (Iic a).indicator fun r => r • g r := by
      funext r
      by_cases hr : r ∈ Iic a
      · rw [indicator_of_mem hr, indicator_of_mem hr]
      · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
    rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le ha]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hg, real_smul]
    push_cast
    ring
  rw [h1, integral_comp_radius_fin_two, h3, integral_diffractionKernel_disc k a hz, real_smul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

private theorem norm_axis_term (k : ℝ) {a z : ℝ} (hz : 0 < z) :
    ‖((z / √(a ^ 2 + z ^ 2) : ℝ) : ℂ) * exp (I * k * √(a ^ 2 + z ^ 2))‖
      = z / √(a ^ 2 + z ^ 2) := by
  rw [norm_mul, norm_real, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, mul_one,
    Real.norm_of_nonneg (div_nonneg hz.le (Real.sqrt_nonneg _))]

/-- On the axis of a round opening the intensity lies between `(1 - z/R)²` and `(1 + z/R)²`. -/
theorem screenField_disc_axis_normSq_mem (k : ℝ) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    normSq (screenField k (apertureField (discOpening a) 1) ![0, 0, z])
      ∈ Icc ((1 - z / √(a ^ 2 + z ^ 2)) ^ 2) ((1 + z / √(a ^ 2 + z ^ 2)) ^ 2) := by
  have hR : 0 < √(a ^ 2 + z ^ 2) := by
    have : 0 < a ^ 2 + z ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)
    positivity
  have hq : z / √(a ^ 2 + z ^ 2) ≤ 1 :=
    (div_le_one hR).2 (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg a)))
  rw [screenField_disc_axis k ha hz, normSq_eq_norm_sq]
  set w := ((z / √(a ^ 2 + z ^ 2) : ℝ) : ℂ) * exp (I * k * √(a ^ 2 + z ^ 2)) with hw
  have h1 : ‖exp (I * k * z)‖ = 1 := by
    rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]
  have h2 : ‖w‖ = z / √(a ^ 2 + z ^ 2) := norm_axis_term k hz
  constructor
  · refine pow_le_pow_left₀ (sub_nonneg.2 hq) ?_ 2
    rw [← h1, ← h2]
    exact norm_sub_norm_le _ _
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← h1, ← h2]
    exact norm_sub_le _ _

/-- **Fresnel's zones**: at the points of the axis where the path from the rim is longer than the
direct one by `m` half wavelengths the intensity is `(1 - (-1)^m z/R)²`: far from the opening
(`a ≪ z`, so `z/R ≈ 1`) nearly zero for even `m` and nearly four times the incident one for odd
`m`. -/
theorem screenField_disc_axis_normSq_zone {k a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) {m : ℕ}
    (h : k * (√(a ^ 2 + z ^ 2) - z) = m * π) :
    normSq (screenField k (apertureField (discOpening a) 1) ![0, 0, z])
      = (1 - (-1) ^ m * (z / √(a ^ 2 + z ^ 2))) ^ 2 := by
  have e : exp (I * k * √(a ^ 2 + z ^ 2)) = exp (I * k * z) * (-1) ^ m := by
    have e1 : I * k * √(a ^ 2 + z ^ 2) = I * k * z + m * (π * I) := by
      have h' : (k : ℂ) * (√(a ^ 2 + z ^ 2) - z) = m * π := by exact_mod_cast h
      linear_combination I * h'
    rw [e1, exp_add, exp_natCast_mul, exp_pi_mul_I]
  have e2 : exp (I * k * z)
        - (z / √(a ^ 2 + z ^ 2) : ℝ) * (exp (I * k * z) * (-1) ^ m)
      = exp (I * k * z) * ((1 - (-1) ^ m * (z / √(a ^ 2 + z ^ 2)) : ℝ) : ℂ) := by
    push_cast
    ring
  have h1 : normSq (exp (I * k * z)) = 1 := by
    rw [normSq_eq_norm_sq, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, one_pow]
  rw [screenField_disc_axis k ha hz, e, e2, normSq_mul, h1, one_mul, normSq_ofReal, ← sq]

/-- **Poisson's spot**: in the middle of the shadow of an opaque disc of radius `a` the intensity
is `z²/(z² + a²)`. -/
theorem normSq_obstacleField_disc_axis (k : ℝ) {a z : ℝ} (ha : 0 ≤ a) (hz : 0 < z) :
    normSq (obstacleField k (discOpening a) ![0, 0, z]) = z ^ 2 / (z ^ 2 + a ^ 2) := by
  have h : planeWaveZ k ![0, 0, z] = exp (I * k * z) := by simp [planeWaveZ]
  rw [obstacleField, h, screenField_disc_axis k ha hz, sub_sub_cancel, normSq_eq_norm_sq,
    norm_axis_term k hz, div_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_comm (a ^ 2)]

end PhysicsMath.Optics.Diffraction
