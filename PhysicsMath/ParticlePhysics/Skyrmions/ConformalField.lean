module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.BoseMomentumIntegrals
public import PhysicsMath.Mathematics.RationalRadialIntegrals
public import PhysicsMath.ParticlePhysics.Skyrmions.Hedgehog

/-!
# A field close to the bound

The hedgehog with `f = 2 arctan (a/r)`, the inverse stereographic projection `ℝ³ → S³`, is smooth,
and `J` is at every point `2a/(a² + r²)` times an orthogonal matrix. It has `B = 1`,
`E₂ = 12π² a` and `E₄ = 6π²/a`; with the best size `a = 1/√2` the energy is `√2 · 12π²`. So the
least energy of a field with `B = 1` is between `12π²` and `√2 · 12π²`.

The identity map of a three-sphere of radius `L` has all three eigenvalues of `J` equal to `1/L`.
On a space of volume `2π² L³` its energy is `6π² (L + 1/L) ≥ 12π²`, with equality exactly for
`L = 1`: on the unit sphere the bound is attained (Manton and Ruback 1986, Manton 1987). Here this
is the energy of a map with the given eigenvalues on a space of the given volume; the geometry of
the sphere is not constructed.

## Physical assumptions
Those of `Energy.lean`.

## Main definitions
- `conformalField a`
- `sphereSkyrmeEnergy L`

## Main results
- `skyrmeCurrent_conformalField_mul_transpose`, `det_skyrmeCurrent_conformalField`
- `energies_conformalField`, `baryonNumber_conformalField`
- `sqrt_two_mul_le_integral_skyrmeDensity_conformalField`: the best size
- `skyrme_least_energy_between`
- `sphereSkyrmeEnergy_eq`, `twelve_pi_sq_le_sphereSkyrmeEnergy`

## Not covered
The best hedgehog (numerically `1.232 · 12π²`); the existence of a field of least energy
(Esteban 1986).

## References
- N. S. Manton, P. J. Ruback, *Skyrmions in flat space and curved space*, Phys. Lett. B **181**,
  137 (1986)
- N. S. Manton, *Geometry of Skyrmions*, Commun. Math. Phys. **111**, 469 (1987)
- M. J. Esteban, *A direct variational approach to Skyrme's model for meson fields*,
  Commun. Math. Phys. **105**, 571 (1986)
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {a L : ℝ} {x : Fin 3 → ℝ}

/-- The inverse stereographic projection `σ = (r² - a²)/(r² + a²)`, `π = 2a x/(r² + a²)`. -/
noncomputable def conformalField (a : ℝ) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons ((radiusSq x - a ^ 2) / (radiusSq x + a ^ 2)) ((2 * a / (radiusSq x + a ^ 2)) • x)

private theorem radiusSq_add_sq_pos (ha : a ≠ 0) (x : Fin 3 → ℝ) : 0 < radiusSq x + a ^ 2 :=
  add_pos_of_nonneg_of_pos (radiusSq_nonneg x) (by positivity)

theorem contDiff_conformalField (ha : a ≠ 0) : ContDiff ℝ ∞ (conformalField a) := by
  have hd : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => radiusSq x + a ^ 2 :=
    contDiff_radiusSq.add contDiff_const
  have hn : ∀ x : Fin 3 → ℝ, radiusSq x + a ^ 2 ≠ 0 := fun x => (radiusSq_add_sq_pos ha x).ne'
  refine contDiff_pi.2 fun k => ?_
  refine Fin.cases ?_ (fun b => ?_) k
  · exact (contDiff_radiusSq.sub contDiff_const).div hd hn
  · exact (contDiff_const.div hd hn).mul (contDiff_pi.1 contDiff_id _)

theorem isPionField_conformalField (ha : a ≠ 0) : IsPionField (conformalField a) := by
  refine ⟨(contDiff_conformalField ha).of_le (by exact_mod_cast le_top), fun x => ?_⟩
  have h := (radiusSq_add_sq_pos ha x).ne'
  have e : ∀ (c : ℝ) (v : Fin 3 → ℝ),
      (Fin.cons c v : Fin 4 → ℝ) ⬝ᵥ Fin.cons c v = c ^ 2 + v ⬝ᵥ v := fun c v => by
    rw [sq]
    exact cons_dotProduct_cons c v c v
  rw [conformalField, e, smul_dotProduct, dotProduct_smul, ← radiusSq_eq_dotProduct]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Away from the origin the field is the hedgehog with `f = 2 arctan (a/r)`. -/
theorem conformalField_eq_hedgehogField (hx : x ≠ 0) :
    conformalField a x = hedgehogField (fun r => 2 * Real.arctan (a / r)) x := by
  have hr := (radius_pos hx).ne'
  have hr2 := radius_pos hx
  set t := a / radius x with ht
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have hc : Real.cos (Real.arctan t) ^ 2 = 1 / (1 + t ^ 2) := by
    rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt h1.le]
  have hcos : Real.cos (2 * Real.arctan t) = (radiusSq x - a ^ 2) / (radiusSq x + a ^ 2) := by
    rw [Real.cos_two_mul, hc, ht, ← radius_sq]
    field_simp
    ring
  have hsin : Real.sin (2 * Real.arctan t) / radius x = 2 * a / (radiusSq x + a ^ 2) := by
    have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      rw [Real.sin_arctan, Real.cos_arctan, mul_one_div]
    rw [Real.sin_two_mul, hs, mul_assoc, mul_assoc t, ← sq, hc, ht, ← radius_sq]
    field_simp
  rw [conformalField, hedgehogField, ← ht, hcos, hsin]

private theorem skyrmeCurrent_conformalField (hx : x ≠ 0) :
    skyrmeCurrent (conformalField a) x
      = skyrmeCurrent (hedgehogField fun r => 2 * Real.arctan (a / r)) x := by
  have h : conformalField a =ᶠ[𝓝 x] hedgehogField fun r => 2 * Real.arctan (a / r) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact conformalField_eq_hedgehogField hy
  simp only [skyrmeCurrent, partialDeriv, h.fderiv_eq, h.eq_of_nhds]

private theorem current_conformalField_of_ne (ha : a ≠ 0) (hx : x ≠ 0) :
    let l := 2 * a / (radius x ^ 2 + a ^ 2)
    skyrmeCurrent (conformalField a) x * (skyrmeCurrent (conformalField a) x)ᵀ = l ^ 2 • 1
      ∧ (skyrmeCurrent (conformalField a) x).det = -l ^ 3 := by
  intro l
  have hr := (radius_pos hx).ne'
  have hden : radius x ^ 2 + a ^ 2 ≠ 0 := by
    rw [radius_sq]
    exact (radiusSq_add_sq_pos ha x).ne'
  set f : ℝ → ℝ := fun r => 2 * Real.arctan (a / r) with hf
  have hfd : HasDerivAt f (-l) (radius x) := by
    have h := (((hasDerivAt_const (radius x) a).fun_div (hasDerivAt_id' _) hr).arctan).const_mul 2
    refine h.congr_deriv ?_
    simp only [l]
    field_simp
    ring
  have hb : Real.sin (f (radius x)) / radius x = l := by
    have h := congrFun (conformalField_eq_hedgehogField (a := a) hx)
    have hs : Real.sin (2 * Real.arctan (a / radius x))
        = 2 * a * radius x / (radius x ^ 2 + a ^ 2) := by
      rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      have h1 : 0 < 1 + (a / radius x) ^ 2 := by positivity
      rw [mul_assoc, div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt h1.le]
      field_simp
    simp only [hf, hs, l]
    field_simp
  have hu := dotProduct_self_inv_radius_smul hx
  have hbb : (Real.cos (f (radius x)) * Real.sin (f (radius x)) / radius x) ^ 2
      + (Real.sin (f (radius x)) ^ 2 / radius x) ^ 2 = l ^ 2 := by
    rw [← hb]
    exact sq_add_sq_polar_coefficients (Real.cos_sq_add_sin_sq _) _
  rw [skyrmeCurrent_conformalField hx, skyrmeCurrent_hedgehogField hx hfd.differentiableAt,
    hfd.deriv, axialMatrix_mul_transpose hu, det_axialMatrix hu, hbb, neg_sq]
  refine ⟨?_, by ring⟩
  rw [axialMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem continuous_conformal_factor (ha : a ≠ 0) :
    Continuous fun x : Fin 3 → ℝ => 2 * a / (radius x ^ 2 + a ^ 2) := by
  refine continuous_const.div ((continuous_radius.pow 2).add continuous_const) fun x => ?_
  rw [radius_sq]
  exact (radiusSq_add_sq_pos ha x).ne'

/-- **The field is conformal**: at every point `J Jᵀ = (2a/(r² + a²))² 1`. -/
theorem skyrmeCurrent_conformalField_mul_transpose (ha : a ≠ 0) (x : Fin 3 → ℝ) :
    skyrmeCurrent (conformalField a) x * (skyrmeCurrent (conformalField a) x)ᵀ
      = (2 * a / (radius x ^ 2 + a ^ 2)) ^ 2 • 1 := by
  have hJ := continuous_skyrmeCurrent (isPionField_conformalField ha).contDiff
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : Fin 3 → ℝ))
    (hJ.matrix_mul hJ.matrix_transpose) (((continuous_conformal_factor ha).pow 2).smul
      continuous_const) fun y hy => (current_conformalField_of_ne ha hy).1) x

theorem det_skyrmeCurrent_conformalField (ha : a ≠ 0) (x : Fin 3 → ℝ) :
    (skyrmeCurrent (conformalField a) x).det = -(2 * a / (radius x ^ 2 + a ^ 2)) ^ 3 := by
  have hJ := continuous_skyrmeCurrent (isPionField_conformalField ha).contDiff
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : Fin 3 → ℝ))
    hJ.matrix_det ((continuous_conformal_factor ha).pow 3).neg
    fun y hy => (current_conformalField_of_ne ha hy).2) x

private theorem densities_conformalField (ha : a ≠ 0) (x : Fin 3 → ℝ) :
    quadraticDensity (conformalField a) x = 3 * (2 * a / (radius x ^ 2 + a ^ 2)) ^ 2
      ∧ quarticDensity (conformalField a) x = 3 * (2 * a / (radius x ^ 2 + a ^ 2)) ^ 4 := by
  have h := skyrmeCurrent_conformalField_mul_transpose ha x
  constructor
  · rw [quadraticDensity, matrixSqSum_eq_trace, h, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul]
    push_cast
    ring
  · rw [quarticDensity, matrixSqSum_cofactorMatrix, h, smul_mul_smul_comm, Matrix.one_mul,
      trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- The density does not depend on the sign of `a`. -/
private theorem skyrmeDensity_conformalField_abs (ha : a ≠ 0) :
    skyrmeDensity (conformalField a) = skyrmeDensity (conformalField |a|) := by
  funext x
  have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
  rw [skyrmeDensity, skyrmeDensity, (densities_conformalField ha x).1,
    (densities_conformalField ha x).2, (densities_conformalField ha' x).1,
    (densities_conformalField ha' x).2]
  rcases abs_cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  ring

private theorem integral_radial_power {n : ℕ} {I : ℝ} (c : ℝ)
    (h : IntegrableOn (fun r => r ^ 2 / (r ^ 2 + a ^ 2) ^ n) (Ioi 0)
      ∧ ∫ r in Ioi (0 : ℝ), r ^ 2 / (r ^ 2 + a ^ 2) ^ n = I) :
    Integrable (fun x : Fin 3 → ℝ => c * (2 * a / (radius x ^ 2 + a ^ 2)) ^ n)
      ∧ ∫ x : Fin 3 → ℝ, c * (2 * a / (radius x ^ 2 + a ^ 2)) ^ n
        = 4 * π * (c * (2 * a) ^ n) * I := by
  set w : ℝ → ℝ := fun r => c * (2 * a / (r ^ 2 + a ^ 2)) ^ n with hw
  have e : ∀ r : ℝ, r ^ 2 * w r = c * (2 * a) ^ n * (r ^ 2 / (r ^ 2 + a ^ 2) ^ n) := by
    intro r
    simp only [hw, div_pow]
    ring
  refine ⟨integrable_comp_radius_fin_three (w := w) ?_, ?_⟩
  · simp only [e]
    exact h.1.const_mul _
  · refine (integral_comp_radius_fin_three w).trans ?_
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, h.2]
    ring

/-- **The two terms**: `E₂ = 12π² a`, `E₄ = 6π²/a`, both with integrable densities. -/
theorem energies_conformalField (ha : 0 < a) :
    (Integrable (quadraticDensity (conformalField a))
        ∧ quadraticEnergy (conformalField a) = 12 * π ^ 2 * a)
      ∧ Integrable (quarticDensity (conformalField a))
        ∧ quarticEnergy (conformalField a) = 6 * π ^ 2 / a := by
  have h2 := integral_radial_power 3 (integral_sq_div_sq_add_sq_pow_two ha)
  have h4 := integral_radial_power 3 (integral_sq_div_sq_add_sq_pow_four ha)
  rw [quadraticEnergy, quarticEnergy,
    funext fun x => (densities_conformalField ha.ne' x).1,
    funext fun x => (densities_conformalField ha.ne' x).2]
  refine ⟨⟨h2.1, h2.2.trans ?_⟩, h4.1, h4.2.trans ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **The baryon number is one.** -/
theorem baryonNumber_conformalField (ha : 0 < a) : baryonNumber (conformalField a) = 1 := by
  have h := (integral_radial_power (-1) (integral_sq_div_sq_add_sq_pow_three ha)).2
  simp only [neg_one_mul] at h
  rw [baryonNumber, funext fun x => det_skyrmeCurrent_conformalField ha.ne' x, h]
  have := Real.pi_ne_zero
  have := ha.ne'
  field_simp
  ring

theorem integrable_skyrmeDensity_conformalField (ha : a ≠ 0) :
    Integrable (skyrmeDensity (conformalField a)) := by
  have h := energies_conformalField (abs_pos.2 ha)
  rw [skyrmeDensity_conformalField_abs ha]
  exact h.1.1.add h.2.1

theorem integral_skyrmeDensity_conformalField (ha : 0 < a) :
    ∫ x, skyrmeDensity (conformalField a) x = 12 * π ^ 2 * a + 6 * π ^ 2 / a := by
  obtain ⟨⟨i2, e2⟩, i4, e4⟩ := energies_conformalField ha
  rw [← skyrmeEnergy_eq_integral i2 i4, skyrmeEnergy, e2, e4]

/-- At the size `a = 1/√2` the energy is `√2 · 12π²`. -/
theorem integral_skyrmeDensity_conformalField_best :
    ∫ x, skyrmeDensity (conformalField (√2)⁻¹) x = √2 * (12 * π ^ 2) := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rw [integral_skyrmeDensity_conformalField (inv_pos.2 h0), div_inv_eq_mul]
  field_simp
  rw [h2]
  ring

/-- **The best size**: no size `a ≠ 0` gives less than `√2 · 12π²`. -/
theorem sqrt_two_mul_le_integral_skyrmeDensity_conformalField (ha : a ≠ 0) :
    √2 * (12 * π ^ 2) ≤ ∫ x, skyrmeDensity (conformalField a) x := by
  have key : ∀ b : ℝ, 0 < b → √2 * (12 * π ^ 2) ≤ ∫ x, skyrmeDensity (conformalField b) x := by
    intro b hb
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have key : 12 * π ^ 2 * b + 6 * π ^ 2 / b - √2 * (12 * π ^ 2)
        = 6 * π ^ 2 * (√2 * b - 1) ^ 2 / b := by
      field_simp
      linear_combination (-6 * b ^ 2) * h2
    rw [integral_skyrmeDensity_conformalField hb, ← sub_nonneg, key]
    positivity
  rw [skyrmeDensity_conformalField_abs ha]
  exact key _ (abs_pos.2 ha)

/-- **The least energy with `B = 1`** is between `12π²` and `√2 · 12π²`: no field with integrable
density has less than `12π²`, and a smooth field has `√2 · 12π²`. -/
theorem skyrme_least_energy_between :
    (∀ φ : (Fin 3 → ℝ) → Fin 4 → ℝ, Integrable (skyrmeDensity φ) → baryonNumber φ = 1 →
        12 * π ^ 2 ≤ ∫ x, skyrmeDensity φ x)
      ∧ ∃ φ, IsPionField φ ∧ ContDiff ℝ ∞ φ ∧ Integrable (skyrmeDensity φ) ∧ baryonNumber φ = 1
        ∧ ∫ x, skyrmeDensity φ x = √2 * (12 * π ^ 2) := by
  have h0 : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  refine ⟨fun φ hi hB => ?_, conformalField (√2)⁻¹, isPionField_conformalField h0.ne',
    contDiff_conformalField h0.ne', integrable_skyrmeDensity_conformalField h0.ne',
    baryonNumber_conformalField h0, integral_skyrmeDensity_conformalField_best⟩
  have h := twelve_pi_sq_mul_abs_baryonNumber_le hi
  rwa [hB, abs_one, mul_one] at h

/-! ### On a three-sphere -/

/-- The energy of a map with all three eigenvalues of `J` equal to `1/L` on a space of volume
`2π² L³`, the volume of the three-sphere of radius `L`. -/
noncomputable def sphereSkyrmeEnergy (L : ℝ) : ℝ :=
  2 * π ^ 2 * L ^ 3 * (matrixSqSum (L⁻¹ • 1) + matrixSqSum (cofactorMatrix (L⁻¹ • 1)))

theorem sphereSkyrmeEnergy_eq (L : ℝ) : sphereSkyrmeEnergy L = 6 * π ^ 2 * (L + L⁻¹) := by
  have h : cofactorMatrix (L⁻¹ • 1) = (L⁻¹) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [cofactorMatrix, adjugate_smul, adjugate_one, Fintype.card_fin, transpose_smul,
      transpose_one]
  have hs : ∀ c : ℝ, matrixSqSum (c • 1) = 3 * c ^ 2 := by
    intro c
    simp [matrixSqSum, Matrix.one_apply]
  rw [sphereSkyrmeEnergy, h, hs, hs]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  field_simp
  ring

/-- **On the sphere the energy is at least `12π²`, with equality exactly for the unit sphere.** -/
theorem twelve_pi_sq_le_sphereSkyrmeEnergy (hL : 0 < L) :
    12 * π ^ 2 ≤ sphereSkyrmeEnergy L ∧ (sphereSkyrmeEnergy L = 12 * π ^ 2 ↔ L = 1) := by
  have key : sphereSkyrmeEnergy L - 12 * π ^ 2 = 6 * π ^ 2 * (L - 1) ^ 2 / L := by
    rw [sphereSkyrmeEnergy_eq]
    field_simp
    ring
  have hπ : (6 * π ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)
  refine ⟨sub_nonneg.1 (key ▸ by positivity), ?_⟩
  rw [← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hL.ne', mul_eq_zero, or_iff_right hπ,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero]

end PhysicsMath.ParticlePhysics.Skyrmions
