module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Electromagnetism.Radiation.Dipole
public import PhysicsMath.Electromagnetism.Radiation.Poynting
public import PhysicsMath.Mathematics.SphereMoments

/-!
# The power radiated by a dipole: Larmor's formula

The energy that a dipole with moment `p(t)` sends through the sphere of radius `r` per unit time, at
the time `t + r`, is exactly
`P(t, r) = (p'' + p'/r + p/r²) · (p'' + p'/r) / (6π)`
with `p` and its derivatives taken at the time `t`. For `r → ∞` it tends to Larmor's
`|p''|²/(6π)`, with the angular distribution `r² (E × B)·n → |n × p''|²/(16π²)`. The rest is a total
time derivative, so for a periodic moment the average over a period is `⟨|p''|²⟩/(6π)` through
every sphere.

For a point charge `q` on the path `x(t)` near the origin, `p = q x`, and the power is
`q² |ẍ|²/(6π)`. This is the leading term for a slow charge; the exact fields and the power for any
speed below that of light (Liénard) are in `Electromagnetism/MovingCharge/`.

## Physical assumptions
- None beyond the Maxwell theory. The moment `p` describes the system; it is assumed `C²`, and `C³`
  for the averages over a period (and in `Dipole.lean` for the field equations).

## Main definitions
- `radiatedPower p t r`: the energy flux through the sphere of radius `r` at the time `t + r`

## Main results
- `tendsto_angularPower`, `radiatedPower_eq`, `tendsto_radiatedPower`
- `average_radiatedPower`: the average over a period, through every sphere
- `average_radiatedPower_cos`: `ω⁴ |p₀|²/(12π)`
- `tendsto_radiatedPower_charge`: `q² |ẍ|²/(6π)`

## References
- J. Larmor, *On the theory of the magnetic influence on spectra; and on the radiation from moving
  ions*, Phil. Mag. **44** (1897) 503
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §9.2
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §66, §67
-/

@[expose] public section

open MeasureTheory Filter Matrix Metric PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Radiation

variable {p : ℝ → Fin 3 → ℝ} {t r : ℝ} {n : Fin 3 → ℝ}

/-- The energy that the dipole field sends through the sphere of radius `r` per unit time, at the
time `t + r`: the flux `∮ (E × B) · n dA`. -/
noncomputable def radiatedPower (p : ℝ → Fin 3 → ℝ) (t r : ℝ) : ℝ :=
  sphereFlux (fun y => poyntingVector (dipolePotential p) (Fin.cons (t + r) y)) 0 r

/-- The flux of the Poynting vector of the dipole through a surface element in the direction `n`
at distance `r`, per solid angle. -/
theorem sq_mul_poynting_dipole (hp : ContDiff ℝ 2 p) (hr : 0 < r) (hn : n ⬝ᵥ n = 1) (t : ℝ) :
    r ^ 2 * (poyntingVector (dipolePotential p) (Fin.cons (t + r) (r • n)) ⬝ᵥ n)
      = (16 * π ^ 2)⁻¹
        * ((deriv (deriv p) t + r⁻¹ • deriv p t + (r ^ 2)⁻¹ • p t)
              ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t)
          - (n ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t + (r ^ 2)⁻¹ • p t))
            * (n ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t))) := by
  set x : FourVector := Fin.cons (t + r) (r • n) with hx
  have htail : (Fin.tail x : Fin 3 → ℝ) = r • n := Fin.tail_cons (α := fun _ => ℝ) _ _
  have hrad : radius (r • n) = r := by
    have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct_self, hn, Real.sqrt_one]
    rw [radius_smul, h1, abs_of_pos hr, mul_one]
  have hne : (Fin.tail x : Fin 3 → ℝ) ≠ 0 := by
    rw [htail]
    intro h
    rw [h, radius_zero] at hrad
    exact hr.ne hrad
  have hret : x 0 - radius (Fin.tail x : Fin 3 → ℝ) = t := by
    rw [htail, hrad, hx, Fin.cons_zero, add_sub_cancel_right]
  have hE := electricField_dipolePotential hp hne
  have hB := magneticField_dipolePotential hp hne
  rw [hret, htail] at hE hB
  have hS : poyntingVector (dipolePotential p) x
      = electricField (dipolePotential p) x ⨯₃ magneticField (dipolePotential p) x := by
    rw [cross_apply]
    rfl
  rw [hS, hE, hB]
  set a := deriv (deriv p) t
  set v := deriv p t
  set q := p t
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa only [dotProduct, Fin.sum_univ_three] using hn
  -- the field is the transverse part plus a multiple of `n`
  set w := a + r⁻¹ • v with hw
  set u := w + (r ^ 2)⁻¹ • q with hu
  set c : ℝ := (4 * π)⁻¹ * ((n ⬝ᵥ a) / r + 3 * (n ⬝ᵥ v) / r ^ 2 + 3 * (n ⬝ᵥ q) / r ^ 3) with hc
  have hE' : dipoleElectricField q v a (r • n) = c • n - (4 * π * r)⁻¹ • u := by
    funext i
    simp only [dipoleElectricField, hrad, smul_dotProduct, hc, hu, hw, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hB' : dipoleMagneticField v a (r • n) = (4 * π * r)⁻¹ • (w ⨯₃ n) := by
    have h1 : (radius (r • n) ^ 2)⁻¹ • a + (radius (r • n) ^ 3)⁻¹ • v = (r ^ 2)⁻¹ • w := by
      rw [hrad, hw, smul_add, smul_smul]
      congr 2
      rw [← mul_inv, ← pow_succ]
    rw [dipoleMagneticField, h1]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    congr 1
    field_simp
  have key : ((c • n - (4 * π * r)⁻¹ • u) ⨯₃ (w ⨯₃ n)) ⬝ᵥ n
      = (4 * π * r)⁻¹ * (u ⬝ᵥ w - (n ⬝ᵥ u) * (n ⬝ᵥ w)) := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((4 * π * r)⁻¹ * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)) * hn'
  rw [hE', hB', map_smul, smul_dotProduct, key, smul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The angular distribution of the radiation**: `r² (E × B)·n → |n × p''|²/(16π²)`. -/
theorem tendsto_angularPower (hp : ContDiff ℝ 2 p) (hn : n ⬝ᵥ n = 1) (t : ℝ) :
    Tendsto (fun r => r ^ 2 * (poyntingVector (dipolePotential p) (Fin.cons (t + r) (r • n)) ⬝ᵥ n))
      atTop (𝓝 (radiusSq (n ⨯₃ deriv (deriv p) t) / (16 * π ^ 2))) := by
  set a := deriv (deriv p) t with ha
  set v := deriv p t
  set q := p t
  set F : ℝ → ℝ := fun s => (16 * π ^ 2)⁻¹
    * ((a + s • v + (s ^ 2) • q) ⬝ᵥ (a + s • v)
      - (n ⬝ᵥ (a + s • v + (s ^ 2) • q)) * (n ⬝ᵥ (a + s • v))) with hF
  have hFc : Continuous F := by
    simp only [hF, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = radiusSq (n ⨯₃ a) / (16 * π ^ 2) := by
    have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
      simpa only [dotProduct, Fin.sum_univ_three] using hn
    simp only [hF, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      radiusSq, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_eq_inv_mul]
    congr 1
    linear_combination (-(a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) * hn'
  have h := (hFc.tendsto 0).comp tendsto_inv_atTop_zero
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [sq_mul_poynting_dipole hp hr hn, Function.comp_apply]
  simp only [hF, inv_pow]
  rfl

/-- The flux through a sphere as an integral over the surface measure. -/
theorem sphereFlux_eq_integral_sphereMeasure (E : Space → Space) (R : ℝ) :
    sphereFlux E 0 R = ∫ n, R ^ 2 * (E (R • n) ⬝ᵥ n) ∂sphereMeasure 3 := by
  have h : MeasurableEmbedding fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding.comp
      (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet)
  rw [integral_const_mul, sphereMeasure, h.integral_map, sphereFlux]
  simp only [zero_add, dotProduct]

/-- **The radiated power through every sphere**:
`P(t, r) = (p'' + p'/r + p/r²) · (p'' + p'/r)/(6π)`. -/
theorem radiatedPower_eq (hp : ContDiff ℝ 2 p) (hr : 0 < r) (t : ℝ) :
    radiatedPower p t r
      = (deriv (deriv p) t + r⁻¹ • deriv p t + (r ^ 2)⁻¹ • p t)
          ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t) / (6 * π) := by
  have h : ∀ᵐ n ∂sphereMeasure 3,
      r ^ 2 * (poyntingVector (dipolePotential p) (Fin.cons (t + r) (r • n)) ⬝ᵥ n)
        = (16 * π ^ 2)⁻¹
          * ((deriv (deriv p) t + r⁻¹ • deriv p t + (r ^ 2)⁻¹ • p t)
                ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t)
            - (n ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t + (r ^ 2)⁻¹ • p t))
              * (n ⬝ᵥ (deriv (deriv p) t + r⁻¹ • deriv p t))) := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    exact sq_mul_poynting_dipole hp hr hn t
  rw [radiatedPower, sphereFlux_eq_integral_sphereMeasure, integral_congr_ae h, integral_const_mul,
    integral_sphereMeasure_transverse]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **Larmor's formula**: far from the dipole the radiated power is `|p''|²/(6π)`. -/
theorem tendsto_radiatedPower (hp : ContDiff ℝ 2 p) (t : ℝ) :
    Tendsto (radiatedPower p t) atTop (𝓝 (radiusSq (deriv (deriv p) t) / (6 * π))) := by
  set a := deriv (deriv p) t
  set v := deriv p t
  set q := p t
  set F : ℝ → ℝ := fun s => (a + s • v + (s ^ 2) • q) ⬝ᵥ (a + s • v) / (6 * π) with hF
  have hFc : Continuous F := by
    simp only [hF, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : F 0 = radiusSq a / (6 * π) := by
    simp [hF, radiusSq_eq_dotProduct_self]
  have h := (hFc.tendsto 0).comp tendsto_inv_atTop_zero
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [radiatedPower_eq hp hr, Function.comp_apply]
  simp only [hF, inv_pow]
  rfl

/-- The power differs from `|p''|²/(6π)` by a total time derivative. -/
theorem radiatedPower_eq_add_deriv (hp : ContDiff ℝ 3 p) (hr : 0 < r) :
    ∃ W : ℝ → ℝ,
      (∀ T, Function.Periodic p T → Function.Periodic W T) ∧
      ∃ W' : ℝ → ℝ, Continuous W' ∧ (∀ t, HasDerivAt W (W' t) t) ∧
        ∀ t, radiatedPower p t r = (radiusSq (deriv (deriv p) t) + W' t) / (6 * π) := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by norm_num)
  have hv : ContDiff ℝ 2 (deriv p) := hp.deriv'
  have ha : ContDiff ℝ 1 (deriv (deriv p)) := hv.deriv'
  have d0 : ∀ i t, HasDerivAt (fun s => p s i) (deriv p t i) t := fun i t =>
    hasDerivAt_pi.1 (hp.differentiable (by norm_num) t).hasDerivAt i
  have d1 : ∀ i t, HasDerivAt (fun s => deriv p s i) (deriv (deriv p) t i) t := fun i t =>
    hasDerivAt_pi.1 (hv.differentiable two_ne_zero t).hasDerivAt i
  refine ⟨fun t => r⁻¹ * (∑ i, deriv p t i * deriv p t i)
      + (r ^ 2)⁻¹ * (∑ i, p t i * deriv p t i) + (r ^ 3)⁻¹ / 2 * (∑ i, p t i * p t i),
    fun T hT => ?_,
    fun t => r⁻¹ * (∑ i, (deriv (deriv p) t i * deriv p t i + deriv p t i * deriv (deriv p) t i))
      + (r ^ 2)⁻¹ * (∑ i, (deriv p t i * deriv p t i + p t i * deriv (deriv p) t i))
      + (r ^ 3)⁻¹ / 2 * (∑ i, (deriv p t i * p t i + p t i * deriv p t i)),
    ?_, fun t => ?_, fun t => ?_⟩
  · have hT1 : Function.Periodic (deriv p) T := fun s => by
      have h : (fun u => p (u + T)) = p := funext hT
      conv_rhs => rw [← h]
      rw [deriv_comp_add_const]
    intro s
    simp only [hT s, hT1 s]
  · have c0 : ∀ i, Continuous fun s => p s i := fun i => (continuous_apply i).comp hp.continuous
    have c1 : ∀ i, Continuous fun s => deriv p s i := fun i =>
      (continuous_apply i).comp hv.continuous
    have c2 : ∀ i, Continuous fun s => deriv (deriv p) s i := fun i =>
      (continuous_apply i).comp ha.continuous
    exact (((continuous_finsetSum _ fun i _ =>
        ((c2 i).mul (c1 i)).add ((c1 i).mul (c2 i))).const_mul _).add
      ((continuous_finsetSum _ fun i _ =>
        ((c1 i).mul (c1 i)).add ((c0 i).mul (c2 i))).const_mul _)).add
      ((continuous_finsetSum _ fun i _ =>
        ((c1 i).mul (c0 i)).add ((c0 i).mul (c1 i))).const_mul _)
  · have h1 : HasDerivAt (fun s => ∑ i, deriv p s i * deriv p s i)
        (∑ i, (deriv (deriv p) t i * deriv p t i + deriv p t i * deriv (deriv p) t i)) t :=
      HasDerivAt.fun_sum fun i _ => (d1 i t).fun_mul (d1 i t)
    have h2 : HasDerivAt (fun s => ∑ i, p s i * deriv p s i)
        (∑ i, (deriv p t i * deriv p t i + p t i * deriv (deriv p) t i)) t :=
      HasDerivAt.fun_sum fun i _ => (d0 i t).fun_mul (d1 i t)
    have h3 : HasDerivAt (fun s => ∑ i, p s i * p s i)
        (∑ i, (deriv p t i * p t i + p t i * deriv p t i)) t :=
      HasDerivAt.fun_sum fun i _ => (d0 i t).fun_mul (d0 i t)
    exact ((h1.const_mul r⁻¹).fun_add (h2.const_mul (r ^ 2)⁻¹)).fun_add
      (h3.const_mul ((r ^ 3)⁻¹ / 2))
  · rw [radiatedPower_eq hp2 hr]
    congr 1
    simp only [radiusSq, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have := hr.ne'
    field_simp
    ring

/-- **The mean radiated power of a periodic dipole** is `⟨|p''|²⟩/(6π)` through every sphere. -/
theorem integral_radiatedPower_periodic (hp : ContDiff ℝ 3 p) {T : ℝ} (hT : Function.Periodic p T)
    (hr : 0 < r) (t₀ : ℝ) :
    ∫ t in t₀..t₀ + T, radiatedPower p t r
      = (∫ t in t₀..t₀ + T, radiusSq (deriv (deriv p) t)) / (6 * π) := by
  obtain ⟨W, hper, W', hW'c, hW, hP⟩ := radiatedPower_eq_add_deriv hp hr
  have ha : Continuous (deriv (deriv p)) := (hp.deriv' (n := 2)).deriv'.continuous (n := 1)
  have h1 : IntervalIntegrable (fun t => radiusSq (deriv (deriv p) t)) volume t₀ (t₀ + T) :=
    (continuous_radiusSq.comp ha).intervalIntegrable _ _
  have h0 : ∫ t in t₀..t₀ + T, W' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hW t)
      (hW'c.intervalIntegrable _ _), hper T hT t₀, sub_self]
  simp only [hP]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1
    (hW'c.intervalIntegrable _ _), h0, add_zero]

theorem average_radiatedPower (hp : ContDiff ℝ 3 p) {T : ℝ} (hT : Function.Periodic p T)
    (hr : 0 < r) :
    (∫ t in (0 : ℝ)..T, radiatedPower p t r) / T
      = (∫ t in (0 : ℝ)..T, radiusSq (deriv (deriv p) t)) / T / (6 * π) := by
  have h := integral_radiatedPower_periodic hp hT hr 0
  rw [zero_add] at h
  rw [h]
  ring

/-- **The oscillating dipole** `p = p₀ cos ωt` radiates the mean power `ω⁴ |p₀|²/(12π)`. -/
theorem average_radiatedPower_cos (p₀ : Fin 3 → ℝ) {w : ℝ} (hw : w ≠ 0) (hr : 0 < r) :
    (∫ t in (0 : ℝ)..2 * π / w, radiatedPower (fun s => Real.cos (w * s) • p₀) t r) / (2 * π / w)
      = w ^ 4 * radiusSq p₀ / (12 * π) := by
  set p : ℝ → Fin 3 → ℝ := fun s => Real.cos (w * s) • p₀ with hp
  have hpc : ContDiff ℝ 3 p :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const
  have hper : Function.Periodic p (2 * π / w) := fun s => by
    have h : w * (s + 2 * π / w) = w * s + 2 * π := by
      field_simp
    simp only [hp, h, Real.cos_add_two_pi]
  have hmul : ∀ s, HasDerivAt (fun u => w * u) w s := fun s => by
    simpa using (hasDerivAt_id' s).const_mul w
  have d1 : deriv p = fun s => (-Real.sin (w * s) * w) • p₀ :=
    funext fun s => (((Real.hasDerivAt_cos (w * s)).comp s (hmul s)).smul_const p₀).deriv
  have d2 : deriv (deriv p) = fun s => (-(Real.cos (w * s) * w) * w) • p₀ := by
    rw [d1]
    exact funext fun s =>
      ((((Real.hasDerivAt_sin (w * s)).comp s (hmul s)).neg.mul_const w).smul_const p₀).deriv
  have hsq : ∀ s, radiusSq (deriv (deriv p) s)
      = w ^ 4 * radiusSq p₀ * Real.cos (w * s) ^ 2 := by
    intro s
    simp only [d2, radiusSq, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hint : ∫ s in (0 : ℝ)..2 * π / w, Real.cos (w * s) ^ 2 = π / w := by
    rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u ^ 2) hw, integral_cos_sq]
    have h : w * (2 * π / w) = 2 * π := by field_simp
    rw [h, mul_zero, Real.cos_two_pi, Real.sin_two_pi, Real.sin_zero, smul_eq_mul]
    ring
  rw [average_radiatedPower hpc hper hr]
  simp only [hsq]
  rw [intervalIntegral.integral_const_mul, hint]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **Larmor's formula for a charge** `q` on the path `x(t)` near the origin, in the dipole
approximation `p = q x`: the power far away is `q² |ẍ|²/(6π)`. -/
theorem tendsto_radiatedPower_charge (q : ℝ) {X : ℝ → Fin 3 → ℝ} (hX : ContDiff ℝ 2 X) (t : ℝ) :
    Tendsto (radiatedPower (fun s => q • X s) t) atTop
      (𝓝 (q ^ 2 * radiusSq (deriv (deriv X) t) / (6 * π))) := by
  have h := tendsto_radiatedPower (p := fun s => q • X s) (hX.const_smul q) t
  have h1 : deriv (fun s => q • X s) = fun s => q • deriv X s :=
    funext fun s => deriv_const_smul q (hX.differentiable two_ne_zero s)
  have h2 : deriv (fun s => q • deriv X s) = fun s => q • deriv (deriv X) s :=
    funext fun s => deriv_const_smul q (hX.deriv'.differentiable one_ne_zero s)
  have h3 : radiusSq (q • deriv (deriv X) t) = q ^ 2 * radiusSq (deriv (deriv X) t) := by
    simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rwa [h1, h2, h3] at h

end PhysicsMath.Electromagnetism.Radiation
