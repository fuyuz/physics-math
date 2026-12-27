module

public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.NewtonPotential

/-!
# The point charge: Coulomb's law

The potential `q/(4π|x|)` solves Laplace's equation away from the charge. Its field is
`q x/(4π|x|³)`, and the flux through every sphere around the charge is `q`. The length `|x|` is the
Euclidean length `radius x`.

## Physical assumptions
- The static field equations, `Electrostatics/Static.lean`. The point charge is described by its
  potential; the delta-function charge density is not constructed here
  (`PhysicsMath.Mathematics.integral_newtonKernel_mul_laplacian` is the statement `-ΔG = δ`).

## Main results
- `isHarmonicOn_coulombPotential`: `Δφ = 0` for `x ≠ 0`
- `negGrad_coulombPotential`: `E = q x/(4π|x|³)`
- `sphereFlux_coulombField`: the flux of `E` through a sphere around the charge is `q`

## References
- J. D. Jackson, *Classical Electrodynamics*, §1.1–§1.7
-/

@[expose] public section

open MeasureTheory Metric PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Electrostatics

/-- The **Coulomb potential** `q/(4π|x|)` of a point charge `q` at the origin. -/
noncomputable def coulombPotential (q : ℝ) (x : Space) : ℝ :=
  q * newtonKernel x

/-- The **Coulomb field** `q x/(4π|x|³)`. -/
noncomputable def coulombField (q : ℝ) (x : Space) : Space :=
  (q / (4 * π * radius x ^ 3)) • x

theorem coulombPotential_eq (q : ℝ) (x : Space) :
    coulombPotential q x = q / (4 * π * radius x) := by
  rw [coulombPotential, newtonKernel, mul_one_div]

theorem contDiffAt_newtonKernel {x : Space} (hx : x ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n newtonKernel x := by
  have hfun : newtonKernel = fun y => (4 * π)⁻¹ * (radiusSq y + 0) ^ (-(1 / 2) : ℝ) := by
    funext y
    rw [add_zero, newtonKernel_eq]
  rw [hfun]
  exact contDiffAt_const.mul
    (contDiffAt_radiusSq_add_rpow (by simpa using (radiusSq_pos hx).ne'))

/-- The Newton kernel is harmonic away from the origin. -/
theorem isHarmonicOn_newtonKernel : IsHarmonicOn newtonKernel {0}ᶜ := by
  refine ⟨fun x hx => (contDiffAt_newtonKernel hx).contDiffWithinAt, fun x hx => ?_⟩
  have hfun : newtonKernel = fun y => (4 * π)⁻¹ * (radiusSq y + 0) ^ (-(1 / 2) : ℝ) := by
    funext y
    rw [add_zero, newtonKernel_eq]
  rw [hfun, laplacian_inv_radius (by simpa using radiusSq_pos hx)]
  simp

/-- The Coulomb potential is harmonic away from the charge. -/
theorem isHarmonicOn_coulombPotential (q : ℝ) : IsHarmonicOn (coulombPotential q) {0}ᶜ := by
  have h0 : IsHarmonicOn (fun _ : Space => (0 : ℝ)) {0}ᶜ :=
    ⟨contDiffOn_const, fun x _ => laplacian_const 0 x⟩
  have h := h0.add_const_mul isHarmonicOn_newtonKernel isOpen_compl_singleton q
  simp only [zero_add] at h
  exact h

/-- **Coulomb's law**: `-∇(q/(4π|x|)) = q x/(4π|x|³)`. -/
theorem negGrad_coulombPotential (q : ℝ) {x : Space} (hx : x ≠ 0) :
    negGrad (coulombPotential q) x = coulombField q x := by
  funext i
  have hd := (partialDeriv_newtonKernel hx i).1
  have h : partialDeriv i (coulombPotential q) x = q * partialDeriv i newtonKernel x :=
    partialDeriv_const_mul q hd
  rw [negGrad, h, (partialDeriv_newtonKernel hx i).2]
  simp only [coulombField, Pi.smul_apply, smul_eq_mul]
  ring

/-- The flux of a vector field through the sphere of radius `R` around `c`,
`∮ E · n dA = R² ∫ E(c + R n) · n dΩ`. -/
noncomputable def sphereFlux (E : Space → Space) (c : Space) (R : ℝ) : ℝ :=
  R ^ 2 * ∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∑ i, E (c + R • WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) i
      * (n : EuclideanSpace ℝ (Fin 3)).ofLp i
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

theorem toSphere_real_univ_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  push_cast
  ring

/-- **Gauss's law for a point charge**: the flux of the Coulomb field of a charge `q` through every
sphere around it is `q`. -/
theorem sphereFlux_coulombField (q : ℝ) (c : Space) {R : ℝ} (hR : 0 < R) :
    sphereFlux (fun x => coulombField q (x - c)) c R = q := by
  have h : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∑ i, coulombField q (c + R • WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3)) - c) i
        * (n : EuclideanSpace ℝ (Fin 3)).ofLp i = q / (4 * π * R ^ 2) := by
    intro n
    have hn : radius (WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) = 1 := by
      rw [radius_eq_norm, WithLp.toLp_ofLp]
      exact mem_sphere_zero_iff_norm.1 n.2
    have hr : radius (R • WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) = R := by
      rw [radius_smul, hn, abs_of_pos hR, mul_one]
    have hsum : ∑ i, (n : EuclideanSpace ℝ (Fin 3)).ofLp i ^ 2 = 1 := by
      change radiusSq (WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) = 1
      rw [← radius_sq, hn, one_pow]
    have hterm : ∀ i : Fin 3,
        coulombField q (R • WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3))) i
          * (n : EuclideanSpace ℝ (Fin 3)).ofLp i
        = q / (4 * π * R ^ 2) * (n : EuclideanSpace ℝ (Fin 3)).ofLp i ^ 2 := by
      intro i
      simp only [coulombField, hr, Pi.smul_apply, smul_eq_mul]
      have := Real.pi_pos.ne'
      field_simp
    simp only [add_sub_cancel_left, hterm]
    rw [← Finset.mul_sum, hsum, mul_one]
  unfold sphereFlux
  simp only [h]
  rw [integral_const, toSphere_real_univ_three, smul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp

end PhysicsMath.Electromagnetism.Electrostatics
