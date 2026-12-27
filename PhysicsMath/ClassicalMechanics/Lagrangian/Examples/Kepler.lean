module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Natural

/-!
# Example: the Kepler problem

A particle in the potential `-k/‖x‖`, which is singular at the origin and therefore defined on
`{x | x ≠ 0}` only. Attraction is `k > 0` (gravity, opposite charges), repulsion `k < 0`. Along
stationary paths the energy and the angular momentum are conserved. Uniform circular motion with
`m ω² r³ = k` (Kepler's third law) is a motion, so the assumptions can be satisfied.

The centre is fixed. Paths are defined for all times and never reach the origin, so collisions are
not covered.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).
- The system is an input: a particle of mass `m` in the potential `-k/‖x‖`.

## Main results
- `force_kepler`: the inverse-square law `F = -k x/‖x‖³`
- `energy_eq_kepler`: conservation of energy
- `angularMomentum_eq_kepler`: conservation of angular momentum
- `circularMotion`: uniform circular motion in the plane with `m ω² r³ = k`
- `exists_isStationary_kepler`: for `k > 0` every radius has a stationary circular path

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §10, §15
-/

@[expose] public section

open Real
open scoped Gradient InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `-k/‖x‖` is twice continuously differentiable at every `x ≠ 0`. -/
theorem contDiffAt_neg_div_norm (k : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : E => -k / ‖y‖) x :=
  contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.2 hx)

/-- A particle of mass `m` in the potential `-k/‖x‖`, defined away from the origin. -/
noncomputable def kepler (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m k : ℝ) (hm : 0 < m) : ConservativeSystem E where
  mass := m
  mass_pos := hm
  potential := fun x => -k / ‖x‖
  domain := {x | x ≠ 0}
  isOpen_domain := isOpen_ne
  differentiableOn_potential := fun _ hx =>
    ((contDiffAt_neg_div_norm k hx).differentiableAt two_ne_zero).differentiableWithinAt

variable {m k : ℝ} {hm : 0 < m}

/-- The potential `-k/‖x‖` is twice continuously differentiable away from the origin. -/
theorem contDiffOn_potential_kepler :
    ContDiffOn ℝ 2 (kepler E m k hm).potential (kepler E m k hm).domain :=
  fun _ hx => (contDiffAt_neg_div_norm k hx).contDiffWithinAt

/-- The **inverse-square law**: the force on the particle is `-k x/‖x‖³`. -/
theorem force_kepler [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    (kepler E m k hm).force x = -(k / ‖x‖ ^ 3) • x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hnorm : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
    simp only [sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    field_simp
  have h : HasFDerivAt (fun y : E => -k / ‖y‖) ((k / ‖x‖ ^ 3) • innerSL ℝ x) x := by
    have h := ((hasDerivAt_inv hr).comp_hasFDerivAt x hnorm).const_mul (-k)
    refine h.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  have hgrad : HasGradientAt (fun y : E => -k / ‖y‖) ((k / ‖x‖ ^ 3) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext w
    simp
  change -∇ (fun y : E => -k / ‖y‖) x = _
  rw [hgrad.gradient, neg_smul]

/-- **Conservation of energy** in the Kepler problem: `m‖v‖²/2 - k/‖x‖` is the same at any two
times along every stationary path. -/
theorem energy_eq_kepler [CompleteSpace E] {x : ℝ → E}
    (hx : IsStationary (natural (kepler E m k hm) contDiffOn_potential_kepler) x) (t₁ t₂ : ℝ) :
    m / 2 * ‖deriv x t₁‖ ^ 2 - k / ‖x t₁‖ = m / 2 * ‖deriv x t₂‖ ^ 2 - k / ‖x t₂‖ := by
  simpa only [kepler, neg_div, ← sub_eq_add_neg] using energy_eq_of_isStationary hx t₁ t₂

/-- **Conservation of angular momentum** in the Kepler problem: `m⟪v, A x⟫` is the same at any two
times along every stationary path, for every skew-adjoint `A`. -/
theorem angularMomentum_eq_kepler [CompleteSpace E] {x : ℝ → E} {A : E →L[ℝ] E}
    (hA : A ∈ skewAdjoint (E →L[ℝ] E))
    (hx : IsStationary (natural (kepler E m k hm) contDiffOn_potential_kepler) x) (t₁ t₂ : ℝ) :
    m * ⟪deriv x t₁, A (x t₁)⟫_ℝ = m * ⟪deriv x t₂, A (x t₂)⟫_ℝ :=
  angularMomentum_eq_of_isStationary
    (fun R y _ _ => by simp only [kepler, LinearIsometryEquiv.norm_map]) hA hx t₁ t₂

/-- The point of the plane with coordinates `(a, b)`, in the standard orthonormal basis. -/
noncomputable def planeVector (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

/-- The length of the vector with coordinates `(a, b)` is `√(a² + b²)`. -/
theorem norm_planeVector (a b : ℝ) : ‖planeVector a b‖ = √(a ^ 2 + b ^ 2) := by
  simp [planeVector, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- A vector with differentiable coordinates is differentiated coordinate by coordinate. -/
theorem hasDerivAt_planeVector {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => planeVector (f s) (g s)) (planeVector f' g') t :=
  (hf.smul_const _).add (hg.smul_const _)

/-- **Uniform circular motion** of radius `r` and angular velocity `ω` around the centre is a motion
of the Kepler system if `m ω² r³ = k` (Kepler's third law). -/
noncomputable def circularMotion (m k : ℝ) (hm : 0 < m) {r ω : ℝ} (hr : 0 < r)
    (h : m * ω ^ 2 * r ^ 3 = k) : Motion (kepler (EuclideanSpace ℝ (Fin 2)) m k hm) where
  position t := planeVector (r * cos (ω * t)) (r * sin (ω * t))
  velocity t := planeVector (-(r * ω * sin (ω * t))) (r * ω * cos (ω * t))
  acceleration t := -ω ^ 2 • planeVector (r * cos (ω * t)) (r * sin (ω * t))
  mem_domain t := by
    change planeVector _ _ ≠ 0
    rw [← norm_ne_zero_iff, norm_planeVector, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq,
      mul_one, sqrt_sq hr.le]
    exact hr.ne'
  hasDerivAt_position t := by
    have hθ : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact hasDerivAt_planeVector ((hθ.cos.const_mul r).congr_deriv (by ring))
      ((hθ.sin.const_mul r).congr_deriv (by ring))
  hasDerivAt_velocity t := by
    have hθ : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine (hasDerivAt_planeVector (f' := -ω ^ 2 * (r * cos (ω * t)))
      (g' := -ω ^ 2 * (r * sin (ω * t)))
      ((hθ.sin.const_mul (r * ω)).neg.congr_deriv (by ring))
      ((hθ.cos.const_mul (r * ω)).congr_deriv (by ring))).congr_deriv ?_
    simp only [planeVector, smul_add, smul_smul]
  second_law t := by
    have hnorm : ‖planeVector (r * cos (ω * t)) (r * sin (ω * t))‖ = r := by
      rw [norm_planeVector, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one,
        sqrt_sq hr.le]
    have hne : planeVector (r * cos (ω * t)) (r * sin (ω * t)) ≠ 0 :=
      norm_ne_zero_iff.1 (hnorm.symm ▸ hr.ne')
    rw [force_kepler hne, hnorm, smul_smul]
    congr 1
    change m * -ω ^ 2 = -(k / r ^ 3)
    rw [← h]
    field_simp

/-- For an attractive potential (`k > 0`) there is a stationary circular path of every radius, so
the hypotheses of the conservation laws can be satisfied. -/
theorem exists_isStationary_kepler (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsStationary (natural (kepler _ m k hm) contDiffOn_potential_kepler) x ∧ ∀ t, ‖x t‖ = r := by
  have h : m * √(k / (m * r ^ 3)) ^ 2 * r ^ 3 = k := by
    rw [sq_sqrt (div_pos hk (mul_pos hm (pow_pos hr 3))).le]
    field_simp
  refine ⟨_, isStationary_position _ (circularMotion m k hm hr h), fun t => ?_⟩
  change ‖planeVector _ _‖ = r
  rw [norm_planeVector, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]

end PhysicsMath.ClassicalMechanics.Lagrangian
