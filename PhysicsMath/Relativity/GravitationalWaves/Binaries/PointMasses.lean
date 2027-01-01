module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import PhysicsMath.ClassicalMechanics.Kepler.EllipticMotion
public import PhysicsMath.Relativity.GravitationalWaves.Emission.Quadrupole

/-!
# The mass quadrupole of two bodies in Newtonian motion

For two point masses at `x₁ = (m₂/M) x` and `x₂ = -(m₁/M) x` the second mass moment is
`μ x_i x_j`, with the reduced mass `μ = m₁ m₂/M`. If the relative position obeys Newton's equation
`x'' = -k x/|x|³`, the third derivative of the traceless quadrupole `Q` has
`∑ (d³Q_ij/dt³)² = (μ²k²/|x|⁶) (32 |x|² |v|² - (88/3) (x·v)²)`.

## Physical assumptions
- Newton's equation for the relative motion, which follows from stationary action
  (`ClassicalMechanics/Kepler/TwoBody.lean`); `k = G M`.
- **The quadrupole formula for a self-gravitating system**: the bodies are bound by their own
  gravity, for which the flat conservation law `∂_μ T^μν = 0` of the matter does not hold, so the
  formula of `Emission/Quadrupole.lean` is not derived for them. That the formula with the mass
  quadrupole is still the leading term follows from the stresses of the gravitational field (Landau
  and Lifshitz; Peters and Mathews) and is an assumption here.

## Main definitions
- `IsKeplerMotion k x v`
- `pointMoment μ x t = μ x_i x_j`

## Main results
- `twoMass_moment`
- `sum_sq_third_pointMoment`, `quadrupolePower_pointMoment`
- `IsKeplerMotion.contDiff`
- `isKeplerMotion_ellipse`: Kepler's ellipses

## References
- P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, Phys.
  Rev. **131**, 435 (1963)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Kepler
open scoped ContDiff

namespace PhysicsMath.Relativity.GravitationalWaves

/-- A **Kepler motion**: the relative position `x` and velocity `v` of two bodies that solve
Newton's equation `x'' = -k x/|x|³`, without collision. -/
structure IsKeplerMotion (k : ℝ) (x v : ℝ → Fin 3 → ℝ) : Prop where
  ne_zero : ∀ t, x t ≠ 0
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  hasDerivAt_velocity : ∀ t, HasDerivAt v (-(k / radius (x t) ^ 3) • x t) t

/-- The second mass moment `μ x_i x_j` of two bodies with the reduced mass `μ` at the relative
position `x`. -/
def pointMoment (μ : ℝ) (x : ℝ → Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => μ * (x t i * x t j)

/-- The second moment of two masses about their centre of mass is that of the reduced mass at the
relative position. -/
theorem twoMass_moment {m₁ m₂ : ℝ} (h : m₁ + m₂ ≠ 0) (x : ℝ → Fin 3 → ℝ) (t : ℝ)
    (i j : Fin 3) :
    m₁ * ((m₂ / (m₁ + m₂) * x t i) * (m₂ / (m₁ + m₂) * x t j))
      + m₂ * ((-(m₁ / (m₁ + m₂)) * x t i) * (-(m₁ / (m₁ + m₂)) * x t j))
      = pointMoment (m₁ * m₂ / (m₁ + m₂)) x t i j := by
  rw [pointMoment, Matrix.of_apply]
  field_simp
  ring

theorem pointMoment_isSymm (μ : ℝ) (x : ℝ → Fin 3 → ℝ) (t : ℝ) : (pointMoment μ x t).IsSymm :=
  IsSymm.ext fun i j => by simp only [pointMoment, Matrix.of_apply, mul_comm (x t i)]

namespace IsKeplerMotion

variable {k : ℝ} {x v : ℝ → Fin 3 → ℝ} (h : IsKeplerMotion k x v)
include h

theorem radius_pos (t : ℝ) : 0 < radius (x t) :=
  lt_of_le_of_ne (radius_nonneg _) fun h0 => h.ne_zero t (radius_eq_zero.1 h0.symm)

/-- A Kepler motion is smooth. -/
theorem contDiff : ContDiff ℝ ∞ x := by
  have key : ∀ n : ℕ, ContDiff ℝ n x ∧ ContDiff ℝ n v := by
    intro n
    induction n with
    | zero =>
      exact ⟨contDiff_zero.2 (Differentiable.continuous fun t =>
          (h.hasDerivAt_position t).differentiableAt),
        contDiff_zero.2 (Differentiable.continuous fun t =>
          (h.hasDerivAt_velocity t).differentiableAt)⟩
    | succ n ih =>
      have hr : ContDiff ℝ n fun t => radius (x t) := by
        unfold radius radiusSq
        refine ContDiff.sqrt (ContDiff.sum fun i _ => ((contDiff_pi.1 ih.1) i).pow 2) fun t => ?_
        exact (Real.sqrt_pos.1 (h.radius_pos t)).ne'
      have ha : ContDiff ℝ n fun t => -(k / radius (x t) ^ 3) • x t :=
        ((contDiff_const.div (hr.pow 3) fun t => (pow_pos (h.radius_pos t) 3).ne').neg).smul ih.1
      push_cast
      constructor
      · refine contDiff_succ_iff_deriv.2
          ⟨fun t => (h.hasDerivAt_position t).differentiableAt, by simp, ?_⟩
        rw [funext fun t => (h.hasDerivAt_position t).deriv]
        exact ih.2
      · refine contDiff_succ_iff_deriv.2
          ⟨fun t => (h.hasDerivAt_velocity t).differentiableAt, by simp, ?_⟩
        rw [funext fun t => (h.hasDerivAt_velocity t).deriv]
        exact ha
  exact contDiff_infty.2 fun n => (key n).1

theorem contDiff_pointMoment (μ : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ fun t => pointMoment μ x t i j :=
  contDiff_const.mul ((contDiff_pi.1 h.contDiff i).mul (contDiff_pi.1 h.contDiff j))

theorem hasDerivAt_apply_position (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => x s i) (v t i) t :=
  hasDerivAt_pi.1 (h.hasDerivAt_position t) i

theorem hasDerivAt_apply_velocity (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => v s i) (-(k / radius (x t) ^ 3) * x t i) t :=
  hasDerivAt_pi.1 (h.hasDerivAt_velocity t) i

/-- `d|x|/dt = (x·v)/|x|`. -/
theorem hasDerivAt_radius (t : ℝ) :
    HasDerivAt (fun s => radius (x s)) ((x t ⬝ᵥ v t) / radius (x t)) t := by
  have hs : HasDerivAt (fun s => radiusSq (x s)) (2 * (x t ⬝ᵥ v t)) t := by
    unfold radiusSq
    rw [dotProduct, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine ((h.hasDerivAt_apply_position i t).fun_pow 2).congr_deriv ?_
    push_cast
    ring
  have hp := Real.sqrt_pos.1 (h.radius_pos t)
  refine (hs.sqrt hp.ne').congr_deriv ?_
  rw [radius]
  field_simp

/-- The second derivative of the second moment. -/
theorem iteratedDeriv_two_pointMoment (μ : ℝ) (i j : Fin 3) :
    iteratedDeriv 2 (fun s => pointMoment μ x s i j)
      = fun s => μ * (2 * (v s i * v s j) - 2 * k * (x s i * x s j) / radius (x s) ^ 3) := by
  have hr : ∀ s, radius (x s) ≠ 0 := fun s => (h.radius_pos s).ne'
  have d1 : deriv (fun s => pointMoment μ x s i j)
      = fun s => μ * (v s i * x s j + x s i * v s j) :=
    funext fun s => (((h.hasDerivAt_apply_position i s).fun_mul
      (h.hasDerivAt_apply_position j s)).const_mul μ).deriv
  have d2 : deriv (fun s => μ * (v s i * x s j + x s i * v s j))
      = fun s => μ * (2 * (v s i * v s j) - 2 * k * (x s i * x s j) / radius (x s) ^ 3) := by
    funext s
    have h' := ((((h.hasDerivAt_apply_velocity i s).fun_mul (h.hasDerivAt_apply_position j s)
      ).fun_add ((h.hasDerivAt_apply_position i s).fun_mul (h.hasDerivAt_apply_velocity j s))
      ).const_mul μ)
    rw [h'.deriv]
    have := hr s
    field_simp
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d2]

/-- The third derivative of the second moment. -/
theorem iteratedDeriv_three_pointMoment (μ : ℝ) (i j : Fin 3) (t : ℝ) :
    iteratedDeriv 3 (fun s => pointMoment μ x s i j) t
      = -(μ * k) * (4 * (x t i * v t j + v t i * x t j) / radius (x t) ^ 3
          - 6 * (x t ⬝ᵥ v t) * (x t i * x t j) / radius (x t) ^ 5) := by
  have hr : ∀ s, radius (x s) ≠ 0 := fun s => (h.radius_pos s).ne'
  have d3 : HasDerivAt
      (fun s => μ * (2 * (v s i * v s j) - 2 * k * (x s i * x s j) / radius (x s) ^ 3))
      (-(μ * k) * (4 * (x t i * v t j + v t i * x t j) / radius (x t) ^ 3
        - 6 * (x t ⬝ᵥ v t) * (x t i * x t j) / radius (x t) ^ 5)) t := by
    have hv := ((h.hasDerivAt_apply_velocity i t).fun_mul (h.hasDerivAt_apply_velocity j t)
      ).const_mul 2
    have hx := (((h.hasDerivAt_apply_position i t).fun_mul (h.hasDerivAt_apply_position j t)
      ).const_mul (2 * k)).fun_div ((h.hasDerivAt_radius t).fun_pow 3) (pow_ne_zero 3 (hr t))
    refine ((hv.fun_sub hx).const_mul μ).congr_deriv ?_
    have := hr t
    push_cast
    field_simp
    ring
  rw [iteratedDeriv_succ, h.iteratedDeriv_two_pointMoment, d3.deriv]

/-- **The third derivative of the quadrupole along a Kepler motion**:
`∑ (d³Q_ij/dt³)² = (μ²k²/r⁶) (32 r² v² - (88/3) (x·v)²)`. -/
theorem sum_sq_third_pointMoment (μ t : ℝ) :
    ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (pointMoment μ x s) i j) t ^ 2
      = μ ^ 2 * k ^ 2 / radius (x t) ^ 6
        * (32 * radius (x t) ^ 2 * (v t ⬝ᵥ v t) - 88 / 3 * (x t ⬝ᵥ v t) ^ 2) := by
  have hr := (h.radius_pos t).ne'
  have hsq : x t ⬝ᵥ x t = radius (x t) ^ 2 := by
    rw [radius_sq, radiusSq_eq_dotProduct]
  -- the three sums of products of `x` and `v`
  have s1 : ∑ i, ∑ j, (x t i * v t j + v t i * x t j) ^ 2
      = 2 * (x t ⬝ᵥ x t) * (v t ⬝ᵥ v t) + 2 * (x t ⬝ᵥ v t) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have s2 : ∑ i, ∑ j, (x t i * v t j + v t i * x t j) * (x t i * x t j)
      = 2 * (x t ⬝ᵥ x t) * (x t ⬝ᵥ v t) := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have s3 : ∑ i, ∑ j, (x t i * x t j) ^ 2 = (x t ⬝ᵥ x t) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  -- the square of the traceless part
  have htl : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      ∑ i, ∑ j, tracelessPart M i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 - M.trace ^ 2 / 3 := fun M => by
    simp only [tracelessPart, trace_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  -- the third derivative commutes with taking the traceless part
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => iteratedDeriv 3 (fun s => pointMoment μ x s i j) t with hM
  have c : ∀ a b : Fin 3, ContDiffAt ℝ 3 (fun s => pointMoment μ x s a b) t := fun a b =>
    (contDiff_infty.1 (h.contDiff_pointMoment μ a b) 3).contDiffAt
  have htr : ∀ i j : Fin 3, iteratedDeriv 3 (fun s => tracelessPart (pointMoment μ x s) i j) t
      = tracelessPart M i j := by
    intro i j
    have e : (fun s => tracelessPart (pointMoment μ x s) i j)
        = fun s => pointMoment μ x s i j - (pointMoment μ x s 0 0 + pointMoment μ x s 1 1
          + pointMoment μ x s 2 2) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j / 3) := by
      funext s
      simp only [tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, trace_fin_three]
      ring
    have c3 : ContDiffAt ℝ 3 (fun s => pointMoment μ x s 0 0 + pointMoment μ x s 1 1
        + pointMoment μ x s 2 2) t := ((c 0 0).add (c 1 1)).add (c 2 2)
    rw [e, iteratedDeriv_fun_sub (c i j) (c3.mul contDiffAt_const), iteratedDeriv_mul_const_field,
      iteratedDeriv_fun_add ((c 0 0).add (c 1 1)) (c 2 2), iteratedDeriv_fun_add (c 0 0) (c 1 1)]
    simp only [tracelessPart, hM, trace_fin_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    ring
  set p : ℝ := -(μ * k) * 4 / radius (x t) ^ 3 with hp
  set q : ℝ := μ * k * 6 * (x t ⬝ᵥ v t) / radius (x t) ^ 5 with hq
  have hMij : ∀ i j, M i j
      = p * (x t i * v t j + v t i * x t j) + q * (x t i * x t j) := by
    intro i j
    rw [hM, Matrix.of_apply, h.iteratedDeriv_three_pointMoment, hp, hq]
    ring
  have hMsq : ∑ i, ∑ j, M i j ^ 2
      = p ^ 2 * ∑ i, ∑ j, (x t i * v t j + v t i * x t j) ^ 2
        + 2 * p * q * ∑ i, ∑ j, (x t i * v t j + v t i * x t j) * (x t i * x t j)
        + q ^ 2 * ∑ i, ∑ j, (x t i * x t j) ^ 2 := by
    simp only [hMij, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hMtr : M.trace = 2 * p * (x t ⬝ᵥ v t) + q * (x t ⬝ᵥ x t) := by
    simp only [trace_fin_three, hMij, dotProduct, Fin.sum_univ_three]
    ring
  simp only [htr]
  rw [htl, hMsq, hMtr, s1, s2, s3, hsq, hp, hq]
  field_simp
  ring

/-- **The power radiated by two bodies** at the time `t`. -/
theorem quadrupolePower_pointMoment (G c μ t : ℝ) :
    quadrupolePower G c (pointMoment μ x) t
      = G / (5 * c ^ 5) * (μ ^ 2 * k ^ 2 / radius (x t) ^ 6
        * (32 * radius (x t) ^ 2 * (v t ⬝ᵥ v t) - 88 / 3 * (x t ⬝ᵥ v t) ^ 2)) := by
  rw [quadrupolePower, h.sum_sq_third_pointMoment]

end IsKeplerMotion

/-! ### Kepler's ellipses -/

/-- The relative position on Kepler's ellipse, in Cartesian components. -/
noncomputable def ellipseOrbit (a e Ω t₀ : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Fin 3 → ℝ :=
  WithLp.ofLp (ellipsePosition a e Ω t₀ P Q t)

/-- The relative velocity on Kepler's ellipse, in Cartesian components. -/
noncomputable def ellipseOrbitVelocity (a e Ω t₀ : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Fin 3 → ℝ :=
  WithLp.ofLp (ellipseVelocity a e Ω t₀ P Q t)

variable {a e Ω : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}

theorem radius_ofLp_three (y : EuclideanSpace ℝ (Fin 3)) : radius (WithLp.ofLp y) = ‖y‖ := by
  rw [radius_eq_norm, WithLp.toLp_ofLp]

/-- Kepler's ellipses with `Ω² a³ = k` are Kepler motions. -/
theorem isKeplerMotion_ellipse (h : IsEllipseData a e Ω P Q) (t₀ : ℝ) :
    IsKeplerMotion (Ω ^ 2 * a ^ 3) (ellipseOrbit a e Ω t₀ P Q)
      (ellipseOrbitVelocity a e Ω t₀ P Q) where
  ne_zero t h0 := by
    refine h.ellipsePosition_ne_zero (t₀ := t₀) t ?_
    have h1 := congrArg (WithLp.toLp 2) h0
    simpa [ellipseOrbit] using h1
  hasDerivAt_position t := by
    exact (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (p := 2) _).comp_hasDerivAt t
      (h.hasDerivAt_ellipsePosition t)
  hasDerivAt_velocity t := by
    have h' := (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (p := 2) _).comp_hasDerivAt t
      (h.hasDerivAt_ellipseVelocity (t₀ := t₀) t)
    refine h'.congr_deriv ?_
    rw [show radius (ellipseOrbit a e Ω t₀ P Q t) = ‖ellipsePosition a e Ω t₀ P Q t‖ from
      radius_ofLp_three _]
    simp [ellipseOrbit, PiLp.coe_continuousLinearEquiv]

end PhysicsMath.Relativity.GravitationalWaves
