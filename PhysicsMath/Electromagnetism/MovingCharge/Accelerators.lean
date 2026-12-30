module

public import PhysicsMath.Electromagnetism.MovingCharge.Lienard

/-!
# Radiation losses in accelerators

In terms of the force `F = d(mγv)/dt` on a particle of mass `m`, Liénard's power is
`q² F²/(6π m²)` for a force along the motion and `q² γ² F²/(6π m²)` for a force across it: at
equal force a ring loses `γ²` times as much as a straight accelerator. On a circle of radius `ρ`
the power is `q² γ⁴ v⁴/(6π ρ²)` and the loss per turn `q² γ⁴ v³/(3ρ)`.

The paths are inputs: the force that keeps the particle on the circle is not described, and the
loss of energy is not fed back into the motion.

## Physical assumptions
- The force is the rate of change of the relativistic momentum, `Relativity/Dynamics/`.
- Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `force m r`: `d(mγv)/dt`
- `circularPath ρ v`: uniform motion with speed `v` on a circle of radius `ρ`

## Main results
- `force_eq`
- `lienardPower_force_parallel`, `lienardPower_force_perpendicular`
- `lienardPower_circularPath`, `integral_lienardPower_circularPath`

## References
- J. Schwinger, *On the Classical Radiation of Accelerated Electrons*, Phys. Rev. **75** (1949)
  1912
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., ch. 14
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §73, §74
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Relativity.Dynamics
open scoped Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q s m ρ v : ℝ}

/-! ### The force -/

/-- The force `F = d(mγv)/dt` on a particle of mass `m` on the path `r`. -/
noncomputable def force (m : ℝ) (r : ℝ → Space) (s : ℝ) : Space :=
  WithLp.ofLp (deriv (fun t => relativisticMomentum m 1 (WithLp.toLp 2 (deriv r t))) s)

/-- `F = m (γ³ (v·a) v + γ a)`. -/
theorem force_eq (h : SlowerThanLight r β) (m s : ℝ) :
    force m r s = m • ((gamma 1 (WithLp.toLp 2 (deriv r s)) ^ 3
          * (deriv r s ⬝ᵥ deriv (deriv r) s)) • deriv r s
        + gamma 1 (WithLp.toLp 2 (deriv r s)) • deriv (deriv r) s) := by
  set L : FourVector →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp spatial
    with hL
  have hL' : ∀ (c : ℝ) (w : Space),
      L (c • (Fin.cons 1 w : FourVector)) = c • WithLp.toLp 2 w := by
    intro c w
    rw [map_smul]
    congr 1
  have e : (fun t => relativisticMomentum m 1 (WithLp.toLp 2 (deriv r t)))
      = fun t => m • L (fourVelocity r t) := by
    funext t
    rw [relativisticMomentum, fourVelocity, hL', smul_smul, mul_comm]
  have h1 := (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_fourVelocity h s)).const_smul m
  have h2 : deriv (fun t => m • L (fourVelocity r t)) s = _ := h1.deriv
  have h3 : ∀ w : Space, L (Fin.cons 0 w : FourVector) = WithLp.toLp 2 w := by
    intro w
    simp [hL]
  rw [force, e, h2, map_add, map_smul L (gamma 1 (WithLp.toLp 2 (deriv r s)))
    (Fin.cons 0 (deriv (deriv r) s) : FourVector), hL', h3]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add]

/-- **A force along the motion**, as in a straight accelerator: `P = q² F²/(6π m²)`. -/
theorem lienardPower_force_parallel (h : SlowerThanLight r β) (hm : m ≠ 0) (q s : ℝ)
    (hF : deriv r s ⨯₃ force m r s = 0) :
    lienardPower q (deriv r s) (deriv (deriv r) s)
      = q ^ 2 / (6 * π * m ^ 2) * (force m r s ⬝ᵥ force m r s) := by
  have hv1 := h.radius_velocity_lt_one s
  have h1 : 1 - deriv r s ⬝ᵥ deriv r s ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv1)).ne'
  have hg := gamma_toLp_sq hv1
  have hFe := force_eq h m s
  set u := deriv r s
  set a := deriv (deriv r) s
  set γ := gamma 1 (WithLp.toLp 2 u) with hγ
  have hw : γ ^ 2 * (1 - u ⬝ᵥ u) = 1 := by rw [hg, inv_mul_cancel₀ h1]
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at hw
    exact zero_ne_one hw
  have hv : u ⨯₃ a = 0 := by
    rw [hFe, map_smul, map_add, map_smul, map_smul, cross_self, smul_zero, zero_add,
      smul_smul] at hF
    exact (smul_eq_zero.1 hF).resolve_left (mul_ne_zero hm hγ0)
  have h2 : (u ⬝ᵥ a) ^ 2 = (u ⬝ᵥ u) * (a ⬝ᵥ a) := by
    have := cross_dotProduct_cross_self u a
    rw [hv, zero_dotProduct] at this
    linarith
  have hFF : force m r s ⬝ᵥ force m r s = m ^ 2 * (γ ^ 2) ^ 3 * (a ⬝ᵥ a) := by
    rw [hFe]
    simp only [dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul,
      dotProduct_comm a u]
    linear_combination (m ^ 2 * γ ^ 6 * (u ⬝ᵥ u) + 2 * m ^ 2 * γ ^ 4) * h2
      - m ^ 2 * γ ^ 2 * (a ⬝ᵥ a) * (γ ^ 2 * (u ⬝ᵥ u) + γ ^ 2 + 1) * hw
  rw [lienardPower, hv, zero_dotProduct, sub_zero, hFF, hg]
  have := Real.pi_pos.ne'
  generalize u ⬝ᵥ u = w at h1 ⊢
  field_simp

/-- **A force across the motion**, as in a ring: `P = q² γ² F²/(6π m²)`. -/
theorem lienardPower_force_perpendicular (h : SlowerThanLight r β) (hm : m ≠ 0) (q s : ℝ)
    (hF : deriv r s ⬝ᵥ force m r s = 0) :
    lienardPower q (deriv r s) (deriv (deriv r) s)
      = q ^ 2 / (6 * π * m ^ 2) * gamma 1 (WithLp.toLp 2 (deriv r s)) ^ 2
        * (force m r s ⬝ᵥ force m r s) := by
  have hv1 := h.radius_velocity_lt_one s
  have h1 : 1 - deriv r s ⬝ᵥ deriv r s ≠ 0 := (sub_pos.2 (dotProduct_self_lt_one hv1)).ne'
  have hg := gamma_toLp_sq hv1
  have hFe := force_eq h m s
  set u := deriv r s
  set a := deriv (deriv r) s
  set γ := gamma 1 (WithLp.toLp 2 u) with hγ
  have hγ0 : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, eq_comm, inv_eq_zero] at hg
    exact h1 hg
  have hw : γ ^ 2 * (1 - u ⬝ᵥ u) = 1 := by rw [hg, inv_mul_cancel₀ h1]
  have hua : u ⬝ᵥ a = 0 := by
    have e : u ⬝ᵥ force m r s = m * γ ^ 3 * (u ⬝ᵥ a) := by
      rw [hFe]
      simp only [dotProduct_smul, dotProduct_add, smul_eq_mul]
      linear_combination (-(m * γ * (u ⬝ᵥ a))) * hw
    rw [hF, eq_comm, mul_eq_zero] at e
    exact e.resolve_left (mul_ne_zero hm (pow_ne_zero 3 hγ0))
  have hFF : force m r s ⬝ᵥ force m r s = m ^ 2 * γ ^ 2 * (a ⬝ᵥ a) := by
    rw [hFe, hua, mul_zero, zero_smul, zero_add]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [lienardPower, cross_dotProduct_cross_self, hua, hFF, hg]
  have := Real.pi_pos.ne'
  have e4 : γ ^ 2 * γ ^ 2 = (1 - u ⬝ᵥ u)⁻¹ ^ 2 := by rw [hg, sq ((1 - u ⬝ᵥ u)⁻¹)]
  have e : q ^ 2 / (6 * π * m ^ 2) * (1 - u ⬝ᵥ u)⁻¹ * (m ^ 2 * (1 - u ⬝ᵥ u)⁻¹ * (a ⬝ᵥ a))
      = q ^ 2 / (6 * π) * (1 - u ⬝ᵥ u)⁻¹ ^ 2 * (a ⬝ᵥ a) := by
    field_simp
  rw [e]
  generalize u ⬝ᵥ u = w at h1 ⊢
  field_simp
  ring

/-! ### The storage ring -/

/-- Uniform motion with the speed `v` on the circle of radius `ρ` in the plane `x₃ = 0`. -/
noncomputable def circularPath (ρ v : ℝ) : ℝ → Space :=
  fun t => ![ρ * Real.cos (v / ρ * t), ρ * Real.sin (v / ρ * t), 0]

theorem deriv_circularPath (hρ : ρ ≠ 0) (v : ℝ) :
    deriv (circularPath ρ v)
      = fun t => ![-(v * Real.sin (v / ρ * t)), v * Real.cos (v / ρ * t), 0] := by
  funext t
  have hl : HasDerivAt (fun t => v / ρ * t) (v / ρ) t := by
    simpa using (hasDerivAt_id' t).const_mul (v / ρ)
  refine (hasDerivAt_pi.2 fun i => ?_).deriv
  fin_cases i
  · simp only [circularPath, Fin.zero_eta, Matrix.cons_val_zero]
    refine (hl.cos.const_mul ρ).congr_deriv ?_
    field_simp
  · simp only [circularPath, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (hl.sin.const_mul ρ).congr_deriv ?_
    field_simp
  · exact hasDerivAt_const t (0 : ℝ)

theorem deriv_deriv_circularPath (hρ : ρ ≠ 0) (v t : ℝ) :
    deriv (deriv (circularPath ρ v)) t
      = ![-(v ^ 2 / ρ * Real.cos (v / ρ * t)), -(v ^ 2 / ρ * Real.sin (v / ρ * t)), 0] := by
  have hl : HasDerivAt (fun t => v / ρ * t) (v / ρ) t := by
    simpa using (hasDerivAt_id' t).const_mul (v / ρ)
  rw [deriv_circularPath hρ]
  refine (hasDerivAt_pi.2 fun i => ?_).deriv
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    refine (hl.sin.const_mul v).neg.congr_deriv ?_
    ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine (hl.cos.const_mul v).congr_deriv ?_
    ring
  · exact hasDerivAt_const t (0 : ℝ)

theorem radius_deriv_circularPath (hρ : ρ ≠ 0) (hv : 0 ≤ v) (t : ℝ) :
    radius (deriv (circularPath ρ v) t) = v := by
  have h : radiusSq (deriv (circularPath ρ v) t) = v ^ 2 := by
    simp only [deriv_circularPath hρ, radiusSq, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination v ^ 2 * Real.sin_sq_add_cos_sq (v / ρ * t)
  rw [radius, h, Real.sqrt_sq hv]

/-- The motion on the circle is slower than light for `v < 1`. -/
theorem slowerThanLight_circularPath (hρ : ρ ≠ 0) (hv0 : 0 ≤ v) (hv : v < 1) :
    SlowerThanLight (circularPath ρ v) v := by
  refine ⟨?_, hv, fun t => (radius_deriv_circularPath hρ hv0 t).le⟩
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact contDiff_const

/-- **The power radiated on a circle**: `q² γ⁴ v⁴/(6π ρ²)`, with `γ² = 1/(1 - v²)`. -/
theorem lienardPower_circularPath (hρ : ρ ≠ 0) (hv : v ^ 2 < 1) (q t : ℝ) :
    lienardPower q (deriv (circularPath ρ v) t) (deriv (deriv (circularPath ρ v)) t)
      = q ^ 2 * (1 - v ^ 2)⁻¹ ^ 2 * v ^ 4 / (6 * π * ρ ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq (v / ρ * t)
  set u := deriv (circularPath ρ v) t with hu
  set a := deriv (deriv (circularPath ρ v)) t with ha
  have huu : u ⬝ᵥ u = v ^ 2 := by
    simp only [hu, deriv_circularPath hρ, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination v ^ 2 * hsc
  have haa : a ⬝ᵥ a = (v ^ 2 / ρ) ^ 2 := by
    simp only [ha, deriv_deriv_circularPath hρ, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v ^ 2 / ρ) ^ 2 * hsc
  have hua : u ⬝ᵥ a = 0 := by
    rw [hu, ha, deriv_deriv_circularPath hρ, deriv_circularPath hρ]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have h1 : 1 - v ^ 2 ≠ 0 := (sub_pos.2 hv).ne'
  rw [lienardPower, cross_dotProduct_cross_self, huu, haa, hua]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The loss per turn** of a storage ring: `q² γ⁴ v³/(3ρ)`. -/
theorem integral_lienardPower_circularPath (hρ : 0 < ρ) (hv0 : 0 < v) (hv : v < 1) (q : ℝ) :
    ∫ t in (0 : ℝ)..2 * π * ρ / v,
        lienardPower q (deriv (circularPath ρ v) t) (deriv (deriv (circularPath ρ v)) t)
      = q ^ 2 * (1 - v ^ 2)⁻¹ ^ 2 * v ^ 3 / (3 * ρ) := by
  have h1 : v ^ 2 < 1 := pow_lt_one₀ hv0.le hv two_ne_zero
  simp only [lienardPower_circularPath hρ.ne' h1, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  have := Real.pi_pos.ne'
  have := hρ.ne'
  have := hv0.ne'
  field_simp
  ring

end PhysicsMath.Electromagnetism.MovingCharge
