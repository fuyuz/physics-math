module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.HillEquation
public import PhysicsMath.Electromagnetism.ParticleBeams.RelativisticMotion
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# Weak focusing in a circular accelerator (Kerst and Serber)

A particle of constant speed moves in a static magnetic field with axial symmetry about the `z`
axis and mirror symmetry in the plane `z = 0`, with `B_z = B₀ (r/R)^{-n}` in that plane and
without curl. The circle of radius `R` with `mγv = qB₀R` is a motion. Every motion obeys the
equations `r'' = G_r(r, r', z, z')`, `z'' = G_z(r, r', z, z')`; their derivatives at the circle are
`-ω²(1 - n)` times the displacement in `r` and `-ω² n` times that in `z`, `ω = v/R`. With the angle
`φ = ωt` as the time, the small deviations obey `x'' + (1 - n) x = 0` and `z'' + n z = 0`, which
are both stable exactly for `0 < n < 1`.

## Physical assumptions
- The equations of motion of `RelativisticMotion.lean`.
- Inputs that describe the magnet: the field is given, has the two symmetries, the profile
  `(r/R)^{-n}` in the middle plane and `∂B_r/∂z = ∂B_z/∂r` at the circle (no current there).

## Main definitions
- `axisymmetricField br bz`, `IsWeakFocusingMagnet B₀ R n br bz`

## Main results
- `isRelativisticChargeMotion_circle`
- `radial_equations_of_isChargeMotion`: the exact equations for `r` and `z`
- `IsWeakFocusingMagnet.hasFDerivAt_radial`, `IsWeakFocusingMagnet.hasFDerivAt_vertical`
- `forall_bounded_weakFocusing_iff`: stable in both directions exactly for `0 < n < 1`

## Not covered
That the motions of the exact equations stay near the circle (nonlinear stability).

## References
- D. W. Kerst, R. Serber, *Electronic Orbits in the Induction Accelerator*, Phys. Rev. **60**, 53
  (1941), doi 10.1103/PhysRev.60.53
-/

@[expose] public section

open Matrix Real Set Filter
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
  PhysicsMath.Electromagnetism.ChargesInFields

/-- The field with axial symmetry with the radial component `br (r, z)` and the axial component
`bz (r, z)`. -/
noncomputable def axisymmetricField (br bz : ℝ → ℝ → ℝ) (y : Space) : Space :=
  ![br (√(y 0 ^ 2 + y 1 ^ 2)) (y 2) * y 0 / √(y 0 ^ 2 + y 1 ^ 2),
    br (√(y 0 ^ 2 + y 1 ^ 2)) (y 2) * y 1 / √(y 0 ^ 2 + y 1 ^ 2),
    bz (√(y 0 ^ 2 + y 1 ^ 2)) (y 2)]

/-- A magnet of field index `n`: mirror symmetry in `z = 0`, the profile `B₀ (r/R)^{-n}` there,
differentiable and without curl at the circle of radius `R`. -/
structure IsWeakFocusingMagnet (B₀ R n : ℝ) (br bz : ℝ → ℝ → ℝ) : Prop where
  radius_pos : 0 < R
  br_odd : ∀ r z, br r (-z) = -br r z
  bz_even : ∀ r z, bz r (-z) = bz r z
  /-- The profile of the field in the middle plane. -/
  profile : ∀ r, 0 < r → bz r 0 = B₀ * (r / R) ^ (-n)
  br_differentiable : DifferentiableAt ℝ (fun p : ℝ × ℝ => br p.1 p.2) (R, 0)
  bz_differentiable : DifferentiableAt ℝ (fun p : ℝ × ℝ => bz p.1 p.2) (R, 0)
  /-- `∇ × B = 0` at the circle: `∂B_r/∂z = ∂B_z/∂r`. -/
  curl_free : deriv (fun z => br R z) 0 = deriv (fun r => bz r 0) R

private theorem hasDerivAt_profile (B₀ n : ℝ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (fun r : ℝ => B₀ * (r / R) ^ (-n)) (-(n * B₀ / R)) R := by
  have h := (((hasDerivAt_id' R).div_const R).rpow_const (p := -n)
    (Or.inl (div_ne_zero hR.ne' hR.ne'))).const_mul B₀
  refine h.congr_deriv ?_
  rw [div_self hR.ne', one_rpow]
  ring

/-- **The magnets exist for every field index `n`**: `B_z = B₀ (r/R)^{-n}` everywhere and
`B_r = -(nB₀/R) z`. Its divergence vanishes in the middle plane; away from it the field of a real
magnet has corrections, which the linear theory does not see. -/
theorem isWeakFocusingMagnet_powerLaw (B₀ n : ℝ) {R : ℝ} (hR : 0 < R) :
    IsWeakFocusingMagnet B₀ R n (fun _ z => -(n * B₀ / R) * z)
      (fun r _ => B₀ * (r / R) ^ (-n)) where
  radius_pos := hR
  br_odd _ _ := by ring
  bz_even _ _ := rfl
  profile _ _ := rfl
  br_differentiable := differentiableAt_snd.const_mul _
  bz_differentiable := DifferentiableAt.comp (g := fun r : ℝ => B₀ * (r / R) ^ (-n))
    (f := Prod.fst) (R, (0 : ℝ)) (hasDerivAt_profile B₀ n hR).differentiableAt
    differentiableAt_fst
  curl_free := by
    rw [(hasDerivAt_profile B₀ n hR).deriv]
    simp

variable {q m B₀ R n V k : ℝ} {br bz : ℝ → ℝ → ℝ} {x v : ℝ → Space}

/-- **The design orbit**: with `mγV = qB₀R` the circle of radius `R`, run through with the speed
`V`, is a motion. -/
theorem isRelativisticChargeMotion_circle (h : IsWeakFocusingMagnet B₀ R n br bz)
    (hV : V ^ 2 < 1) (hp : m * (√(1 - V ^ 2))⁻¹ * V = q * B₀ * R) :
    IsRelativisticChargeMotion q m 0 (fun _ => axisymmetricField br bz)
      (fun t => ![R * cos (V / R * t), -(R * sin (V / R * t)), 0])
      (fun t => ![-(V * sin (V / R * t)), -(V * cos (V / R * t)), 0]) := by
  have hR := h.radius_pos
  refine isRelativisticChargeMotion_of_isChargeMotion (V := V) ⟨fun t => ?_, fun t => ?_⟩ hV
    fun t => ?_
  rotate_left 2
  · simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    linear_combination V ^ 2 * sin_sq_add_cos_sq (V / R * t)
  all_goals
    have hl : HasDerivAt (fun t => V / R * t) (V / R) t := by
      simpa using (hasDerivAt_id' t).const_mul (V / R)
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine (hl.cos.const_mul R).congr_deriv ?_
      simp only [Fin.zero_eta, cons_val_zero]
      field_simp
    · refine (hl.sin.const_mul R).neg.congr_deriv ?_
      simp only [Fin.mk_one, cons_val_one, cons_val_zero]
      field_simp
    · exact hasDerivAt_const t (0 : ℝ)
  · have hr : √((R * cos (V / R * t)) ^ 2 + (-(R * sin (V / R * t))) ^ 2) = R := by
      rw [show (R * cos (V / R * t)) ^ 2 + (-(R * sin (V / R * t))) ^ 2 = R ^ 2 by
        linear_combination R ^ 2 * sin_sq_add_cos_sq (V / R * t), sqrt_sq hR.le]
    have hbr : br R 0 = 0 := by
      have h0 := h.br_odd R 0
      rw [neg_zero] at h0
      linear_combination h0 / 2
    have hbz : bz R 0 = B₀ := by rw [h.profile R hR, div_self hR.ne', one_rpow, mul_one]
    set M := m * (√(1 - V ^ 2))⁻¹ with hM
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine ((hl.sin.const_mul V).neg.const_mul M).congr_deriv ?_
      simp only [axisymmetricField, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
        cross_apply, Fin.zero_eta, cons_val_zero, cons_val_one, cons_val, hr, hbr, hbz]
      generalize V / R * t = θ
      field_simp
      linear_combination (-(V * cos θ)) * hp
    · refine ((hl.cos.const_mul V).neg.const_mul M).congr_deriv ?_
      simp only [axisymmetricField, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
        cross_apply, Fin.mk_one, cons_val_zero, cons_val_one, cons_val, hr, hbr, hbz]
      generalize V / R * t = θ
      field_simp
      linear_combination (V * sin θ) * hp
    · refine ((hasDerivAt_const t (0 : ℝ)).const_mul M).congr_deriv ?_
      rw [neg_sq] at hr
      simp [axisymmetricField, cross_apply, hr, hbr]

/-- The radial acceleration `G_r = W²/r - k W B_z(r, z)` with `W = √(V² - u² - w²)` the speed
around the axis, `u = r'`, `w = z'`, `k = q/(mγ)`; the state is `(r, u, z, w)`. -/
noncomputable def radialAcceleration (k V : ℝ) (bz : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  √(V ^ 2 - p.2.1 ^ 2 - p.2.2.2 ^ 2) ^ 2 / p.1
    - k * √(V ^ 2 - p.2.1 ^ 2 - p.2.2.2 ^ 2) * bz p.1 p.2.2.1

/-- The axial acceleration `G_z = k W B_r(r, z)`. -/
noncomputable def axialAcceleration (k V : ℝ) (br : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  k * √(V ^ 2 - p.2.1 ^ 2 - p.2.2.2 ^ 2) * br p.1 p.2.2.1

/-- **The exact equations for `r` and `z`** of a motion with speed `V` that turns around the axis
with negative angular momentum: `r' = u`, `u' = G_r`, `z' = w`, `w' = G_z`. -/
theorem radial_equations_of_isChargeMotion {M : ℝ} (hM : M ≠ 0)
    (h : IsChargeMotion q M 0 (fun _ => axisymmetricField br bz) x v)
    (hV : ∀ t, v t ⬝ᵥ v t = V ^ 2) (hL : ∀ t, x t 0 * v t 1 - x t 1 * v t 0 < 0) (t : ℝ) :
    let r := fun t => √(x t 0 ^ 2 + x t 1 ^ 2)
    let u := fun t => (x t 0 * v t 0 + x t 1 * v t 1) / r t
    let state := (r t, u t, x t 2, v t 2)
    HasDerivAt r (u t) t ∧ HasDerivAt u (radialAcceleration (q / M) V bz state) t ∧
      HasDerivAt (fun t => x t 2) (v t 2) t ∧
      HasDerivAt (fun t => v t 2) (axialAcceleration (q / M) V br state) t := by
  intro r u state
  have hx := hasDerivAt_pi.1 (h.position t)
  have hv := hasDerivAt_pi.1 (h.hasDerivAt_velocity hM t)
  have hpos : 0 < x t 0 ^ 2 + x t 1 ^ 2 := by
    by_contra hc
    have h0 : x t 0 = 0 := by nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1)]
    have h1 : x t 1 = 0 := by nlinarith [sq_nonneg (x t 0), sq_nonneg (x t 1)]
    have := hL t
    rw [h0, h1] at this
    simp at this
  have hr0 : 0 < r t := sqrt_pos.2 hpos
  have hr2 : r t ^ 2 = x t 0 ^ 2 + x t 1 ^ 2 := sq_sqrt hpos.le
  set Lz := x t 0 * v t 1 - x t 1 * v t 0 with hLz
  have hW : √(V ^ 2 - u t ^ 2 - v t 2 ^ 2) = -Lz / r t := by
    have e : V ^ 2 - u t ^ 2 - v t 2 ^ 2 = (-Lz / r t) ^ 2 := by
      have hs := hV t
      simp only [dotProduct, Fin.sum_univ_three] at hs
      simp only [u]
      field_simp
      rw [hr2, hLz]
      linear_combination (-(x t 0 ^ 2 + x t 1 ^ 2)) * hs
    rw [e, sqrt_sq (div_nonneg (neg_nonneg.2 (hL t).le) hr0.le)]
  have hrd : HasDerivAt r (u t) t := by
    refine (((hx 0).pow 2).add ((hx 1).pow 2)).sqrt hpos.ne' |>.congr_deriv ?_
    simp only [u, r, Pi.add_apply, Pi.pow_apply]
    push_cast
    ring
  have ha0 : (q / M) • ((0 : ℝ → Space → Space) t (x t)
      + v t ⨯₃ axisymmetricField br bz (x t))
      = ![q / M * (v t 1 * bz (r t) (x t 2) - v t 2 * (br (r t) (x t 2) * x t 1 / r t)),
        q / M * (v t 2 * (br (r t) (x t 2) * x t 0 / r t) - v t 0 * bz (r t) (x t 2)),
        q / M * (v t 0 * (br (r t) (x t 2) * x t 1 / r t)
          - v t 1 * (br (r t) (x t 2) * x t 0 / r t))] := by
    funext i
    fin_cases i <;> simp [axisymmetricField, cross_apply, r]
  rw [ha0] at hv
  refine ⟨hrd, ?_, hx 2, (hv 2).congr_deriv ?_⟩
  · have hnum := ((hx 0).mul (hv 0)).add ((hx 1).mul (hv 1))
    refine (hnum.div hrd hr0.ne').congr_deriv ?_
    simp only [radialAcceleration, state, hW, Pi.add_apply, Pi.mul_apply, cons_val_zero,
      cons_val_one, u]
    have ha : x t 0 * (q / M * (v t 1 * bz (r t) (x t 2)
          - v t 2 * (br (r t) (x t 2) * x t 1 / r t)))
        + x t 1 * (q / M * (v t 2 * (br (r t) (x t 2) * x t 0 / r t)
          - v t 0 * bz (r t) (x t 2))) = q / M * bz (r t) (x t 2) * Lz := by
      rw [hLz]
      ring
    have hlag : v t 0 ^ 2 + v t 1 ^ 2
        = ((x t 0 * v t 0 + x t 1 * v t 1) ^ 2 + Lz ^ 2) / r t ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hr0.ne'), hr2, hLz]
      ring
    have e : v t 0 * v t 0 + x t 0 * (q / M * (v t 1 * bz (r t) (x t 2)
          - v t 2 * (br (r t) (x t 2) * x t 1 / r t)))
        + (v t 1 * v t 1 + x t 1 * (q / M * (v t 2 * (br (r t) (x t 2) * x t 0 / r t)
          - v t 0 * bz (r t) (x t 2))))
        = ((x t 0 * v t 0 + x t 1 * v t 1) ^ 2 + Lz ^ 2) / r t ^ 2
          + q / M * bz (r t) (x t 2) * Lz := by
      linear_combination ha + hlag
    rw [e]
    field_simp
    ring
  · simp only [axialAcceleration, state, hW, cons_val]
    rw [hLz]
    field_simp
    ring

namespace IsWeakFocusingMagnet

theorem br_midplane (h : IsWeakFocusingMagnet B₀ R n br bz) (r : ℝ) : br r 0 = 0 := by
  have h0 := h.br_odd r 0
  rw [neg_zero] at h0
  linear_combination h0 / 2

theorem bz_circle (h : IsWeakFocusingMagnet B₀ R n br bz) : bz R 0 = B₀ := by
  rw [h.profile R h.radius_pos, div_self h.radius_pos.ne', one_rpow, mul_one]

/-- The derivatives of the two components of the field at the circle. -/
theorem hasFDerivAt_field (h : IsWeakFocusingMagnet B₀ R n br bz) :
    HasFDerivAt (fun p : ℝ × ℝ => bz p.1 p.2)
        ((-(n * B₀ / R)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (R, 0) ∧
      HasFDerivAt (fun p : ℝ × ℝ => br p.1 p.2)
        ((-(n * B₀ / R)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (R, 0) := by
  have hR := h.radius_pos
  -- derivatives along the two axes
  have line : ∀ {f : ℝ → ℝ → ℝ}, DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (R, 0) →
      HasDerivAt (fun r => f r 0) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (R, 0) (1, 0)) R ∧
      HasDerivAt (fun z => f R z) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (R, 0) (0, 1)) 0 := by
    intro f hf
    have h1 := hf.hasFDerivAt.comp_hasDerivAt R
      ((hasDerivAt_id' R).prodMk (hasDerivAt_const R (0 : ℝ)))
    have h2 := HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => f p.1 p.2) (0 : ℝ)
      hf.hasFDerivAt ((hasDerivAt_const (0 : ℝ) R).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact ⟨h1, h2⟩
  have ext : ∀ (L L' : ℝ × ℝ →L[ℝ] ℝ), L (1, 0) = L' (1, 0) → L (0, 1) = L' (0, 1) → L = L' := by
    intro L L' h1 h2
    refine ContinuousLinearMap.ext fun p => ?_
    have e : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • (0, 1) := by simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]
  have hzr : deriv (fun r => bz r 0) R = -(n * B₀ / R) := by
    have hp : HasDerivAt (fun r => B₀ * (r / R) ^ (-n)) (-(n * B₀ / R)) R := by
      refine ((((hasDerivAt_id' R).div_const R).rpow_const (p := -n)
        (Or.inl (by simp [hR.ne']))).const_mul B₀).congr_deriv ?_
      rw [div_self hR.ne', one_rpow]
      ring
    refine (hp.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hR] with r hr using h.profile r hr
  have hzz : deriv (fun z => bz R z) 0 = 0 := by
    have e := deriv_comp_neg (fun z => bz R z) (0 : ℝ)
    simp only [h.bz_even, neg_zero] at e
    linear_combination e / 2
  have hrr : deriv (fun r => br r 0) R = 0 := by
    simp only [h.br_midplane, deriv_const]
  constructor
  · refine h.bz_differentiable.hasFDerivAt.congr_fderiv (ext _ _ ?_ ?_)
    · rw [← (line h.bz_differentiable).1.deriv, hzr]
      simp
    · rw [← (line h.bz_differentiable).2.deriv, hzz]
      simp
  · refine h.br_differentiable.hasFDerivAt.congr_fderiv (ext _ _ ?_ ?_)
    · rw [← (line h.br_differentiable).1.deriv, hrr]
      simp
    · rw [← (line h.br_differentiable).2.deriv, h.curl_free, hzr]
      simp

end IsWeakFocusingMagnet

private theorem hasFDerivAt_around {V : ℝ} (hV : 0 < V) (R : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ => √(V ^ 2 - p.2.1 ^ 2 - p.2.2.2 ^ 2))
      (0 : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ) (R, 0, 0, 0) := by
  set P := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  set Q := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp P) (R, 0, 0, 0) :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp P).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (Q.comp P)) (R, 0, 0, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (Q.comp P)).hasFDerivAt
  have h := (((h1.pow 2).const_sub (V ^ 2)).sub (h2.pow 2)).sqrt
    (by simpa using pow_ne_zero 2 hV.ne')
  refine h.congr_fderiv ?_
  simp

namespace IsWeakFocusingMagnet

private theorem hasFDerivAt_along (R : ℝ) {f : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) L (R, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.2.1)
      (L.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))) (R, 0, 0, 0) := by
  exact HasFDerivAt.comp (g := fun p : ℝ × ℝ => f p.1 p.2)
    (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1)) (R, 0, 0, 0) hf
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))).hasFDerivAt)

/-- **The radial equation linearized at the circle**: `δr'' = -ω²(1 - n) δr`, `ω = V/R`. -/
theorem hasFDerivAt_radial (h : IsWeakFocusingMagnet B₀ R n br bz) (hV : 0 < V)
    (hk : k * B₀ = V / R) :
    HasFDerivAt (radialAcceleration k V bz)
      ((-((V / R) ^ 2 * (1 - n))) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))
      (R, 0, 0, 0) := by
  have hR := h.radius_pos.ne'
  have hW := hasFDerivAt_around hV R
  have hb := hasFDerivAt_along R h.hasFDerivAt_field.1
  have hr : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ => p.1) _ (R, 0, 0, 0) :=
    hasFDerivAt_fst (𝕜 := ℝ)
  have h1 := (hW.pow 2).mul ((hasDerivAt_inv hR).comp_hasFDerivAt (R, (0 : ℝ), (0 : ℝ), (0 : ℝ))
    hr)
  have h2 := (hW.const_mul k).mul hb
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  have e : V ^ 2 - (0 : ℝ) ^ 2 - 0 ^ 2 = V ^ 2 := by ring
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, e, sqrt_sq hV.le, smul_zero, add_zero, h.bz_circle, Function.comp_apply]
  linear_combination (n * V * p.1 / R) * hk

/-- **The axial equation linearized at the circle**: `δz'' = -ω² n δz`. -/
theorem hasFDerivAt_vertical (h : IsWeakFocusingMagnet B₀ R n br bz) (hV : 0 < V)
    (hk : k * B₀ = V / R) :
    HasFDerivAt (axialAcceleration k V br)
      ((-((V / R) ^ 2 * n)) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) (R, 0, 0, 0) := by
  have hR := h.radius_pos.ne'
  have hW := hasFDerivAt_around hV R
  have hb := hasFDerivAt_along R h.hasFDerivAt_field.2
  refine ((hW.const_mul k).mul hb).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  have e : V ^ 2 - (0 : ℝ) ^ 2 - 0 ^ 2 = V ^ 2 := by ring
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, e, sqrt_sq hV.le,
    smul_zero, add_zero, h.br_midplane]
  linear_combination (-(n * V * p.2.2.1 / R)) * hk

end IsWeakFocusingMagnet

/-- **With the angle `φ = ωt` as the time** a solution of the linearized equation
`ρ'' = -ω² κ ρ` obeys `x'' + κ x = 0`. -/
theorem isHillMotion_angle {ω κ : ℝ} (hω : ω ≠ 0) {ρ ρ' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt ρ (ρ' t) t) (h2 : ∀ t, HasDerivAt ρ' (-(ω ^ 2 * κ) * ρ t) t) :
    IsHillMotion (fun _ => κ) (fun φ => ρ (φ / ω)) (fun φ => ρ' (φ / ω) / ω) := by
  have hl : ∀ φ : ℝ, HasDerivAt (fun φ => φ / ω) (1 / ω) φ := fun φ =>
    (hasDerivAt_id' φ).div_const ω
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · exact ((h1 (φ / ω)).comp φ (hl φ)).congr_deriv (by ring)
  · refine (((h2 (φ / ω)).comp φ (hl φ)).div_const ω).congr_deriv ?_
    field_simp

/-- All solutions of `x'' + κx = 0` are bounded exactly if `κ > 0`. -/
theorem forall_bounded_const_iff (κ : ℝ) :
    (∀ y w, IsHillMotion (fun _ => κ) y w → ∃ C, ∀ s, |y s| ≤ C) ↔ 0 < κ := by
  have hs : IsHillMotion (fun _ => κ) (sinMode κ) (cosMode κ) :=
    ⟨hasDerivAt_sinMode κ, fun s => (hasDerivAt_cosMode κ s).congr_deriv (by ring)⟩
  constructor
  · intro h
    by_contra hκ
    obtain ⟨C, hC⟩ := h _ _ hs
    set s := |C| + 1 with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hgrow : s ≤ sinMode κ s := by
      rcases (not_lt.1 hκ).lt_or_eq with h | h
      · have hk : 0 < √(-κ) := sqrt_pos.2 (neg_pos.2 h)
        rw [sinMode_of_neg h, le_div_iff₀ hk, mul_comm]
        exact self_le_sinh_iff.2 (mul_nonneg hk.le hs0)
      · simp [h]
    have := (hgrow.trans (le_abs_self _)).trans (hC s)
    linarith [le_abs_self C]
  · intro hκ y w h
    have hc : IsHillMotion (fun _ => κ) (cosMode κ) (fun s => -κ * sinMode κ s) :=
      ⟨hasDerivAt_cosMode κ, fun s => ((hasDerivAt_sinMode κ s).const_mul (-κ)).congr_deriv
        (by ring)⟩
    have e := h.unique (hc.linear_combination hs (y 0) (w 0)) continuous_const
      (by simp [cosMode_zero_time, sinMode_zero_time])
      (by simp [cosMode_zero_time, sinMode_zero_time])
    refine ⟨|y 0| + |w 0| / √κ, fun s => ?_⟩
    rw [congrFun e.1 s, cosMode_of_pos hκ, sinMode_of_pos hκ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    · rw [abs_mul, abs_div, abs_of_pos (sqrt_pos.2 hκ), div_eq_mul_inv |w 0|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 (sqrt_nonneg _)) (abs_sin_le_one _)

/-- **Weak focusing**: the small deviations in both directions are bounded exactly for
`0 < n < 1`. -/
theorem forall_bounded_weakFocusing_iff (n : ℝ) :
    ((∀ y w, IsHillMotion (fun _ => 1 - n) y w → ∃ C, ∀ s, |y s| ≤ C) ∧
      ∀ y w, IsHillMotion (fun _ => n) y w → ∃ C, ∀ s, |y s| ≤ C) ↔ 0 < n ∧ n < 1 := by
  rw [forall_bounded_const_iff, forall_bounded_const_iff, sub_pos, and_comm]

end PhysicsMath.Electromagnetism.ParticleBeams
