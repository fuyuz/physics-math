module

public import PhysicsMath.Electromagnetism.ChargesInFields.AxialSymmetry
public import PhysicsMath.Electromagnetism.ParticleBeams.RelativisticMotion

/-!
# The betatron (Wideröe)

A charge runs on a circle of radius `R` in the plane `z = 0`, in a field with axial symmetry that
grows with time. The induced electric field changes its momentum, `dp/dt = -(q/2πR) dΦ/dt`
(`p` counted in the direction of the angle, `Φ` the flux through the circle), and the radius stays
constant exactly if `dΦ/dt = 2πR² dB/dt`, `B` the field on the orbit: the mean field `Φ/(πR²)`
inside changes twice as fast as that at the orbit.

## Physical assumptions
- The equations of motion of `RelativisticMotion.lean`.
- The fields of the potential `α(t, r², z)(-y, x, 0)` of `ChargesInFields/AxialSymmetry.lean`
  (an input that describes the magnet).

## Main definitions
- `orbitFlux α R t`, `orbitField α R t`

## Main results
- `integral_axialPotential_circle`: `Φ` is the circulation of the potential around the circle
- `betatron_necessary`, `betatron_sufficient`

## Not covered
The stability of the orbit (`Focusing/WeakFocusing.lean` treats a static field).

## References
- D. W. Kerst, R. Serber, *Electronic Orbits in the Induction Accelerator*, Phys. Rev. **60**, 53
  (1941), doi 10.1103/PhysRev.60.53
-/

@[expose] public section

open Matrix Real

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Electromagnetism.ChargesInFields

variable {q m R : ℝ} {α : ℝ → ℝ → ℝ → ℝ} {θ ω : ℝ → ℝ} {v : ℝ → Space}

/-- The flux `Φ = 2πR² α(t, R², 0)` through the circle of radius `R`. -/
noncomputable def orbitFlux (α : ℝ → ℝ → ℝ → ℝ) (R t : ℝ) : ℝ := 2 * π * R ^ 2 * α t (R ^ 2) 0

/-- The axial magnetic field on the circle. -/
noncomputable def orbitField (α : ℝ → ℝ → ℝ → ℝ) (R t : ℝ) : ℝ :=
  axialMagnetic α t ![R, 0, 0] 2

/-- The point of the circle at the angle `θ`. -/
noncomputable def orbitPoint (R θ : ℝ) : Space := ![R * cos θ, R * sin θ, 0]

/-- **The flux is the circulation of the potential** around the circle (Stokes' theorem). -/
theorem integral_axialPotential_circle (α : ℝ → ℝ → ℝ → ℝ) (R t : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π,
        axialPotential α t (orbitPoint R θ) ⬝ᵥ ![-(R * sin θ), R * cos θ, 0]
      = orbitFlux α R t := by
  have h : ∀ θ, axialPotential α t (orbitPoint R θ) ⬝ᵥ ![-(R * sin θ), R * cos θ, 0]
      = R ^ 2 * α t (R ^ 2) 0 := by
    intro θ
    have hr : (R * cos θ) ^ 2 + (R * sin θ) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * sin_sq_add_cos_sq θ
    simp only [axialPotential, orbitPoint, cons_val_zero, cons_val_one, cons_val, hr,
      dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    linear_combination (α t (R ^ 2) 0 * R ^ 2) * sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_congr (fun θ _ => h θ), intervalIntegral.integral_const,
    orbitFlux, sub_zero, smul_eq_mul]
  ring

section

variable (hα : Differentiable ℝ fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2)
include hα

/-- The time derivative of the flux. -/
theorem hasDerivAt_orbitFlux (R t : ℝ) :
    HasDerivAt (orbitFlux α R) (2 * π * R ^ 2 *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0)) t := by
  have h := (hα (t, R ^ 2, 0)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t ((R ^ 2, 0) : ℝ × ℝ)))
  exact h.const_mul (2 * π * R ^ 2)

/-- The radial and azimuthal components of the Lorentz force on the circle. -/
private theorem force_components (R t θ w : ℝ) :
    let F := q • (axialElectric α t (orbitPoint R θ)
      + ![-(R * w * sin θ), R * w * cos θ, 0] ⨯₃ axialMagnetic α t (orbitPoint R θ))
    F 0 * -sin θ + F 1 * cos θ
        = -(q * R * fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0)) ∧
      F 0 * cos θ + F 1 * sin θ = q * R * w * orbitField α R t := by
  intro F
  have hr : (R * cos θ) ^ 2 + (R * sin θ) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * sin_sq_add_cos_sq θ
  have hr0 : R ^ 2 + (0 : ℝ) ^ 2 = R ^ 2 := by ring
  obtain ⟨hE, hB⟩ := axialFields_eq hα t (orbitPoint R θ)
  have hB0 := (axialFields_eq hα t ![R, 0, 0]).2
  simp only [orbitPoint, cons_val_zero, cons_val_one, cons_val, hr] at hE hB
  simp only [cons_val_zero, cons_val_one, cons_val, hr0] at hB0
  have hb : orbitField α R t = 2 * α t (R ^ 2) 0 + 2 * R ^ 2 *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (0, 1, 0) := by
    simp [orbitField, hB0]
  have hsc := sin_sq_add_cos_sq θ
  constructor
  · simp only [F, orbitPoint, hE, hB, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
      cons_val_zero, cons_val_one, cons_val]
    linear_combination (-(q * R *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0))) * hsc
  · simp only [F, orbitPoint, hE, hB, hb, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
      cons_val_zero, cons_val_one, cons_val]
    linear_combination (q * R * w * (2 * α t (R ^ 2) 0 + 2 * R ^ 2 *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (0, 1, 0))) * hsc

/-- On a circular orbit the momentum is `p = -qRB`, and the induced field changes it. -/
private theorem momentum_on_circle
    (h : IsRelativisticChargeMotion q m (axialElectric α) (axialMagnetic α)
      (fun t => orbitPoint R (θ t)) v)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, ω t ≠ 0) (t : ℝ) :
    let p := fun t => m * (√(1 - (R * ω t) ^ 2))⁻¹ * (R * ω t)
    p t = -(q * R * orbitField α R t) ∧ HasDerivAt p (-(q * R *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0))) t := by
  intro p
  have hv : ∀ t, v t = ![-(R * ω t * sin (θ t)), R * ω t * cos (θ t), 0] := by
    intro t
    refine (h.position t).unique (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · exact ((hθ t).cos.const_mul R).congr_deriv (by
        simp only [Fin.zero_eta, cons_val_zero]
        ring)
    · exact ((hθ t).sin.const_mul R).congr_deriv (by
        simp only [Fin.mk_one, cons_val_one, cons_val_zero]
        ring)
    · exact hasDerivAt_const t (0 : ℝ)
  have hsq : ∀ t, v t ⬝ᵥ v t = (R * ω t) ^ 2 := by
    intro t
    simp only [hv, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    linear_combination (R * ω t) ^ 2 * sin_sq_add_cos_sq (θ t)
  set P : ℝ → Space := fun s => (m * (√(1 - v s ⬝ᵥ v s))⁻¹) • v s with hP
  have hP0 : ∀ s, P s 0 = p s * -sin (θ s) := fun s => by
    simp only [hP, p, hsq, Pi.smul_apply, smul_eq_mul]
    rw [hv]
    simp only [cons_val_zero]
    ring
  have hP1 : ∀ s, P s 1 = p s * cos (θ s) := fun s => by
    simp only [hP, p, hsq, Pi.smul_apply, smul_eq_mul]
    rw [hv]
    simp only [cons_val_one, cons_val_zero]
    ring
  have hPd := fun i => hasDerivAt_pi.1 (h.newton t) i
  set F := q • (axialElectric α t (orbitPoint R (θ t))
    + v t ⨯₃ axialMagnetic α t (orbitPoint R (θ t))) with hF
  obtain ⟨hFθ, hFr⟩ := force_components (q := q) hα R t (θ t) (ω t)
  rw [← hv t, ← hF] at hFθ hFr
  have hp : HasDerivAt p (F 0 * -sin (θ t) + F 1 * cos (θ t)) t := by
    have e : p = fun s => P s 0 * -sin (θ s) + P s 1 * cos (θ s) := by
      funext s
      rw [hP0, hP1]
      linear_combination (-(p s)) * sin_sq_add_cos_sq (θ s)
    rw [e]
    refine (((hPd 0).mul (hθ t).sin.neg).add ((hPd 1).mul (hθ t).cos)).congr_deriv ?_
    have h0 := hP0 t
    have h1 := hP1 t
    simp only [hP] at h0 h1
    simp only [Pi.neg_apply, h0, h1]
    ring
  have hrad : F 0 * cos (θ t) + F 1 * sin (θ t) = -(p t * ω t) := by
    have h0 : HasDerivAt (fun s => P s 0 * cos (θ s) + P s 1 * sin (θ s)) 0 t := by
      have e : (fun s => P s 0 * cos (θ s) + P s 1 * sin (θ s)) = fun _ => 0 := by
        funext s
        rw [hP0, hP1]
        ring
      rw [e]
      exact hasDerivAt_const t (0 : ℝ)
    have h1 : HasDerivAt (fun s => P s 0 * cos (θ s) + P s 1 * sin (θ s))
        (F 0 * cos (θ t) + P t 0 * (-sin (θ t) * ω t)
          + (F 1 * sin (θ t) + P t 1 * (cos (θ t) * ω t))) t :=
      ((hPd 0).mul (hθ t).cos).add ((hPd 1).mul (hθ t).sin)
    have h2 := h1.unique h0
    rw [hP0, hP1] at h2
    linear_combination h2 - (p t * ω t) * sin_sq_add_cos_sq (θ t)
  have hmom : p t = -(q * R * orbitField α R t) := by
    have e : (p t + q * R * orbitField α R t) * ω t = 0 := by
      linear_combination hrad - hFr
    linear_combination (mul_eq_zero.1 e).resolve_right (hω t)
  exact ⟨hmom, hp.congr_deriv hFθ⟩

/-- **A circular orbit needs Wideröe's condition**: if a charge runs on the circle with
`θ' = ω ≠ 0`, its momentum `p = γmRω` obeys `p = -qRB` and `dp/dt = -(q/2πR) dΦ/dt`, hence
`dB/dt = (1/2πR²) dΦ/dt`. -/
theorem betatron_necessary (hq : q ≠ 0) (hR : R ≠ 0)
    (h : IsRelativisticChargeMotion q m (axialElectric α) (axialMagnetic α)
      (fun t => orbitPoint R (θ t)) v)
    (hθ : ∀ t, HasDerivAt θ (ω t) t) (hω : ∀ t, ω t ≠ 0) (t : ℝ) :
    let p := fun t => m * (√(1 - (R * ω t) ^ 2))⁻¹ * (R * ω t)
    p t = -(q * R * orbitField α R t) ∧
      HasDerivAt p (-(q / (2 * π * R) * deriv (orbitFlux α R) t)) t ∧
      HasDerivAt (orbitField α R) (deriv (orbitFlux α R) t / (2 * π * R ^ 2)) t := by
  intro p
  have key := fun t => momentum_on_circle hα h hθ hω t
  have hflux := (hasDerivAt_orbitFlux hα R t).deriv
  refine ⟨(key t).1, (key t).2.congr_deriv ?_, ?_⟩
  · rw [hflux]
    field_simp
  have e : orbitField α R = fun s => -(p s) / (q * R) := by
    funext s
    rw [show p s = _ from (key s).1, neg_neg, mul_div_cancel_left₀ _ (mul_ne_zero hq hR)]
  rw [e]
  refine ((key t).2.neg.div_const (q * R)).congr_deriv ?_
  rw [hflux]
  field_simp

/-- With the momentum `p = -qRB`, `p' = -qR ∂_tα`, the momentum on the circle obeys Newton's
equation. -/
private theorem newton_on_circle (R t : ℝ) {p : ℝ → ℝ} {w : ℝ} {u : Space}
    (hθ : HasDerivAt θ w t)
    (hpd : HasDerivAt p (-(q * R *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0))) t)
    (hpb : p t = -(q * R * orbitField α R t))
    (hu : u = ![-(R * w * sin (θ t)), R * w * cos (θ t), 0])
    (hz : fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (0, 0, 1) = 0) :
    HasDerivAt (fun s => ![p s * -sin (θ s), p s * cos (θ s), 0])
      (q • (axialElectric α t (orbitPoint R (θ t))
        + u ⨯₃ axialMagnetic α t (orbitPoint R (θ t)))) t := by
  subst hu
  obtain ⟨hEl, hBl⟩ := axialFields_eq hα t (orbitPoint R (θ t))
  have hr : (R * cos (θ t)) ^ 2 + (R * sin (θ t)) ^ 2 = R ^ 2 := by
    linear_combination R ^ 2 * sin_sq_add_cos_sq (θ t)
  have hr0 : R ^ 2 + (0 : ℝ) ^ 2 = R ^ 2 := by ring
  have hB0 := (axialFields_eq hα t ![R, 0, 0]).2
  simp only [orbitPoint, cons_val_zero, cons_val_one, cons_val, hr] at hEl hBl
  simp only [cons_val_zero, cons_val_one, cons_val, hr0] at hB0
  have hb : orbitField α R t = 2 * α t (R ^ 2) 0 + 2 * R ^ 2 *
      fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (0, 1, 0) := by
    simp [orbitField, hB0]
  have hRω : p t * w = -(q * (R * w) * orbitField α R t) := by
    linear_combination w * hpb
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (hpd.mul hθ.sin.neg).congr_deriv ?_
    simp only [orbitPoint, hEl, hBl, hz, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
      Fin.zero_eta, cons_val_zero, cons_val_one, cons_val, Pi.neg_apply]
    rw [← hb]
    linear_combination (-(cos (θ t))) * hRω
  · refine (hpd.mul hθ.cos).congr_deriv ?_
    simp only [orbitPoint, hEl, hBl, hz, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply,
      Fin.mk_one, cons_val_zero, cons_val_one, cons_val]
    rw [← hb]
    linear_combination (-(sin (θ t))) * hRω
  · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp [orbitPoint, hEl, hBl, hz, cross_apply]

/-- **Wideröe's condition suffices**: if `dB/dt = (1/2πR²) dΦ/dt` and the field has no radial
component on the circle, the charge with the momentum `p = -qRB` stays on the circle. -/
theorem betatron_sufficient (hm : 0 < m) (hR : 0 < R)
    (hz : ∀ t, fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (0, 0, 1) = 0)
    (hW : ∀ t, HasDerivAt (orbitField α R) (deriv (orbitFlux α R) t / (2 * π * R ^ 2)) t) :
    ∃ (θ : ℝ → ℝ) (v : ℝ → Space), IsRelativisticChargeMotion q m (axialElectric α)
        (axialMagnetic α) (fun t => orbitPoint R (θ t)) v ∧
      ∀ t, m * (√(1 - v t ⬝ᵥ v t))⁻¹ * (R * deriv θ t)
        = -(q * R * orbitField α R t) := by
  set D := fun t => fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, R ^ 2, 0) (1, 0, 0)
    with hD
  set p : ℝ → ℝ := fun t => -(q * R * orbitField α R t) with hp
  have hpd : ∀ t, HasDerivAt p (-(q * R * D t)) t := fun t => by
    refine ((hW t).const_mul (q * R)).neg.congr_deriv ?_
    rw [(hasDerivAt_orbitFlux hα R t).deriv]
    simp only [D]
    field_simp
  set E := fun t => √(m ^ 2 + p t ^ 2) with hE
  have hE0 : ∀ t, 0 < E t := fun t => sqrt_pos.2 (by positivity)
  have hE2 : ∀ t, E t ^ 2 = m ^ 2 + p t ^ 2 := fun t => sq_sqrt (by positivity)
  set ω := fun t => p t / (R * E t) with hω
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hpd t).continuousAt
  have hωc : Continuous ω := by
    refine hpc.div (continuous_const.mul ?_) fun t => (mul_pos hR (hE0 t)).ne'
    exact (continuous_const.add (hpc.pow 2)).sqrt
  set θ := fun t => ∫ s in (0 : ℝ)..t, ω s with hθ
  have hθd : ∀ t, HasDerivAt θ (ω t) t := fun t =>
    (hωc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set v : ℝ → Space := fun t => ![-(R * ω t * sin (θ t)), R * ω t * cos (θ t), 0] with hv
  have hsq : ∀ t, v t ⬝ᵥ v t = (p t / E t) ^ 2 := by
    intro t
    have e : R * ω t = p t / E t := by
      simp only [ω]
      field_simp
    simp only [hv, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, e]
    linear_combination (p t / E t) ^ 2 * sin_sq_add_cos_sq (θ t)
  have hsub : ∀ t, 1 - v t ⬝ᵥ v t = (m / E t) ^ 2 := by
    intro t
    have := (hE0 t).ne'
    rw [hsq]
    field_simp
    linear_combination hE2 t
  have hgamma : ∀ t, m * (√(1 - v t ⬝ᵥ v t))⁻¹ = E t := by
    intro t
    rw [hsub, sqrt_sq (div_pos hm (hE0 t)).le, inv_div, mul_div_cancel₀ _ hm.ne']
  have hmom : ∀ t, m * (√(1 - v t ⬝ᵥ v t))⁻¹ * (R * ω t) = p t := by
    intro t
    have := (hE0 t).ne'
    rw [hgamma]
    simp only [ω]
    field_simp
  refine ⟨θ, v, ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t => ?_⟩
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hθd t).cos.const_mul R).congr_deriv (by
        simp only [v, Fin.zero_eta, cons_val_zero]
        ring)
    · exact ((hθd t).sin.const_mul R).congr_deriv (by
        simp only [v, Fin.mk_one, cons_val_one, cons_val_zero]
        ring)
    · exact hasDerivAt_const t (0 : ℝ)
  · have := pow_pos (div_pos hm (hE0 t)) 2
    linarith [hsub t]
  · have hmv : (fun s => (m * (√(1 - v s ⬝ᵥ v s))⁻¹) • v s)
        = fun s => ![p s * -sin (θ s), p s * cos (θ s), 0] := by
      funext s i
      have e := hmom s
      fin_cases i
      · have c : v s 0 = -(R * ω s * sin (θ s)) := cons_val_zero _ _
        rw [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, c, cons_val_zero]
        linear_combination (-(sin (θ s))) * e
      · have c : v s 1 = R * ω s * cos (θ s) := by simp [v]
        rw [Pi.smul_apply, smul_eq_mul, Fin.mk_one, c, cons_val_one, cons_val_zero]
        linear_combination (cos (θ s)) * e
      · have c : v s 2 = 0 := by simp [v]
        simp [c]
    rw [hmv]
    exact newton_on_circle hα R t (hθd t) (hpd t) rfl rfl (hz t)
  · rw [(hθd t).deriv]
    exact hmom t

end

end PhysicsMath.Electromagnetism.ParticleBeams
