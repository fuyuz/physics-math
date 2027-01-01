module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.ParticlePhysics.Axions.VacuumEnergy

/-!
# The mechanism of Peccei and Quinn and the mass of the axion

With a field `a` that enters as `θ + a/f_a`, the potential of `a` is the energy of the vacuum
`E(θ + a/f_a)`. For positive quark masses it is smallest exactly where the total angle vanishes
modulo `2π`, whatever `θ` is: the angle of the strong interaction relaxes to zero. The second
derivative there is the square of the mass of the particle of the field `a`, the **axion**:
`m_a² f_a² = m_π² f² m_u m_d/(m_u + m_d)²`, and so `m_a f_a ≤ m_π f/2`.

The axion is a **hypothetical** particle; none has been observed.

## Physical assumptions
The tree level chiral model with a heavy ninth meson of `VacuumEnergy.lean` (inputs), and a
pseudoscalar field `a` with a coupling that shifts the angle to `θ + a/f_a` and no other potential:
this **field content** is an input that describes a model. The mixing of `a` with the neutral
mesons is contained in the minimization over the phases. The potential `axionPotential` is that
of this model; the cosine potential `axionEnergy` of the dilute gas of instantons is in
`GaugeTheory/Instantons/Theta.lean`.

## Main definitions
- `axionPotential f B m fa θ a`
- `axionMassSq f B m fa`

## Main results
- `isMin_axionPotential_iff`, `exists_isMin_axionPotential`
- `deriv_deriv_axionPotential`: the second derivative at every minimum is `axionMassSq`
- `axionMassSq_mul_sq`: `m_a² f_a² = m_π² f² m_u m_d/(m_u + m_d)²`
- `axionMassSq_mul_sq_le`

## Not covered
The couplings of the axion to photons and fermions; the origin of the field `a` in a symmetry that
is broken at the scale `f_a`.

## References
- R. D. Peccei, H. R. Quinn, *CP Conservation in the Presence of Pseudoparticles*,
  Phys. Rev. Lett. **38**, 1440 (1977), doi 10.1103/PhysRevLett.38.1440
- S. Weinberg, *A New Light Boson?*, Phys. Rev. Lett. **40**, 223 (1978),
  doi 10.1103/PhysRevLett.40.223
- F. Wilczek, *Problem of Strong P and T Invariance in the Presence of Instantons*,
  Phys. Rev. Lett. **40**, 279 (1978), doi 10.1103/PhysRevLett.40.279
-/

@[expose] public section

open Real Filter PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped Topology

namespace PhysicsMath.ParticlePhysics.Axions

variable {ι : Type*} [Fintype ι] {f B fa θ a : ℝ}

/-- The potential of the axion field `a`: the energy of the vacuum at the angle `θ + a/f_a`. -/
noncomputable def axionPotential (f B : ℝ) (m : ι → ℝ) (fa θ a : ℝ) : ℝ :=
  thetaEnergy f B m (θ + a / fa)

/-- The field can cancel every angle `θ`. -/
theorem exists_total_angle (hfa : fa ≠ 0) (θ x : ℝ) : ∃ a : ℝ, θ + a / fa = x :=
  ⟨(x - θ) * fa, by rw [mul_div_cancel_right₀ _ hfa, add_sub_cancel]⟩

/-- **Peccei and Quinn**: for positive quark masses the potential of the axion is smallest exactly
where the total angle `θ + a/f_a` is a multiple of `2π`. -/
theorem isMin_axionPotential_iff [Nonempty ι] {m : ι → ℝ} (hf : f ≠ 0) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) (hfa : fa ≠ 0) (θ a : ℝ) :
    (∀ b, axionPotential f B m fa θ a ≤ axionPotential f B m fa θ b)
      ↔ ∃ k : ℤ, θ + a / fa = k * (2 * π) := by
  have hle := thetaEnergy_zero_le (f := f) hB.le fun i => (hm i).le
  rw [← thetaEnergy_eq_zero_angle_iff (m := m) hf hB hm]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_total_angle hfa θ 0
    have h1 := h b
    rw [axionPotential, axionPotential, hb] at h1
    exact le_antisymm h1 (hle _)
  · intro h b
    rw [axionPotential, axionPotential, h]
    exact hle _

/-- There is a minimum, whatever `θ` is, and at every minimum the potential has the value of the
vacuum without an angle. -/
theorem exists_isMin_axionPotential [Nonempty ι] {m : ι → ℝ} (hB : 0 ≤ B) (hm : ∀ i, 0 ≤ m i)
    (hfa : fa ≠ 0) (θ : ℝ) :
    ∃ a, θ + a / fa = 0 ∧ ∀ b, axionPotential f B m fa θ a ≤ axionPotential f B m fa θ b := by
  obtain ⟨a, ha⟩ := exists_total_angle hfa θ 0
  refine ⟨a, ha, fun b => ?_⟩
  rw [axionPotential, axionPotential, ha]
  exact thetaEnergy_zero_le hB hm _

/-! ### The mass of the axion for two flavours -/

/-- **The square of the mass of the axion**: the second derivative of its potential at the
minimum `a = 0` for `θ = 0`. -/
noncomputable def axionMassSq (f B : ℝ) (m : ι → ℝ) (fa : ℝ) : ℝ :=
  deriv (deriv (axionPotential f B m fa 0)) 0

private theorem deriv_deriv_sqrt_cos {P Q : ℝ} (h : 0 < P + Q) :
    deriv (deriv fun x => √(P + Q * cos x)) 0 = -(Q / (2 * √(P + Q))) := by
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < P + Q * cos x := by
    have hc : Continuous fun x => P + Q * cos x := by fun_prop
    exact (hc.tendsto' 0 (P + Q) (by simp)).eventually_const_lt h
  have hin : ∀ x, HasDerivAt (fun x => P + Q * cos x) (Q * -sin x) x := fun x =>
    ((hasDerivAt_cos x).const_mul Q).const_add P
  have hd : deriv (fun x => √(P + Q * cos x))
      =ᶠ[𝓝 0] fun x => Q * -sin x / (2 * √(P + Q * cos x)) :=
    hpos.mono fun x hx => ((hin x).sqrt hx.ne').deriv
  have h0 : P + Q * cos 0 = P + Q := by rw [cos_zero, mul_one]
  have hs : 2 * √(P + Q * cos 0) ≠ 0 := by
    rw [h0]
    exact mul_ne_zero two_ne_zero (sqrt_pos.2 h).ne'
  have hnum : HasDerivAt (fun x => Q * -sin x) (Q * -cos 0) 0 :=
    ((hasDerivAt_sin 0).neg).const_mul Q
  have hden := ((hin 0).sqrt (h0 ▸ h.ne')).const_mul 2
  rw [hd.deriv_eq, (hnum.fun_div hden hs).deriv]
  have h2 : √(P + Q) ≠ 0 := (sqrt_pos.2 h).ne'
  simp only [sin_zero, neg_zero, mul_zero, zero_mul, sub_zero, cos_zero]
  field_simp

private theorem deriv_deriv_thetaEnergy_two (hB : 0 ≤ B) {m : Fin 2 → ℝ} (hm : 0 < m 0 + m 1) :
    deriv (deriv (thetaEnergy f B m)) 0 = f ^ 2 * B * (m 0 * m 1 / (m 0 + m 1)) := by
  have h : thetaEnergy f B m = fun x => -(f ^ 2 * B)
      * √(m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 * cos x) := funext (thetaEnergy_two hB m)
  have hsum : m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 = (m 0 + m 1) ^ 2 := by ring
  have hpos : 0 < m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 := hsum ▸ pow_pos hm 2
  have h1 : deriv (thetaEnergy f B m) = fun x => -(f ^ 2 * B)
      * deriv (fun x => √(m 0 ^ 2 + m 1 ^ 2 + 2 * m 0 * m 1 * cos x)) x := by
    funext x
    rw [h, deriv_const_mul_field']
  rw [h1, deriv_const_mul_field']
  beta_reduce
  rw [deriv_deriv_sqrt_cos hpos, hsum, sqrt_sq hm.le]
  field_simp

/-- At every minimum of the potential the second derivative is the same, `axionMassSq`: the mass
of the axion does not depend on `θ`. -/
theorem deriv_deriv_axionPotential (m : ι → ℝ) {k : ℤ} (h : θ + a / fa = k * (2 * π)) :
    deriv (deriv (axionPotential f B m fa θ)) a = axionMassSq f B m fa := by
  have hs : axionPotential f B m fa θ = fun x => axionPotential f B m fa 0 (x - a) := by
    funext x
    have hx : θ + x / fa = 0 + (x - a) / fa + k * (2 * π) := by
      rw [← h]
      ring
    rw [axionPotential, axionPotential, hx]
    exact (thetaEnergy_periodic f B m).int_mul k _
  have hd : deriv (axionPotential f B m fa θ)
      = fun x => deriv (axionPotential f B m fa 0) (x - a) := by
    funext x
    rw [hs, deriv_comp_sub_const]
  rw [hd, deriv_comp_sub_const, sub_self, axionMassSq]

private theorem axionMassSq_eq (m : ι → ℝ) :
    axionMassSq f B m fa = fa⁻¹ ^ 2 * deriv (deriv (thetaEnergy f B m)) 0 := by
  have h : axionPotential f B m fa 0 = fun x => thetaEnergy f B m (fa⁻¹ * x) := by
    funext x
    rw [axionPotential, zero_add, div_eq_inv_mul]
  have hd : deriv (axionPotential f B m fa 0)
      = fun x => fa⁻¹ * deriv (thetaEnergy f B m) (fa⁻¹ * x) := by
    funext x
    rw [h, deriv_comp_mul_left, smul_eq_mul]
  rw [axionMassSq, hd, deriv_const_mul_field']
  beta_reduce
  rw [deriv_comp_mul_left, mul_zero, smul_eq_mul]
  ring

/-- **The mass of the axion**: `m_a² f_a² = m_π² f² m_u m_d/(m_u + m_d)²`, with
`m_π² = B (m_u + m_d)`. -/
theorem axionMassSq_mul_sq (hB : 0 ≤ B) (hfa : fa ≠ 0) {m : Fin 3 → ℝ} (hm : 0 < m 0 + m 1) :
    axionMassSq f B ![m 0, m 1] fa * fa ^ 2
      = mesonMassSq B m 0 1 * f ^ 2 * (m 0 * m 1 / (m 0 + m 1) ^ 2) := by
  rw [axionMassSq_eq, deriv_deriv_thetaEnergy_two hB (by simpa using hm), mesonMassSq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp

/-- `m_a f_a ≤ m_π f/2`. -/
theorem axionMassSq_mul_sq_le (hB : 0 ≤ B) (hfa : fa ≠ 0) {m : Fin 3 → ℝ} (hm : 0 < m 0 + m 1) :
    axionMassSq f B ![m 0, m 1] fa * fa ^ 2 ≤ mesonMassSq B m 0 1 * f ^ 2 / 4 := by
  rw [axionMassSq_mul_sq hB hfa hm, div_eq_mul_inv _ (4 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hB hm.le) (sq_nonneg f))
  rw [div_le_iff₀ (pow_pos hm 2)]
  linarith [sq_nonneg (m 0 - m 1)]

end PhysicsMath.ParticlePhysics.Axions
