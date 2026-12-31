module

public import PhysicsMath.Electromagnetism.MovingCharge.UniformMotion
public import PhysicsMath.Mathematics.AlgebraicCosineTransform

/-!
# The push that a fast charge gives in passing, and the loss of energy in matter

A charge `q` moves with the speed `β` along the direction `n` past a point at the distance `b`
from its path. The time integral of the electric field there is `(q/2πbβ) e`, across the path,
without the Lorentz factor `γ`: the field is stronger by `γ` and lasts shorter by `1/γ`. The part
along the path integrates to zero. A free electron that is at rest at this point gets the energy
`q²qₑ²/(8π² mₑ b² β²)`, and so the charge loses in a gas of electrons with the density `N` the
energy `(q²qₑ²N/4π mₑ β²) ln(b₂/b₁)` per length from the collisions at distances between `b₁` and
`b₂` (Bohr): a slower particle loses more.

## Physical assumptions
The field of a charge in uniform motion (`MovingCharge/UniformMotion.lean`), a solution of
Maxwell's equations; Newton's law for the electron. Approximations that describe the collision:
the path of the charge is not changed, and the electron does not move during the passage (so that
the magnetic force vanishes) and is free, without the binding to its atom. The distances `b₁`,
`b₂` outside which these approximations fail are not derived here. Heaviside–Lorentz units with
`c = 1`.

## Main definitions
- `passingField`: the field at the distance `b`
- `collisionEnergy`: the energy of the electron after the passage

## Main results
- `passingField_eq`
- `integral_passingField`: **the time integral is `(q/2πbβ) e`**
- `tendsto_momentum_passing`: the momentum of an electron that is held at the point
- `collisionEnergy_eq`, `energyLoss_eq`: **Bohr's formula**

## References
- N. Bohr, *On the theory of the decrease of velocity of moving electrified particles on passing
  through matter*, Philos. Mag. **25**, 10 (1913)
-/

@[expose] public section

open MeasureTheory Filter Matrix Real Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation PhysicsMath.Electromagnetism.MovingCharge
open PhysicsMath.Relativity.Dynamics
open scoped Topology

namespace PhysicsMath.Electromagnetism.EquivalentPhotons

/-- The electric field at the point `b e` of a charge `q` that moves with the velocity `β n`
through the origin at `t = 0`. -/
noncomputable def passingField (q β b : ℝ) (n e : Space) (t : ℝ) : Space :=
  electricField (movingPotential q fun s : ℝ => s • (β • n)) (Fin.cons t (b • e))

/-- The data of a passage: a speed below that of light, a positive distance, and unit vectors `n`
along the path and `e` from the path to the point of observation. -/
structure IsPassage (β b : ℝ) (n e : Space) : Prop where
  /-- The charge moves. -/
  speed_pos : 0 < β
  /-- Slower than light. -/
  speed_lt : β < 1
  /-- The point is not on the path. -/
  dist_pos : 0 < b
  /-- `n` is a unit vector. -/
  unit_n : n ⬝ᵥ n = 1
  /-- `e` is a unit vector. -/
  unit_e : e ⬝ᵥ e = 1
  /-- `e` is perpendicular to the path. -/
  orth : n ⬝ᵥ e = 0

/-- A passage exists. -/
theorem exists_isPassage : ∃ n e : Space, IsPassage (1 / 2) 1 n e :=
  ⟨![1, 0, 0], ![0, 1, 0], by norm_num, by norm_num, one_pos, by simp [dotProduct,
    Fin.sum_univ_three], by simp [dotProduct, Fin.sum_univ_three], by
    simp [dotProduct, Fin.sum_univ_three]⟩

/-- The Lorentz factor `(1 - β²)^(-1/2)`. -/
noncomputable def lorentzFactor (β : ℝ) : ℝ := (√(1 - β ^ 2))⁻¹

theorem lorentzFactor_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : 0 < lorentzFactor β := by
  have := pow_lt_one₀ h0.le h1 two_ne_zero
  exact inv_pos.2 (sqrt_pos.2 (by linarith))

variable {q β b : ℝ} {n e : Space}

/-- **The field during the passage**:
`E = (q/4π) γ (b e - β t n)/(b² + γ²β²t²)^(3/2)`, written with `w(u) = (1 + u²)^(-3/2)`. -/
theorem passingField_eq (h : IsPassage β b n e) (t : ℝ) :
    passingField q β b n e t
      = (q * lorentzFactor β / (4 * π * b ^ 2)
          * algebraicWeight (lorentzFactor β * β / b * t)) • (e - (β * t / b) • n) := by
  have hβ := h.speed_pos
  have hb := h.dist_pos
  have hμ : 0 < 1 - β ^ 2 := by
    have := pow_lt_one₀ hβ.le h.speed_lt two_ne_zero
    linarith
  have hvv : (β • n) ⬝ᵥ (β • n) = β ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, h.unit_n, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have hv : radius (β • n) < 1 := by
    rw [radius, radiusSq_eq_dotProduct, hvv, sqrt_sq hβ.le]
    exact h.speed_lt
  set x : FourVector := Fin.cons t (b • e) with hx
  have hX : presentSeparation (β • n) x = b • e - t • (β • n) := by
    rw [presentSeparation]
    congr 1
  set X := b • e - t • (β • n) with hXd
  have hne : e ⬝ᵥ n = 0 := by rw [dotProduct_comm, h.orth]
  have hXX : X ⬝ᵥ X = b ^ 2 + β ^ 2 * t ^ 2 := by
    simp only [hXd, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      h.unit_e, h.unit_n, h.orth, hne, smul_eq_mul]
    ring
  have hvX : (β • n) ⬝ᵥ X = -(β ^ 2 * t) := by
    simp only [hXd, dotProduct_sub, smul_dotProduct, dotProduct_smul, h.unit_n, h.orth,
      smul_eq_mul]
    ring
  have hX0 : X ≠ 0 := fun h0 => by
    rw [h0, zero_dotProduct] at hXX
    have := pow_pos hb 2
    have := mul_nonneg (sq_nonneg β) (sq_nonneg t)
    linarith
  have hγ : gamma 1 (WithLp.toLp 2 (β • n)) = lorentzFactor β := by
    have h2 : ‖WithLp.toLp 2 (β • n)‖ ^ 2 = β ^ 2 := by
      rw [← radius_eq_norm, radius_sq, radiusSq_eq_dotProduct, hvv]
    rw [gamma_eq, h2, one_pow, div_one, one_div, lorentzFactor]
  have hγ2 : lorentzFactor β ^ 2 * (1 - β ^ 2) = 1 := by
    rw [lorentzFactor, inv_pow, sq_sqrt hμ.le, inv_mul_cancel₀ hμ.ne']
  set γ := lorentzFactor β with hγd
  have hS : √(X ⬝ᵥ X + γ ^ 2 * ((β • n) ⬝ᵥ X) ^ 2)
      = b * √(1 + (γ * β / b * t) ^ 2) := by
    have h2 : X ⬝ᵥ X + γ ^ 2 * ((β • n) ⬝ᵥ X) ^ 2
        = b ^ 2 * (1 + (γ * β / b * t) ^ 2) := by
      rw [hXX, hvX]
      have := hb.ne'
      field_simp
      linear_combination (-(β ^ 2 * t ^ 2)) * hγ2
    rw [h2, sqrt_mul (sq_nonneg _), sqrt_sq hb.le]
  have hXe : X = b • (e - (β * t / b) • n) := by
    rw [hXd, smul_sub, smul_smul, smul_smul]
    congr 2
    have := hb.ne'
    field_simp
  rw [passingField, ← hx, electricField_uniform hv (by rw [hX]; exact hX0), hX, hγ, hS]
  conv_lhs => arg 2; rw [hXe]
  rw [smul_smul, algebraicWeight]
  congr 1
  have h3 : √(1 + (γ * β / b * t) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have := hb.ne'
  have := pi_ne_zero
  field_simp

private theorem passingRate_pos (h : IsPassage β b n e) : 0 < lorentzFactor β * β / b :=
  div_pos (mul_pos (lorentzFactor_pos h.speed_pos h.speed_lt) h.speed_pos) h.dist_pos

/-- The component across the path. -/
theorem dotProduct_passingField (h : IsPassage β b n e) (t : ℝ) :
    e ⬝ᵥ passingField q β b n e t
      = q * lorentzFactor β / (4 * π * b ^ 2)
          * algebraicWeight (lorentzFactor β * β / b * t) := by
  rw [passingField_eq h, dotProduct_smul, dotProduct_sub, dotProduct_smul, h.unit_e,
    dotProduct_comm e n, h.orth, smul_zero, sub_zero, smul_eq_mul, mul_one]

/-- The field is integrable over the time of the passage. -/
theorem integrable_passingField (h : IsPassage β b n e) :
    Integrable (passingField q β b n e) := by
  have hc := (passingRate_pos h).ne'
  have h1 := integrable_algebraicWeight.comp_mul_left' hc
  have h2 := integrable_mul_algebraicWeight.comp_mul_left' hc
  have h3 := (h1.smul_const ((q * lorentzFactor β / (4 * π * b ^ 2)) • e)).sub
    (h2.smul_const ((q * lorentzFactor β / (4 * π * b ^ 2) * (β / b)
      / (lorentzFactor β * β / b)) • n))
  refine h3.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply, passingField_eq h]
  have := h.speed_pos.ne'
  have := h.dist_pos.ne'
  have := (lorentzFactor_pos h.speed_pos h.speed_lt).ne'
  match_scalars <;> field_simp

/-- **The time integral of the field of a passing charge** is `(q/2πbβ) e`: across the path,
independent of the Lorentz factor. -/
theorem integral_passingField (h : IsPassage β b n e) :
    ∫ t, passingField q β b n e t = (q / (2 * π * b * β)) • e := by
  have hc := passingRate_pos h
  set c := lorentzFactor β * β / b with hcd
  set A := q * lorentzFactor β / (4 * π * b ^ 2) with hA
  have h1 := integrable_algebraicWeight.comp_mul_left' hc.ne'
  have h2 := integrable_mul_algebraicWeight.comp_mul_left' hc.ne'
  have e1 : ∫ t, algebraicWeight (c * t) = 2 / c := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 hc), smul_eq_mul]
    have h3 : ∫ u, algebraicWeight u = 2 := by
      have h4 := integral_cexp_mul_algebraicWeight 0
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        algebraicCosine_zero, Complex.ofReal_one, mul_one] at h4
      rw [integral_complex_ofReal] at h4
      exact_mod_cast h4
    rw [h3]
    ring
  have e2 : ∫ t, c * t * algebraicWeight (c * t) = 0 := by
    rw [Measure.integral_comp_mul_left (fun u => u * algebraicWeight u),
      integral_mul_algebraicWeight, smul_zero]
  have h3 : ∀ t, passingField q β b n e t
      = algebraicWeight (c * t) • (A • e)
        - (c * t * algebraicWeight (c * t)) • ((A * (β / b) / c) • n) := by
    intro t
    rw [passingField_eq h, ← hcd, ← hA]
    have := h.dist_pos.ne'
    have := hc.ne'
    match_scalars <;> field_simp
  simp only [h3]
  rw [integral_sub (h1.smul_const _) (h2.smul_const _), integral_smul_const, integral_smul_const,
    e1, e2, zero_smul, sub_zero, smul_smul]
  congr 1
  rw [hA, hcd]
  have := h.speed_pos.ne'
  have := h.dist_pos.ne'
  have := (lorentzFactor_pos h.speed_pos h.speed_lt).ne'
  have := pi_ne_zero
  field_simp
  ring

/-- The part of the field along the path has the time integral zero. -/
theorem integral_dotProduct_passingField_path (h : IsPassage β b n e) :
    ∫ t, n ⬝ᵥ passingField q β b n e t = 0 := by
  have h1 : ∫ t, n ⬝ᵥ passingField q β b n e t
      = n ⬝ᵥ ∫ t, passingField q β b n e t := by
    have h2 := (LinearMap.toContinuousLinearMap
      (dotProductBilin ℝ ℝ n : Space →ₗ[ℝ] ℝ)).integral_comp_comm
      (integrable_passingField (q := q) h)
    simpa using h2
  rw [h1, integral_passingField h, dotProduct_smul, h.orth, smul_zero]

/-- **The momentum of an electron held at the point** `b e`: if `p' = qₑ E`, the momentum changes
during the whole passage by `(qₑ q/2πbβ) e`. -/
theorem tendsto_momentum_passing (h : IsPassage β b n e) {qe : ℝ} {p : ℝ → Space}
    (hp : ∀ t, HasDerivAt p (qe • passingField q β b n e t) t) :
    Tendsto (fun T => p T - p (-T)) atTop (𝓝 ((qe * q / (2 * π * b * β)) • e)) := by
  have hi := (integrable_passingField (q := q) h).smul qe
  have h1 := intervalIntegral_tendsto_integral (μ := volume) hi tendsto_neg_atTop_atBot
    tendsto_id
  have h2 : ∫ t, (qe • passingField q β b n e) t = (qe * q / (2 * π * b * β)) • e := by
    simp only [Pi.smul_apply]
    rw [integral_smul, integral_passingField h, smul_smul]
    congr 1
    ring
  rw [h2] at h1
  refine h1.congr fun T => ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp t) hi.intervalIntegrable

/-- The kinetic energy that a free electron of charge `qₑ` and mass `mₑ`, at rest, gets from the
momentum transferred in the passage. -/
noncomputable def collisionEnergy (q qe me β b : ℝ) (n e : Space) : ℝ :=
  ((qe • ∫ t, passingField q β b n e t) ⬝ᵥ (qe • ∫ t, passingField q β b n e t)) / (2 * me)

/-- **The energy of the electron** is `q²qₑ²/(8π² mₑ b² β²)`. -/
theorem collisionEnergy_eq (h : IsPassage β b n e) (qe me : ℝ) :
    collisionEnergy q qe me β b n e = q ^ 2 * qe ^ 2 / (8 * π ^ 2 * me * b ^ 2 * β ^ 2) := by
  rw [collisionEnergy, integral_passingField h]
  simp only [smul_dotProduct, dotProduct_smul, h.unit_e, smul_eq_mul]
  have := h.speed_pos.ne'
  have := h.dist_pos.ne'
  have := pi_ne_zero
  field_simp
  ring

/-- **Bohr's formula**: the energy that the charge loses per length to the electrons of density
`N` at distances between `b₁` and `b₂` from its path is
`(q²qₑ²N/4π mₑ β²) ln(b₂/b₁)`. -/
theorem energyLoss_eq (hβ0 : 0 < β) (hβ1 : β < 1) (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1)
    (hne : n ⬝ᵥ e = 0) (qe me N : ℝ) {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h2 : 0 < b₂) :
    ∫ b in b₁..b₂, N * (2 * π * b) * collisionEnergy q qe me β b n e
      = q ^ 2 * qe ^ 2 * N / (4 * π * me * β ^ 2) * log (b₂ / b₁) := by
  rw [← integral_inv_of_pos h1 h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun b hb => ?_
  have hb0 : 0 < b := lt_of_lt_of_le (lt_min h1 h2) hb.1
  rw [collisionEnergy_eq ⟨hβ0, hβ1, hb0, hn, he, hne⟩]
  have := hβ0.ne'
  have := hb0.ne'
  have := pi_ne_zero
  field_simp
  ring

end PhysicsMath.Electromagnetism.EquivalentPhotons
