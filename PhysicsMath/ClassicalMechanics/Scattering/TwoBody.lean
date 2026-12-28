module

public import PhysicsMath.ClassicalMechanics.Kepler.TwoBody
public import PhysicsMath.ClassicalMechanics.Scattering.CrossSection

/-!
# Scattering of two bodies

Two particles with the masses `m₁`, `m₂` and the interaction energy `-k/‖x₁ - x₂‖`, `k ≠ 0`. The
relative position `x₁ - x₂` moves like one particle of the reduced mass `μ = m₁ m₂/(m₁ + m₂)`
around a fixed centre, and the centre of mass moves uniformly. Hence in the centre of mass frame
Rutherford's formula holds for the direction of the first particle with `E = μ V²/2`, where `V` is
the incoming relative speed; `E` is the energy of the two particles in that frame.

In the laboratory frame with the second particle initially at rest the centre of mass moves with
`(m₁/(m₁ + m₂)) V n`, and the deflection `θ₁` of the first particle is given by
`tan θ₁ = sin θ/(cos θ + m₁/m₂)`, where `θ` is the deflection in the centre of mass frame.

## Physical assumptions
- The principle of stationary action, `IsStationaryOn` (from `Lagrangian/Postulates.lean`).

The system itself is an input: two particles with the potential `-k/‖x₁ - x₂‖`. No screening, no
quantum mechanics (in particular no interference for identical particles), no radiation, no
relativity.

## Main results
- `isStationary_relative`: the relative motion is a motion of the reduced system
- `tendsto_deriv_fst`: the outgoing velocity of the first particle
- `rutherford_twoBody`: Rutherford's formula in the centre of mass frame
- `tan_lab_angle`: the deflection angle in the laboratory frame

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §13, §17–§19
-/

@[expose] public section

open Real MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ENNReal

namespace PhysicsMath.ClassicalMechanics.Scattering

open Newtonian Lagrangian Kepler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Two particles with the interaction energy `-k/‖x₁ - x₂‖`. -/
noncomputable abbrev coulombPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₁ m₂ k : ℝ) : Lagrangian (E × E) :=
  twoBody m₁ m₂ (fun x : E => -k / ‖x‖) {x | x ≠ 0} isOpen_ne
    (fun _ hx => (contDiffAt_neg_div_norm k hx).contDiffWithinAt)

/-- The reduced mass `m₁ m₂/(m₁ + m₂)`. -/
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

theorem reducedMass_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) : 0 < reducedMass m₁ m₂ :=
  div_pos (mul_pos h₁ h₂) (add_pos h₁ h₂)

variable {m₁ m₂ k : ℝ} {x : ℝ → E × E}

/-- The relative position of the two particles is a motion of one particle of the reduced mass
around a fixed centre. -/
theorem isStationary_relative (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hx : IsStationaryOn (coulombPair E m₁ m₂ k) univ x) :
    IsStationary (keplerLagrangian E (reducedMass m₁ m₂) k (reducedMass_pos h₁ h₂))
      (fun t => (x t).1 - (x t).2) :=
  isStationary_iff_isStationaryOn_univ.2 ((isStationaryOn_twoBody_iff h₁ h₂).1 hx).1

/-- The centre of mass of a motion of the two particles moves uniformly. -/
theorem exists_uniform_centreOfMass (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hx : IsStationaryOn (coulombPair E m₁ m₂ k) univ x) :
    ∃ R₀ U : E, ∀ t, centreOfMass m₁ m₂ x t = R₀ + t • U := by
  obtain ⟨-, hc, ha⟩ := (isStationaryOn_twoBody_iff h₁ h₂).1 hx
  obtain ⟨R₀, U, h⟩ := centreOfMass_eq isOpen_univ isPreconnected_univ hc ha
  exact ⟨R₀, U, fun t => h t trivial⟩

/-- A relative motion together with a centre of mass at rest is a motion of the two particles. -/
theorem isStationaryOn_of_relative (h₁ : 0 < m₁) (h₂ : 0 < m₂) {r : ℝ → E}
    (hr : IsStationary (keplerLagrangian E (reducedMass m₁ m₂) k (reducedMass_pos h₁ h₂)) r) :
    IsStationaryOn (coulombPair E m₁ m₂ k) univ
      (fun t => ((m₂ / (m₁ + m₂)) • r t, -(m₁ / (m₁ + m₂)) • r t)) := by
  set x : ℝ → E × E := fun t => ((m₂ / (m₁ + m₂)) • r t, -(m₁ / (m₁ + m₂)) • r t) with hx
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hrel : (fun t => (x t).1 - (x t).2) = r := by
    funext t
    simp only [hx]
    match_scalars
    field_simp
    ring
  have hcm : centreOfMass m₁ m₂ x = fun _ => 0 := by
    funext t
    simp only [centreOfMass, hx]
    match_scalars
    field_simp
    ring
  refine (isStationaryOn_twoBody_iff h₁ h₂).2 ⟨?_, ?_, fun t _ => ?_⟩
  · rw [hrel]
    exact isStationary_iff_isStationaryOn_univ.1 hr
  · rw [hcm]
    exact contDiffOn_const
  · simp [hcm]

/-- **The outgoing velocity of the first particle** of a motion whose relative position has the
incoming data `v`, `b`: the velocity `U` of the centre of mass plus `m₂/(m₁ + m₂)` times the
outgoing relative velocity. -/
theorem tendsto_deriv_fst (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hk : k ≠ 0)
    (hx : IsStationaryOn (coulombPair E m₁ m₂ k) univ x) {v b R₀ U : E} (hv : v ≠ 0) (hb : b ≠ 0)
    (hvb : ⟪v, b⟫_ℝ = 0) (hd : HasIncomingData (fun t => (x t).1 - (x t).2) v b)
    (hU : ∀ t, centreOfMass m₁ m₂ x t = R₀ + t • U) :
    Tendsto (deriv fun t => (x t).1) atTop (𝓝 (U + (m₂ / (m₁ + m₂)) •
      (‖v‖ • outDirection (‖v‖⁻¹ • v) (halfAxis (reducedMass m₁ m₂) k v) (potentialSign k) b))) :=
    by
  have hrel := isStationary_relative h₁ h₂ hx
  have hout := tendsto_deriv_atTop_of_incoming (reducedMass_pos h₁ h₂) hk hv hb hvb hrel hd
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hrd : ∀ t, HasDerivAt (fun t => (x t).1 - (x t).2)
      (deriv (fun t => (x t).1 - (x t).2) t) t := fun t =>
    (newton_kepler (isStationary_iff_isStationaryOn_univ.1 hrel) (mem_univ t)).2.1
  have hfst : ∀ t, (x t).1 = R₀ + t • U + (m₂ / (m₁ + m₂)) • ((x t).1 - (x t).2) := fun t => by
    rw [← hU]
    simp only [centreOfMass]
    match_scalars <;> field_simp
    ring
  have hder : (deriv fun t => (x t).1)
      = fun t => U + (m₂ / (m₁ + m₂)) • deriv (fun t => (x t).1 - (x t).2) t := by
    funext t
    have h := (((hasDerivAt_id t).smul_const U).const_add R₀).add
      ((hrd t).const_smul (m₂ / (m₁ + m₂)))
    rw [one_smul] at h
    exact (h.congr_of_eventuallyEq (Eventually.of_forall hfst)).deriv
  rw [hder]
  exact (hout.const_smul _).const_add U

/-- Three-dimensional Euclidean space. -/
local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- **Rutherford's formula for two bodies** in the centre of mass frame: let `out b` be the
direction of the outgoing velocity of the first particle relative to the centre of mass, for the
incoming relative velocity `V n` and the impact vector `b`. Then the cross-section is
`(κ/(4E))²/sin⁴(θ/2) dΩ` with `E = μ V²/2`. -/
theorem rutherford_twoBody {n : Space} {V : ℝ} (hn : ‖n‖ = 1) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hk : k ≠ 0) (hV : 0 < V) (out : (ℝ ∙ n)ᗮ → sphere (0 : Space) 1)
    (hout : ∀ b : (ℝ ∙ n)ᗮ, b ≠ 0 → ∀ x : ℝ → Space × Space,
      IsStationaryOn (coulombPair Space m₁ m₂ k) univ x →
      HasIncomingData (fun t => (x t).1 - (x t).2) (V • n) b →
      Tendsto (deriv fun t => (x t).1 - centreOfMass m₁ m₂ x t) atTop
        (𝓝 (((m₂ / (m₁ + m₂)) * V) • (out b : Space)))) :
    crossSection n out = (volume : Measure Space).toSphere.withDensity fun w =>
      ENNReal.ofReal ((k / (4 * (reducedMass m₁ m₂ * V ^ 2 / 2))) ^ 2
        / sin (InnerProductGeometry.angle n (w : Space) / 2) ^ 4) := by
  have hM : m₁ + m₂ ≠ 0 := (add_pos h₁ h₂).ne'
  have hμ : m₂ / (m₁ + m₂) ≠ 0 := div_ne_zero h₂.ne' hM
  refine rutherford (m := reducedMass m₁ m₂) (hm := reducedMass_pos h₁ h₂) hn
    (reducedMass_pos h₁ h₂) hk hV out fun b hb r hr hd => ?_
  set x : ℝ → Space × Space :=
    fun t => ((m₂ / (m₁ + m₂)) • r t, -(m₁ / (m₁ + m₂)) • r t) with hx
  have hrel : (fun t => (x t).1 - (x t).2) = r := by
    funext t
    simp only [hx]
    match_scalars
    field_simp
    ring
  have h := hout b hb x (isStationaryOn_of_relative h₁ h₂ hr) (by rwa [hrel])
  have hfst : (fun t => (x t).1 - centreOfMass m₁ m₂ x t)
      = fun t => (m₂ / (m₁ + m₂)) • r t := by
    funext t
    simp only [centreOfMass, hx]
    match_scalars
    field_simp
    ring
  have hrd : ∀ t, HasDerivAt r (deriv r t) t := fun t =>
    (newton_kepler (isStationary_iff_isStationaryOn_univ.1 hr) (mem_univ t)).2.1
  have hder : (deriv fun t => (m₂ / (m₁ + m₂)) • r t)
      = fun t => (m₂ / (m₁ + m₂)) • deriv r t :=
    funext fun t => ((hrd t).fun_const_smul (m₂ / (m₁ + m₂))).deriv
  rw [hfst, hder, mul_smul] at h
  have h' := h.const_smul (m₂ / (m₁ + m₂))⁻¹
  simpa only [inv_smul_smul₀ hμ] using h'

/-- **The deflection angle in the laboratory frame.** With the target at rest, the outgoing
velocity of the first particle is a positive multiple of `(m₁/m₂) n + w`, where `w` is the outgoing
direction in the centre of mass frame. With `r = m₁/m₂` and `θ` the angle between `n` and `w`, the
angle `θ₁` between `n` and this velocity satisfies `tan θ₁ = sin θ/(cos θ + r)`. -/
theorem tan_lab_angle {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n w : F}
    (hn : ‖n‖ = 1) (hw : ‖w‖ = 1) {r : ℝ} (h0 : r • n + w ≠ 0) :
    tan (InnerProductGeometry.angle n (r • n + w))
      = sin (InnerProductGeometry.angle n w) / (cos (InnerProductGeometry.angle n w) + r) := by
  have hN : 0 < ‖r • n + w‖ := norm_pos_iff.2 h0
  have hcos : cos (InnerProductGeometry.angle n w) = ⟪n, w⟫_ℝ := by
    rw [InnerProductGeometry.cos_angle, hn, hw, one_mul, div_one]
  have hcos' : cos (InnerProductGeometry.angle n (r • n + w))
      = (⟪n, w⟫_ℝ + r) / ‖r • n + w‖ := by
    rw [InnerProductGeometry.cos_angle, hn, one_mul, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  have hsq : ‖r • n + w‖ ^ 2 = r ^ 2 + 2 * r * ⟪n, w⟫_ℝ + 1 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, hn, hw, real_inner_smul_left, Real.norm_eq_abs,
      sq_abs]
    ring
  have hsin : sin (InnerProductGeometry.angle n (r • n + w))
      = sin (InnerProductGeometry.angle n w) / ‖r • n + w‖ := by
    have hs1 := InnerProductGeometry.sin_angle_nonneg n (r • n + w)
    have hs2 := div_nonneg (InnerProductGeometry.sin_angle_nonneg n w) hN.le
    rw [← sq_eq_sq₀ hs1 hs2, div_pow, sin_sq, sin_sq, hcos, hcos']
    field_simp
    rw [hsq]
    ring
  rw [tan_eq_sin_div_cos, hsin, hcos', div_div_div_cancel_right₀ hN.ne', hcos]

end PhysicsMath.ClassicalMechanics.Scattering
