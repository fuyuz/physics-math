module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.AtomicPhysics.LaserCooling.Doppler
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FluctuationDissipation

/-!
# The Doppler limit of laser cooling

Near rest the force of two opposite beams is a friction `-α p/m` with `α = -F'(0)`, and the
momentum diffuses with the coefficient `D = ħ²k²(R₊ + R₋)` at `v = 0`. The mean square of the
momentum then obeys `d⟨p²⟩/dt = -2(α/m)⟨p²⟩ + 2D`, and every solution tends to `mD/α`. The
temperature `T = ⟨p²⟩/m` of this state (with `k_B = 1`) is

`T = D/α = (ħΓ/4) (x + 1/x)`, `x = 2|Δ|/Γ`.

So `T ≥ ħΓ/2`, with equality exactly for `Δ = -Γ/2`: **the Doppler limit**. It does not depend on
the wave number, the mass or the strength of the light. The same temperature is the one at which
the Maxwell distribution is stationary for a Brownian particle with the friction `α` and the noise
`√(2D)` (`BrownianMotion/FluctuationDissipation.lean`).

## Physical assumptions
- Those of `Doppler.lean`.
- Linearization around rest: the friction is `α p/m` and the diffusion coefficient is that of
  `v = 0` (approximations, for `kv ≪ Γ`).
- For the connection with Brownian motion, the many small jumps are replaced by a white noise (an
  approximation, for `ħk ≪ √(mT)`).

## Not covered
Cooling below the Doppler limit with several ground states (Lett et al. observed it; see
`DarkState.lean` for one mechanism), the motion in three dimensions, the recoil limit.

## Main definitions
- `friction`, `diffusion`, `IsMeanSquare`, `cooledParticle`

## Main results
- `diffusion_div_friction`: `D/α = (ħΓ/4)(x + 1/x)`
- `IsMeanSquare.tendsto`: every solution tends to `mD/α`
- `doppler_limit_le`, `doppler_limit_eq_iff`: **the Doppler limit**
- `maxwell_stationary_cooled_iff`: the temperature of the Brownian particle

## References
- D. J. Wineland, W. M. Itano, *Laser cooling of atoms*, Phys. Rev. A **20**, 1521 (1979)
- P. D. Lett et al., *Observation of Atoms Laser Cooled below the Doppler Limit*, Phys. Rev. Lett.
  **61**, 169 (1988) (not covered)
-/

@[expose] public section

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace PhysicsMath.AtomicPhysics.LaserCooling

open StatisticalMechanics.BrownianMotion

variable {ħ k Γ s Δ m α D : ℝ}

/-- The **friction coefficient** `α = -F'(0)` with respect to the velocity, for two weak beams. -/
noncomputable def friction (ħ k Γ s Δ : ℝ) : ℝ :=
  -(8 * ħ * k ^ 2 * s * Δ / (Γ * (1 + 4 * Δ ^ 2 / Γ ^ 2) ^ 2))

theorem hasDerivAt_molassesForce_zero_friction (hΓ : 0 < Γ) :
    HasDerivAt (molassesForce ħ k Γ s Δ) (-friction ħ k Γ s Δ) 0 := by
  unfold friction
  rw [neg_neg]
  exact hasDerivAt_molassesForce_zero hΓ

/-- The **momentum diffusion coefficient** of an atom at rest in the two beams. -/
noncomputable def diffusion (ħ k Γ s Δ : ℝ) : ℝ :=
  ħ ^ 2 * k ^ 2 * (absorptionRate Γ s Δ + absorptionRate Γ s Δ)

theorem friction_pos (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0) :
    0 < friction ħ k Γ s Δ := by
  unfold friction
  rw [neg_pos]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hΔ) (by positivity)

theorem diffusion_pos (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ) (hs : 0 < s) :
    0 < diffusion ħ k Γ s Δ := by
  have := absorptionRate_pos (Δ := Δ) hΓ hs
  unfold diffusion
  positivity

/-- **The temperature**: `D/α = (ħΓ/4)(x + 1/x)` with `x = -2Δ/Γ`. -/
theorem diffusion_div_friction (hħ : ħ ≠ 0) (hk : k ≠ 0) (hΓ : 0 < Γ) (hs : s ≠ 0)
    (hΔ : Δ ≠ 0) :
    diffusion ħ k Γ s Δ / friction ħ k Γ s Δ
      = ħ * Γ / 4 * (-(2 * Δ) / Γ + (-(2 * Δ) / Γ)⁻¹) := by
  have h0 := hΓ.ne'
  have h1 : Γ ^ 2 + 4 * Δ ^ 2 ≠ 0 := by positivity
  unfold diffusion friction absorptionRate
  field_simp
  ring

/-- The equation `d⟨p²⟩/dt = -2(α/m)⟨p²⟩ + 2D` of the mean square of the momentum of a particle of
mass `m` with the friction `α p/m` and the diffusion coefficient `D`. -/
def IsMeanSquare (α D m : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (-(2 * (α / m)) * f t + 2 * D) (Ici 0) t

theorem isMeanSquare_const (hα : α ≠ 0) (hm : m ≠ 0) :
    IsMeanSquare α D m fun _ => m * D / α := by
  intro t _
  refine (hasDerivWithinAt_const t (Ici (0 : ℝ)) _).congr_deriv ?_
  field_simp
  ring

/-- The distance from the stationary value decays exponentially. -/
theorem IsMeanSquare.eq_exp {f : ℝ → ℝ} (h : IsMeanSquare α D m f) (hα : α ≠ 0) (hm : m ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    f t = m * D / α + (f 0 - m * D / α) * exp (-(2 * (α / m)) * t) := by
  set r := 2 * (α / m) with hr
  set c := m * D / α with hc
  set g : ℝ → ℝ := fun u => (f u - c) * exp (r * u) with hg
  have hrc : r * c = 2 * D := by
    rw [hr, hc]
    field_simp
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) u := by
    intro u hu
    have he : HasDerivWithinAt (fun u => exp (r * u)) (exp (r * u) * r) (Ici 0) u := by
      simpa using ((hasDerivAt_id u).const_mul r).exp.hasDerivWithinAt
    refine (((h u hu).sub_const c).mul he).congr_deriv ?_
    rw [← hr]
    linear_combination -(exp (r * u)) * hrc
  have h0 : g t = g 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun u hu => ((hd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩
  simp only [hg, mul_zero, exp_zero, mul_one] at h0
  rw [← h0, neg_mul, exp_neg]
  have := (exp_pos (r * t)).ne'
  field_simp
  ring

/-- **Every solution tends to `mD/α`**, so that `⟨p²⟩/m` tends to the temperature `D/α`. -/
theorem IsMeanSquare.tendsto {f : ℝ → ℝ} (h : IsMeanSquare α D m f) (hα : 0 < α) (hm : 0 < m) :
    Tendsto (fun t => f t / m) atTop (𝓝 (D / α)) := by
  have hr : 0 < 2 * (α / m) := by positivity
  have he : Tendsto (fun t => exp (-(2 * (α / m)) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr))
  have h1 := ((he.const_mul (f 0 - m * D / α)).const_add (m * D / α)).div_const m
  have e : (m * D / α + (f 0 - m * D / α) * 0) / m = D / α := by
    have := hm.ne'
    field_simp
    ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.eq_exp hα.ne' hm.ne' ht]

private theorem two_le_add_inv {x : ℝ} (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
  have e : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have : 0 ≤ (x - 1) ^ 2 / x := by positivity
  linarith

/-- **The Doppler limit**: the temperature is at least `ħΓ/2`. -/
theorem doppler_limit_le (hħ : 0 < ħ) (hk : k ≠ 0) (hΓ : 0 < Γ) (hs : s ≠ 0) (hΔ : Δ < 0) :
    ħ * Γ / 2 ≤ diffusion ħ k Γ s Δ / friction ħ k Γ s Δ := by
  rw [diffusion_div_friction hħ.ne' hk hΓ hs hΔ.ne]
  have hx : 0 < -(2 * Δ) / Γ := div_pos (by linarith) hΓ
  have := mul_le_mul_of_nonneg_left (two_le_add_inv hx)
    (show 0 ≤ ħ * Γ / 4 by positivity)
  linarith

/-- The limit `ħΓ/2` is reached exactly for the detuning `Δ = -Γ/2`. -/
theorem doppler_limit_eq_iff (hħ : 0 < ħ) (hk : k ≠ 0) (hΓ : 0 < Γ) (hs : s ≠ 0) (hΔ : Δ < 0) :
    diffusion ħ k Γ s Δ / friction ħ k Γ s Δ = ħ * Γ / 2 ↔ Δ = -(Γ / 2) := by
  rw [diffusion_div_friction hħ.ne' hk hΓ hs hΔ.ne]
  set x := -(2 * Δ) / Γ with hx
  have hx0 : 0 < x := div_pos (by linarith) hΓ
  have h1 : ħ * Γ / 4 * (x + x⁻¹) = ħ * Γ / 2 ↔ (x - 1) ^ 2 = 0 := by
    have e : ħ * Γ / 4 * (x + x⁻¹) - ħ * Γ / 2 = ħ * Γ / (4 * x) * (x - 1) ^ 2 := by
      field_simp
      ring
    have h0 : ħ * Γ / (4 * x) ≠ 0 := (div_pos (mul_pos hħ hΓ) (by positivity)).ne'
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right h0]
  rw [h1, sq_eq_zero_iff, sub_eq_zero, hx, div_eq_one_iff_eq hΓ.ne']
  constructor <;> intro h <;> linarith

/-! ### The atom as a Brownian particle -/

/-- The atom of mass `m` in the two beams as a Brownian particle: the friction coefficient `α` and
a random force of strength `√(2D)`. -/
noncomputable def cooledParticle (ħ k Γ s Δ m : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < k)
    (hΓ : 0 < Γ) (hs : 0 < s) (hΔ : Δ < 0) : Particle where
  mass := m
  friction := friction ħ k Γ s Δ
  noise := √(2 * diffusion ħ k Γ s Δ)
  mass_pos := hm
  friction_pos := friction_pos hħ hk hΓ hs hΔ

/-- **The stationary temperature**: the Maxwell distribution at temperature `T` is kept exactly if
`T = D/α`. -/
theorem maxwell_stationary_cooled_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (E : Ensemble P) {T : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hħ : 0 < ħ) (hk : 0 < k) (hΓ : 0 < Γ)
    (hs : 0 < s) (hΔ : Δ < 0) (h₀ : HasLaw E.initialVelocity (maxwell T m) P) :
    (∀ t, 0 ≤ t → HasLaw (E.velocity (cooledParticle ħ k Γ s Δ m hm hħ hk hΓ hs hΔ) 0 t)
        (maxwell T m) P)
      ↔ T = diffusion ħ k Γ s Δ / friction ħ k Γ s Δ := by
  set S := cooledParticle ħ k Γ s Δ m hm hħ hk hΓ hs hΔ with hS
  have hα := friction_pos hħ hk hΓ hs hΔ
  have hn : S.noise ^ 2 = 2 * diffusion ħ k Γ s Δ :=
    sq_sqrt (mul_nonneg zero_le_two (diffusion_pos (Δ := Δ) hħ hk hΓ hs).le)
  have hf : S.friction = friction ħ k Γ s Δ := by rw [hS, cooledParticle]
  have hmS : S.mass = m := by rw [hS, cooledParticle]
  have h := E.maxwell_stationary_iff S hT (by rwa [hmS])
  rw [hmS, hn, hf] at h
  rw [h, eq_div_iff hα.ne']
  constructor <;> intro h <;> linarith

end PhysicsMath.AtomicPhysics.LaserCooling
