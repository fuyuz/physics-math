module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Mechanics
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Temperature
public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody

/-!
# The evaporation of a black hole

A black body with the area of the horizon and the Hawking temperature radiates the power
`P = (c/4) a T⁴ A` (Stefan–Boltzmann, `a = π²/(15 ħ³ c³)`, `k_B = 1`). For the Schwarzschild black
hole `P = ħ c⁶/(15360 π G² M²)`. If this energy is taken from `M c²`, then `M³` decreases linearly
in the time, and the black hole lives for `5120 π G² M³/(ħ c⁴)`.

## Physical assumptions
- The black hole radiates like a black body with the area of its horizon and the Hawking
  temperature, and the energy is taken from `M c²`. This is an input: the factors that describe the
  scattering by the gravitational field are left out, and only the photons are counted.
- The temperature of a black hole is the Hawking temperature, `hawkingTemperature`.

## Main definitions
- `evaporationPower`, `Evaporates`, `evaporationTime`, `evaporationMass`

## Main results
- `evaporationPower_eq`
- `Evaporates.cube_mass`: `M³` decreases linearly
- `Evaporates.lt_evaporationTime`
- `evaporates_evaporationMass`, `tendsto_evaporationMass`: the solution, which reaches zero mass at
  the time `5120 π G² M³/(ħ c⁴)`

## Not covered
The end of the evaporation, where the approximation breaks down, and the other kinds of particles.

## References
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43, 199 (1975)
-/

@[expose] public section

open scoped Topology
open Filter Set PhysicsMath.StatisticalMechanics.IdealGases

namespace PhysicsMath.Relativity.BlackHoles

/-- The power radiated by a black body with the area of the horizon of a Schwarzschild black hole of
mass `M`, at its Hawking temperature: `(c/4) a T⁴ A` with `r_s = 2 G M / c²`. -/
noncomputable def evaporationPower (ħ c G M : ℝ) : ℝ :=
  c / 4 * radiationConstant ħ c
    * hawkingTemperature ħ c (surfaceGravity (2 * G * M / c ^ 2) 0) ^ 4
    * horizonArea (2 * G * M / c ^ 2)

/-- `P = ħ c⁶/(15360 π G² M²)`. -/
theorem evaporationPower_eq (ħ c G M : ℝ) :
    evaporationPower ħ c G M = ħ * c ^ 6 / (15360 * Real.pi * G ^ 2 * M ^ 2) := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp [evaporationPower, radiationConstant]
  rcases eq_or_ne c 0 with rfl | hc
  · simp [evaporationPower]
  rcases eq_or_ne G 0 with rfl | hG
  · simp [evaporationPower, horizonArea]
  rcases eq_or_ne M 0 with rfl | hM
  · simp [evaporationPower, horizonArea]
  have := Real.pi_ne_zero
  rw [evaporationPower, hawkingTemperature_schwarzschild, radiationConstant, horizonArea]
  field_simp
  ring

/-- The mass `M(t)` of a black hole **evaporates** on the set of times `s`: it is positive, and
`d(M c²)/dt = -P(M)`. -/
def Evaporates (ħ c G : ℝ) (M : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < M t ∧ HasDerivAt (fun t => M t * c ^ 2) (-evaporationPower ħ c G (M t)) t

/-- The time `5120 π G² M³/(ħ c⁴)` that a black hole of mass `M` needs to evaporate. -/
noncomputable def evaporationTime (ħ c G M : ℝ) : ℝ :=
  5120 * Real.pi * G ^ 2 * M ^ 3 / (ħ * c ^ 4)

/-- The mass as a function of the time, `(M₀³ - ħ c⁴ t/(5120 π G²))^(1/3)`. -/
noncomputable def evaporationMass (ħ c G M₀ t : ℝ) : ℝ :=
  (M₀ ^ 3 - ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) * t) ^ (1 / 3 : ℝ)

variable {ħ c G M₀ t : ℝ} {M : ℝ → ℝ}

/-- **The cube of the mass decreases linearly**: `M(t)³ = M(0)³ - ħ c⁴ t/(5120 π G²)`. -/
theorem Evaporates.cube_mass (hc : c ≠ 0) (ht : 0 ≤ t)
    (h : Evaporates ħ c G M (Icc 0 t)) :
    M t ^ 3 = M 0 ^ 3 - ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) * t := by
  set q := ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) with hq
  have hd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => M s ^ 3 + q * s) 0 s := fun s hs => by
    obtain ⟨hM, hE⟩ := h s hs
    have hM' : HasDerivAt M (-evaporationPower ħ c G (M s) / c ^ 2) s := by
      refine (hE.div_const (c ^ 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      exact (mul_div_cancel_right₀ (M u) (pow_ne_zero 2 hc)).symm
    refine ((hM'.fun_pow 3).add ((hasDerivAt_id s).const_mul q)).congr_deriv ?_
    rw [evaporationPower_eq, hq]
    rcases eq_or_ne G 0 with rfl | hG
    · simp
    have := Real.pi_ne_zero
    have := hM.ne'
    push_cast
    field_simp
    ring
  have h0 := constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.2 ht)
  simp only [mul_zero, add_zero] at h0
  linear_combination h0

/-- **A black hole does not live longer than `5120 π G² M³/(ħ c⁴)`.** -/
theorem Evaporates.lt_evaporationTime (hħ : 0 < ħ) (hc : 0 < c) (hG : G ≠ 0) (ht : 0 ≤ t)
    (h : Evaporates ħ c G M (Icc 0 t)) : t < evaporationTime ħ c G (M 0) := by
  have h1 := h.cube_mass hc.ne' ht
  have h2 := pow_pos (h t (right_mem_Icc.2 ht)).1 3
  rw [h1, sub_pos] at h2
  have hπ := Real.pi_pos
  have hG2 : 0 < G ^ 2 := by positivity
  rw [evaporationTime, lt_div_iff₀ (mul_pos hħ (pow_pos hc 4))]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h2
  linear_combination h2

private theorem base_pos (hħ : 0 < ħ) (hc : 0 < c) (hG : G ≠ 0)
    (ht : t < evaporationTime ħ c G M₀) :
    0 < M₀ ^ 3 - ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) * t := by
  have hπ := Real.pi_pos
  have hG2 : 0 < G ^ 2 := by positivity
  rw [evaporationTime, lt_div_iff₀ (mul_pos hħ (pow_pos hc 4))] at ht
  rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linear_combination ht

/-- At the time `0` the mass is `M₀`. -/
theorem evaporationMass_zero (hM : 0 ≤ M₀) : evaporationMass ħ c G M₀ 0 = M₀ := by
  rw [evaporationMass, mul_zero, sub_zero, one_div]
  exact_mod_cast Real.pow_rpow_inv_natCast hM three_ne_zero

/-- **The evaporating black hole exists**: `M(t) = (M₀³ - ħ c⁴ t/(5120 π G²))^(1/3)` solves the
equation up to the time `5120 π G² M₀³/(ħ c⁴)`. -/
theorem evaporates_evaporationMass (hħ : 0 < ħ) (hc : 0 < c) (hG : G ≠ 0) (M₀ : ℝ) :
    Evaporates ħ c G (evaporationMass ħ c G M₀) (Iio (evaporationTime ħ c G M₀)) := by
  intro t ht
  set q := ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) with hq
  have hb : 0 < M₀ ^ 3 - q * t := base_pos hħ hc hG ht
  have hM : 0 < evaporationMass ħ c G M₀ t := Real.rpow_pos_of_pos hb _
  refine ⟨hM, ?_⟩
  have h3 : evaporationMass ħ c G M₀ t ^ 3 = M₀ ^ 3 - q * t := by
    rw [evaporationMass, one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow hb.le three_ne_zero
  have hd := ((((hasDerivAt_id t).const_mul q).const_sub (M₀ ^ 3)).rpow_const
    (p := 1 / 3) (Or.inl hb.ne')).mul_const (c ^ 2)
  refine hd.congr_deriv ?_
  have e : (M₀ ^ 3 - q * t) ^ ((1 : ℝ) / 3 - 1)
      = evaporationMass ħ c G M₀ t / (M₀ ^ 3 - q * t) := by
    rw [Real.rpow_sub_one hb.ne']
    rfl
  simp only [id_eq]
  rw [e, ← h3, evaporationPower_eq, hq]
  have := Real.pi_ne_zero
  have := hM.ne'
  field_simp
  ring

/-- The mass goes to zero at the time `5120 π G² M₀³/(ħ c⁴)`. -/
theorem tendsto_evaporationMass (hħ : ħ ≠ 0) (hc : c ≠ 0) (hG : G ≠ 0) (M₀ : ℝ) :
    Tendsto (evaporationMass ħ c G M₀) (𝓝 (evaporationTime ħ c G M₀)) (𝓝 0) := by
  have h : Continuous (evaporationMass ħ c G M₀) := by
    unfold evaporationMass
    exact (by fun_prop : Continuous fun t : ℝ =>
      M₀ ^ 3 - ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) * t).rpow_const fun _ => Or.inr (by norm_num)
  have h0 : evaporationMass ħ c G M₀ (evaporationTime ħ c G M₀) = 0 := by
    have e : M₀ ^ 3 - ħ * c ^ 4 / (5120 * Real.pi * G ^ 2) * evaporationTime ħ c G M₀ = 0 := by
      have := Real.pi_ne_zero
      rw [evaporationTime]
      field_simp
      ring
    rw [evaporationMass, e, Real.zero_rpow (by norm_num)]
  exact h0 ▸ h.tendsto _

end PhysicsMath.Relativity.BlackHoles
