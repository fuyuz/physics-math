module

public import PhysicsMath.CondensedMatter.Ferroelectrics.CrystalWaves

/-!
# Total reflection between `ω_T` and `ω_L`

Light in vacuum falls at normal incidence on a thick ionic crystal that fills `z ≥ 0`. For
`ω_T < ω < ω_L` the permittivity is negative, the field in the crystal decays as `e^{-κz}` with
`κ² = -ω² ε(ω)`, and the continuity of the tangential fields gives a reflection amplitude of
modulus `1`: everything is reflected.

## Physical assumptions
- `IonicCrystal.SolvesAt` in the crystal (Huang's equations, an input without damping, and
  Maxwell's equations) and Maxwell's equations in vacuum.
- The continuity of the tangential components of `E` and `B = H` at the surface, as in
  `Optics/Interfaces/`.
- The field in the crystal decays with the depth: nothing comes in from the far side.
- The surface is sharp, and Huang's equations hold up to it.

## Main definitions
- `incidentE`, `incidentB`, `reflectedE`, `reflectedB`, `crystalE`, `crystalB`
- `SurfaceContinuity`

## Main results
- `IonicCrystal.solvesAt_crystal`
- `surfaceContinuity_iff`
- `IonicCrystal.totalReflection`
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.CondensedMatter.Ferroelectrics

variable (ω κ : ℝ) (r t : ℂ)

/-- The electric field of the incident wave `e^{iω(z - t)}`, polarized along `x`. -/
noncomputable def incidentE : VectorField ℂ := planeWave ![0, 0, (ω : ℂ)] ω ![1, 0, 0]

/-- The magnetic field of the incident wave. -/
noncomputable def incidentB : VectorField ℂ := planeWave ![0, 0, (ω : ℂ)] ω ![0, 1, 0]

/-- The electric field of the reflected wave with the amplitude `r`. -/
noncomputable def reflectedE : VectorField ℂ := planeWave ![0, 0, -(ω : ℂ)] ω ![r, 0, 0]

/-- The magnetic field of the reflected wave. -/
noncomputable def reflectedB : VectorField ℂ := planeWave ![0, 0, -(ω : ℂ)] ω ![0, -r, 0]

/-- The electric field `t e^{-κz - iωt}` in the crystal. -/
noncomputable def crystalE : VectorField ℂ := planeWave ![0, 0, I * κ] ω ![t, 0, 0]

/-- The magnetic field in the crystal. -/
noncomputable def crystalB : VectorField ℂ := planeWave ![0, 0, I * κ] ω ![0, I * κ * t / ω, 0]

/-- The tangential components of `E` and `B` are continuous at the surface `z = 0`. -/
def SurfaceContinuity : Prop :=
  ∀ x : FourVector, x 3 = 0 → ∀ i : Fin 3, i ≠ 2 →
    incidentE ω x i + reflectedE ω r x i = crystalE ω κ t x i ∧
      incidentB ω x i + reflectedB ω r x i = crystalB ω κ t x i

/-- The continuity conditions are two linear equations for the amplitudes. -/
theorem surfaceContinuity_iff :
    SurfaceContinuity ω κ r t ↔ 1 + r = t ∧ 1 - r = I * κ * t / ω := by
  have hp : ∀ (p : ℂ) (x : FourVector), x 3 = 0 →
      phase ![0, 0, p] ω x = exp (-(I * ω * x 0)) := fun p x hx => by
    rw [phase, phaseExponent_apply, hx]
    simp [mul_assoc]
  constructor
  · intro h
    have h0 := (h 0 rfl 0 (by decide)).1
    have h1 := (h 0 rfl 1 (by decide)).2
    simp only [incidentE, reflectedE, crystalE, incidentB, reflectedB, crystalB, planeWave,
      hp _ 0 rfl, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, ofReal_zero,
      mul_zero, neg_zero, exp_zero, mul_one] at h0 h1
    exact ⟨h0, by rw [sub_eq_add_neg, h1]⟩
  · rintro ⟨h1, h2⟩ x hx i hi
    simp only [incidentE, reflectedE, crystalE, incidentB, reflectedB, crystalB, planeWave,
      hp _ x hx, ← add_mul]
    fin_cases i
    · simp [h1]
    · simp [← h2, sub_eq_add_neg]
    · exact absurd rfl hi

/-- The incident and the reflected wave solve Maxwell's equations in vacuum. -/
theorem maxwellAt_vacuum_reflection (x : FourVector) :
    MaxwellAt ⟨1, 1, one_pos, one_pos⟩ (incidentE ω) (incidentB ω) x ∧
      MaxwellAt ⟨1, 1, one_pos, one_pos⟩ (reflectedE ω r) (reflectedB ω r) x := by
  constructor <;> refine (maxwellAt_planeWave_iff _ _ _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | (simp [dotProduct, Fin.sum_univ_three]; done)
      | (funext i; fin_cases i <;> simp [cross_apply])

namespace IonicCrystal

variable (C : IonicCrystal)

/-- **The evanescent wave in the crystal** solves the equations if `κ² = -ω² ε(ω)`. -/
theorem solvesAt_crystal {ω κ : ℝ} (hω : ω ≠ 0) (hres : ω ^ 2 ≠ C.ωT ^ 2)
    (hκ : κ ^ 2 = -(ω ^ 2 * C.permittivity ω)) (t : ℂ) (x : FourVector) :
    C.SolvesAt
      (planeWave ![0, 0, I * κ] ω ((C.g / ((C.ωT : ℂ) ^ 2 - ω ^ 2)) • ![t, 0, 0]))
      (crystalE ω κ t) (crystalB ω κ t) x := by
  have h := C.solvesAt_transverse (k := ![0, 0, I * κ]) (e := ![t, 0, 0]) hω hres
    (by simp [dotProduct, Fin.sum_univ_three]) ?_ x
  · have e : (ω : ℂ)⁻¹ • (![0, 0, I * κ] ⨯₃ ![t, 0, 0]) = ![0, I * κ * t / ω, 0] := by
      funext i
      fin_cases i <;> simp [cross_apply]
      ring
    rw [e] at h
    exact h
  · have h' : ((κ : ℂ)) ^ 2 = -((ω : ℂ) ^ 2 * C.permittivity ω) := by exact_mod_cast hκ
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_add]
    linear_combination (κ : ℂ) ^ 2 * I_sq - h'

/-- **Total reflection**: for `ω_T < ω < ω_L` there is a decaying wave in the crystal, with a
unique reflected amplitude, and that amplitude has modulus `1`. -/
theorem totalReflection {ω : ℝ} (hω : ω ∈ Set.Ioo C.ωT C.longitudinalFrequency) :
    ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 = -(ω ^ 2 * C.permittivity ω) ∧
      (∃! rt : ℂ × ℂ, SurfaceContinuity ω κ rt.1 rt.2) ∧
      ∀ r t : ℂ, SurfaceContinuity ω κ r t → ‖r‖ = 1 := by
  have hω0 : 0 < ω := C.ωT_pos.trans hω.1
  have h1 : C.ωT ^ 2 < ω ^ 2 := pow_lt_pow_left₀ hω.1 C.ωT_pos.le two_ne_zero
  have h2 := pow_lt_pow_left₀ hω.2 hω0.le two_ne_zero
  have h3 := (C.permittivity_neg_iff h1.ne').mpr ⟨h1, h2⟩
  have h4 : 0 < -(ω ^ 2 * C.permittivity ω) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (pow_pos hω0 2) h3)
  set κ := √(-(ω ^ 2 * C.permittivity ω)) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.mpr h4
  -- the amplitudes in terms of the refractive index `n = i κ/ω`
  obtain ⟨n, hn⟩ : ∃ n : ℂ, n = I * κ / ω := ⟨_, rfl⟩
  have hn1 : 1 + n ≠ 0 := fun h => by
    have := congrArg re h
    simp [hn, div_ofReal_re] at this
  have hsol : ∀ r t : ℂ, SurfaceContinuity ω κ r t ↔
      r = (1 - n) / (1 + n) ∧ t = 2 / (1 + n) := fun r t => by
    have e : I * κ * t / ω = n * t := by
      rw [hn]
      ring
    rw [surfaceContinuity_iff, e, eq_div_iff hn1, eq_div_iff hn1]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linear_combination -hb + n * ha, by linear_combination -ha - hb⟩
    · rintro ⟨ha, hb⟩
      have hr : 1 + r = t := by
        refine mul_right_cancel₀ hn1 ?_
        linear_combination ha - hb
      exact ⟨hr, by linear_combination -ha + n * hr⟩
  refine ⟨κ, hκ0, Real.sq_sqrt h4.le, ?_, fun r t h => ?_⟩
  · refine ⟨((1 - n) / (1 + n), 2 / (1 + n)), (hsol _ _).mpr ⟨rfl, rfl⟩, fun rt h => ?_⟩
    obtain ⟨ha, hb⟩ := (hsol _ _).mp h
    exact Prod.ext ha hb
  · have hn2 : n = ((κ / ω : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    have hc : (starRingEnd ℂ) (1 + n) = 1 - n := by
      rw [hn2, map_add, map_one, map_mul, conj_ofReal, conj_I]
      ring
    rw [((hsol r t).mp h).1, ← hc, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hn1)]

end IonicCrystal

end PhysicsMath.CondensedMatter.Ferroelectrics
