module

public import PhysicsMath.Optics.SurfaceWaves.Plasmon
public import PhysicsMath.Mathematics.ImaginaryRatio

/-!
# A metal without friction reflects all light below the plasma frequency

Light in the vacuum (`z < 0`) falls at any angle on a metal (`z > 0`). For `ω < ω_p` the field in
the metal decays, and in both polarizations the reflected wave has an amplitude of modulus `1`.

## Physical assumptions
Those of `Plasmon.lean`: Drude's permittivity without friction, Maxwell's equations with the
continuity of the tangential fields at a sharp surface. The field in the metal decays with the
depth: nothing comes in from the far side.

## Main definitions
- `vacuumTME`, `vacuumTMB`, `vacuumTEE`, `vacuumTEB`, `metalTEE`, `metalTEB`

## Main results
- `totalReflection_tm`, `totalReflection_te`

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.5
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces

namespace PhysicsMath.Optics.SurfaceWaves

/-- The wave `e^{ipz}` as a function of the height. -/
noncomputable def heightWave (p z : ℝ) : ℂ := exp (I * p * z)

theorem hasDerivAt_heightWave (p z : ℝ) :
    HasDerivAt (heightWave p) (I * p * heightWave p z) z := by
  have h : HasDerivAt (fun z : ℝ => I * p * (z : ℂ)) (I * p) z := by
    simpa using (hasDerivAt_id z).ofReal_comp.const_mul (I * p)
  refine h.cexp.congr_deriv ?_
  rw [heightWave, mul_comm]

private theorem heightWave_zero (p : ℝ) : heightWave p 0 = 1 := by
  rw [heightWave, ofReal_zero, mul_zero, exp_zero]

/-- `b_y = e^{ikz} + r e^{-ikz}`, incident and reflected wave, `p` polarization. -/
noncomputable def vacuumTMB (k : ℝ) (r : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![0, heightWave k z + r * heightWave (-k) z, 0]

/-- The electric field that goes with `vacuumTMB`. -/
noncomputable def vacuumTME (ω β k : ℝ) (r : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![k / ω * (heightWave k z - r * heightWave (-k) z), 0,
    -(β / ω) * (heightWave k z + r * heightWave (-k) z)]

/-- `e_y = e^{ikz} + r e^{-ikz}`, `s` polarization. -/
noncomputable def vacuumTEE (k : ℝ) (r : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![0, heightWave k z + r * heightWave (-k) z, 0]

/-- The magnetic field that goes with `vacuumTEE`. -/
noncomputable def vacuumTEB (ω β k : ℝ) (r : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![-(k / ω) * (heightWave k z - r * heightWave (-k) z), 0,
    β / ω * (heightWave k z + r * heightWave (-k) z)]

/-- The decaying field `e_y = t e^{-κz}` in the metal. -/
noncomputable def metalTEE (κ : ℝ) (t : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![0, t * Real.exp (-κ * z), 0]

/-- The magnetic field that goes with `metalTEE`. -/
noncomputable def metalTEB (ω β κ : ℝ) (t : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![-(I * κ / ω) * (t * Real.exp (-κ * z)), 0, β / ω * (t * Real.exp (-κ * z))]

variable {ω β k κ : ℝ} {r t : ℂ}

private theorem hasDerivAt_sum (k : ℝ) (c r : ℂ) (z : ℝ) :
    HasDerivAt (fun z => c * (heightWave k z + r * heightWave (-k) z))
      (c * (I * k * (heightWave k z - r * heightWave (-k) z))) z := by
  refine (((hasDerivAt_heightWave k z).add
    ((hasDerivAt_heightWave (-k) z).const_mul r)).const_mul c).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_diff (k : ℝ) (c r : ℂ) (z : ℝ) :
    HasDerivAt (fun z => c * (heightWave k z - r * heightWave (-k) z))
      (c * (I * k * (heightWave k z + r * heightWave (-k) z))) z := by
  refine (((hasDerivAt_heightWave k z).sub
    ((hasDerivAt_heightWave (-k) z).const_mul r)).const_mul c).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_decay (κ : ℝ) (c t : ℂ) (z : ℝ) :
    HasDerivAt (fun z => c * (t * Real.exp (-κ * z))) (c * (t * (-κ * Real.exp (-κ * z)))) z := by
  have h := (((hasDerivAt_id z).const_mul (-κ)).exp).ofReal_comp
  simp only [id_eq, mul_one] at h
  refine ((h.const_mul t).const_mul c).congr_deriv ?_
  push_cast
  ring

/-- The incident and reflected waves in `p` polarization solve Maxwell's equations in the
vacuum if `β² + k² = ω²`. -/
theorem maxwellEps_vacuumTM (hω : ω ≠ 0) (hk : β ^ 2 + k ^ 2 = ω ^ 2) (r : ℂ)
    (x : FourVector) :
    MaxwellEps 1 (surfaceField β ω (vacuumTME ω β k r)) (surfaceField β ω (vacuumTMB k r)) x := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hk' : (β : ℂ) ^ 2 + (k : ℂ) ^ 2 = (ω : ℂ) ^ 2 := by exact_mod_cast hk
  have s := fun c z => (hasDerivAt_sum k c r z)
  have d := fun c z => (hasDerivAt_diff k c r z)
  have a0 : (fun z => vacuumTME ω β k r z 0)
      = fun z => k / ω * (heightWave k z - r * heightWave (-k) z) := rfl
  have a1 : (fun z => vacuumTME ω β k r z 1) = fun _ => 0 := rfl
  have a2 : (fun z => vacuumTME ω β k r z 2)
      = fun z => -((β : ℂ) / ω) * (heightWave k z + r * heightWave (-k) z) := rfl
  have b0 : (fun z => vacuumTMB k r z 0) = fun _ => 0 := rfl
  have b1 : (fun z => vacuumTMB k r z 1)
      = fun z => 1 * (heightWave k z + r * heightWave (-k) z) := by
    funext z
    rw [one_mul]
    rfl
  have b2 : (fun z => vacuumTMB k r z 2) = fun _ => 0 := rfl
  have da : ∀ i, DifferentiableAt ℝ (fun z => vacuumTME ω β k r z i) (x 3) := fun i => by
    fin_cases i
    exacts [(d _ _).differentiableAt, differentiableAt_const _, (s _ _).differentiableAt]
  have db : ∀ i, DifferentiableAt ℝ (fun z => vacuumTMB k r z i) (x 3) := fun i => by
    fin_cases i
    exacts [differentiableAt_const _, b1 ▸ (s _ _).differentiableAt, differentiableAt_const _]
  refine (maxwellEps_surfaceField_iff one_ne_zero da db).mpr ?_
  rw [a0, a1, a2, b0, b1, b2, (d _ _).deriv, (s _ _).deriv, (s _ _).deriv]
  simp only [deriv_const', vacuumTME, vacuumTMB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ofReal_one, mul_one, one_mul]
  refine ⟨by ring, ?_, by ring, by field_simp, by ring, by ring, ?_, by ring⟩
  · field_simp
  · rw [← sub_eq_zero]
    set S := heightWave k (x 3) + r * heightWave (-k) (x 3)
    have e : k / ω * (I * k * S) - I * β * (-(β / ω) * S) - I * ω * S
        = I * S / ω * (β ^ 2 + k ^ 2 - ω ^ 2) := by
      field_simp
      ring
    rw [e, hk', sub_self, mul_zero]

/-- The same for the `s` polarization. -/
theorem maxwellEps_vacuumTE (hω : ω ≠ 0) (hk : β ^ 2 + k ^ 2 = ω ^ 2) (r : ℂ)
    (x : FourVector) :
    MaxwellEps 1 (surfaceField β ω (vacuumTEE k r)) (surfaceField β ω (vacuumTEB ω β k r)) x := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hk' : (β : ℂ) ^ 2 + (k : ℂ) ^ 2 = (ω : ℂ) ^ 2 := by exact_mod_cast hk
  have s := fun c z => (hasDerivAt_sum k c r z)
  have d := fun c z => (hasDerivAt_diff k c r z)
  have a0 : (fun z => vacuumTEE k r z 0) = fun _ => 0 := rfl
  have a1 : (fun z => vacuumTEE k r z 1)
      = fun z => 1 * (heightWave k z + r * heightWave (-k) z) := by
    funext z
    rw [one_mul]
    rfl
  have a2 : (fun z => vacuumTEE k r z 2) = fun _ => 0 := rfl
  have b0 : (fun z => vacuumTEB ω β k r z 0)
      = fun z => -((k : ℂ) / ω) * (heightWave k z - r * heightWave (-k) z) := rfl
  have b1 : (fun z => vacuumTEB ω β k r z 1) = fun _ => 0 := rfl
  have b2 : (fun z => vacuumTEB ω β k r z 2)
      = fun z => (β : ℂ) / ω * (heightWave k z + r * heightWave (-k) z) := rfl
  have da : ∀ i, DifferentiableAt ℝ (fun z => vacuumTEE k r z i) (x 3) := fun i => by
    fin_cases i
    exacts [differentiableAt_const _, a1 ▸ (s _ _).differentiableAt, differentiableAt_const _]
  have db : ∀ i, DifferentiableAt ℝ (fun z => vacuumTEB ω β k r z i) (x 3) := fun i => by
    fin_cases i
    exacts [(d _ _).differentiableAt, differentiableAt_const _, (s _ _).differentiableAt]
  refine (maxwellEps_surfaceField_iff one_ne_zero da db).mpr ?_
  rw [a0, a1, a2, b0, b1, b2, (s _ _).deriv, (d _ _).deriv, (s _ _).deriv]
  simp only [deriv_const', vacuumTEE, vacuumTEB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ofReal_one, mul_one, one_mul]
  refine ⟨by ring, by ring, ?_, by ring, by ring, ?_, by ring, ?_⟩
  · rw [← sub_eq_zero]
    set S := heightWave k (x 3) + r * heightWave (-k) (x 3)
    have e : -((k : ℂ) / ω) * (I * k * S) - I * β * (β / ω * S) - -(I * ω * S)
        = -(I * S / ω) * (β ^ 2 + k ^ 2 - ω ^ 2) := by
      field_simp
      ring
    rw [e, hk', sub_self, mul_zero]
  · field_simp
  · field_simp

/-- The decaying wave in `s` polarization solves Maxwell's equations with the permittivity `ε` if
`κ² = β² - ω² ε`. -/
theorem maxwellEps_metalTE {ε : ℝ} (hε : ε ≠ 0) (hω : ω ≠ 0) (hκ : κ ^ 2 = β ^ 2 - ω ^ 2 * ε)
    (t : ℂ) (x : FourVector) :
    MaxwellEps ε (surfaceField β ω (metalTEE κ t)) (surfaceField β ω (metalTEB ω β κ t)) x := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hκ' : (κ : ℂ) ^ 2 = β ^ 2 - ω ^ 2 * ε := by exact_mod_cast hκ
  have s := fun c z => (hasDerivAt_decay κ c t z)
  have a0 : (fun z => metalTEE κ t z 0) = fun _ => 0 := rfl
  have a1 : (fun z => metalTEE κ t z 1) = fun z => 1 * (t * Real.exp (-κ * z)) := by
    funext z
    rw [one_mul]
    rfl
  have a2 : (fun z => metalTEE κ t z 2) = fun _ => 0 := rfl
  have b0 : (fun z => metalTEB ω β κ t z 0)
      = fun z => -(I * κ / ω) * (t * Real.exp (-κ * z)) := rfl
  have b1 : (fun z => metalTEB ω β κ t z 1) = fun _ => 0 := rfl
  have b2 : (fun z => metalTEB ω β κ t z 2)
      = fun z => (β : ℂ) / ω * (t * Real.exp (-κ * z)) := rfl
  have da : ∀ i, DifferentiableAt ℝ (fun z => metalTEE κ t z i) (x 3) := fun i => by
    fin_cases i
    exacts [differentiableAt_const _, a1 ▸ (s _ _).differentiableAt, differentiableAt_const _]
  have db : ∀ i, DifferentiableAt ℝ (fun z => metalTEB ω β κ t z i) (x 3) := fun i => by
    fin_cases i
    exacts [(s _ _).differentiableAt, differentiableAt_const _, (s _ _).differentiableAt]
  refine (maxwellEps_surfaceField_iff hε da db).mpr ?_
  rw [a0, a1, a2, b0, b1, b2, (s _ _).deriv, (s _ _).deriv, (s _ _).deriv]
  simp only [deriv_const', metalTEE, metalTEB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul]
  refine ⟨by ring, by ring, ?_, by ring, ?_, ?_, by ring, by field_simp⟩
  · rw [← sub_eq_zero]
    set X : ℂ := t * Real.exp (-κ * x 3) with hX
    have e : -(I * κ / ω) * (t * (-κ * Real.exp (-κ * x 3))) - I * β * (β / ω * X)
        - -(I * ω * ε * X) = I * X / ω * (κ ^ 2 - (β ^ 2 - ω ^ 2 * ε)) := by
      rw [hX]
      field_simp
      ring
    rw [e, hκ', sub_self, mul_zero]
  · linear_combination (-((β : ℂ) * κ / ω * (t * Real.exp (-κ * x 3)))) * I_sq
  · rw [show t * (-(κ : ℂ) * Real.exp (-κ * x 3)) = -κ * (t * Real.exp (-κ * x 3)) by ring]
    field_simp
    linear_combination ((κ : ℂ) * t) * I_sq

private theorem metal_data {ωp : ℝ} (hω : 0 < ω) (hp : ω < ωp) :
    plasmaPermittivity ωp ω < 0 ∧ 0 < β ^ 2 - ω ^ 2 * plasmaPermittivity ωp ω := by
  have h1 : ω ^ 2 < ωp ^ 2 := pow_lt_pow_left₀ hp hω.le two_ne_zero
  have h2 : plasmaPermittivity ωp ω < 0 := by
    rw [plasmaPermittivity, sub_neg, one_lt_div (pow_pos hω 2)]
    exact h1
  refine ⟨h2, ?_⟩
  have h3 := mul_neg_of_pos_of_neg (pow_pos hω 2) h2
  linarith [sq_nonneg β]

/-- **Total reflection, `p` polarization**: below the plasma frequency the continuity of `E_x` and
`B_y` determines the reflected amplitude, and it has modulus `1`. -/
theorem totalReflection_tm {ωp : ℝ} (hω : 0 < ω) (hp : ω < ωp) (hk : 0 < k)
    (hβ : β ^ 2 + k ^ 2 = ω ^ 2) :
    let ε := plasmaPermittivity ωp ω
    let κ := decayRate ε ω β
    (∀ (r : ℂ) (x : FourVector), MaxwellEps 1 (surfaceField β ω (vacuumTME ω β k r))
        (surfaceField β ω (vacuumTMB k r)) x) ∧
      (∀ (t : ℂ) (x : FourVector), MaxwellEps ε (surfaceField β ω (t • tmE ε ω β (-κ)))
        (surfaceField β ω (t • tmB (-κ))) x) ∧
      (∃! rt : ℂ × ℂ, vacuumTME ω β k rt.1 0 0 = (rt.2 • tmE ε ω β (-κ) 0) 0 ∧
        vacuumTMB k rt.1 0 1 = (rt.2 • tmB (-κ) 0) 1) ∧
      ∀ r t : ℂ, vacuumTME ω β k r 0 0 = (t • tmE ε ω β (-κ) 0) 0 →
        vacuumTMB k r 0 1 = (t • tmB (-κ) 0) 1 → ‖r‖ = 1 := by
  intro ε κ
  obtain ⟨hε, hκ2⟩ := metal_data hω hp
  have hκ : κ ^ 2 = β ^ 2 - ω ^ 2 * ε := Real.sq_sqrt hκ2.le
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε.ne
  set n : ℂ := I * κ / (k * ε) with hn
  have hre : n.re = 0 := by
    rw [hn, ← ofReal_mul, div_ofReal_re]
    simp
  have hsol : ∀ r t : ℂ, (vacuumTME ω β k r 0 0 = (t • tmE ε ω β (-κ) 0) 0 ∧
      vacuumTMB k r 0 1 = (t • tmB (-κ) 0) 1) ↔ (1 + r = t ∧ 1 - r = n * t) := fun r t => by
    have h1 : vacuumTME ω β k r 0 0 = k / ω * (1 - r) := by
      simp [vacuumTME, heightWave_zero]
    have h2 : (t • tmE ε ω β (-κ) 0) 0 = k / ω * (n * t) := by
      simp only [tmE, Pi.smul_apply, Matrix.cons_val_zero, mul_zero, Real.exp_zero, ofReal_one,
        mul_one, smul_eq_mul, ofReal_neg, hn]
      field_simp
    have h3 : vacuumTMB k r 0 1 = 1 + r := by simp [vacuumTMB, heightWave_zero]
    have h4 : (t • tmB (-κ) 0) 1 = t := by simp [tmB]
    rw [h1, h2, h3, h4, mul_right_inj' (div_ne_zero hk' hω'), and_comm]
  have hn1 := one_add_ne_zero_of_re_eq_zero hre
  refine ⟨maxwellEps_vacuumTM hω.ne' hβ, fun t x => ?_, ?_, fun r t h1 h2 => ?_⟩
  · have h := maxwellEps_tm (ε := ε) (ω := ω) (β := β) (q := -κ) hε.ne hω.ne'
      (by rw [neg_sq]; exact hκ) x
    have d := differentiable_tm ε ω β (-κ)
    exact h.smul_profiles hε.ne (fun i => differentiable_pi.mp d.1 i _)
      (fun i => differentiable_pi.mp d.2 i _) t
  · refine ⟨((1 - n) / (1 + n), 2 / (1 + n)),
      (hsol _ _).mpr ((add_eq_and_sub_eq_iff hn1).mpr ⟨rfl, rfl⟩), fun rt h => ?_⟩
    obtain ⟨ha, hb⟩ := (add_eq_and_sub_eq_iff hn1).mp ((hsol _ _).mp h)
    exact Prod.ext ha hb
  · rw [((add_eq_and_sub_eq_iff hn1).mp ((hsol r t).mp ⟨h1, h2⟩)).1, norm_one_sub_div_one_add hre]

/-- **Total reflection, `s` polarization**: the same with `E_y` and `B_x`. -/
theorem totalReflection_te {ωp : ℝ} (hω : 0 < ω) (hp : ω < ωp) (hk : 0 < k)
    (hβ : β ^ 2 + k ^ 2 = ω ^ 2) :
    let ε := plasmaPermittivity ωp ω
    let κ := decayRate ε ω β
    (∀ (r : ℂ) (x : FourVector), MaxwellEps 1 (surfaceField β ω (vacuumTEE k r))
        (surfaceField β ω (vacuumTEB ω β k r)) x) ∧
      (∀ (t : ℂ) (x : FourVector), MaxwellEps ε (surfaceField β ω (metalTEE κ t))
        (surfaceField β ω (metalTEB ω β κ t)) x) ∧
      (∃! rt : ℂ × ℂ, vacuumTEE k rt.1 0 1 = metalTEE κ rt.2 0 1 ∧
        vacuumTEB ω β k rt.1 0 0 = metalTEB ω β κ rt.2 0 0) ∧
      ∀ r t : ℂ, vacuumTEE k r 0 1 = metalTEE κ t 0 1 →
        vacuumTEB ω β k r 0 0 = metalTEB ω β κ t 0 0 → ‖r‖ = 1 := by
  intro ε κ
  obtain ⟨hε, hκ2⟩ := metal_data (β := β) hω hp
  have hκ : κ ^ 2 = β ^ 2 - ω ^ 2 * ε := Real.sq_sqrt hκ2.le
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω.ne'
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  set n : ℂ := I * κ / k with hn
  have hre : n.re = 0 := by
    rw [hn, div_ofReal_re]
    simp
  have hsol : ∀ r t : ℂ, (vacuumTEE k r 0 1 = metalTEE κ t 0 1 ∧
      vacuumTEB ω β k r 0 0 = metalTEB ω β κ t 0 0) ↔ (1 + r = t ∧ 1 - r = n * t) := by
    intro r t
    have h1 : vacuumTEE k r 0 1 = 1 + r := by simp [vacuumTEE, heightWave_zero]
    have h2 : metalTEE κ t 0 1 = t := by simp [metalTEE]
    have h3 : vacuumTEB ω β k r 0 0 = -(k / ω) * (1 - r) := by
      simp [vacuumTEB, heightWave_zero]
    have h4 : metalTEB ω β κ t 0 0 = -(k / ω) * (n * t) := by
      simp only [metalTEB, Matrix.cons_val_zero, mul_zero, Real.exp_zero, ofReal_one, mul_one, hn]
      field_simp
    rw [h1, h2, h3, h4, mul_right_inj' (neg_ne_zero.mpr (div_ne_zero hk' hω'))]
  have hn1 := one_add_ne_zero_of_re_eq_zero hre
  refine ⟨maxwellEps_vacuumTE hω.ne' hβ, maxwellEps_metalTE hε.ne hω.ne' hκ, ?_,
    fun r t h1 h2 => ?_⟩
  · refine ⟨((1 - n) / (1 + n), 2 / (1 + n)),
      (hsol _ _).mpr ((add_eq_and_sub_eq_iff hn1).mpr ⟨rfl, rfl⟩), fun rt h => ?_⟩
    obtain ⟨ha, hb⟩ := (add_eq_and_sub_eq_iff hn1).mp ((hsol _ _).mp h)
    exact Prod.ext ha hb
  · rw [((add_eq_and_sub_eq_iff hn1).mp ((hsol r t).mp ⟨h1, h2⟩)).1, norm_one_sub_div_one_add hre]

end PhysicsMath.Optics.SurfaceWaves
