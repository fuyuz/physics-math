module

public import PhysicsMath.CondensedMatter.Ferroelectrics.IonicCrystal
public import PhysicsMath.Optics.Interfaces.PlaneWave

/-!
# Waves in an ionic crystal

Huang's equations together with Maxwell's equations in matter without free charges, for fields
`u, E, B` on spacetime. For plane waves they say that the permittivity `ε(ω)` takes the place of
the permittivity of a transparent medium. At the longitudinal frequency `ω_L` there is a wave
without a magnetic field for every wave vector; a transverse wave has `k² = ω² ε(ω)`.

## Physical assumptions
- Huang's equations, an input that describes the material (one mode, no damping, long waves).
- The macroscopic Maxwell equations without free charges and currents, with `B = H`
  (`Electromagnetism/Matter/Macroscopic.lean` derives them from Maxwell's equations in vacuum).

## Main definitions
- `IonicCrystal.SolvesAt`

## Main results
- `IonicCrystal.solvesAt_planeWave_iff`
- `IonicCrystal.solvesAt_longitudinal`, `IonicCrystal.permittivity_eq_zero_of_longitudinal`
- `IonicCrystal.dispersion_of_transverse`

## References
- K. Huang, *Lattice Vibrations and Optical Waves in Ionic Crystals*, Nature **167**, 779
  (1951), doi 10.1038/167779b0
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.CondensedMatter.Ferroelectrics

namespace IonicCrystal

variable (C : IonicCrystal)

/-- The displacement field `D = ε_∞ E + g u`. -/
noncomputable def displacement (u E : VectorField ℂ) : VectorField ℂ :=
  fun y i => C.εInf * E y i + C.g * u y i

/-- The displacement of the ions `u` and the fields `E, B` satisfy **Huang's and Maxwell's
equations** at the event `x`. -/
structure SolvesAt (u E B : VectorField ℂ) (x : FourVector) : Prop where
  contDiff_u : ContDiff ℝ 2 u
  contDiff_E : ContDiff ℝ 1 E
  contDiff_B : ContDiff ℝ 1 B
  /-- Huang's equation of motion `∂_t² u = -ω_T² u + g E`. -/
  motion : ∀ i, partialDeriv 0 (partialDeriv 0 fun y => u y i) x
    = -(C.ωT : ℂ) ^ 2 * u x i + C.g * E x i
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : spatialDiv (C.displacement u E) x = 0
  /-- Ampère–Maxwell law `∇ × B = ∂_t D`. -/
  ampere : ∀ i, spatialCurl B x i = partialDeriv 0 (fun y => C.displacement u E y i) x
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : spatialDiv B x = 0
  /-- Faraday's law `∇ × E = -∂_t B`. -/
  faraday : ∀ i, spatialCurl E x i = -partialDeriv 0 (fun y => B y i) x

theorem displacement_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a e : Fin 3 → ℂ) :
    C.displacement (planeWave k ω a) (planeWave k ω e)
      = planeWave k ω fun i => C.εInf * e i + C.g * a i := by
  funext y i
  simp only [displacement, planeWave]
  ring

/-- **Plane waves**: the equations hold exactly if the amplitudes satisfy the equation of motion
of the ions and Maxwell's equations in Fourier form. -/
theorem solvesAt_planeWave_iff (k : Fin 3 → ℂ) (ω : ℝ) (a e b : Fin 3 → ℂ) (x : FourVector) :
    C.SolvesAt (planeWave k ω a) (planeWave k ω e) (planeWave k ω b) x ↔
      (∀ i, ((C.ωT : ℂ) ^ 2 - ω ^ 2) * a i = C.g * e i)
      ∧ k ⬝ᵥ (fun i => C.εInf * e i + C.g * a i) = 0
      ∧ k ⨯₃ b = -((ω : ℂ) • fun i => C.εInf * e i + C.g * a i)
      ∧ k ⬝ᵥ b = 0
      ∧ k ⨯₃ e = (ω : ℂ) • b := by
  have hP : phase k ω x ≠ 0 := phase_ne_zero k ω x
  have hI : I * phase k ω x ≠ 0 := mul_ne_zero I_ne_zero hP
  set d : Fin 3 → ℂ := fun i => C.εInf * e i + C.g * a i with hd
  have hm : ∀ i, (partialDeriv 0 (partialDeriv 0 fun y => planeWave k ω a y i) x
        = -(C.ωT : ℂ) ^ 2 * planeWave k ω a x i + C.g * planeWave k ω e x i)
      ↔ ((C.ωT : ℂ) ^ 2 - ω ^ 2) * a i = C.g * e i := fun i => by
    have h1 : partialDeriv 0 (fun y => planeWave k ω a y i)
        = fun y => planeWave k ω (fun j => -(I * ω) * a j) y i := by
      funext y
      rw [partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [planeWave]
      ring
    have h2 : partialDeriv 0 (partialDeriv 0 fun y => planeWave k ω a y i) x
        - (-(C.ωT : ℂ) ^ 2 * planeWave k ω a x i + C.g * planeWave k ω e x i)
        = phase k ω x * (((C.ωT : ℂ) ^ 2 - ω ^ 2) * a i - C.g * e i) := by
      rw [h1, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [planeWave]
      linear_combination (ω : ℂ) ^ 2 * a i * phase k ω x * I_sq
    rw [← sub_eq_zero, h2, mul_eq_zero, or_iff_right hP, sub_eq_zero]
  have hg : spatialDiv (C.displacement (planeWave k ω a) (planeWave k ω e)) x = 0
      ↔ k ⬝ᵥ d = 0 := by
    rw [C.displacement_planeWave, divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have ha : ∀ i, (spatialCurl (planeWave k ω b) x i = partialDeriv 0
        (fun y => C.displacement (planeWave k ω a) (planeWave k ω e) y i) x)
      ↔ (k ⨯₃ b) i = -((ω : ℂ) • d) i := fun i => by
    have h1 : spatialCurl (planeWave k ω b) x i - partialDeriv 0
          (fun y => C.displacement (planeWave k ω a) (planeWave k ω e) y i) x
        = I * phase k ω x * ((k ⨯₃ b) i - -((ω : ℂ) • d) i) := by
      rw [curl_planeWave, C.displacement_planeWave, partialDeriv_planeWave,
        phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  have hb : spatialDiv (planeWave k ω b) x = 0 ↔ k ⬝ᵥ b = 0 := by
    rw [divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have hf : ∀ i,
      (spatialCurl (planeWave k ω e) x i = -partialDeriv 0 (fun y => planeWave k ω b y i) x)
      ↔ (k ⨯₃ e) i = ((ω : ℂ) • b) i := fun i => by
    have h1 : spatialCurl (planeWave k ω e) x i - -partialDeriv 0 (fun y => planeWave k ω b y i) x
        = I * phase k ω x * ((k ⨯₃ e) i - ((ω : ℂ) • b) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => (hm i).1 (h.motion i), hg.1 h.gauss, funext fun i => (ha i).1 (h.ampere i),
      hb.1 h.gauss_magnetism, funext fun i => (hf i).1 (h.faraday i)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨contDiff_planeWave _ _ _, contDiff_planeWave _ _ _, contDiff_planeWave _ _ _,
      fun i => (hm i).2 (h1 i), hg.2 h2, fun i => (ha i).2 (congrFun h3 i), hb.2 h4,
      fun i => (hf i).2 (congrFun h5 i)⟩

/-- Away from the resonance the displacement amplitude is `ε(ω) e`. -/
theorem displacement_amplitude {ω : ℝ} (hω : ω ^ 2 ≠ C.ωT ^ 2) {a e : Fin 3 → ℂ}
    (h : ∀ i, ((C.ωT : ℂ) ^ 2 - ω ^ 2) * a i = C.g * e i) :
    (fun i => C.εInf * e i + C.g * a i) = (C.permittivity ω : ℂ) • e := by
  funext i
  have h1 := C.polarization_eq hω (h i)
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination h1

/-- **Longitudinal waves**: at the frequency `ω_L`, for every wave vector `k` there is a wave
with `E` along `k` and without a magnetic field. -/
theorem solvesAt_longitudinal (k : Fin 3 → ℂ) (s : ℂ) (x : FourVector) :
    let ω := C.longitudinalFrequency
    C.SolvesAt (planeWave k ω ((C.g / ((C.ωT : ℂ) ^ 2 - ω ^ 2)) • s • k))
      (planeWave k ω (s • k)) (planeWave k ω 0) x := by
  intro ω
  have hω : ω ^ 2 ≠ C.ωT ^ 2 := C.ωT_sq_lt_longitudinalFrequency_sq.ne'
  have hd : (C.ωT : ℂ) ^ 2 - ω ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hω.symm
  have h1 : ∀ i, ((C.ωT : ℂ) ^ 2 - ω ^ 2)
      * ((C.g / ((C.ωT : ℂ) ^ 2 - ω ^ 2)) • s • k) i = C.g * (s • k) i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  have h0 := C.displacement_amplitude hω h1
  rw [(C.permittivity_eq_zero_iff hω).mpr rfl, ofReal_zero, zero_smul] at h0
  rw [C.solvesAt_planeWave_iff, h0]
  refine ⟨h1, dotProduct_zero k, ?_, dotProduct_zero k, ?_⟩
  · rw [map_zero, smul_zero, neg_zero]
  · rw [map_smul, cross_self, smul_zero, smul_zero]

/-- Conversely, a wave with a nonzero field `E` and without a magnetic field, of nonzero frequency
away from the resonance, has the frequency `ω_L`. -/
theorem permittivity_eq_zero_of_longitudinal {k a e : Fin 3 → ℂ} {ω : ℝ} {x : FourVector}
    (h : C.SolvesAt (planeWave k ω a) (planeWave k ω e) (planeWave k ω 0) x)
    (hω : ω ≠ 0) (hres : ω ^ 2 ≠ C.ωT ^ 2) (he : e ≠ 0) :
    ω ^ 2 = C.longitudinalFrequency ^ 2 := by
  obtain ⟨h1, -, h3, -, -⟩ := (C.solvesAt_planeWave_iff _ _ _ _ _ _).mp h
  rw [C.displacement_amplitude hres h1, map_zero, eq_comm, neg_eq_zero, smul_smul,
    smul_eq_zero, or_iff_left he, mul_eq_zero, or_iff_right (ofReal_ne_zero.mpr hω),
    ofReal_eq_zero] at h3
  exact (C.permittivity_eq_zero_iff hres).mp h3

/-- **Transverse waves** have `k · k = ω² ε(ω)`. -/
theorem dispersion_of_transverse {k a e b : Fin 3 → ℂ} {ω : ℝ} {x : FourVector}
    (h : C.SolvesAt (planeWave k ω a) (planeWave k ω e) (planeWave k ω b) x)
    (hres : ω ^ 2 ≠ C.ωT ^ 2) (he : e ≠ 0) (htr : k ⬝ᵥ e = 0) :
    k ⬝ᵥ k = ω ^ 2 * C.permittivity ω := by
  obtain ⟨h1, -, h3, -, h5⟩ := (C.solvesAt_planeWave_iff _ _ _ _ _ _).mp h
  rw [C.displacement_amplitude hres h1] at h3
  have h6 := cross_cross_self k e
  rw [h5, map_smul, h3, htr, zero_smul, zero_sub, smul_neg, neg_inj, smul_smul, smul_smul] at h6
  have h7 := smul_left_injective ℂ he h6
  rw [← h7]
  ring

/-- **A transverse wave exists** for every wave vector and amplitude `e ⊥ k` with
`k · k = ω² ε(ω)`. -/
theorem solvesAt_transverse {k e : Fin 3 → ℂ} {ω : ℝ} (hω : ω ≠ 0) (hres : ω ^ 2 ≠ C.ωT ^ 2)
    (htr : k ⬝ᵥ e = 0) (hk : k ⬝ᵥ k = ω ^ 2 * C.permittivity ω) (x : FourVector) :
    C.SolvesAt (planeWave k ω ((C.g / ((C.ωT : ℂ) ^ 2 - ω ^ 2)) • e)) (planeWave k ω e)
      (planeWave k ω ((ω : ℂ)⁻¹ • (k ⨯₃ e))) x := by
  have hd : (C.ωT : ℂ) ^ 2 - ω ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hres.symm
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have h1 : ∀ i, ((C.ωT : ℂ) ^ 2 - ω ^ 2) * ((C.g / ((C.ωT : ℂ) ^ 2 - ω ^ 2)) • e) i
      = C.g * e i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [C.solvesAt_planeWave_iff, C.displacement_amplitude hres h1]
  refine ⟨h1, by rw [dotProduct_smul, htr, smul_zero], ?_, ?_, ?_⟩
  · rw [map_smul, cross_cross_self, htr, hk, zero_smul, zero_sub, smul_neg, smul_smul,
      smul_smul]
    congr 2
    field_simp
  · rw [dotProduct_smul, dot_self_cross, smul_zero]
  · rw [smul_inv_smul₀ hω']

end IonicCrystal

end PhysicsMath.CondensedMatter.Ferroelectrics
