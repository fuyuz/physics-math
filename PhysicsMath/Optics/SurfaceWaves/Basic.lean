module

public import PhysicsMath.Optics.Interfaces.PlaneWave

/-!
# Fields along a plane surface

Fields `E = a(z) e^{i(βx - ωt)}`, `B = b(z) e^{i(βx - ωt)}` in a medium with `D = εE` and `H = B`,
where `ε` is a real number of either sign. Maxwell's equations are first order equations for the
profiles `a, b`.

## Physical assumptions
The macroscopic Maxwell equations of a linear medium with `μ = 1` and a real permittivity `ε` at
the frequency of the wave: no losses and no spatial dispersion. For a negative `ε`, as in a metal
or between the two lattice frequencies of an ionic crystal, `ε` depends on the frequency; the
equations are those for one frequency.

## Main definitions
- `MaxwellEps`, `surfaceField`

## Main results
- `maxwellAt_iff_maxwellEps`: agreement with `Optics/Interfaces/`
- `maxwellEps_surfaceField_iff`: the equations for the profiles

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces

namespace PhysicsMath.Optics.SurfaceWaves

/-- Maxwell's equations without free charges and currents, with `D = εE` and `H = B`, at the
event `x`. -/
structure MaxwellEps (ε : ℝ) (E B : VectorField ℂ) (x : FourVector) : Prop where
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : ε • spatialDiv E x = 0
  /-- Ampère–Maxwell law `∇ × B = ∂_t D`. -/
  ampere : ∀ i, spatialCurl B x i = ε • partialDeriv 0 (fun y => E y i) x
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : spatialDiv B x = 0
  /-- Faraday's law `∇ × E = -∂_t B`. -/
  faraday : ∀ i, spatialCurl E x i = -partialDeriv 0 (fun y => B y i) x

/-- For a medium with `μ = 1` these are the equations of `Optics/Interfaces/`. -/
theorem maxwellAt_iff_maxwellEps (M : Medium) (hμ : M.μ = 1) (E B : VectorField ℂ)
    (x : FourVector) : MaxwellAt M E B x ↔ MaxwellEps M.ε E B x := by
  constructor <;> intro h
  · exact ⟨h.gauss, fun i => by simpa [hμ] using h.ampere i, h.gauss_magnetism, h.faraday⟩
  · exact ⟨h.gauss, fun i => by simpa [hμ] using h.ampere i, h.gauss_magnetism, h.faraday⟩

/-- The field `a(z) e^{i(βx - ωt)}`. -/
noncomputable def surfaceField (β ω : ℝ) (a : ℝ → Fin 3 → ℂ) : VectorField ℂ :=
  fun x i => a (x 3) i * phase ![(β : ℂ), 0, 0] ω x

variable {β ω : ℝ} {a : ℝ → Fin 3 → ℂ} {x : FourVector} {i : Fin 3}

private theorem partialDeriv_surfaceField (ha : DifferentiableAt ℝ (fun z => a z i) (x 3))
    (μ : Fin 4) :
    partialDeriv μ (fun y => surfaceField β ω a y i) x
      = ((Pi.single μ 1 : FourVector) 3 • deriv (fun z => a z i) (x 3)
          + a (x 3) i * phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single μ 1))
        * phase ![(β : ℂ), 0, 0] ω x := by
  have h1 : HasFDerivAt (fun y : FourVector => a (y 3) i) _ x :=
    ha.hasDerivAt.hasFDerivAt.comp (f := fun y : FourVector => y 3) x (hasFDerivAt_apply 3 x)
  have h2 : HasFDerivAt (fun y => phase ![(β : ℂ), 0, 0] ω y)
      (phase ![(β : ℂ), 0, 0] ω x • phaseExponent ![(β : ℂ), 0, 0] ω) x :=
    (phaseExponent _ ω).hasFDerivAt.cexp
  have h : HasFDerivAt (fun y => surfaceField β ω a y i) _ x := h1.mul h2
  rw [partialDeriv, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

/-- The derivatives of a surface field: `∂_t = -iω`, `∂_x = iβ`, `∂_y = 0`, `∂_z` on the
profile. -/
theorem partialDeriv_surfaceField_coords (ha : DifferentiableAt ℝ (fun z => a z i) (x 3)) :
    partialDeriv 0 (fun y => surfaceField β ω a y i) x
        = -(I * ω) * a (x 3) i * phase ![(β : ℂ), 0, 0] ω x ∧
      partialDeriv 1 (fun y => surfaceField β ω a y i) x
        = I * β * a (x 3) i * phase ![(β : ℂ), 0, 0] ω x ∧
      partialDeriv 2 (fun y => surfaceField β ω a y i) x = 0 ∧
      partialDeriv 3 (fun y => surfaceField β ω a y i) x
        = deriv (fun z => a z i) (x 3) * phase ![(β : ℂ), 0, 0] ω x := by
  have h1 : phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single 1 1) = I * β :=
    phaseExponent_single_succ _ ω 0
  have h2 : phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single 2 1) = 0 := by
    have h : phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single 2 1) = I * 0 :=
      phaseExponent_single_succ _ ω 1
    rw [h, mul_zero]
  have h3 : phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single 3 1) = 0 := by
    have h : phaseExponent ![(β : ℂ), 0, 0] ω (Pi.single 3 1) = I * 0 :=
      phaseExponent_single_succ _ ω 2
    rw [h, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [partialDeriv_surfaceField ha]
  · rw [phaseExponent_single_zero, Pi.single_eq_of_ne (by decide), zero_smul, zero_add]
    ring
  · rw [h1, Pi.single_eq_of_ne (by decide), zero_smul, zero_add]
    ring
  · rw [h2, Pi.single_eq_of_ne (by decide), zero_smul, zero_add, mul_zero, zero_mul]
  · rw [h3, Pi.single_eq_same, one_smul, mul_zero, add_zero]

/-- The curl of a surface field. -/
theorem spatialCurl_surfaceField {c : ℝ → Fin 3 → ℂ}
    (hc : ∀ i, DifferentiableAt ℝ (fun z => c z i) (x 3)) :
    spatialCurl (surfaceField β ω c) x
      = ![(-deriv (fun z => c z 1) (x 3)) * phase ![(β : ℂ), 0, 0] ω x,
        (deriv (fun z => c z 0) (x 3) - I * β * c (x 3) 2) * phase ![(β : ℂ), 0, 0] ω x,
        (I * β * c (x 3) 1) * phase ![(β : ℂ), 0, 0] ω x] := by
  have d := fun i => partialDeriv_surfaceField_coords (β := β) (ω := ω) (hc i)
  funext i
  fin_cases i
  · simp [spatialCurl, (d _).2.2.1, (d _).2.2.2]
  · simp [spatialCurl, (d _).2.1, (d _).2.2.2]
    ring
  · simp [spatialCurl, (d _).2.1, (d _).2.2.1]

/-- **The equations for the profiles**: the eight equations of Maxwell for
`a(z) e^{i(βx - ωt)}`, `b(z) e^{i(βx - ωt)}`, at the height of the event `x`. -/
theorem maxwellEps_surfaceField_iff {ε : ℝ} (hε : ε ≠ 0) {b : ℝ → Fin 3 → ℂ}
    (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) (x 3))
    (hb : ∀ i, DifferentiableAt ℝ (fun z => b z i) (x 3)) :
    MaxwellEps ε (surfaceField β ω a) (surfaceField β ω b) x ↔
      I * β * a (x 3) 0 + deriv (fun z => a z 2) (x 3) = 0
      ∧ -deriv (fun z => b z 1) (x 3) = -(I * ω * ε * a (x 3) 0)
      ∧ deriv (fun z => b z 0) (x 3) - I * β * b (x 3) 2 = -(I * ω * ε * a (x 3) 1)
      ∧ I * β * b (x 3) 1 = -(I * ω * ε * a (x 3) 2)
      ∧ I * β * b (x 3) 0 + deriv (fun z => b z 2) (x 3) = 0
      ∧ -deriv (fun z => a z 1) (x 3) = I * ω * b (x 3) 0
      ∧ deriv (fun z => a z 0) (x 3) - I * β * a (x 3) 2 = I * ω * b (x 3) 1
      ∧ I * β * a (x 3) 1 = I * ω * b (x 3) 2 := by
  set P := phase ![(β : ℂ), 0, 0] ω x with hP
  have hP0 : P ≠ 0 := phase_ne_zero _ _ _
  have da := fun i => partialDeriv_surfaceField_coords (β := β) (ω := ω) (ha i)
  have db := fun i => partialDeriv_surfaceField_coords (β := β) (ω := ω) (hb i)
  simp only [← hP] at da db
  have cancel : ∀ {u v s t : ℂ}, s = u * P → t = v * P → (s = t ↔ u = v) := by
    rintro u v _ _ rfl rfl
    exact mul_left_inj' hP0
  have diva : ∀ (c : ℝ → Fin 3 → ℂ), (∀ i, DifferentiableAt ℝ (fun z => c z i) (x 3)) →
      spatialDiv (surfaceField β ω c) x
        = (I * β * c (x 3) 0 + deriv (fun z => c z 2) (x 3)) * P := fun c hc => by
    have d := fun i => partialDeriv_surfaceField_coords (β := β) (ω := ω) (hc i)
    rw [spatialDiv, Fin.sum_univ_three, show (0 : Fin 3).succ = 1 from rfl,
      show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
      (d 0).2.1, (d 1).2.2.1, (d 2).2.2.2, ← hP]
    ring
  have g : ε • spatialDiv (surfaceField β ω a) x = 0
      ↔ I * β * a (x 3) 0 + deriv (fun z => a z 2) (x 3) = 0 := by
    rw [smul_eq_zero_iff_right hε, diva a ha, mul_eq_zero, or_iff_left hP0]
  have m : spatialDiv (surfaceField β ω b) x = 0
      ↔ I * β * b (x 3) 0 + deriv (fun z => b z 2) (x 3) = 0 := by
    rw [diva b hb, mul_eq_zero, or_iff_left hP0]
  have am : ∀ (i : Fin 3) (u : ℂ), spatialCurl (surfaceField β ω b) x i = u * P →
      ((spatialCurl (surfaceField β ω b) x i
          = ε • partialDeriv 0 (fun y => surfaceField β ω a y i) x)
        ↔ u = -(I * ω * ε * a (x 3) i)) := fun i u hu => by
    refine cancel hu ?_
    rw [(da i).1, real_smul]
    ring
  have fa : ∀ (i : Fin 3) (u : ℂ), spatialCurl (surfaceField β ω a) x i = u * P →
      ((spatialCurl (surfaceField β ω a) x i
          = -partialDeriv 0 (fun y => surfaceField β ω b y i) x)
        ↔ u = I * ω * b (x 3) i) := fun i u hu => by
    refine cancel hu ?_
    rw [(db i).1]
    ring
  have a0 := am 0 _ (congrFun (spatialCurl_surfaceField hb) 0)
  have a1 := am 1 _ (congrFun (spatialCurl_surfaceField hb) 1)
  have a2 := am 2 _ (congrFun (spatialCurl_surfaceField hb) 2)
  have f0 := fa 0 _ (congrFun (spatialCurl_surfaceField ha) 0)
  have f1 := fa 1 _ (congrFun (spatialCurl_surfaceField ha) 1)
  have f2 := fa 2 _ (congrFun (spatialCurl_surfaceField ha) 2)
  constructor
  · intro h
    exact ⟨g.1 h.gauss, a0.1 (h.ampere 0), a1.1 (h.ampere 1), a2.1 (h.ampere 2),
      m.1 h.gauss_magnetism, f0.1 (h.faraday 0), f1.1 (h.faraday 1), f2.1 (h.faraday 2)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨g.2 h1, fun i => ?_, m.2 h5, fun i => ?_⟩
    · fin_cases i
      exacts [a0.2 h2, a1.2 h3, a2.2 h4]
    · fin_cases i
      exacts [f0.2 h6, f1.2 h7, f2.2 h8]

/-- Multiples of a solution are solutions. -/
theorem MaxwellEps.smul_profiles {ε : ℝ} (hε : ε ≠ 0) {b : ℝ → Fin 3 → ℂ}
    (ha : ∀ i, DifferentiableAt ℝ (fun z => a z i) (x 3))
    (hb : ∀ i, DifferentiableAt ℝ (fun z => b z i) (x 3))
    (h : MaxwellEps ε (surfaceField β ω a) (surfaceField β ω b) x) (c : ℂ) :
    MaxwellEps ε (surfaceField β ω (c • a)) (surfaceField β ω (c • b)) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (maxwellEps_surfaceField_iff hε ha hb).mp h
  refine (maxwellEps_surfaceField_iff (a := c • a) (b := c • b) hε
    (fun i => (ha i).const_mul c) fun i => (hb i).const_mul c).mpr ?_
  simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul c (ha _), deriv_const_mul c (hb _)]
  exact ⟨by linear_combination c * h1, by linear_combination c * h2,
    by linear_combination c * h3, by linear_combination c * h4, by linear_combination c * h5,
    by linear_combination c * h6, by linear_combination c * h7, by linear_combination c * h8⟩

end PhysicsMath.Optics.SurfaceWaves
