module

public import PhysicsMath.Optics.Crystals.Basic
public import PhysicsMath.Optics.Interfaces.Normal

/-!
# Nonlinear polarization, and an exact wave in a Kerr medium

The polarization of a medium in a strong field contains terms of second and third order in `E`.
A term of second order vanishes if the medium has inversion symmetry; a term of third order in a
harmonic field contains the third harmonic. In a medium with `D = (ε + χ|E|²)E` a circularly
polarized plane wave satisfies Maxwell's equations exactly, with `n² = ε + χ|E|²`.

## Physical assumptions
The macroscopic Maxwell equations with `H = B`. The **response of the material** is an input that
describes it: a polarization that depends locally and instantaneously on the field, hence without
dispersion; for the exact wave `D = (ε + χ|E|²)E`, where `E` is the real field.

Not covered: the stability of the wave, dispersion of the susceptibilities.

## Main results
- `quadratic_eq_zero_of_inversion`: no term of second order with inversion symmetry
- `cos_sq_eq`, `cos_cube_eq`: the second and the third harmonic
- `maxwellD_circular_kerr`: the circularly polarized wave

## References
- P. A. Franken, A. E. Hill, C. W. Peters, G. Weinreich, *Generation of Optical Harmonics*,
  Phys. Rev. Lett. **7**, 118 (1961)
- P. L. Kelley, *Self-Focusing of Optical Beams*, Phys. Rev. Lett. **15**, 1005 (1965)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces PhysicsMath.Optics.Crystals
open scoped Matrix

namespace PhysicsMath.Optics.NonlinearOptics

/-- **Inversion symmetry forbids a polarization of second order**: a homogeneous quadratic function
of the field that changes sign with the field vanishes. -/
theorem quadratic_eq_zero_of_inversion {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (P : V → W) (hquad : ∀ (c : ℝ) (E : V), P (c • E) = c ^ 2 • P E)
    (hinv : ∀ E, P (-E) = -P E) (E : V) : P E = 0 := by
  have h : P (-E) = P E := by
    rw [← neg_one_smul ℝ E, hquad, neg_one_sq, one_smul]
  have h2 : (2 : ℝ) • P E = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    rw [hinv, neg_add_cancel]
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A term of second order in a harmonic field contains a constant and the second harmonic. -/
theorem cos_sq_eq (θ : ℝ) : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
  rw [Real.cos_two_mul]
  ring

/-- A term of third order in a harmonic field contains the third harmonic. -/
theorem cos_cube_eq (θ : ℝ) : Real.cos θ ^ 3 = (3 * Real.cos θ + Real.cos (3 * θ)) / 4 := by
  rw [Real.cos_three_mul]
  ring

/-- The real part of a complex field, as a complex field. -/
noncomputable def realPart (F : VectorField ℂ) : VectorField ℂ :=
  mapField (ofRealCLM.comp reCLM) F

/-- The equations are linear with real coefficients: the real parts of a solution form a
solution. -/
theorem maxwellD_realPart {D E B : VectorField ℂ} {x : FourVector} (h : MaxwellD D E B x)
    (hD : Differentiable ℝ D) (hE : Differentiable ℝ E) (hB : Differentiable ℝ B) :
    MaxwellD (realPart D) (realPart E) (realPart B) x := by
  set L : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM
  have hd : ∀ {F : VectorField ℂ}, Differentiable ℝ F → ∀ (i : Fin 3) (μ : Fin 4),
      partialDeriv μ (fun y => mapField L F y i) x = L (partialDeriv μ (fun y => F y i) x) :=
    fun hF i μ => partialDeriv_clm_comp L (differentiable_pi.1 hF i x) μ
  have dv : ∀ {F : VectorField ℂ}, Differentiable ℝ F →
      spatialDiv (mapField L F) x = L (spatialDiv F x) := by
    intro F hF
    simp only [spatialDiv, hd hF, map_sum]
  have cl : ∀ {F : VectorField ℂ}, Differentiable ℝ F → ∀ i,
      spatialCurl (mapField L F) x i = L (spatialCurl F x i) := by
    intro F hF i
    fin_cases i <;> simp [spatialCurl, hd hF]
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [realPart, dv hD, h.gauss, map_zero]
  · rw [realPart, realPart, cl hB, hd hD, h.ampere]
  · rw [realPart, dv hB, h.gauss_magnetism, map_zero]
  · rw [realPart, realPart, cl hE, hd hB, h.faraday, map_neg]

/-- The amplitude `a(1, i, 0)` of circularly polarized light that runs along `z`. -/
noncomputable def circularAmplitude (a : ℝ) : Fin 3 → ℂ := ![(a : ℂ), a * I, 0]

/-- The square `|E|²` of a real field, stored as a complex field. -/
noncomputable def fieldSq (E : VectorField ℂ) (x : FourVector) : ℝ := ∑ i, (E x i).re ^ 2

/-- The real field of a circularly polarized wave has a constant length. -/
theorem fieldSq_circular (a n ω : ℝ) (x : FourVector) :
    fieldSq (realPart (planeWave (waveVector n ω ![0, 0, 1]) ω (circularAmplitude a))) x
      = a ^ 2 := by
  set θ : ℝ := n * ω * x 3 - ω * x 0 with hθ
  have hp : phase (waveVector n ω ![0, 0, 1]) ω x = exp (θ * I) := by
    rw [phase, phaseExponent_apply, hθ]
    congr 1
    simp [waveVector, complexVector]
    ring
  have h := Real.cos_sq_add_sin_sq θ
  simp only [fieldSq, realPart, mapField, ContinuousLinearMap.comp_apply, reCLM_apply,
    ofRealCLM_apply, ofReal_re, planeWave, hp, circularAmplitude, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, I_re, I_im,
    ofReal_im, zero_mul, zero_re, zero_im]
  linear_combination a ^ 2 * h

/-- **A circularly polarized wave in a Kerr medium**: with `n² = ε + χa²` the real fields solve
Maxwell's equations with `D = (ε + χ|E|²)E` exactly. -/
theorem maxwellD_circular_kerr {ε χ a n ω : ℝ} (hn : n ^ 2 = ε + χ * a ^ 2) (x : FourVector) :
    let E := realPart (planeWave (waveVector n ω ![0, 0, 1]) ω (circularAmplitude a))
    let B := realPart (planeWave (waveVector n ω ![0, 0, 1]) ω
      ((n : ℂ) • ![-(a * I), (a : ℂ), 0]))
    MaxwellD (fun y => ((ε + χ * fieldSq E y : ℝ) : ℂ) • E y) E B x := by
  intro E B
  set k := waveVector n ω ![0, 0, 1] with hk
  set e := circularAmplitude a with he
  set b : Fin 3 → ℂ := (n : ℂ) • ![-(a * I), (a : ℂ), 0] with hb
  set d : Fin 3 → ℂ := ((n ^ 2 : ℝ) : ℂ) • e with hd
  have hw : IsDisplacementWave k ω d e b := by
    have hk' : k = ![0, 0, (n : ℂ) * ω] := by
      funext i
      fin_cases i <;> simp [hk, waveVector, complexVector]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hk', hd, he, circularAmplitude, dotProduct, Fin.sum_univ_three]
    · funext i
      rw [hk', hd, he, hb]
      fin_cases i <;> simp [circularAmplitude, cross_apply] <;> ring_nf
    · simp [hk', hb, dotProduct, Fin.sum_univ_three]
    · funext i
      rw [hk', he, hb]
      fin_cases i <;> simp [circularAmplitude, cross_apply] <;> ring_nf
  have hdiff : ∀ a : Fin 3 → ℂ, Differentiable ℝ (planeWave k ω a) := fun a =>
    (contDiff_planeWave k ω a (n := 1)).differentiable one_ne_zero
  have h := maxwellD_realPart ((maxwellD_planeWave_iff k ω d e b x).2 hw) (hdiff d) (hdiff e)
    (hdiff b)
  have hD : (fun y => ((ε + χ * fieldSq E y : ℝ) : ℂ) • E y) = realPart (planeWave k ω d) := by
    funext y i
    have hf : fieldSq E y = a ^ 2 := fieldSq_circular a n ω y
    have hdi : planeWave k ω d y i = ((n ^ 2 : ℝ) : ℂ) * planeWave k ω e y i := by
      simp only [planeWave, hd, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [Pi.smul_apply, hf, ← hn, smul_eq_mul]
    simp only [E, realPart, mapField, ContinuousLinearMap.comp_apply, reCLM_apply,
      ofRealCLM_apply, ← hk, ← he, hdi, re_ofReal_mul, ofReal_mul]
  rw [hD]
  exact h

end PhysicsMath.Optics.NonlinearOptics
