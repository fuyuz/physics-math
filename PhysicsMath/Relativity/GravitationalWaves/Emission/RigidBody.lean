module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import PhysicsMath.Electromagnetism.Multipoles.Expansion
public import PhysicsMath.Relativity.GravitationalWaves.Emission.Quadrupole

/-!
# Which bodies radiate: spherical sources and rigid rotation

In the leading far field of a slow source a spherically symmetric source does not radiate, and
neither does a body that turns about an axis of symmetry. A rigid body that turns about a principal
axis with the angular velocity `Ω` radiates `P = (32/5)(G/c⁵)(I₁ - I₂)² Ω⁶`, where `I₁` and `I₂` are
the moments of inertia about the other two principal axes, and the wave has the frequency `2Ω`.

## Physical assumptions
- The quadrupole formula, `Emission/Quadrupole.lean`, with its assumptions. For a spherical source
  the statement is about a `ConservedSource`.
- **A rigid body is an input**: the density at the time `t` is the density at `t = 0`, rotated. The
  forces that hold the body together are not treated: their stresses belong to the conserved source
  and are small compared with the mass density.

## Main definitions
- `rotationAboutAxis θ`, `secondMassMoment ρ`, `rotatingMoment A B C Ω`

## Main results
- `momentFarField_eq_zero_of_isRadial`: **no radiation from a spherical source**
- `secondMassMoment_rotated`: the second moment of a rotated density
- `momentFarField_rotatingMoment_self`, `quadrupolePower_rotatingMoment`
- `periodic_momentFarField_rotatingMoment`: the wave has the period `π/Ω`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Multipoles
open scoped Real ContDiff

namespace PhysicsMath.Relativity.GravitationalWaves

/-! ### Spherical sources -/

/-- A second moment that is a multiple of the unit matrix gives no wave. -/
theorem momentFarField_eq_zero_of_smul_one {I : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ → ℝ}
    (hI : ∀ s, I s = f s • 1) (κ u : ℝ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    momentFarField κ I n u = 0 := by
  have e : (Matrix.of fun i j => -(κ / (4 * π)) * iteratedDeriv 2 (fun s => I s i j) u)
      = (-(κ / (4 * π)) * iteratedDeriv 2 f u) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    have h : (fun s => I s i j) = fun s => f s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      funext s
      rw [hI, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.of_apply, h, iteratedDeriv_mul_const_field, Matrix.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [momentFarField, e, transverseProjection_smul, transverseProjection_one hn, smul_zero]

/-- **A spherical source does not radiate**: if the energy density of a conserved source depends
only on the distance from a centre and on the time, its slow far field vanishes. -/
theorem momentFarField_eq_zero_of_isRadial {R : ℝ} (T : ConservedSource R)
    (h : ∀ u, IsRadial fun y => T.stress (Fin.cons u y) 0 0) (κ u : ℝ) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) : momentFarField κ T.secondMoment n u = 0 := by
  set ρ : ℝ → (Fin 3 → ℝ) → ℝ := fun s y => T.stress (Fin.cons s y) 0 0 with hρ
  refine momentFarField_eq_zero_of_smul_one
    (f := fun s => (∫ y, radiusSq y * ρ s y) / 3) (fun s => ?_) κ u hn
  have hc : Continuous (ρ s) := (T.smooth 0 0).continuous.comp
    (continuous_const.finCons continuous_id : Continuous fun y : Fin 3 → ℝ =>
      (Fin.cons s y : Fin 4 → ℝ))
  have hs : ∀ y, R < radius y → ρ s y = 0 := fun y hy => by
    have h0 := T.supported (Fin.cons s y) (by rwa [Fin.tail_cons (α := fun _ => ℝ)])
    simp only [hρ, h0, Matrix.zero_apply]
  have hint : Integrable (ρ s) := by
    refine hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun y hy => ?_)
    rw [mem_closedBall_zero_iff, not_le] at hy
    exact hs y (hy.trans_le (norm_le_radius y))
  have hq := quadrupoleMoment_radial (h s) hint hs
  have hsq : Continuous fun y : Fin 3 → ℝ => radiusSq y := by
    unfold radiusSq
    fun_prop
  ext i j
  have hij : ∫ y : Fin 3 → ℝ,
      (3 * y i * y j - radiusSq y * if i = j then 1 else 0) * ρ s y = 0 :=
    congrFun (congrFun hq i) j
  have e : ∀ y : Fin 3 → ℝ, (3 * y i * y j - radiusSq y * if i = j then 1 else 0) * ρ s y
      = 3 * (ρ s y * (y i * y j)) - (radiusSq y * ρ s y) * (if i = j then 1 else 0) :=
    fun y => by ring
  have i1 : Integrable fun y => ρ s y * (y i * y j) := by
    simpa only [mul_comm] using integrable_mul_density hint hs
      (f := fun y => y i * y j) (by fun_prop)
  have i2 := integrable_mul_density hint hs hsq
  simp only [e] at hij
  rw [integral_sub (i1.const_mul 3) (i2.mul_const _), integral_const_mul, integral_mul_const,
    sub_eq_zero] at hij
  have hI : T.secondMoment s i j = ∫ y, ρ s y * (y i * y j) := rfl
  rw [hI, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  linear_combination hij / 3

/-! ### Rigid rotation -/

/-- The rotation by the angle `θ` about the third axis of space. -/
noncomputable def rotationAboutAxis (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The second mass moment `∫ ρ y_i y_j` of a mass density. -/
noncomputable def secondMassMoment (ρ : (Fin 3 → ℝ) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ∫ y, ρ y * (y i * y j)

/-- The second moment of a body with the principal second moments `A`, `B`, `C` (along the axes at
`t = 0`) that turns about the third axis with the angular velocity `Ω`. -/
noncomputable def rotatingMoment (A B C Ω t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(A + B) / 2 + (A - B) / 2 * Real.cos (2 * Ω * t), (A - B) / 2 * Real.sin (2 * Ω * t), 0;
    (A - B) / 2 * Real.sin (2 * Ω * t), (A + B) / 2 - (A - B) / 2 * Real.cos (2 * Ω * t), 0;
    0, 0, C]

theorem rotatingMoment_isSymm (A B C Ω t : ℝ) : (rotatingMoment A B C Ω t).IsSymm :=
  IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [rotatingMoment]

/-- `R(Ωt) diag(A, B, C) R(Ωt)ᵀ`. -/
theorem rotationAboutAxis_mul_diagonal (A B C Ω t : ℝ) :
    rotationAboutAxis (Ω * t) * diagonal ![A, B, C] * (rotationAboutAxis (Ω * t))ᵀ
      = rotatingMoment A B C Ω t := by
  have h2 : 2 * Ω * t = 2 * (Ω * t) := by ring
  have hp := Real.sin_sq_add_cos_sq (Ω * t)
  have hd : diagonal ![A, B, C] = !![A, 0, 0; 0, B, 0; 0, 0, C] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal]
  rw [hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationAboutAxis, rotatingMoment, Matrix.mul_apply, Fin.sum_univ_three,
      h2, Real.cos_two_mul, Real.sin_two_mul] <;> first
      | ring1
      | linear_combination B * hp
      | linear_combination A * hp

/-- **The second moment of a rotated density** `ρ(R⁻¹ y)` is `R M Rᵀ`. -/
theorem secondMassMoment_rotated {ρ : (Fin 3 → ℝ) → ℝ}
    (hi : ∀ i j : Fin 3, Integrable fun y => ρ y * (y i * y j)) (θ : ℝ) :
    secondMassMoment (fun y => ρ ((rotationAboutAxis θ)ᵀ *ᵥ y))
      = rotationAboutAxis θ * secondMassMoment ρ * (rotationAboutAxis θ)ᵀ := by
  set Q := rotationAboutAxis θ with hQ
  have horth : Qᵀ * Q = 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hQ, rotationAboutAxis, Matrix.mul_apply, Fin.sum_univ_three] <;> first
        | ring1
        | linear_combination h
  have horth' : Q * Qᵀ = 1 := mul_eq_one_comm.1 horth
  have hdet : Q.det = 1 := by
    rw [hQ, rotationAboutAxis, det_fin_three]
    simp
    linear_combination Real.sin_sq_add_cos_sq θ
  have hmp : MeasurePreserving (mulVecLin Q) volume volume := by
    refine ⟨(mulVecLin Q).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  have hemb : MeasurableEmbedding (mulVecLin Q) := by
    refine (Continuous.measurableEmbedding
      (mulVecLin Q).continuous_of_finiteDimensional fun a b hab => ?_)
    have h := congrArg (Qᵀ *ᵥ ·) hab
    simpa [mulVec_mulVec, horth] using h
  ext i j
  have h1 := hmp.integral_comp hemb fun y => ρ (Qᵀ *ᵥ y) * (y i * y j)
  simp only [mulVecLin_apply, mulVec_mulVec, horth, one_mulVec] at h1
  have e : ∀ y : Fin 3 → ℝ, ρ y * ((Q *ᵥ y) i * (Q *ᵥ y) j)
      = ∑ a, ∑ b, Q i a * Q j b * (ρ y * (y a * y b)) := fun y => by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hint : ∀ a b : Fin 3, Integrable fun y => Q i a * Q j b * (ρ y * (y a * y b)) :=
    fun a b => (hi a b).const_mul _
  simp only [secondMassMoment, Matrix.of_apply]
  rw [← h1]
  simp only [e]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x k => Q i k * (∫ y, ρ y * (y k * y x)) * Q j x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  ring

/-- **A rigidly rotating body**: if the axes are principal axes of the density `ρ` at `t = 0`, the
second moment of the rotated density is `rotatingMoment`. -/
theorem secondMassMoment_rotating {ρ : (Fin 3 → ℝ) → ℝ}
    (hi : ∀ i j : Fin 3, Integrable fun y => ρ y * (y i * y j)) {A B C : ℝ}
    (hA : secondMassMoment ρ = diagonal ![A, B, C]) (Ω t : ℝ) :
    secondMassMoment (fun y => ρ ((rotationAboutAxis (Ω * t))ᵀ *ᵥ y))
      = rotatingMoment A B C Ω t := by
  rw [secondMassMoment_rotated hi, hA, rotationAboutAxis_mul_diagonal]

/-- The entries of `rotatingMoment` are a constant plus `cos 2Ωt` and `sin 2Ωt`. -/
theorem rotatingMoment_apply (A B C Ω t : ℝ) (i j : Fin 3) :
    rotatingMoment A B C Ω t i j
      = !![(A + B) / 2, 0, 0; 0, (A + B) / 2, 0; 0, 0, C] i j
        + (!![(A - B) / 2, 0, 0; 0, -((A - B) / 2), 0; 0, 0, 0] i j * Real.cos (2 * Ω * t)
          + !![0, (A - B) / 2, 0; (A - B) / 2, 0, 0; 0, 0, 0] i j * Real.sin (2 * Ω * t)) := by
  fin_cases i <;> fin_cases j <;> simp [rotatingMoment, sub_eq_add_neg]

theorem contDiff_rotatingMoment (A B C Ω : ℝ) (i j : Fin 3) :
    ContDiff ℝ ∞ fun t => rotatingMoment A B C Ω t i j := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Ω * t := contDiff_const.mul contDiff_id
  simp only [rotatingMoment_apply]
  exact contDiff_const.add ((contDiff_const.mul (Real.contDiff_cos.comp h)).add
    (contDiff_const.mul (Real.contDiff_sin.comp h)))

private theorem deriv_harmonic (p q w : ℝ) :
    deriv (fun t => p * Real.cos (w * t) + q * Real.sin (w * t))
      = fun t => q * w * Real.cos (w * t) + -(p * w) * Real.sin (w * t) := by
  funext t
  have h : HasDerivAt (fun t => w * t) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  refine ((h.cos.const_mul p).fun_add (h.sin.const_mul q)).deriv.trans ?_
  ring

private theorem iteratedDeriv_two_harmonic (c p q w t : ℝ) :
    iteratedDeriv 2 (fun t => c + (p * Real.cos (w * t) + q * Real.sin (w * t))) t
      = -w ^ 2 * (p * Real.cos (w * t) + q * Real.sin (w * t)) := by
  have h : deriv (fun t => c + (p * Real.cos (w * t) + q * Real.sin (w * t)))
      = fun t => q * w * Real.cos (w * t) + -(p * w) * Real.sin (w * t) := by
    rw [← deriv_harmonic]
    exact funext fun t => deriv_const_add _
  rw [iteratedDeriv_succ, iteratedDeriv_one, h, deriv_harmonic]
  ring

private theorem iteratedDeriv_three_harmonic (c p q w t : ℝ) :
    iteratedDeriv 3 (fun t => c + (p * Real.cos (w * t) + q * Real.sin (w * t))) t
      = w ^ 3 * (p * Real.sin (w * t) - q * Real.cos (w * t)) := by
  have h : iteratedDeriv 2 (fun t => c + (p * Real.cos (w * t) + q * Real.sin (w * t)))
      = fun t => -w ^ 2 * p * Real.cos (w * t) + -w ^ 2 * q * Real.sin (w * t) := by
    funext t
    rw [iteratedDeriv_two_harmonic]
    ring
  rw [iteratedDeriv_succ, h, deriv_harmonic]
  ring

/-- The second time derivative of the rotating moment. -/
theorem iteratedDeriv_two_rotatingMoment (A B C Ω t : ℝ) (i j : Fin 3) :
    iteratedDeriv 2 (fun s => rotatingMoment A B C Ω s i j) t
      = -(2 * Ω) ^ 2
        * (!![(A - B) / 2, 0, 0; 0, -((A - B) / 2), 0; 0, 0, 0] i j * Real.cos (2 * Ω * t)
          + !![0, (A - B) / 2, 0; (A - B) / 2, 0, 0; 0, 0, 0] i j * Real.sin (2 * Ω * t)) := by
  simp only [rotatingMoment_apply]
  exact iteratedDeriv_two_harmonic _ _ _ _ _

/-- **A body that turns about an axis of symmetry**, `A = B`, has a constant second moment and no
wave. -/
theorem momentFarField_rotatingMoment_self (A C Ω κ u : ℝ) (n : Fin 3 → ℝ) :
    momentFarField κ (rotatingMoment A A C Ω) n u = 0 := by
  have e : (Matrix.of fun i j => -(κ / (4 * π))
      * iteratedDeriv 2 (fun s => rotatingMoment A A C Ω s i j) u)
      = (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    rw [Matrix.of_apply, iteratedDeriv_two_rotatingMoment]
    fin_cases i <;> fin_cases j <;> simp
  rw [momentFarField, e, transverseProjection_smul, zero_smul]

/-- **The power of a rotating body**:
`P = (32/5)(G/c⁵)(I₁ - I₂)² Ω⁶` with the moments of inertia `I₁ = B + C` and `I₂ = A + C` about the
first and the second axis. -/
theorem quadrupolePower_rotatingMoment (G c A B C Ω t : ℝ) :
    quadrupolePower G c (rotatingMoment A B C Ω) t
      = 32 / 5 * (G / c ^ 5) * ((B + C) - (A + C)) ^ 2 * Ω ^ 6 := by
  have h3 : ∀ i j : Fin 3,
      iteratedDeriv 3 (fun s => tracelessPart (rotatingMoment A B C Ω s) i j) t
        = (2 * Ω) ^ 3
          * (!![(A - B) / 2, 0, 0; 0, -((A - B) / 2), 0; 0, 0, 0] i j * Real.sin (2 * Ω * t)
            - !![0, (A - B) / 2, 0; (A - B) / 2, 0, 0; 0, 0, 0] i j * Real.cos (2 * Ω * t)) := by
    intro i j
    have htr : ∀ s, (rotatingMoment A B C Ω s).trace = A + B + C := fun s => by
      simp [rotatingMoment, trace_fin_three]
    have e : (fun s => tracelessPart (rotatingMoment A B C Ω s) i j)
        = fun s => (!![(A + B) / 2, 0, 0; 0, (A + B) / 2, 0; 0, 0, C] i j
            - (A + B + C) / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
          + (!![(A - B) / 2, 0, 0; 0, -((A - B) / 2), 0; 0, 0, 0] i j * Real.cos (2 * Ω * s)
            + !![0, (A - B) / 2, 0; (A - B) / 2, 0, 0; 0, 0, 0] i j * Real.sin (2 * Ω * s)) := by
      funext s
      rw [tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htr,
        rotatingMoment_apply]
      ring
    rw [e]
    exact iteratedDeriv_three_harmonic _ _ _ _ _
  have hp := Real.sin_sq_add_cos_sq (2 * Ω * t)
  simp only [quadrupolePower, h3]
  simp [Fin.sum_univ_three]
  linear_combination (32 / 5 * (G / c ^ 5) * (A - B) ^ 2 * Ω ^ 6) * hp

/-- **The wave of a rotating body has the frequency `2Ω`**: the field at the retarded time `u = c t`
has the period `π c/Ω`. -/
theorem periodic_momentFarField_rotatingMoment {Ω c : ℝ} (hΩ : Ω ≠ 0) (hc : c ≠ 0)
    (A B C κ : ℝ) (n : Fin 3 → ℝ) :
    Function.Periodic (momentFarField κ (fun u => c ^ 2 • rotatingMoment A B C Ω (u / c)) n)
      (π * c / Ω) := by
  intro u
  have h : Function.Periodic (fun u => c ^ 2 • rotatingMoment A B C Ω (u / c)) (π * c / Ω) := by
    intro s
    have e : 2 * Ω * ((s + π * c / Ω) / c) = 2 * Ω * (s / c) + 2 * π := by
      field_simp
    simp only [rotatingMoment, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2 : ∀ i j : Fin 3, iteratedDeriv 2
        (fun s => (c ^ 2 • rotatingMoment A B C Ω (s / c)) i j) (u + π * c / Ω)
      = iteratedDeriv 2 (fun s => (c ^ 2 • rotatingMoment A B C Ω (s / c)) i j) u := by
    intro i j
    have e : (fun s => (c ^ 2 • rotatingMoment A B C Ω ((s + π * c / Ω) / c)) i j)
        = fun s => (c ^ 2 • rotatingMoment A B C Ω (s / c)) i j :=
      funext fun s => congrFun (congrFun (h s) i) j
    have hs := congrFun (iteratedDeriv_comp_add_const 2
      (fun s => (c ^ 2 • rotatingMoment A B C Ω (s / c)) i j) (π * c / Ω)) u
    rw [e] at hs
    exact hs.symm
  simp only [momentFarField, h2]

end PhysicsMath.Relativity.GravitationalWaves
