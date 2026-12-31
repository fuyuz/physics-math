module

public import PhysicsMath.Optics.Crystals.Basic

/-!
# Rotation of the plane of polarization

In a medium with `D = εE + ig ẑ × E` the two waves along `z` are circularly polarized, with
`n² = ε ± g`. Linearly polarized light is a superposition of the two, and its direction turns by
`φ = (n₊ - n₋)ωL/2` over the length `L`. If the light is sent back, the angle **doubles** (Faraday
effect). In a medium with natural optical activity `D = εE + γ ∇ × E` it returns to zero instead.

## Physical assumptions
The macroscopic Maxwell equations with `H = B`. The **response of the material** is an input that
describes it, at one frequency `ω`: `D = εE + ig ẑ × E` with real `ε, g` (magnetized along `z`),
or `D = εE + γ ∇ × E` with real `ε, γ` (natural optical activity). Absorption is left out. The
reflection at the end of the medium is not modelled: the returning waves are taken to have the
field of the incoming ones at `z = L`.

`Crystals/Oscillators.lean` derives `ε` and `g` from charges on springs in a magnetic field.

Not covered: waves in other directions than the magnetization, and the reflection at the faces.

## Main results
- `eq_circular_of_isGyroWave`: the waves along `z` are circular with `n² = ε ± g`
- `maxwellD_gyro`, `linear_rotation`: the rotation of linearly polarized light
- `faraday_return`: on the way back the angle doubles
- `maxwellD_natural`, `natural_return`: with natural activity it goes back to zero

## References
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media* (Course of Theoretical
  Physics, vol. 8)
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.Crystals

/-- The response `D = εe + ig ẑ × e` of a medium that is magnetized along `z`. -/
noncomputable def gyroDisplacement (ε g : ℝ) (e : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![ε * e 0 - I * g * e 1, ε * e 1 + I * g * e 0, ε * e 2]

theorem gyroDisplacement_add (ε g : ℝ) (e e' : Fin 3 → ℂ) :
    gyroDisplacement ε g (e + e') = gyroDisplacement ε g e + gyroDisplacement ε g e' := by
  funext i
  fin_cases i <;> simp [gyroDisplacement] <;> ring

/-- The amplitude `(1, σi, 0)` of circularly polarized light; `σ = ±1`. -/
noncomputable def circular (σ : ℝ) : Fin 3 → ℂ := ![1, σ * I, 0]

/-- The amplitude of `B` of the circular wave with the wave vector `(0, 0, κ)`. -/
noncomputable def circularB (κ ω σ : ℝ) : Fin 3 → ℂ := ((κ / ω : ℝ) : ℂ) • ![-(σ * I), 1, 0]

/-- For `σ² = 1` the response to circular light is `(ε + σg) e`. -/
theorem gyroDisplacement_smul_circular (ε g : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (c : ℂ) :
    gyroDisplacement ε g (c • circular σ) = ((ε + σ * g : ℝ) : ℂ) • c • circular σ := by
  have h : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  funext i
  fin_cases i
  · simp [gyroDisplacement, circular]
    linear_combination (-(c * g * σ)) * I_sq
  · simp [gyroDisplacement, circular]
    linear_combination (-(c * I * g)) * h
  · simp [gyroDisplacement, circular]

/-- A circular wave with `κ² = ω²m` in a medium that responds with `D = m e`. -/
theorem isDisplacementWave_circular {κ ω σ m : ℝ} (hω : ω ≠ 0) (hσ : σ ^ 2 = 1)
    (h : κ ^ 2 = ω ^ 2 * m) (c : ℂ) :
    IsDisplacementWave ![0, 0, (κ : ℂ)] ω ((m : ℂ) • c • circular σ) (c • circular σ)
      (c • circularB κ ω σ) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hs : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have h' : (κ : ℂ) ^ 2 = ω ^ 2 * m := by exact_mod_cast h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [circular, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> simp [circular, circularB, cross_apply] <;> field_simp
    · linear_combination c * h'
    · linear_combination (c * σ) * h'
  · simp [circularB, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> simp [circular, circularB, cross_apply] <;> field_simp

/-- **The waves along `z` are circular**: a wave with the wave number `nω` along `z` has
`n² = ε + g` and `E ∝ (1, i, 0)`, or `n² = ε - g` and `E ∝ (1, -i, 0)`. -/
theorem eq_circular_of_isGyroWave {ε g n ω : ℝ} (hε : ε ≠ 0) (hg : g ≠ 0) (hω : ω ≠ 0)
    {e b : Fin 3 → ℂ}
    (h : IsDisplacementWave ![0, 0, ((n * ω : ℝ) : ℂ)] ω (gyroDisplacement ε g e) e b)
    (he : e ≠ 0) :
    (n ^ 2 = ε + g ∧ e = e 0 • circular 1) ∨ (n ^ 2 = ε - g ∧ e = e 0 • circular (-1)) := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have key : (ω : ℂ) ^ 2 • gyroDisplacement ε g e
      = ((n * ω : ℝ) : ℂ) ^ 2 • ![e 0, e 1, 0] := by
    have h1 := congrArg (![0, 0, ((n * ω : ℝ) : ℂ)] ⨯₃ ·) h.cross_E
    simp only [map_smul, h.cross_B] at h1
    rw [smul_neg, smul_smul, ← sq] at h1
    rw [← neg_neg ((ω : ℂ) ^ 2 • gyroDisplacement ε g e), ← h1]
    funext i
    fin_cases i <;> simp [cross_apply] <;> ring
  have c0 : (ε : ℂ) * e 0 - I * g * e 1 = (n : ℂ) ^ 2 * e 0 := by
    have := congrFun key 0
    simp [gyroDisplacement] at this
    refine mul_left_cancel₀ (pow_ne_zero 2 hω') ?_
    linear_combination this
  have c1 : (ε : ℂ) * e 1 + I * g * e 0 = (n : ℂ) ^ 2 * e 1 := by
    have := congrFun key 1
    simp [gyroDisplacement] at this
    refine mul_left_cancel₀ (pow_ne_zero 2 hω') ?_
    linear_combination this
  have e2 : e 2 = 0 := by
    have := congrFun key 2
    simp [gyroDisplacement, hω, hε] at this
    exact this
  have h0 : e 0 ≠ 0 := by
    intro h0
    refine he (funext fun i => ?_)
    have h1 : e 1 = 0 := by
      rw [h0, mul_zero, mul_zero, zero_sub, neg_eq_zero] at c0
      exact (mul_eq_zero.1 c0).resolve_left (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hg))
    fin_cases i <;> assumption
  have hδ : ((ε : ℂ) - n ^ 2) ^ 2 = g ^ 2 := by
    refine mul_right_cancel₀ h0 ?_
    linear_combination ((ε : ℂ) - n ^ 2) * c0 + I * g * c1 - (g : ℂ) ^ 2 * e 0 * I_sq
  have vec : ∀ σ : ℝ, e 1 = σ * I * e 0 → e = e 0 • circular σ := by
    intro σ h1
    funext i
    fin_cases i <;> simp [circular, e2, h1, mul_comm]
  have hg' : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hg
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hδ with hd | hd
  · refine Or.inr ⟨?_, vec (-1) ?_⟩
    · have : (n : ℂ) ^ 2 = ε - g := by linear_combination -hd
      exact_mod_cast this
    · refine mul_left_cancel₀ (mul_ne_zero I_ne_zero hg') ?_
      push_cast
      linear_combination -c0 + e 0 * hd + (g : ℂ) * e 0 * I_sq
  · refine Or.inl ⟨?_, vec 1 ?_⟩
    · have : (n : ℂ) ^ 2 = ε + g := by linear_combination -hd
      exact_mod_cast this
    · refine mul_left_cancel₀ (mul_ne_zero I_ne_zero hg') ?_
      push_cast
      linear_combination -c0 + e 0 * hd - (g : ℂ) * e 0 * I_sq

/-! ### Superposition of the two circular waves -/

/-- The sum of a right and a left circular wave with the wave vectors `(0, 0, κ₁)`,
`(0, 0, κ₂)` and the coefficients `c₁, c₂`. -/
noncomputable def twoCircular (κ₁ κ₂ ω : ℝ) (c₁ c₂ : ℂ) : VectorField ℂ :=
  planeWave ![0, 0, (κ₁ : ℂ)] ω (c₁ • circular 1)
    + planeWave ![0, 0, (κ₂ : ℂ)] ω (c₂ • circular (-1))

/-- The magnetic field of `twoCircular`. -/
noncomputable def twoCircularB (κ₁ κ₂ ω : ℝ) (c₁ c₂ : ℂ) : VectorField ℂ :=
  planeWave ![0, 0, (κ₁ : ℂ)] ω (c₁ • circularB κ₁ ω 1)
    + planeWave ![0, 0, (κ₂ : ℂ)] ω (c₂ • circularB κ₂ ω (-1))

private theorem differentiable_planeWave (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) :
    Differentiable ℝ (planeWave k ω a) :=
  (contDiff_planeWave k ω a (n := 1)).differentiable one_ne_zero

/-- Two circular waves with `κᵢ² = ω²mᵢ` solve Maxwell's equations with the displacement
`m₁E₊ + m₂E₋`. -/
theorem maxwellD_twoCircular {κ₁ κ₂ ω m₁ m₂ : ℝ} (hω : ω ≠ 0) (h₁ : κ₁ ^ 2 = ω ^ 2 * m₁)
    (h₂ : κ₂ ^ 2 = ω ^ 2 * m₂) (c₁ c₂ : ℂ) (x : FourVector) :
    MaxwellD (planeWave ![0, 0, (κ₁ : ℂ)] ω ((m₁ : ℂ) • c₁ • circular 1)
        + planeWave ![0, 0, (κ₂ : ℂ)] ω ((m₂ : ℂ) • c₂ • circular (-1)))
      (twoCircular κ₁ κ₂ ω c₁ c₂) (twoCircularB κ₁ κ₂ ω c₁ c₂) x :=
  MaxwellD.add
    ((maxwellD_planeWave_iff _ _ _ _ _ x).2
      (isDisplacementWave_circular hω (one_pow 2) h₁ c₁))
    ((maxwellD_planeWave_iff _ _ _ _ _ x).2
      (isDisplacementWave_circular hω neg_one_sq h₂ c₂))
    (differentiable_planeWave _ _ _) (differentiable_planeWave _ _ _)
    (differentiable_planeWave _ _ _) (differentiable_planeWave _ _ _)
    (differentiable_planeWave _ _ _) (differentiable_planeWave _ _ _)

/-- **Solutions in the magnetized medium**: `n₁² = ε + g` for the right and `n₂² = ε - g` for the
left circular wave. The signs of `n₁, n₂` give the direction of propagation. -/
theorem maxwellD_gyro {ε g n₁ n₂ ω : ℝ} (hω : ω ≠ 0) (h₁ : n₁ ^ 2 = ε + g)
    (h₂ : n₂ ^ 2 = ε - g) (c₁ c₂ : ℂ) (x : FourVector) :
    MaxwellD (fun y => gyroDisplacement ε g (twoCircular (n₁ * ω) (n₂ * ω) ω c₁ c₂ y))
      (twoCircular (n₁ * ω) (n₂ * ω) ω c₁ c₂) (twoCircularB (n₁ * ω) (n₂ * ω) ω c₁ c₂) x := by
  have h := maxwellD_twoCircular (κ₁ := n₁ * ω) (κ₂ := n₂ * ω) (m₁ := ε + g) (m₂ := ε - g) hω
    (by rw [← h₁]; ring) (by rw [← h₂]; ring) c₁ c₂ x
  convert h using 1
  funext y
  have s : ∀ (k : Fin 3 → ℂ) (a : Fin 3 → ℂ), planeWave k ω a y = phase k ω y • a :=
    fun k a => funext fun i => mul_comm _ _
  have r := gyroDisplacement_smul_circular ε g (one_pow 2)
  have l := gyroDisplacement_smul_circular ε g neg_one_sq
  simp only [twoCircular, Pi.add_apply, s, gyroDisplacement_add, smul_smul] at r l ⊢
  rw [r, l]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- At the height `z = L` two circular waves with half amplitudes form linearly polarized light at
the angle `-φ`, with `φ = (κ₁ - κ₂)L/2`. -/
theorem linear_rotation (κ₁ κ₂ ω : ℝ) (x : FourVector) :
    twoCircular κ₁ κ₂ ω (1 / 2) (1 / 2) x
      = exp (I * (((κ₁ + κ₂) / 2 * x 3 - ω * x 0 : ℝ) : ℂ)) •
        ![(Real.cos ((κ₁ - κ₂) / 2 * x 3) : ℂ), -(Real.sin ((κ₁ - κ₂) / 2 * x 3) : ℂ), 0] := by
  set m : ℝ := (κ₁ + κ₂) / 2 * x 3 - ω * x 0 with hm
  set φ : ℝ := (κ₁ - κ₂) / 2 * x 3 with hφ
  have p : ∀ κ : ℝ, phase ![0, 0, (κ : ℂ)] ω x = exp (I * ((κ * x 3 - ω * x 0 : ℝ) : ℂ)) := by
    intro κ
    rw [phase, phaseExponent_apply]
    congr 2
    simp
  have p1 : phase ![0, 0, (κ₁ : ℂ)] ω x = exp (I * m) * exp (φ * I) := by
    rw [p, ← exp_add]
    congr 1
    rw [hm, hφ]
    push_cast
    ring
  have p2 : phase ![0, 0, (κ₂ : ℂ)] ω x = exp (I * m) * exp (-φ * I) := by
    rw [p, ← exp_add]
    congr 1
    rw [hm, hφ]
    push_cast
    ring
  funext i
  simp only [twoCircular, Pi.add_apply, planeWave, p1, p2]
  rw [ofReal_cos, ofReal_sin, Complex.cos, Complex.sin]
  fin_cases i <;> simp [circular] <;> ring

/-- **The Faraday effect adds up.** Waves that run back (`κ → -κ`, same two indices) and have the
field of the incoming light at `z = L` arrive at `z = 0` turned by twice the angle. -/
theorem faraday_return (κ₁ κ₂ ω L t : ℝ) :
    let back := twoCircular (-κ₁) (-κ₂) ω (exp (2 * I * κ₁ * L) / 2) (exp (2 * I * κ₂ * L) / 2)
    back ![t, 0, 0, L] = twoCircular κ₁ κ₂ ω (1 / 2) (1 / 2) ![t, 0, 0, L] ∧
      back ![t, 0, 0, 0]
        = exp (I * (((κ₁ + κ₂) * L - ω * t : ℝ) : ℂ)) •
          ![(Real.cos ((κ₁ - κ₂) * L) : ℂ), -(Real.sin ((κ₁ - κ₂) * L) : ℂ), 0] := by
  intro back
  have key : ∀ (κ z : ℝ), phase ![0, 0, (κ : ℂ)] ω ![t, 0, 0, z]
      = exp (I * κ * z - I * ω * t) := by
    intro κ z
    rw [phase, phaseExponent_apply]
    congr 1
    simp
    ring
  constructor
  · funext i
    simp only [back, twoCircular, Pi.add_apply, planeWave, key, Pi.smul_apply, smul_eq_mul]
    have h : ∀ κ : ℝ, exp (2 * I * κ * L) / 2 * exp (I * (-κ : ℝ) * L - I * ω * t)
        = 1 / 2 * exp (I * κ * L - I * ω * t) := by
      intro κ
      rw [div_mul_eq_mul_div, ← exp_add, one_div_mul_eq_div]
      congr 2
      push_cast
      ring
    rw [mul_right_comm, h, mul_right_comm _ (circular (-1) i), h, mul_right_comm,
      mul_right_comm _ (exp (I * κ₂ * L - I * ω * t))]
  · have h : back ![t, 0, 0, 0]
        = twoCircular (2 * κ₁) (2 * κ₂) ω (1 / 2) (1 / 2) ![t, 0, 0, L] := by
      funext i
      simp only [back, twoCircular, Pi.add_apply, planeWave, key, Pi.smul_apply, smul_eq_mul]
      have h : ∀ κ κ' : ℝ, exp (2 * I * κ * L) / 2 * exp (I * κ' * (0 : ℝ) - I * ω * t)
          = 1 / 2 * exp (I * (2 * κ : ℝ) * L - I * ω * t) := by
        intro κ κ'
        rw [div_mul_eq_mul_div, ← exp_add, one_div_mul_eq_div]
        congr 2
        push_cast
        ring
      rw [mul_right_comm, h, mul_right_comm _ (circular (-1) i), h, mul_right_comm,
        mul_right_comm _ (exp (I * (2 * κ₂ : ℝ) * L - I * ω * t))]
    rw [h, linear_rotation]
    have a : (2 * κ₁ + 2 * κ₂) / 2 = κ₁ + κ₂ := by ring
    have b : (2 * κ₁ - 2 * κ₂) / 2 = κ₁ - κ₂ := by ring
    simp [a, b]

/-! ### Natural optical activity -/

/-- **Solutions with natural activity** `D = εE + γ∇×E`, for circular waves with the wave numbers
`κ₁, κ₂` (of either sign) that satisfy `κ₁² = ω²(ε + γκ₁)` and `κ₂² = ω²(ε - γκ₂)`. -/
theorem maxwellD_natural {ε γ κ₁ κ₂ ω : ℝ} (hω : ω ≠ 0) (h₁ : κ₁ ^ 2 = ω ^ 2 * (ε + γ * κ₁))
    (h₂ : κ₂ ^ 2 = ω ^ 2 * (ε - γ * κ₂)) (c₁ c₂ : ℂ) (x : FourVector) :
    MaxwellD
      (fun y i => (ε : ℂ) * twoCircular κ₁ κ₂ ω c₁ c₂ y i
        + γ * spatialCurl (twoCircular κ₁ κ₂ ω c₁ c₂) y i)
      (twoCircular κ₁ κ₂ ω c₁ c₂) (twoCircularB κ₁ κ₂ ω c₁ c₂) x := by
  have h := maxwellD_twoCircular hω h₁ h₂ c₁ c₂ x
  convert h using 1
  funext y i
  have hd : ∀ (k a : Fin 3 → ℂ) (j : Fin 3),
      DifferentiableAt ℝ (fun y => planeWave k ω a y j) y :=
    fun k a j => (hasFDerivAt_planeWave k ω a y j).differentiableAt
  have add : ∀ (k k' a a' : Fin 3 → ℂ) (i : Fin 3),
      spatialCurl (planeWave k ω a + planeWave k' ω a') y i
        = spatialCurl (planeWave k ω a) y i + spatialCurl (planeWave k' ω a') y i := by
    intro k k' a a' i
    have key : ∀ (j : Fin 3) (ν : Fin 4),
        partialDeriv ν (fun y => (planeWave k ω a + planeWave k' ω a') y j) y
          = partialDeriv ν (fun y => planeWave k ω a y j) y
            + partialDeriv ν (fun y => planeWave k' ω a' y j) y := by
      intro j ν
      simp only [partialDeriv, Pi.add_apply]
      rw [fderiv_fun_add (hd k a j) (hd k' a' j), _root_.add_apply]
    fin_cases i <;>
      simp only [spatialCurl, key, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> ring
  rw [twoCircular, add, curl_planeWave, curl_planeWave]
  have s : (I : ℂ) ^ 2 = -1 := I_sq
  fin_cases i <;> simp [planeWave, circular, cross_apply] <;> ring_nf
  simp only [s]
  ring

/-- **Natural activity is undone on the way back.** The indices are `n₁ = √(ε + γ²ω²/4) + γω/2`,
`n₂ = √(…) - γω/2` for the two circular waves forward, and they change places backward. The
returning waves with the field of the incoming light at `z = L` arrive at `z = 0` polarized as the
incoming light. -/
theorem natural_return (n₁ n₂ ω L t : ℝ) :
    let back := twoCircular (-(n₂ * ω)) (-(n₁ * ω)) ω (exp (I * ((n₁ + n₂) * ω * L : ℝ)) / 2)
      (exp (I * ((n₁ + n₂) * ω * L : ℝ)) / 2)
    back ![t, 0, 0, L] = twoCircular (n₁ * ω) (n₂ * ω) ω (1 / 2) (1 / 2) ![t, 0, 0, L] ∧
      back ![t, 0, 0, 0]
        = exp (I * (((n₁ + n₂) * ω * L - ω * t : ℝ) : ℂ)) • ![1, 0, 0] := by
  intro back
  have key : ∀ (κ z : ℝ), phase ![0, 0, (κ : ℂ)] ω ![t, 0, 0, z]
      = exp (I * κ * z - I * ω * t) := by
    intro κ z
    rw [phase, phaseExponent_apply]
    congr 1
    simp
    ring
  constructor
  · funext i
    simp only [back, twoCircular, Pi.add_apply, planeWave, key, Pi.smul_apply, smul_eq_mul]
    have h : ∀ a b : ℝ, a + b = n₁ + n₂ →
        exp (I * ((n₁ + n₂) * ω * L : ℝ)) / 2 * exp (I * (-(a * ω) : ℝ) * L - I * ω * t)
          = 1 / 2 * exp (I * (b * ω : ℝ) * L - I * ω * t) := by
      intro a b hab
      rw [← hab, div_mul_eq_mul_div, ← exp_add, one_div_mul_eq_div]
      congr 2
      push_cast
      ring
    rw [mul_right_comm, h n₂ n₁ (add_comm _ _), mul_right_comm _ (circular (-1) i), h n₁ n₂ rfl,
      mul_right_comm, mul_right_comm _ (exp (I * (n₂ * ω : ℝ) * L - I * ω * t))]
  · have h : ∀ κ : ℝ, exp (I * ((n₁ + n₂) * ω * L : ℝ)) / 2
        * exp (I * κ * (0 : ℝ) - I * ω * t)
          = exp (I * (((n₁ + n₂) * ω * L - ω * t : ℝ) : ℂ)) / 2 := by
      intro κ
      rw [div_mul_eq_mul_div, ← exp_add]
      congr 2
      push_cast
      ring
    funext i
    simp only [back, twoCircular, Pi.add_apply, planeWave, key, Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, h, mul_right_comm _ (circular (-1) i), h]
    fin_cases i <;> simp [circular]

/-- The two indices `√(ε + γ²ω²/4) ± γω/2` satisfy the conditions of natural activity in both
directions. -/
theorem natural_indices {ε γ ω : ℝ} (h : 0 ≤ ε + γ ^ 2 * ω ^ 2 / 4) :
    let n₁ := √(ε + γ ^ 2 * ω ^ 2 / 4) + γ * ω / 2
    let n₂ := √(ε + γ ^ 2 * ω ^ 2 / 4) - γ * ω / 2
    ((n₁ * ω) ^ 2 = ω ^ 2 * (ε + γ * (n₁ * ω)) ∧ (n₂ * ω) ^ 2 = ω ^ 2 * (ε - γ * (n₂ * ω))) ∧
      (-(n₂ * ω)) ^ 2 = ω ^ 2 * (ε + γ * -(n₂ * ω)) ∧
        (-(n₁ * ω)) ^ 2 = ω ^ 2 * (ε - γ * -(n₁ * ω)) := by
  intro n₁ n₂
  have hs := Real.sq_sqrt h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [n₁, n₂] <;> linear_combination ω ^ 2 * hs

end PhysicsMath.Optics.Crystals
