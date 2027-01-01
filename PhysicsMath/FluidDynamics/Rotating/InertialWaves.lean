module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.FluidDynamics.Ideal.Euler
public import PhysicsMath.FluidDynamics.Rotating.Basic
public import PhysicsMath.Mathematics.PlaneWaveDerivatives

/-!
# Inertial waves

A rotating fluid carries waves whose only restoring force is the Coriolis force. A circularly
polarized plane wave `u = A (e₁ cos θ + s e₂ sin θ)`, `θ = k·x − ωt`, with `e₁, e₂, k/|k|`
orthonormal and right-handed, is an **exact solution of the nonlinear** equations of an ideal fluid
in the rotating frame, because `(u·∇)u = 0`. Its frequency is `ω = s 2Ω k₃/|k|`.

## Physical assumptions
`SolvesEuler` (`Ideal/Euler.lean`) with constant density in the rotating frame (see
`FrameEuler.lean`; the centrifugal force is part of the pressure). The fluid fills all of space.

## Main definitions
- `inertialFrequency`, `inertialWave`, `inertialPressure`, `inertialGroupVelocity`

## Main results
- `solvesEuler_inertialWave`: the exact solution, without divergence
- `abs_inertialFrequency_le`: `|ω| ≤ 2|Ω|`; `inertialFrequency_smul`: the frequency depends on
  the direction of `k` only
- `hasDerivAt_inertialFrequency`: the group velocity `∂ω/∂k`, which is orthogonal to `k`
  (`dotProduct_inertialGroupVelocity`) and has the size `2|Ω| |k_h|/|k|²`
  (`inertialGroupVelocity_sq`)

## Not covered
Reflection at walls, and sums of waves (the nonlinear term does not vanish for them).
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Ideal

namespace PhysicsMath.FluidDynamics.Rotating

/-- The frequency `s 2Ω k₃/|k|` of the inertial wave with the wave vector `k` and the sense of
polarization `s = ±1`. -/
noncomputable def inertialFrequency (Ω s : ℝ) (k : Fin 3 → ℝ) : ℝ :=
  s * (2 * Ω) * k 2 / √(k ⬝ᵥ k)

/-- The velocity `A (e₁ cos θ + s e₂ sin θ)` with `θ = k·x − ωt`. -/
noncomputable def inertialWave (A s ω : ℝ) (k e₁ e₂ : Fin 3 → ℝ) : VectorField :=
  fun x => (A * cos (wavePhase k ω x)) • e₁ + (s * A * sin (wavePhase k ω x)) • e₂

/-- The pressure of the inertial wave, `(2ΩρA/|k|)(s (e₁)₃ cos θ + (e₂)₃ sin θ)`. -/
noncomputable def inertialPressure (ρ Ω A s ω κ : ℝ) (k e₁ e₂ : Fin 3 → ℝ) : ScalarField :=
  fun x => 2 * Ω * ρ * A / κ
    * (s * e₁ 2 * cos (wavePhase k ω x) + e₂ 2 * sin (wavePhase k ω x))

/-- The group velocity `∂ω/∂k = s 2Ω (e₃/|k| − k₃ k/|k|³)`. -/
noncomputable def inertialGroupVelocity (Ω s : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => s * (2 * Ω) * ((if j = 2 then 1 else 0) / √(k ⬝ᵥ k) - k 2 * k j / √(k ⬝ᵥ k) ^ 3)

variable {ρ Ω A s κ : ℝ} {k e₁ e₂ : Fin 3 → ℝ}

/-- `e₃ × e₁` and `e₃ × e₂` in the orthonormal frame `e₁, e₂, e₁ × e₂`. -/
private theorem cross_vertical_frame (h1 : e₁ ⬝ᵥ e₁ = 1) (h2 : e₂ ⬝ᵥ e₂ = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) :
    let n := e₁ ⨯₃ e₂
    (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ e₁ = n 2 • e₂ - e₂ 2 • n
      ∧ (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ e₂ = e₁ 2 • n - n 2 • e₁ := by
  intro n
  have hn : n = e₁ ⨯₃ e₂ := rfl
  have b1 : e₂ ⨯₃ n = e₁ := by
    rw [hn, cross_cross_eq_smul_sub_smul', h2, h12, one_smul, zero_smul, sub_zero]
  have b2 : n ⨯₃ e₁ = e₂ := by
    rw [hn, cross_cross_eq_smul_sub_smul, h1, dotProduct_comm, h12, one_smul, zero_smul,
      sub_zero]
  have c1 : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ e₁ = n 2 • e₂ - e₂ 2 • n := by
    conv_lhs => rw [← b1]
    rw [cross_cross_eq_smul_sub_smul']
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  have c2 : (![0, 0, 1] : Fin 3 → ℝ) ⨯₃ e₂ = e₁ 2 • n - n 2 • e₁ := by
    conv_lhs => rw [← b2]
    rw [cross_cross_eq_smul_sub_smul']
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  exact ⟨c1, c2⟩

/-- **Inertial waves**: for `s = ±1` and an orthonormal pair `e₁, e₂` with `k = κ e₁ × e₂`,
`κ > 0`, the circularly polarized wave with the frequency `s 2Ω k₃/κ` solves Euler's equations in
the rotating frame exactly, and has no divergence. -/
theorem solvesEuler_inertialWave (hs : s ^ 2 = 1) (hκ : 0 < κ) (h1 : e₁ ⬝ᵥ e₁ = 1)
    (h2 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) (hk : k = κ • (e₁ ⨯₃ e₂)) :
    let ω := inertialFrequency Ω s k
    SolvesEuler (fun _ => ρ) (inertialWave A s ω k e₁ e₂) (inertialPressure ρ Ω A s ω κ k e₁ e₂)
        (-coriolis Ω (inertialWave A s ω k e₁ e₂))
      ∧ ∀ x, spatialDiv (inertialWave A s ω k e₁ e₂) x = 0 := by
  intro ω
  set n := e₁ ⨯₃ e₂ with hn
  have hnn : n ⬝ᵥ n = 1 := by
    rw [hn, cross_dot_cross, h1, h2, h12, dotProduct_comm e₂, h12]
    ring
  have hω : ω = s * (2 * Ω) * n 2 := by
    have hkk : k ⬝ᵥ k = κ ^ 2 := by
      rw [hk, smul_dotProduct, dotProduct_smul, hnn, smul_eq_mul, smul_eq_mul, mul_one, sq]
    simp only [ω, inertialFrequency, hkk, sqrt_sq hκ.le]
    rw [hk, Pi.smul_apply, smul_eq_mul]
    field_simp
  have ke1 : k ⬝ᵥ e₁ = 0 := by
    rw [hk, smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  have ke2 : k ⬝ᵥ e₂ = 0 := by
    rw [hk, smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  obtain ⟨c1, c2⟩ := cross_vertical_frame h1 h2 h12
  rw [← hn] at c1 c2
  set u := inertialWave A s ω k e₁ e₂ with hu
  set g : Fin 3 → ℝ → ℝ := fun i θ => A * cos θ * e₁ i + s * A * sin θ * e₂ i with hg
  set g' : Fin 3 → ℝ → ℝ := fun i θ => A * -sin θ * e₁ i + s * A * cos θ * e₂ i with hg'
  have ui : ∀ i, (fun y => u y i) = fun y => g i (wavePhase k ω y) * 1 := by
    intro i
    funext y
    simp [hu, hg, inertialWave]
  have dg : ∀ i θ, HasDerivAt (g i) (g' i θ) θ := fun i θ =>
    (((hasDerivAt_cos θ).const_mul A).mul_const _).add
      (((hasDerivAt_sin θ).const_mul (s * A)).mul_const _)
  have d0 : ∀ i x, partialDeriv 0 (fun y => u y i) x = -ω * g' i (wavePhase k ω x) := by
    intro i x
    rw [ui, partialDeriv_zero_wave (dg i _), mul_one]
  have dj : ∀ i j x, partialDeriv (Fin.succ j) (fun y => u y i) x
      = k j * g' i (wavePhase k ω x) := by
    intro i j x
    rw [ui, partialDeriv_succ_wave (dg i _), mul_one]
  have transport : ∀ x i, ∑ j, u x j * partialDeriv j.succ (fun y => u y i) x = 0 := by
    intro x i
    have h : u x ⬝ᵥ k = 0 := by
      rw [hu, inertialWave, add_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_comm e₁, dotProduct_comm e₂, ke1, ke2, smul_zero, smul_zero, add_zero]
    simp only [dj, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ j, u x j * k j = u x ⬝ᵥ k from rfl, h, zero_mul]
  have cphase : ContDiff ℝ 1 (wavePhase k ω) := contDiff_wavePhase
  refine ⟨⟨?_, ?_, fun x i => ?_⟩, fun x => ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    rw [ui]
    exact ((contDiff_const.mul cphase.cos).mul contDiff_const |>.add
      ((contDiff_const.mul cphase.sin).mul contDiff_const)).mul contDiff_const
  · exact contDiff_const.mul ((contDiff_const.mul cphase.cos).add
      (contDiff_const.mul cphase.sin))
  · set P : ℝ → ℝ := fun θ => 2 * Ω * ρ * A / κ * (s * e₁ 2 * cos θ + e₂ 2 * sin θ) with hP
    have dP : ∀ θ, HasDerivAt P (2 * Ω * ρ * A / κ * (s * e₁ 2 * -sin θ + e₂ 2 * cos θ)) θ :=
      fun θ => (((hasDerivAt_cos θ).const_mul _).add
        ((hasDerivAt_sin θ).const_mul _)).const_mul _
    have dp : partialDeriv i.succ (inertialPressure ρ Ω A s ω κ k e₁ e₂) x = n i * (2 * Ω * ρ * A
        * (s * e₁ 2 * -sin (wavePhase k ω x) + e₂ 2 * cos (wavePhase k ω x))) := by
      have e : inertialPressure ρ Ω A s ω κ k e₁ e₂ = fun y => P (wavePhase k ω y) * 1 := by
        funext y
        simp [inertialPressure, hP]
      rw [e, partialDeriv_succ_wave (dP _), mul_one, hk, Pi.smul_apply, smul_eq_mul]
      field_simp
    have c : coriolis Ω u x i = 2 * Ω * A
        * (cos (wavePhase k ω x) * (n 2 * e₂ i - e₂ 2 * n i)
          + s * sin (wavePhase k ω x) * (e₁ 2 * n i - n 2 * e₁ i)) := by
      have h : coriolis Ω u x = (2 * Ω) • ((![0, 0, 1] : Fin 3 → ℝ) ⨯₃ u x) := by
        funext j
        fin_cases j <;> simp [coriolis, cross_apply]
      rw [h, hu, inertialWave, map_add, map_smul, map_smul, c1, c2]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [materialDeriv, transport, add_zero, d0, dp, Pi.neg_apply, Pi.neg_apply, c, hω]
    simp only [hg']
    linear_combination (ρ * 2 * Ω * A * n 2 * cos (wavePhase k (s * (2 * Ω) * n 2) x)
      * e₂ i * -1) * hs
  · simp only [spatialDiv, dj]
    have h : ∀ θ, ∑ j, k j * g' j θ = 0 := by
      intro θ
      have e : ∑ j, k j * g' j θ = (A * -sin θ) * (k ⬝ᵥ e₁) + (s * A * cos θ) * (k ⬝ᵥ e₂) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, hg']
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, ke1, ke2, mul_zero, mul_zero, add_zero]
    exact h _

/-- The frequency of an inertial wave is at most `2|Ω|`. -/
theorem abs_inertialFrequency_le (Ω : ℝ) (hs : |s| = 1) (k : Fin 3 → ℝ) :
    |inertialFrequency Ω s k| ≤ 2 * |Ω| := by
  have h : |k 2| ≤ √(k ⬝ᵥ k) := by
    refine abs_le_sqrt ?_
    rw [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
  rw [inertialFrequency, abs_div, abs_mul, abs_mul, abs_mul, hs, one_mul, abs_two,
    abs_of_nonneg (sqrt_nonneg _), mul_div_assoc]
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h (sqrt_nonneg _))

/-- The frequency depends on the direction of the wave vector only, not on the wavelength. -/
theorem inertialFrequency_smul (Ω s : ℝ) (k : Fin 3 → ℝ) {c : ℝ} (hc : 0 < c) :
    inertialFrequency Ω s (c • k) = inertialFrequency Ω s k := by
  have h : √((c • k) ⬝ᵥ (c • k)) = c * √(k ⬝ᵥ k) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      sqrt_mul (mul_self_nonneg c), sqrt_mul_self hc.le]
  rw [inertialFrequency, inertialFrequency, h, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    mul_div_mul_left _ _ hc.ne']

private theorem dotProduct_self_pos' (hk : k ≠ 0) : 0 < k ⬝ᵥ k := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hk ?_
  exact dotProduct_self_eq_zero.1 h.symm

/-- The group velocity is the derivative of the frequency with respect to the wave vector. -/
theorem hasDerivAt_inertialFrequency (Ω s : ℝ) (hk : k ≠ 0) (j : Fin 3) :
    HasDerivAt (fun h : ℝ => inertialFrequency Ω s (k + h • Pi.single j 1))
      (inertialGroupVelocity Ω s k j) 0 := by
  have hpos := dotProduct_self_pos' hk
  have hr : 0 < √(k ⬝ᵥ k) := sqrt_pos.2 hpos
  have e : ∀ h : ℝ, (k + h • Pi.single j 1) ⬝ᵥ (k + h • Pi.single j 1)
      = k ⬝ᵥ k + 2 * k j * h + h ^ 2 := by
    intro h
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      single_dotProduct, dotProduct_single, Pi.single_eq_same, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply]
    ring
  have d1 : HasDerivAt (fun h : ℝ => k ⬝ᵥ k + 2 * k j * h + h ^ 2) (2 * k j) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * k j)).const_add (k ⬝ᵥ k)).fun_add
      (hasDerivAt_pow 2 (0 : ℝ))
  have d2 := d1.sqrt (by simpa using hpos.ne')
  have d3 : HasDerivAt (fun h : ℝ => s * (2 * Ω) * (k 2 + h * (Pi.single j 1 : Fin 3 → ℝ) 2))
      (s * (2 * Ω) * (Pi.single j 1 : Fin 3 → ℝ) 2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single j 1 : Fin 3 → ℝ) 2)).const_add
      (k 2)).const_mul (s * (2 * Ω))
  have d := d3.div d2 (by simpa using hr.ne')
  refine (d.congr_of_eventuallyEq (.of_forall fun h => ?_)).congr_deriv ?_
  · simp only [inertialFrequency, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.div_apply]
  · have h2 : (Pi.single j 1 : Fin 3 → ℝ) 2 = if j = 2 then 1 else 0 := by
      simp [Pi.single_apply, eq_comm]
    simp only [inertialGroupVelocity, h2, mul_zero, add_zero, zero_pow two_ne_zero, zero_mul]
    field_simp

/-- **The energy of an inertial wave moves at a right angle to its crests' normal**:
`k · ∂ω/∂k = 0`. -/
theorem dotProduct_inertialGroupVelocity (Ω s : ℝ) (k : Fin 3 → ℝ) :
    k ⬝ᵥ inertialGroupVelocity Ω s k = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact zero_dotProduct _
  have hpos := dotProduct_self_pos' hk
  have hr : √(k ⬝ᵥ k) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have hsq : √(k ⬝ᵥ k) ^ 2 = k 0 * k 0 + k 1 * k 1 + k 2 * k 2 := by
    rw [sq_sqrt hpos.le, dotProduct, Fin.sum_univ_three]
  rw [dotProduct, Fin.sum_univ_three]
  simp only [inertialGroupVelocity, Fin.reduceEq, ite_true, ite_false]
  field_simp
  rw [hsq]
  ring

/-- The size of the group velocity of an inertial wave: `|∂ω/∂k|² = (2Ω)² |k_h|²/|k|⁴` for
`s = ±1`. -/
theorem inertialGroupVelocity_sq (Ω : ℝ) (hs : s ^ 2 = 1) (k : Fin 3 → ℝ) :
    inertialGroupVelocity Ω s k ⬝ᵥ inertialGroupVelocity Ω s k
      = (2 * Ω) ^ 2 * (k 0 ^ 2 + k 1 ^ 2) / (k ⬝ᵥ k) ^ 2 := by
  -- at `k = 0` both sides are zero
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : inertialGroupVelocity Ω s 0 = 0 := by
      funext j
      simp [inertialGroupVelocity]
    simp [h0]
  have hpos := dotProduct_self_pos' hk
  have hr : √(k ⬝ᵥ k) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have hsq : √(k ⬝ᵥ k) ^ 2 = k 0 * k 0 + k 1 * k 1 + k 2 * k 2 := by
    rw [sq_sqrt hpos.le, dotProduct, Fin.sum_univ_three]
  have h4 : (k ⬝ᵥ k) ^ 2 = √(k ⬝ᵥ k) ^ 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt hpos.le]
  rw [h4, dotProduct, Fin.sum_univ_three]
  simp only [inertialGroupVelocity, Fin.reduceEq, ite_true, ite_false]
  field_simp
  rw [hsq, hs]
  ring

end PhysicsMath.FluidDynamics.Rotating
