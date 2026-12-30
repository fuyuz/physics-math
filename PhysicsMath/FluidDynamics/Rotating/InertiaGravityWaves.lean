module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.ComplexPlaneWaves

/-!
# Waves by rotation and stratification

In a rotating fluid with a stable stratification of the buoyancy frequency `N`, small
disturbances obey the linear equations of Boussinesq
`∂ₜu + f e₃ × u = −∇φ + b e₃`, `∂ₜb + N² u₃ = 0`, `div u = 0`.
A plane wave `e^{i(k·x − ωt)}` with `k ≠ 0` and `ω ≠ 0` exists exactly if
`ω² |k|² = N² |k_h|² + f² k₃²`, so that `|ω|` lies between `N` and `|f|`.

Complex solutions stand for their real and imaginary parts, which solve the same linear equations.

The nonlinear equations of Boussinesq without rotation, with diffusion and in units of a heated
layer, are `IsBoussinesqFlow` (`Convection/Boussinesq.lean`); the steady balance of rotation,
pressure and buoyancy is `IsRotationBalance` (`Balance.lean`).

## Physical assumptions
The linear equations of Boussinesq in the rotating frame (`IsLinearBoussinesq`): the
approximation of **Boussinesq** and the linearization about the state of rest with a constant `N`
are inputs that describe the system. The fluid fills all of space.

## Main definitions
- `IsLinearBoussinesq`

## Main results
- `exists_isLinearBoussinesq_wave_iff`: the dispersion relation
- `frequency_mem_of_dispersion`: `min(N², f²) ≤ ω² ≤ max(N², f²)`

## Not covered
Boundaries, and sums of plane waves.
-/

@[expose] public section

open Complex Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Rotating

/-- The linear equations of **Boussinesq** in the rotating frame, about the state of rest with the
buoyancy frequency `N`: `u` is the velocity, `b` the buoyancy, `φ` the pressure per density. -/
structure IsLinearBoussinesq (f N : ℝ) (u : Event → Fin 3 → ℂ) (b φ : Event → ℂ) : Prop where
  contDiff_velocity : ContDiff ℝ 1 u
  contDiff_buoyancy : ContDiff ℝ 1 b
  contDiff_pressure : ContDiff ℝ 1 φ
  /-- `∂ₜu + f e₃ × u = −∇φ + b e₃`. -/
  momentum : ∀ x i, partialDeriv 0 (fun y => u y i) x
      + (![-(f * u x 1), f * u x 0, 0] : Fin 3 → ℂ) i
    = -partialDeriv i.succ φ x + (![0, 0, b x] : Fin 3 → ℂ) i
  /-- The buoyancy changes by the vertical motion through the stratification. -/
  buoyancy : ∀ x, partialDeriv 0 b x + N ^ 2 * u x 2 = 0
  /-- The fluid is incompressible. -/
  incompressible : ∀ x, ∑ i : Fin 3, partialDeriv i.succ (fun y => u y i) x = 0

/-- The matrix of the amplitudes `(a₁, a₂, a₃, B, P)` of a plane wave. -/
private noncomputable def waveMatrix (f N ω : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-(I * ω), -f, 0, 0, I * k 0;
     f, -(I * ω), 0, 0, I * k 1;
     0, 0, -(I * ω), -1, I * k 2;
     0, 0, (N : ℂ) ^ 2, -(I * ω), 0;
     I * k 0, I * k 1, I * k 2, 0, 0]

private theorem det_waveMatrix (f N ω : ℝ) (k : Fin 3 → ℝ) :
    (waveMatrix f N ω k).det = I * ω
      * (ω ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) - N ^ 2 * (k 0 ^ 2 + k 1 ^ 2) - f ^ 2 * k 2 ^ 2) :=
        by
  simp [waveMatrix, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf
  simp only [I_pow_three, show I ^ 5 = I by rw [pow_succ, I_pow_four,
    one_mul]]
  ring

private theorem isLinearBoussinesq_wave_iff (f N ω : ℝ) (k : Fin 3 → ℝ) (a : Fin 3 → ℂ) (B P : ℂ) :
    IsLinearBoussinesq f N (fun x i => a i * complexWave k ω x) (fun x => B * complexWave k ω x)
        (fun x => P * complexWave k ω x) ↔
      waveMatrix f N ω k *ᵥ ![a 0, a 1, a 2, B, P] = 0 := by
  have key : ∀ x : Event, (∀ i : Fin 3,
        partialDeriv 0 (fun y => a i * complexWave k ω y) x
          + (![-(f * (a 1 * complexWave k ω x)), f * (a 0 * complexWave k ω x), 0] : Fin 3 → ℂ) i
        = -partialDeriv i.succ (fun y => P * complexWave k ω y) x
          + (![0, 0, B * complexWave k ω x] : Fin 3 → ℂ) i)
      ∧ partialDeriv 0 (fun y => B * complexWave k ω y) x
          + N ^ 2 * (a 2 * complexWave k ω x) = 0
      ∧ ∑ i : Fin 3, partialDeriv i.succ (fun y => a i * complexWave k ω y) x = 0 ↔
      waveMatrix f N ω k *ᵥ ![a 0, a 1, a 2, B, P] = 0 := by
    intro x
    have e := complexWave_ne_zero (k := k) (ω := ω) x
    have z : ∀ c d : ℂ, c = d * complexWave k ω x → (c = 0 ↔ d = 0) := fun c d h => by
      rw [h, mul_eq_zero, or_iff_left e]
    rw [funext_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, and_assoc]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    all_goals
      rw [← sub_eq_zero]
      refine z _ _ ?_
      simp [partialDeriv_complexWave, waveMatrix, mulVec, dotProduct, Fin.sum_univ_succ]
      ring
  constructor
  · intro H
    exact (key 0).1 ⟨H.momentum 0, H.buoyancy 0, H.incompressible 0⟩
  · intro H
    have c : ∀ d : ℂ, ContDiff ℝ 1 fun x => d * complexWave k ω x := fun d =>
      contDiff_const.mul contDiff_complexWave
    exact ⟨contDiff_pi.2 fun i => c _, c _, c _, fun x => ((key x).2 H).1,
      fun x => ((key x).2 H).2.1, fun x => ((key x).2 H).2.2⟩

/-- **The dispersion relation of internal waves in a rotating fluid**: for `k ≠ 0` and `ω ≠ 0` a
nonzero plane wave solves the linear equations of Boussinesq if and only if
`ω² |k|² = N² (k₁² + k₂²) + f² k₃²`. -/
theorem exists_isLinearBoussinesq_wave_iff (f N : ℝ) {ω : ℝ} (hω : ω ≠ 0) (k : Fin 3 → ℝ) :
    (∃ (a : Fin 3 → ℂ) (B P : ℂ), (a ≠ 0 ∨ B ≠ 0 ∨ P ≠ 0) ∧
        IsLinearBoussinesq f N (fun x i => a i * complexWave k ω x)
          (fun x => B * complexWave k ω x) (fun x => P * complexWave k ω x)) ↔
      ω ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) = N ^ 2 * (k 0 ^ 2 + k 1 ^ 2) + f ^ 2 * k 2 ^ 2 := by
  have det : (waveMatrix f N ω k).det = 0 ↔
      ω ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) = N ^ 2 * (k 0 ^ 2 + k 1 ^ 2) + f ^ 2 * k 2 ^ 2 := by
    rw [det_waveMatrix, mul_eq_zero, or_iff_right (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hω)),
      sub_sub, sub_eq_zero]
    exact_mod_cast Iff.rfl
  rw [← det, ← exists_mulVec_eq_zero_iff]
  have vec : ∀ (a : Fin 3 → ℂ) (B P : ℂ),
      (![a 0, a 1, a 2, B, P] : Fin 5 → ℂ) ≠ 0 ↔ (a ≠ 0 ∨ B ≠ 0 ∨ P ≠ 0) := by
    intro a B P
    simp only [ne_eq, funext_iff, Fin.forall_fin_succ, Pi.zero_apply, IsEmpty.forall_iff,
      and_true, cons_val_zero, cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    tauto
  constructor
  · rintro ⟨a, B, P, hne, H⟩
    exact ⟨_, (vec a B P).2 hne, (isLinearBoussinesq_wave_iff f N ω k a B P).1 H⟩
  · rintro ⟨v, hv, h⟩
    have e : (![v 0, v 1, v 2, v 3, v 4] : Fin 5 → ℂ) = v := by
      funext i
      fin_cases i <;> rfl
    have e' : (![(![v 0, v 1, v 2] : Fin 3 → ℂ) 0, (![v 0, v 1, v 2] : Fin 3 → ℂ) 1,
        (![v 0, v 1, v 2] : Fin 3 → ℂ) 2, v 3, v 4] : Fin 5 → ℂ) = v := e
    refine ⟨![v 0, v 1, v 2], v 3, v 4, (vec _ _ _).1 (e'.symm ▸ hv),
      (isLinearBoussinesq_wave_iff f N ω k _ _ _).2 ?_⟩
    rw [e']
    exact h

/-- The frequency of an internal wave lies between the buoyancy frequency and the Coriolis
parameter. -/
theorem frequency_mem_of_dispersion {f N ω : ℝ} {k : Fin 3 → ℝ} (hk : k ≠ 0)
    (h : ω ^ 2 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)
      = N ^ 2 * (k 0 ^ 2 + k 1 ^ 2) + f ^ 2 * k 2 ^ 2) :
    min (N ^ 2) (f ^ 2) ≤ ω ^ 2 ∧ ω ^ 2 ≤ max (N ^ 2) (f ^ 2) := by
  have pos : 0 < k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have := sq_pos_of_ne_zero hi
    fin_cases i <;> simp at this <;>
      nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have hh : (0 : ℝ) ≤ k 0 ^ 2 + k 1 ^ 2 := by positivity
  have h3 := sq_nonneg (k 2)
  constructor
  · refine le_of_mul_le_mul_right ?_ pos
    rw [h]
    linarith [mul_le_mul_of_nonneg_right (min_le_left (N ^ 2) (f ^ 2)) hh,
      mul_le_mul_of_nonneg_right (min_le_right (N ^ 2) (f ^ 2)) h3]
  · refine le_of_mul_le_mul_right ?_ pos
    rw [h]
    linarith [mul_le_mul_of_nonneg_right (le_max_left (N ^ 2) (f ^ 2)) hh,
      mul_le_mul_of_nonneg_right (le_max_right (N ^ 2) (f ^ 2)) h3]

end PhysicsMath.FluidDynamics.Rotating
