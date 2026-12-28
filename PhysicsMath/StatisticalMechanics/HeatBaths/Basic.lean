module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A particle in a bath of oscillators: exact elimination of the bath

A particle of mass `M` on a line in a force field `F` is coupled to finitely many oscillators of
mass `1`, with the frequencies `ω j > 0` and the couplings `c j`. The potential energy of the
whole system is `V(x) + ∑ j, ω j² (q j - c j x / ω j²)² / 2` with `F = -V'`, so
`M x'' = F(x) + ∑ j, c j (q j - c j x / ω j²)` and `q j'' = -ω j² q j + c j x`.
Solving for the oscillators and inserting the result into the equation of the particle gives,
**exactly** and for any `F`,

`M x''(t) = F(x(t)) - ∫₀ᵗ Γ(t - s) x'(s) ds + ξ(t)`,

with the memory `Γ(t) = ∑ j, (c j² / ω j²) cos ω j t` of the friction and a force `ξ` that only
depends on the state of the bath at time `0`, relative to the position of the particle.

## Physical assumptions
The equations of motion above (`IsBathMotion`). They follow from Hamilton's equations for the
Hamiltonian named above, see `Hamiltonian.lean`. That Hamiltonian is an input that describes the
system.

## Main definitions
- `OscillatorBath`, `IsBathMotion`
- `memory`: the memory `Γ` of the friction; `frictionIntegral`: `∫₀ᵗ Γ`
- `bathForce`: the force `ξ`

## Main results
- `IsBathMotion.displacement_eq`, `IsBathMotion.momentum_eq`: the motion of one oscillator
- `IsBathMotion.hasDerivAt_momentum_memory`: **the generalized Langevin equation**

## Not covered
Quantum baths. The limit of infinitely many oscillators is taken in `LangevinLimit.lean`, for the
free particle only.

## References
- G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*,
  J. Math. Phys. **6**, 504 (1965)
- R. Zwanzig, *Nonlinear generalized Langevin equations*, J. Stat. Phys. **9**, 215 (1973)
-/

@[expose] public section

open Real intervalIntegral

namespace PhysicsMath.StatisticalMechanics.HeatBaths

/-- A bath of finitely many harmonic oscillators of mass `1`, coupled to the position of a
particle. -/
structure OscillatorBath (ι : Type*) where
  /-- The frequency `ω j` of the oscillator `j`. -/
  freq : ι → ℝ
  /-- The strength `c j` of its coupling to the particle. -/
  coupling : ι → ℝ
  freq_pos : ∀ j, 0 < freq j

variable {ι : Type*} [Fintype ι] (B : OscillatorBath ι)

/-- **The memory of the friction** `Γ(t) = ∑ j, (c j² / ω j²) cos ω j t`. -/
noncomputable def memory (t : ℝ) : ℝ :=
  ∑ j, B.coupling j ^ 2 / B.freq j ^ 2 * cos (B.freq j * t)

/-- The integral `∫₀ᵗ Γ` of the memory, see `hasDerivAt_frictionIntegral`. -/
noncomputable def frictionIntegral (t : ℝ) : ℝ :=
  ∑ j, B.coupling j ^ 2 / B.freq j ^ 2 * (sin (B.freq j * t) / B.freq j)

/-- **The force of the bath** `ξ(t)`, for the displacements `y j` of the oscillators from their
equilibrium positions and their momenta `p j` at time `0`. -/
noncomputable def bathForce (y p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j, B.coupling j * (y j * cos (B.freq j * t) + p j / B.freq j * sin (B.freq j * t))

/-- The displacement `q j - c j x / ω j²` of an oscillator from its equilibrium position for the
position `x` of the particle. -/
noncomputable def displacement (j : ι) (q x : ℝ) : ℝ :=
  q - B.coupling j * x / B.freq j ^ 2

theorem continuous_memory : Continuous (memory B) := by
  unfold memory
  fun_prop

theorem continuous_frictionIntegral : Continuous (frictionIntegral B) := by
  unfold frictionIntegral
  fun_prop

@[simp]
theorem frictionIntegral_zero : frictionIntegral B 0 = 0 := by
  simp [frictionIntegral]

theorem hasDerivAt_frictionIntegral (t : ℝ) :
    HasDerivAt (frictionIntegral B) (memory B t) t := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hω := (B.freq_pos j).ne'
  refine ((((hasDerivAt_id t).const_mul (B.freq j)).sin.div_const (B.freq j)).const_mul
    (B.coupling j ^ 2 / B.freq j ^ 2)).congr_deriv ?_
  simp only [id]
  field_simp

/-- `frictionIntegral` is the integral of the memory. -/
theorem frictionIntegral_eq_integral (t : ℝ) :
    frictionIntegral B t = ∫ s in 0..t, memory B s := by
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_frictionIntegral B s)
    ((continuous_memory B).intervalIntegrable _ _), frictionIntegral_zero, sub_zero]

/-- **The equations of motion** of a particle of mass `M` in the force field `F`, coupled to the
bath `B`: position `x`, velocity `v` of the particle, positions `q j` and momenta `p j` of the
oscillators, at all times. -/
structure IsBathMotion (M : ℝ) (F x v : ℝ → ℝ) (q p : ι → ℝ → ℝ) : Prop where
  /-- `x' = v`. -/
  position : ∀ t, HasDerivAt x (v t) t
  /-- `M v' = F(x) + ∑ j, c j (q j - c j x / ω j²)`. -/
  momentum : ∀ t, HasDerivAt (fun s => M * v s)
    (F (x t) + ∑ j, B.coupling j * displacement B j (q j t) (x t)) t
  /-- `q j' = p j`. -/
  oscillator_position : ∀ j t, HasDerivAt (q j) (p j t) t
  /-- `p j' = -ω j² q j + c j x`. -/
  oscillator_momentum : ∀ j t,
    HasDerivAt (p j) (-(B.freq j ^ 2) * q j t + B.coupling j * x t) t

namespace IsBathMotion

variable {B} {M : ℝ} {F x v : ℝ → ℝ} {q p : ι → ℝ → ℝ}

theorem continuous_velocity (h : IsBathMotion B M F x v q p) (hM : M ≠ 0) : Continuous v := by
  have hc : Continuous fun s => M * v s :=
    continuous_iff_continuousAt.2 fun t => (h.momentum t).continuousAt
  have := hc.const_mul M⁻¹
  simpa only [inv_mul_cancel_left₀ hM] using this

/-- The two rotating combinations of the displacement and the momentum of one oscillator change
only through the velocity of the particle. -/
private theorem rotating (h : IsBathMotion B M F x v q p) (hv : Continuous v) (j : ι) (t : ℝ) :
    B.freq j * displacement B j (q j t) (x t) * cos (B.freq j * t) - p j t * sin (B.freq j * t)
        = B.freq j * displacement B j (q j 0) (x 0)
          - B.coupling j / B.freq j * ∫ s in 0..t, v s * cos (B.freq j * s) ∧
      B.freq j * displacement B j (q j t) (x t) * sin (B.freq j * t)
          + p j t * cos (B.freq j * t)
        = p j 0 - B.coupling j / B.freq j * ∫ s in 0..t, v s * sin (B.freq j * s) := by
  set ω := B.freq j with hω
  set c := B.coupling j with hc
  have hω0 : ω ≠ 0 := (B.freq_pos j).ne'
  set y : ℝ → ℝ := fun s => displacement B j (q j s) (x s) with hy
  have hyd : ∀ s, HasDerivAt y (p j s - c * v s / ω ^ 2) s := fun s =>
    (h.oscillator_position j s).sub (((h.position s).const_mul c).div_const _)
  have hpd : ∀ s, HasDerivAt (p j) (-(ω ^ 2) * y s) s := fun s => by
    refine (h.oscillator_momentum j s).congr_deriv ?_
    simp only [hy, displacement, ← hω, ← hc]
    field_simp
    ring
  have hcos : ∀ s, HasDerivAt (fun s => cos (ω * s)) (-sin (ω * s) * ω) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul ω).cos
  have hsin : ∀ s, HasDerivAt (fun s => sin (ω * s)) (cos (ω * s) * ω) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul ω).sin
  have hg : ∀ s, HasDerivAt (fun s => ω * y s * cos (ω * s) - p j s * sin (ω * s))
      (-(c / ω) * (v s * cos (ω * s))) s := fun s => by
    refine ((((hyd s).const_mul ω).mul (hcos s)).sub ((hpd s).mul (hsin s))).congr_deriv ?_
    field_simp
    ring
  have hk : ∀ s, HasDerivAt (fun s => ω * y s * sin (ω * s) + p j s * cos (ω * s))
      (-(c / ω) * (v s * sin (ω * s))) s := fun s => by
    refine ((((hyd s).const_mul ω).mul (hsin s)).add ((hpd s).mul (hcos s))).congr_deriv ?_
    field_simp
    ring
  have h1 := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hg s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hk s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h1 h2
  simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero, zero_add] at h1 h2
  exact ⟨by simp only [hy] at h1; linarith, by simp only [hy] at h2; linarith⟩

/-- **The motion of one oscillator**: its free oscillation and the response to the velocity of the
particle. -/
theorem displacement_eq (h : IsBathMotion B M F x v q p) (hv : Continuous v) (j : ι) (t : ℝ) :
    displacement B j (q j t) (x t)
      = displacement B j (q j 0) (x 0) * cos (B.freq j * t)
        + p j 0 / B.freq j * sin (B.freq j * t)
        - B.coupling j / B.freq j ^ 2 * ∫ s in 0..t, cos (B.freq j * (t - s)) * v s := by
  obtain ⟨h1, h2⟩ := h.rotating hv j t
  have hω := (B.freq_pos j).ne'
  have hint : ∫ s in 0..t, cos (B.freq j * (t - s)) * v s
      = cos (B.freq j * t) * (∫ s in 0..t, v s * cos (B.freq j * s))
        + sin (B.freq j * t) * ∫ s in 0..t, v s * sin (B.freq j * s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun s _ => ?_
    simp only [mul_sub, cos_sub]
    ring
  have key : B.freq j * displacement B j (q j t) (x t)
      = (B.freq j * displacement B j (q j t) (x t) * cos (B.freq j * t)
            - p j t * sin (B.freq j * t)) * cos (B.freq j * t)
        + (B.freq j * displacement B j (q j t) (x t) * sin (B.freq j * t)
            + p j t * cos (B.freq j * t)) * sin (B.freq j * t) := by
    linear_combination (-(B.freq j * displacement B j (q j t) (x t)))
      * cos_sq_add_sin_sq (B.freq j * t)
  rw [h1, h2] at key
  refine mul_left_cancel₀ hω (key.trans ?_)
  rw [hint]
  field_simp
  ring

/-- The momentum of one oscillator. -/
theorem momentum_eq (h : IsBathMotion B M F x v q p) (hv : Continuous v) (j : ι) (t : ℝ) :
    p j t = p j 0 * cos (B.freq j * t)
      - B.freq j * displacement B j (q j 0) (x 0) * sin (B.freq j * t)
      + B.coupling j / B.freq j * ∫ s in 0..t, sin (B.freq j * (t - s)) * v s := by
  obtain ⟨h1, h2⟩ := h.rotating hv j t
  have hint : ∫ s in 0..t, sin (B.freq j * (t - s)) * v s
      = sin (B.freq j * t) * (∫ s in 0..t, v s * cos (B.freq j * s))
        - cos (B.freq j * t) * ∫ s in 0..t, v s * sin (B.freq j * s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine integral_congr fun s _ => ?_
    simp only [mul_sub, sin_sub]
    ring
  have key : p j t
      = (B.freq j * displacement B j (q j t) (x t) * sin (B.freq j * t)
            + p j t * cos (B.freq j * t)) * cos (B.freq j * t)
        - (B.freq j * displacement B j (q j t) (x t) * cos (B.freq j * t)
            - p j t * sin (B.freq j * t)) * sin (B.freq j * t) := by
    linear_combination (-(p j t)) * cos_sq_add_sin_sq (B.freq j * t)
  rw [h1, h2] at key
  rw [key, hint]
  ring

/-- **The generalized Langevin equation**: after the elimination of the bath the particle feels its
force field, a friction with memory, and a force that depends only on the state of the bath at time
`0`. It is exact. -/
theorem hasDerivAt_momentum_memory (h : IsBathMotion B M F x v q p) (hM : M ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => M * v s)
      (F (x t) - (∫ s in 0..t, memory B (t - s) * v s)
        + bathForce B (fun j => displacement B j (q j 0) (x 0)) (fun j => p j 0) t) t := by
  have hv := h.continuous_velocity hM
  refine (h.momentum t).congr_deriv ?_
  have hmem : ∫ s in 0..t, memory B (t - s) * v s
      = ∑ j, B.coupling j ^ 2 / B.freq j ^ 2
          * ∫ s in 0..t, cos (B.freq j * (t - s)) * v s := by
    simp only [memory, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_const_mul]
  rw [hmem, bathForce, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.displacement_eq hv j t]
  ring

end IsBathMotion

end PhysicsMath.StatisticalMechanics.HeatBaths
