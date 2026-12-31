module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Optics.Crystals.Rotation

/-!
# The magnetized medium from charges on springs

A charge `q` of mass `m` on a spring with the frequency `ω₀`, in a constant magnetic field `B`
along `z` and driven by the field `E e^{-iωt}`, obeys `m(r̈ + ω₀² r) = q(E e^{-iωt} + ṙ × B ẑ)`.
The harmonic response of `N` such charges in a unit volume gives `D = εE + ig ẑ × E` for
transverse `E`.

## Physical assumptions
Lorentz's model of matter is an input: independent charges bound by isotropic harmonic forces,
without damping and without the fields of each other, and `D = E + N q r`. The magnetic field of
the wave is neglected in the force.

Not covered: damping, several resonances, and the fields of the charges on each other.

## Main results
- `solvesOscillator_iff`: the equation for the amplitude of a harmonic motion
- `displacement_of_oscillators`: `D = εE + ig ẑ × E`, with `ω_c = qB/m`,
  `Δ = ω₀² - ω²`, `ε = 1 + (Nq²/m) Δ/(Δ² - ω_c²ω²)`, `g = (Nq²/m) ω_c ω/(Δ² - ω_c²ω²)`

## References
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media* (Course of Theoretical
  Physics, vol. 8)
-/

@[expose] public section

open Complex
open scoped Matrix

namespace PhysicsMath.Optics.Crystals

/-- The harmonic motion `X e^{-iωt}`. -/
noncomputable def harmonicMotion (ω : ℝ) (X : Fin 3 → ℂ) (t : ℝ) : Fin 3 → ℂ :=
  exp (-(I * ω * t)) • X

theorem hasDerivAt_harmonicMotion (ω : ℝ) (X : Fin 3 → ℂ) (t : ℝ) :
    HasDerivAt (harmonicMotion ω X) (harmonicMotion ω ((-(I * ω)) • X) t) t := by
  have h : HasDerivAt (fun t : ℝ => exp (-(I * ω * t)))
      (exp (-(I * ω * t)) * -(I * ω)) t := by
    have := (((hasDerivAt_id t).ofReal_comp.const_mul (I * ω)).neg).cexp
    simpa using this
  refine (h.smul_const X).congr_deriv ?_
  simp only [harmonicMotion, smul_smul]

/-- `m(r̈ + ω₀²r) = q(E e^{-iωt} + ṙ × Bẑ)` holds for the harmonic motion `r = X e^{-iωt}`
exactly if its amplitude satisfies `m(ω₀² - ω²)X = q(E - iω X × Bẑ)`. -/
theorem solvesOscillator_iff (m q ω₀ ω B : ℝ) (E X : Fin 3 → ℂ) :
    (∀ t, (m : ℂ) • (deriv (deriv (harmonicMotion ω X)) t + (ω₀ : ℂ) ^ 2 • harmonicMotion ω X t)
        = (q : ℂ) • (harmonicMotion ω E t + deriv (harmonicMotion ω X) t ⨯₃ ![0, 0, (B : ℂ)]))
      ↔ ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) • X
          = (q : ℂ) • (E + (-(I * ω)) • (X ⨯₃ ![0, 0, (B : ℂ)])) := by
  have d1 : deriv (harmonicMotion ω X) = harmonicMotion ω ((-(I * ω)) • X) :=
    funext fun t => (hasDerivAt_harmonicMotion ω X t).deriv
  have d2 : ∀ t, deriv (harmonicMotion ω ((-(I * ω)) • X)) t
      = harmonicMotion ω ((-(I * ω)) • (-(I * ω)) • X) t :=
    fun t => (hasDerivAt_harmonicMotion ω _ t).deriv
  have h : ∀ t, ((m : ℂ) • (harmonicMotion ω ((-(I * ω)) • (-(I * ω)) • X) t
          + (ω₀ : ℂ) ^ 2 • harmonicMotion ω X t)
        = (q : ℂ) • (harmonicMotion ω E t
          + harmonicMotion ω ((-(I * ω)) • X) t ⨯₃ ![0, 0, (B : ℂ)]))
      ↔ ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) • X
          = (q : ℂ) • (E + (-(I * ω)) • (X ⨯₃ ![0, 0, (B : ℂ)])) := by
    intro t
    have l : (m : ℂ) • (harmonicMotion ω ((-(I * ω)) • (-(I * ω)) • X) t
          + (ω₀ : ℂ) ^ 2 • harmonicMotion ω X t)
        = exp (-(I * ω * t)) • (((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) • X) := by
      funext i
      simp only [harmonicMotion, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      linear_combination (exp (-(I * ω * t)) * m * ω ^ 2 * X i) * I_sq
    have r : (q : ℂ) • (harmonicMotion ω E t
          + harmonicMotion ω ((-(I * ω)) • X) t ⨯₃ ![0, 0, (B : ℂ)])
        = exp (-(I * ω * t)) • ((q : ℂ) • (E + (-(I * ω)) • (X ⨯₃ ![0, 0, (B : ℂ)]))) := by
      simp only [harmonicMotion, map_smul, LinearMap.smul_apply]
      rw [← smul_add, smul_comm]
    rw [l, r]
    exact smul_right_injective _ (exp_ne_zero _) |>.eq_iff
  simp only [d1, d2]
  exact ⟨fun k => (h 0).1 (k 0), fun k t => (h t).2 k⟩

/-- **The response of charges on springs** to a transverse field is `D = εE + ig ẑ × E`. -/
theorem displacement_of_oscillators {m q ω₀ ω B N : ℝ} (hm : m ≠ 0) {E X : Fin 3 → ℂ}
    (hE : E 2 = 0) (h0 : ω₀ ^ 2 - ω ^ 2 ≠ 0)
    (hres : (ω₀ ^ 2 - ω ^ 2) ^ 2 - (q * B / m) ^ 2 * ω ^ 2 ≠ 0)
    (h : ((m * (ω₀ ^ 2 - ω ^ 2) : ℝ) : ℂ) • X
      = (q : ℂ) • (E + (-(I * ω)) • (X ⨯₃ ![0, 0, (B : ℂ)]))) :
    let Δ := ω₀ ^ 2 - ω ^ 2
    let ωc := q * B / m
    E + ((N * q : ℝ) : ℂ) • X = gyroDisplacement
      (1 + N * q ^ 2 / m * Δ / (Δ ^ 2 - ωc ^ 2 * ω ^ 2))
      (N * q ^ 2 / m * (ωc * ω) / (Δ ^ 2 - ωc ^ 2 * ω ^ 2)) E := by
  intro Δ ωc
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hq : (q : ℂ) * B = m * ωc := by
    have : q * B = m * ωc := by
      simp only [ωc]
      field_simp
    exact_mod_cast this
  have hres' : (Δ : ℂ) ^ 2 - (ωc : ℂ) ^ 2 * ω ^ 2 ≠ 0 := by exact_mod_cast hres
  have c0 : (Δ : ℂ) * X 0 = q / m * E 0 - I * ω * ωc * X 1 := by
    have := congrFun h 0
    simp [cross_apply, Matrix.vecHead, Matrix.vecTail] at this
    refine mul_left_cancel₀ hm' ?_
    field_simp
    simp only [Δ]
    push_cast
    linear_combination this - (I * ω * X 1) * hq
  have c1 : (Δ : ℂ) * X 1 = q / m * E 1 + I * ω * ωc * X 0 := by
    have := congrFun h 1
    simp [cross_apply, Matrix.vecHead, Matrix.vecTail] at this
    refine mul_left_cancel₀ hm' ?_
    field_simp
    simp only [Δ]
    push_cast
    linear_combination this + (I * ω * X 0) * hq
  have c2 : X 2 = 0 := by
    have := congrFun h 2
    simp [cross_apply, Matrix.vecHead, Matrix.vecTail, hE, hm] at this
    exact this.resolve_left (by exact_mod_cast h0)
  have x0 : X 0 = q / m * (Δ * E 0 - I * (ωc * ω) * E 1) / (Δ ^ 2 - ωc ^ 2 * ω ^ 2) := by
    rw [eq_div_iff hres']
    linear_combination (Δ : ℂ) * c0 - I * ω * ωc * c1 - ((ω : ℂ) ^ 2 * ωc ^ 2 * X 0) * I_sq
  have x1 : X 1 = q / m * (Δ * E 1 + I * (ωc * ω) * E 0) / (Δ ^ 2 - ωc ^ 2 * ω ^ 2) := by
    rw [eq_div_iff hres']
    linear_combination (Δ : ℂ) * c1 + I * ω * ωc * c0 - ((ω : ℂ) ^ 2 * ωc ^ 2 * X 1) * I_sq
  funext i
  fin_cases i <;>
    simp only [gyroDisplacement, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [x0]
    push_cast
    ring
  · rw [x1]
    push_cast
    ring
  · simp [hE, c2]

end PhysicsMath.Optics.Crystals
