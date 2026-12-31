module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.TwistedWirtinger
public import PhysicsMath.QuantumMechanics.GaugePotentials.Ring

/-!
# Helium in a rotating ring (Hess and Fairbank)

A particle on a ring of radius `R`, seen from a frame that turns with the angular velocity `Ω`,
has the Hamiltonian `H - ΩL = -(ħ²/2mR²) ∂²/∂θ² + iħΩ ∂/∂θ`. With `a = mR²Ω/ħ` its levels are
`(ħ²/2mR²)((l - a)² - a²)` with the integers `l`, and the angular momentum of the level `l` is
`ħl`. The lowest level has the integer nearest to `a`. Hence for `|Ω| < ħ/(2mR²)` the lowest
state does not move at all: a condensate that is cooled in a slowly turning ring stays at rest,
although its container turns (Hess and Fairbank). When `Ω` grows, the angular momentum per
particle rises in steps of `ħ`.

## Physical assumptions (inputs and approximations)
- A frame that turns with `Ω` is described by the Hamiltonian `H - ΩL` (an input).
- Non-interacting particles on a thin ring; in equilibrium at low temperature all `N` particles of
  the condensate are in the lowest state (an input). Interactions are needed for the metastability
  of flow, which is not covered.
No new postulate.

## Main definitions
- `ringHamiltonian ħ m R Ω ψ`, `ringLevel ħ m R Ω l`

## Main results
- `ringHamiltonian_mode`: the eigenfunctions `e^{ilθ}`
- `integral_conj_mul_ringHamiltonian`
- `ringLevel_round_le_energy`: **the lowest energy** among all periodic wave functions
- `ringLevel_lt_of_abs_sub_lt`: which level is lowest; `ringLevel_zero_lt` (Hess and Fairbank)

## References
- G. B. Hess, W. M. Fairbank, *Measurements of Angular Momentum in Superfluid Helium*, Phys. Rev.
  Lett. **19**, 216 (1967), doi 10.1103/PhysRevLett.19.216
-/

@[expose] public section

open MeasureTheory Complex Real Set PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- The **Hamiltonian in the rotating frame** of a particle on a ring,
`-(ħ²/2mR²) ψ'' + iħΩ ψ'`, on functions of the angle. -/
noncomputable def ringHamiltonian (ħ m R Ω : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  -((ħ ^ 2 / (2 * m * R ^ 2) : ℝ) : ℂ) * deriv (deriv ψ) θ + I * ħ * Ω * deriv ψ θ

/-- The level `(ħ²/2mR²)((l - a)² - a²)` with `a = mR²Ω/ħ`. -/
noncomputable def ringLevel (ħ m R Ω : ℝ) (l : ℤ) : ℝ :=
  ħ ^ 2 / (2 * m * R ^ 2) * ((l - m * R ^ 2 * Ω / ħ) ^ 2 - (m * R ^ 2 * Ω / ħ) ^ 2)

/-- A ring that turns is a ring with a flux `α = m R² Ω / ħ`
(`QuantumMechanics/GaugePotentials/Ring.lean`): its levels are those of the flux, measured from
the level of the state at rest. -/
theorem ringLevel_eq_sub_ringLevel (ħ m R Ω : ℝ) (l : ℤ) :
    ringLevel ħ m R Ω l
      = QuantumMechanics.GaugePotentials.ringLevel m R ħ (m * R ^ 2 * Ω / ħ) l
        - QuantumMechanics.GaugePotentials.ringLevel m R ħ (m * R ^ 2 * Ω / ħ) 0 := by
  simp only [ringLevel, QuantumMechanics.GaugePotentials.ringLevel, Int.cast_zero]
  ring

/-- The wave function `e^{ilθ}`. -/
noncomputable def ringMode (l : ℤ) (θ : ℝ) : ℂ := Complex.exp (I * l * θ)

variable {ħ m R Ω : ℝ}

theorem hasDerivAt_ringMode (l : ℤ) (θ : ℝ) :
    HasDerivAt (ringMode l) (I * l * ringMode l θ) θ := by
  have h : HasDerivAt (fun x : ℝ => I * l * (x : ℂ)) (I * l) θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.const_mul (I * l)
  exact h.cexp.congr_deriv (by rw [ringMode, mul_comm])

/-- The angular momentum `-iħ ∂/∂θ` of the state `e^{ilθ}` is `ħl`. -/
theorem angularMomentum_ringMode (l : ℤ) (θ : ℝ) :
    -I * ħ * deriv (ringMode l) θ = ħ * l * ringMode l θ := by
  rw [(hasDerivAt_ringMode l θ).deriv]
  linear_combination (-(ħ * l * ringMode l θ : ℂ)) * I_sq

/-- **The eigenfunctions** `e^{ilθ}` of the Hamiltonian in the rotating frame. -/
theorem ringHamiltonian_mode (hħ : ħ ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) (l : ℤ) (θ : ℝ) :
    ringHamiltonian ħ m R Ω (ringMode l) θ = ringLevel ħ m R Ω l * ringMode l θ := by
  have h1 : deriv (ringMode l) = fun θ => I * l * ringMode l θ :=
    funext fun θ => (hasDerivAt_ringMode l θ).deriv
  have h2 : deriv (deriv (ringMode l)) θ = I * l * (I * l * ringMode l θ) := by
    rw [h1]
    exact ((hasDerivAt_ringMode l θ).const_mul (I * l)).deriv
  have e : ringLevel ħ m R Ω l = ħ ^ 2 / (2 * m * R ^ 2) * l ^ 2 - ħ * Ω * l := by
    rw [ringLevel]
    field_simp
    ring
  rw [ringHamiltonian, h2, h1, e]
  push_cast
  linear_combination (-((ħ : ℂ) ^ 2 / (2 * m * R ^ 2)) * l ^ 2 * ringMode l θ
    + ħ * Ω * l * ringMode l θ) * I_sq

private theorem integral_deriv_eq_zero_of_periodic {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (hp : f (2 * π) = f 0) : ∫ x in (0 : ℝ)..(2 * π), f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hc.intervalIntegrable _ _), hp, sub_self]

/-- The expectation value of the Hamiltonian as the kinetic energy of the twisted derivative,
`∫ ψ̄ Hψ = (ħ²/2mR²) (∫ |ψ' - iaψ|² - a² ∫ |ψ|²)`. -/
theorem integral_conj_mul_ringHamiltonian (hħ : ħ ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hp : Function.Periodic ψ (2 * π)) :
    ∫ θ in (0 : ℝ)..(2 * π), conj (ψ θ) * ringHamiltonian ħ m R Ω ψ θ
      = ((ħ ^ 2 / (2 * m * R ^ 2)
          * ((∫ θ in (0 : ℝ)..(2 * π),
              ‖deriv ψ θ - I * (m * R ^ 2 * Ω / ħ : ℝ) * ψ θ‖ ^ 2)
            - (m * R ^ 2 * Ω / ħ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), ‖ψ θ‖ ^ 2) : ℝ) : ℂ) := by
  set a := m * R ^ 2 * Ω / ħ with ha
  set ε := ħ ^ 2 / (2 * m * R ^ 2) with hε
  have hΩ : ħ * Ω = 2 * ε * a := by
    rw [hε, ha]
    field_simp
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := hψ.deriv' (n := 1)
  have hc : Continuous ψ := hψ.continuous
  have hc' : Continuous (deriv ψ) := hψ1.continuous
  have hc'' : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv le_rfl
  have hd : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x =>
    (hψ.differentiable two_ne_zero x).hasDerivAt
  have hd' : ∀ x, HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := fun x =>
    (hψ1.differentiable one_ne_zero x).hasDerivAt
  have hcc : Continuous fun x => conj (ψ x) := Complex.continuous_conj.comp hc
  have hcc' : Continuous fun x => conj (deriv ψ x) := Complex.continuous_conj.comp hc'
  have hp0 : ψ (2 * π) = ψ 0 := by simpa using hp 0
  have hp1 : deriv ψ (2 * π) = deriv ψ 0 := by
    have h : (fun x => ψ (x + 2 * π)) = ψ := funext hp
    have := deriv_comp_add_const ψ (2 * π) 0
    rw [h, zero_add] at this
    exact this.symm
  have hI : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun f hf => hf.intervalIntegrable _ _
  -- the two integrations by parts
  have h1 : ∫ x in (0 : ℝ)..(2 * π), conj (ψ x) * deriv (deriv ψ) x
      = -∫ x in (0 : ℝ)..(2 * π), conj (deriv ψ x) * deriv ψ x := by
    have h := integral_deriv_eq_zero_of_periodic (f := fun x => conj (ψ x) * deriv ψ x)
      (f' := fun x => conj (deriv ψ x) * deriv ψ x + conj (ψ x) * deriv (deriv ψ) x)
      (fun x => (hd x).star.mul (hd' x)) ((hcc'.mul hc').add (hcc.mul hc''))
      (by simp only [hp0, hp1])
    rw [intervalIntegral.integral_add (hI (fun x => conj (deriv ψ x) * deriv ψ x) (hcc'.mul hc'))
      (hI (fun x => conj (ψ x) * deriv (deriv ψ) x) (hcc.mul hc''))] at h
    exact eq_neg_of_add_eq_zero_right h
  have h2 : ∫ x in (0 : ℝ)..(2 * π), conj (deriv ψ x) * ψ x
      = -∫ x in (0 : ℝ)..(2 * π), conj (ψ x) * deriv ψ x := by
    have h := integral_deriv_eq_zero_of_periodic (f := fun x => conj (ψ x) * ψ x)
      (f' := fun x => conj (deriv ψ x) * ψ x + conj (ψ x) * deriv ψ x)
      (fun x => (hd x).star.mul (hd x)) ((hcc'.mul hc).add (hcc.mul hc'))
      (by simp only [hp0])
    rw [intervalIntegral.integral_add (hI (fun x => conj (deriv ψ x) * ψ x) (hcc'.mul hc))
      (hI (fun x => conj (ψ x) * deriv ψ x) (hcc.mul hc'))] at h
    exact eq_neg_of_add_eq_zero_left h
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := fun z => by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  set A := ∫ x in (0 : ℝ)..(2 * π), conj (deriv ψ x) * deriv ψ x with hA
  set B := ∫ x in (0 : ℝ)..(2 * π), conj (ψ x) * ψ x with hB
  set C := ∫ x in (0 : ℝ)..(2 * π), conj (ψ x) * deriv ψ x with hC
  have hL : ∫ θ in (0 : ℝ)..(2 * π), conj (ψ θ) * ringHamiltonian ħ m R Ω ψ θ
      = ε * A + I * ħ * Ω * C := by
    have e : ∀ θ, conj (ψ θ) * ringHamiltonian ħ m R Ω ψ θ
        = -(ε : ℂ) * (conj (ψ θ) * deriv (deriv ψ) θ)
          + I * ħ * Ω * (conj (ψ θ) * deriv ψ θ) := fun θ => by
      rw [ringHamiltonian, ← hε]
      ring
    simp only [e]
    rw [intervalIntegral.integral_add
      (hI (fun θ => -(ε : ℂ) * (conj (ψ θ) * deriv (deriv ψ) θ))
        (continuous_const.mul (hcc.mul hc'')))
      (hI (fun θ => I * ħ * Ω * (conj (ψ θ) * deriv ψ θ))
        (continuous_const.mul (hcc.mul hc'))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1, ← hC]
    ring
  have hN : ((∫ θ in (0 : ℝ)..(2 * π), ‖ψ θ‖ ^ 2 : ℝ) : ℂ) = B := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [hnorm, hB]
  have hT : ((∫ θ in (0 : ℝ)..(2 * π), ‖deriv ψ θ - I * a * ψ θ‖ ^ 2 : ℝ) : ℂ)
      = A + 2 * I * a * C + a ^ 2 * B := by
    rw [← intervalIntegral.integral_ofReal]
    have e : ∀ θ, ((‖deriv ψ θ - I * a * ψ θ‖ ^ 2 : ℝ) : ℂ)
        = conj (deriv ψ θ) * deriv ψ θ + I * a * (conj (ψ θ) * deriv ψ θ)
          - I * a * (conj (deriv ψ θ) * ψ θ) + a ^ 2 * (conj (ψ θ) * ψ θ) := fun θ => by
      rw [hnorm]
      simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination (-(a : ℂ) ^ 2 * (conj (ψ θ) * ψ θ)) * I_sq
    simp only [e]
    have i1 := hI (fun θ => conj (deriv ψ θ) * deriv ψ θ) (hcc'.mul hc')
    have i2 := hI (fun θ => I * a * (conj (ψ θ) * deriv ψ θ))
      (continuous_const.mul (hcc.mul hc'))
    have i3 := hI (fun θ => I * a * (conj (deriv ψ θ) * ψ θ))
      (continuous_const.mul (hcc'.mul hc))
    have i4 := hI (fun θ => (a : ℂ) ^ 2 * (conj (ψ θ) * ψ θ))
      (continuous_const.mul (hcc.mul hc))
    rw [intervalIntegral.integral_add ((i1.add i2).sub i3) i4,
      intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h2, ← hA, ← hB, ← hC]
    ring
  rw [hL, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, hT, hN]
  have h : (ħ : ℂ) * Ω = 2 * ε * a := by exact_mod_cast hΩ
  linear_combination I * C * h

/-- **The lowest energy** of a particle on the rotating ring is the level of the integer nearest
to `a = mR²Ω/ħ`: no periodic wave function has a lower mean energy. -/
theorem ringLevel_round_le_energy (hħ : ħ ≠ 0) (hm : 0 < m) (hR : R ≠ 0) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (hp : Function.Periodic ψ (2 * π)) :
    ringLevel ħ m R Ω (round (m * R ^ 2 * Ω / ħ)) * ∫ θ in (0 : ℝ)..(2 * π), ‖ψ θ‖ ^ 2
      ≤ (∫ θ in (0 : ℝ)..(2 * π), conj (ψ θ) * ringHamiltonian ħ m R Ω ψ θ).re := by
  set a := m * R ^ 2 * Ω / ħ with ha
  have h := twisted_wirtinger (hψ.of_le one_le_two) (by simpa using hp 0) (a := a)
    (d := (round a - a) ^ 2) fun n => by
      rw [sq_le_sq, abs_sub_comm, abs_sub_comm (n : ℝ)]
      exact round_le a n
  rw [integral_conj_mul_ringHamiltonian hħ hm.ne' hR hψ hp, Complex.ofReal_re, ← ha, ringLevel,
    ← ha, mul_assoc, sub_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _)
    (div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hm.le) (sq_nonneg _)))

/-- **Which level is lowest**: if `a = mR²Ω/ħ` is closer than `1/2` to the integer `l`, the level
`l` lies below all others. The angular momentum `ħl` per particle rises in steps of `ħ`. -/
theorem ringLevel_lt_of_abs_sub_lt (hħ : ħ ≠ 0) (hm : 0 < m) (hR : R ≠ 0) {l j : ℤ}
    (hl : |m * R ^ 2 * Ω / ħ - l| < 1 / 2) (hj : j ≠ l) :
    ringLevel ħ m R Ω l < ringLevel ħ m R Ω j := by
  set a := m * R ^ 2 * Ω / ħ with ha
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - l| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
  have h2 : |(l : ℝ) - a| < |(j : ℝ) - a| := by
    have h3 := abs_sub_le (j : ℝ) a l
    rw [abs_sub_comm (l : ℝ)]
    linarith
  rw [ringLevel, ringLevel, ← ha]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (sq_lt_sq.2 h2) _)
    (div_pos (pow_two_pos_of_ne_zero hħ) (mul_pos (mul_pos two_pos hm) (pow_two_pos_of_ne_zero hR)))

/-- **Hess and Fairbank**: for `|Ω| < ħ/(2mR²)` the lowest state is the one at rest, `l = 0`. -/
theorem ringLevel_zero_lt (hħ : 0 < ħ) (hm : 0 < m) (hR : R ≠ 0)
    (hΩ : |Ω| < ħ / (2 * m * R ^ 2)) {j : ℤ} (hj : j ≠ 0) :
    ringLevel ħ m R Ω 0 < ringLevel ħ m R Ω j := by
  refine ringLevel_lt_of_abs_sub_lt hħ.ne' hm hR ?_ hj
  have hR2 := pow_two_pos_of_ne_zero hR
  have h : 0 < m * R ^ 2 := mul_pos hm hR2
  rw [Int.cast_zero, sub_zero, abs_div, abs_mul, abs_of_pos h, abs_of_pos hħ, div_lt_iff₀ hħ]
  have := mul_lt_mul_of_pos_left hΩ h
  refine this.trans_eq ?_
  field_simp

end PhysicsMath.CondensedMatter.Superfluidity
