module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.QuantumMechanics.MagneticResonance.MotionalNarrowing

/-!
# Jumps between two frequencies: the signal (Anderson)

The frequency of a spin jumps between `+δ` and `-δ` at the rate `k`, as for a nucleus that is
exchanged between two sites of a molecule. The mean signal from equal occupation of the two states
obeys `G'' + 2k G' + δ² G = 0`, `G 0 = 1`, `G' 0 = 0`,

`G t = e^{-kt} (cosh st + (k/s) sinh st)`, `s² = k² - δ²`.

The line shape, its coalescence and narrowing are in `ExchangeLineShape.lean`.

## Inputs
The frequencies and the rate are a model of the motion of the surroundings
(`MotionalNarrowing.lean`). No law of physics is used.

## Main definitions
- `twoSiteSignal k δ t`

## Main results
- `twoSiteSignal_eq_of_solves`: **the equation of the signal**
- `twoSiteSignal_eq`, `twoSiteSignal_eq_critical`: the explicit signal

## References
- P. W. Anderson, *A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion*,
  J. Phys. Soc. Jpn. **9**, 316 (1954)
- R. Kubo, *Note on the Stochastic Theory of Resonance Absorption*, J. Phys. Soc. Jpn. **9**, 935
  (1954)
-/

@[expose] public section

open Complex

namespace PhysicsMath.QuantumMechanics.MagneticResonance

open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

variable {k δ t : ℝ}

/-- **The mean signal** of a spin whose frequency jumps between `±δ` at the rate `k`, from equal
occupation. -/
noncomputable def twoSiteSignal (k δ t : ℝ) : ℂ :=
  jumpSignal (fun _ _ : Fin 2 => k) ![δ, -δ] (fun _ => 1 / 2) t

/-- **The signal is the solution of `F'' + 2k F' + δ² F = 0`** with `F 0 = 1`, `F' 0 = 0`. -/
theorem twoSiteSignal_eq_of_solves (hk : 0 ≤ k) {F F' : ℝ → ℂ}
    (hF : ∀ t, HasDerivAt F (F' t) t)
    (hF' : ∀ t, HasDerivAt F' (-(2 * k) * F' t - (δ : ℂ) ^ 2 * F t) t)
    (h0 : F 0 = 1) (h1 : F' 0 = 0) (ht : 0 ≤ t) : twoSiteSignal k δ t = F t := by
  have hr : IsRateMatrix fun _ _ : Fin 2 => k := fun _ _ _ => hk
  rcases eq_or_ne δ 0 with rfl | hδ
  · -- without a frequency the derivative stays zero and the signal stays `1`
    have hF'0 : ∀ t, F' t = 0 := fun t => by
      have hd : ∀ t, HasDerivAt (fun t : ℝ => F' t * cexp (2 * k * t)) 0 t := fun t => by
        have h := (((hasDerivAt_id (t : ℂ)).const_mul (2 * k : ℂ)).cexp).comp_ofReal
        refine ((hF' t).mul h).congr_deriv ?_
        simp only [ofReal_zero, id_eq]
        ring
      have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) t 0
      rw [h1, zero_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (Complex.exp_ne_zero _)
    have hF1 : F t = 1 := h0 ▸ is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
      (fun t => (hF t).deriv.trans (hF'0 t)) t 0
    have h := fun i => meanPhase_eq_of_solves (Ω := ![0, -0]) (g := fun _ _ => 1) hr
      (fun _ => rfl) (fun i t => (hasDerivAt_const t (1 : ℂ)).congr_deriv (by
        fin_cases i <;> simp [phaseExponent, exitRate])) i ht
    simp only [twoSiteSignal, jumpSignal, Fin.sum_univ_two, h, hF1]
    push_cast
    ring
  have hd : (δ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hδ) I_ne_zero
  set g : Fin 2 → ℝ → ℂ := ![fun t => F t + F' t / (δ * I), fun t => F t - F' t / (δ * I)] with hg
  have g0 : ∀ i, g i 0 = 1 := fun i => by
    fin_cases i <;> simp [hg, h0, h1]
  have e0 : exitRate (fun _ _ : Fin 2 => k) 0 = k := by
    simp [exitRate, jumpRate, Fin.sum_univ_two]
  have e1 : exitRate (fun _ _ : Fin 2 => k) 1 = k := by
    simp [exitRate, jumpRate, Fin.sum_univ_two]
  have hF'' : ∀ t, HasDerivAt (fun t => F' t / (δ * I))
      (-(2 * k) * (F' t / (δ * I)) + δ * I * F t) t := fun t => by
    refine ((hF' t).div_const (δ * I)).congr_deriv ?_
    have := ofReal_ne_zero.2 hδ
    field_simp
    linear_combination (-(F t) * (δ : ℂ) ^ 2) * I_sq
  have gd : ∀ i t, HasDerivAt (g i) (phaseExponent (fun _ _ : Fin 2 => k) ![δ, -δ] i * g i t
      + ∑ j, (jumpRate (fun _ _ : Fin 2 => k) i j : ℂ) * g j t) t := by
    have hc : ∀ t, F' t = δ * I * (F' t / (δ * I)) := fun t => (mul_div_cancel₀ _ hd).symm
    intro i t
    fin_cases i
    · refine ((hF t).add (hF'' t)).congr_deriv ?_
      simp only [phaseExponent, Fin.zero_eta, e0, hg, jumpRate, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, zero_ne_one, ite_false, ofReal_zero,
        zero_mul, zero_add]
      linear_combination hc t
    · refine ((hF t).sub (hF'' t)).congr_deriv ?_
      simp only [phaseExponent, Fin.mk_one, e1, hg, jumpRate, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, ite_false, ofReal_zero,
        zero_mul, add_zero, ofReal_neg]
      linear_combination hc t
  have h := fun i => (meanPhase_eq_of_solves hr g0 gd i ht).trans rfl
  simp only [twoSiteSignal, jumpSignal, Fin.sum_univ_two, h, hg, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  push_cast
  ring

/-! ### The explicit signal -/

private theorem hasDerivAt_exp_neg (k t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (-(k * t))) (cexp (-(k * t)) * -k) t := by
  have h := (((hasDerivAt_id (t : ℂ)).const_mul (k : ℂ)).neg.cexp).comp_ofReal
  simpa using h

private theorem hasDerivAt_hyperbolic (s : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.cosh (s * t)) (Complex.sinh (s * t) * s) t
      ∧ HasDerivAt (fun t : ℝ => Complex.sinh (s * t)) (Complex.cosh (s * t) * s) t := by
  have h := (hasDerivAt_id (t : ℂ)).const_mul s
  constructor
  · simpa using ((Complex.hasDerivAt_cosh _).comp (t : ℂ) h).comp_ofReal
  · simpa using ((Complex.hasDerivAt_sinh _).comp (t : ℂ) h).comp_ofReal

/-- The explicit signal for `k² ≠ δ²` solves the equation of the signal. -/
theorem solves_hyperbolic {s : ℂ} (hs : s ^ 2 = (k : ℂ) ^ 2 - (δ : ℂ) ^ 2)
    (hs0 : s ≠ 0) :
    (∀ t : ℝ, HasDerivAt
        (fun t : ℝ => cexp (-(k * t)) * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)))
        (-((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t))) t) ∧
      ∀ t : ℝ, HasDerivAt
        (fun t : ℝ => -((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t)))
        (-(2 * k) * (-((δ : ℂ) ^ 2 / s) * (cexp (-(k * t)) * Complex.sinh (s * t)))
          - (δ : ℂ) ^ 2 * (cexp (-(k * t))
            * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)))) t := by
  constructor <;> intro t
  · refine ((hasDerivAt_exp_neg k t).mul ((hasDerivAt_hyperbolic s t).1.add
      ((hasDerivAt_hyperbolic s t).2.const_mul (k / s)))).congr_deriv ?_
    simp only [Pi.add_apply]
    generalize Complex.sinh (s * t) = S
    generalize Complex.cosh (s * t) = C
    generalize cexp (-(k * t)) = E
    field_simp
    linear_combination (E * S) * hs
  · refine (((hasDerivAt_exp_neg k t).mul (hasDerivAt_hyperbolic s t).2).const_mul
      (-((δ : ℂ) ^ 2 / s))).congr_deriv ?_
    field_simp
    ring

/-- The explicit signal for `k² = δ²` solves the equation of the signal. -/
theorem solves_critical (h : k ^ 2 = δ ^ 2) :
    (∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(k * t)) * (1 + k * t))
        (-((k : ℂ) ^ 2 * t) * cexp (-(k * t))) t) ∧
      ∀ t : ℝ, HasDerivAt (fun t : ℝ => -((k : ℂ) ^ 2 * t) * cexp (-(k * t)))
        (-(2 * k) * (-((k : ℂ) ^ 2 * t) * cexp (-(k * t)))
          - (δ : ℂ) ^ 2 * (cexp (-(k * t)) * (1 + k * t))) t := by
  have h' : (δ : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast h.symm
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
    (hasDerivAt_id (t : ℂ)).comp_ofReal
  constructor <;> intro t
  · refine ((hasDerivAt_exp_neg k t).mul (((hid t).const_mul (k : ℂ)).const_add 1)).congr_deriv ?_
    ring
  · refine (((hid t).const_mul ((k : ℂ) ^ 2)).neg.mul (hasDerivAt_exp_neg k t)).congr_deriv ?_
    rw [h']
    simp only [Pi.neg_apply]
    ring

/-- **The signal**, `e^{-kt} (cosh st + (k/s) sinh st)` with `s² = k² - δ²`. -/
theorem twoSiteSignal_eq (hk : 0 ≤ k) {s : ℂ}
    (hs : s ^ 2 = (k : ℂ) ^ 2 - (δ : ℂ) ^ 2) (hs0 : s ≠ 0) (ht : 0 ≤ t) :
    twoSiteSignal k δ t
      = cexp (-(k * t)) * (Complex.cosh (s * t) + k / s * Complex.sinh (s * t)) :=
  twoSiteSignal_eq_of_solves hk (solves_hyperbolic hs hs0).1 (solves_hyperbolic hs hs0).2
    (by simp) (by simp) ht

/-- At the critical rate `k² = δ²` the signal is `e^{-kt} (1 + kt)`. -/
theorem twoSiteSignal_eq_critical (hk : 0 ≤ k) (h : k ^ 2 = δ ^ 2) (ht : 0 ≤ t) :
    twoSiteSignal k δ t = cexp (-(k * t)) * (1 + k * t) :=
  twoSiteSignal_eq_of_solves hk (solves_critical h).1 (solves_critical h).2
    (by simp) (by simp) ht

end PhysicsMath.QuantumMechanics.MagneticResonance
