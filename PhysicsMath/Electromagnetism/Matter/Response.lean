module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Models of the response of matter

Simple models from which the constants of a material are computed: the free electron with friction
(Drude), the harmonically bound electron (Lorentz), and the relation of Clausius and Mossotti.

## Physical assumptions
Each model describes a material and is an input, not a law of nature.
- Drude: the carriers are free particles with mass `m`, charge `q` and density `n`, which obey
  Newton's equation `m v' = q E - mγ v` with a friction `γ`.
- Lorentz: each electron is bound by a spring with the frequency `ω₀`,
  `x'' + γx' + ω₀²x = (q/m) E`.
- Both: the field is uniform over the motion, `E(t) = E₀ e^{-iωt}` in complex notation; the
  equations are real-linear, so the real part is the physical motion. The magnetic force and the
  interaction of the particles are neglected. Only the steady oscillation is considered.
- Clausius–Mossotti: each molecule has the dipole moment `α E_loc`, and the **local field** is
  `E_loc = E + P/3`. The latter is assumed here (it is the field in a spherical cavity, for
  molecules on a cubic lattice or placed at random) and not derived.

Units are Heaviside–Lorentz: there is no `4π` in `ω_p² = nq²/m`.

For constant fields, Drude's law follows from the Boltzmann equation in
`CondensedMatter/ElectronTransport/Drude.lean`.

## Main results
- `drude_steady_iff`, `drudeConductivity`, `drudePermittivity_eq`
- `lorentz_steady_iff`, `im_lorentzPermittivity`, `im_lorentzPermittivity_pos`
- `clausius_mossotti`

## References
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media*
- J. D. Jackson, *Classical Electrodynamics*, §4.4
-/

@[expose] public section

open Complex

namespace PhysicsMath.Electromagnetism.Matter

/-- The oscillation `a e^{-iωt}`. -/
noncomputable def oscillation (ω : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  a * exp (-(I * ω * t))

theorem hasDerivAt_oscillation (ω : ℝ) (a : ℂ) (t : ℝ) :
    HasDerivAt (oscillation ω a) (oscillation ω (-(I * ω) * a) t) t := by
  have h : HasDerivAt (fun s : ℝ => -(I * ω) * (s : ℂ)) (-(I * ω)) t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-(I * ω))
  have e : oscillation ω a = fun s : ℝ => a * exp (-(I * ω) * s) :=
    funext fun s => by rw [oscillation, neg_mul]
  rw [e]
  refine (h.cexp.const_mul a).congr_deriv ?_
  simp only [oscillation, neg_mul]
  ring

theorem deriv_oscillation (ω : ℝ) (a : ℂ) :
    deriv (oscillation ω a) = oscillation ω (-(I * ω) * a) :=
  funext fun t => (hasDerivAt_oscillation ω a t).deriv

/-- Two oscillations of one frequency agree at all times if their amplitudes do. -/
theorem forall_mul_oscillation_iff {ω : ℝ} {a b : ℂ} :
    (∀ t, oscillation ω a t = oscillation ω b t) ↔ a = b := by
  refine ⟨fun h => ?_, fun h t => by rw [h]⟩
  have := h 0
  simpa [oscillation] using this

/-! ### Drude -/

/-- **Newton's equation with friction** `m v' + mγ v = q E` in an oscillating field: the steady
velocity is `v₀ e^{-iωt}` with `v₀ = qE₀/(m(γ - iω))`. -/
theorem drude_steady_iff {m γ q ω : ℝ} (hm : m ≠ 0) (hγ : γ ≠ 0) (E₀ v₀ : ℂ) :
    (∀ t, m * deriv (oscillation ω v₀) t + m * γ * oscillation ω v₀ t
        = q * oscillation ω E₀ t) ↔ v₀ = q * E₀ / (m * (γ - I * ω)) := by
  have hd : (γ : ℂ) - I * ω ≠ 0 := fun h => hγ (by simpa using congrArg re h)
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h : ∀ t, m * deriv (oscillation ω v₀) t + m * γ * oscillation ω v₀ t
      = oscillation ω (m * (γ - I * ω) * v₀) t := by
    intro t
    rw [deriv_oscillation]
    simp only [oscillation]
    ring
  have h' : ∀ t, (q : ℂ) * oscillation ω E₀ t = oscillation ω (q * E₀) t := by
    intro t
    simp only [oscillation]
    ring
  simp only [h, h']
  rw [forall_mul_oscillation_iff, eq_div_iff (mul_ne_zero hm' hd), mul_comm v₀]

/-- The **Drude conductivity** `σ(ω) = nq²/(m(γ - iω))`. -/
noncomputable def drudeConductivity (n q m γ ω : ℝ) : ℂ :=
  n * q ^ 2 / (m * (γ - I * ω))

/-- The current `n q v` of the steady motion is `σ(ω) E`. -/
theorem drude_current (n q m γ ω : ℝ) (E₀ : ℂ) :
    n * q * (q * E₀ / (m * (γ - I * ω))) = drudeConductivity n q m γ ω * E₀ := by
  rw [drudeConductivity]
  ring

/-- The permittivity `1 + iσ(ω)/ω` that a conductivity amounts to, for fields `∝ e^{-iωt}`. -/
noncomputable def drudePermittivity (n q m γ ω : ℝ) : ℂ :=
  1 + I * drudeConductivity n q m γ ω / ω

/-- `ε(ω) = 1 - ω_p²/(ω² + iγω)` with the **plasma frequency** `ω_p² = nq²/m`. -/
theorem drudePermittivity_eq {n q m γ ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (hγ : γ ≠ 0) :
    drudePermittivity n q m γ ω = 1 - (n * q ^ 2 / m : ℝ) / (ω ^ 2 + I * γ * ω) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hd : (γ : ℂ) - I * ω ≠ 0 := fun h => hγ (by simpa using congrArg re h)
  have e : (ω : ℂ) ^ 2 + I * γ * ω = I * ω * (γ - I * ω) := by
    linear_combination (ω : ℂ) ^ 2 * I_sq
  rw [drudePermittivity, drudeConductivity, e]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-! ### Lorentz -/

/-- **The harmonically bound electron** `x'' + γx' + ω₀²x = (q/m) E`: the steady motion has the
amplitude `x₀ = qE₀/(m(ω₀² - ω² - iγω))`, away from an undamped resonance. -/
theorem lorentz_steady_iff {m γ q ω ω₀ : ℝ} (hm : m ≠ 0)
    (hd : (ω₀ : ℂ) ^ 2 - ω ^ 2 - I * γ * ω ≠ 0) (E₀ x₀ : ℂ) :
    (∀ t, deriv (deriv (oscillation ω x₀)) t + γ * deriv (oscillation ω x₀) t
        + ω₀ ^ 2 * oscillation ω x₀ t = q / m * oscillation ω E₀ t)
      ↔ x₀ = q * E₀ / (m * (ω₀ ^ 2 - ω ^ 2 - I * γ * ω)) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have h : ∀ t, deriv (deriv (oscillation ω x₀)) t + γ * deriv (oscillation ω x₀) t
      + ω₀ ^ 2 * oscillation ω x₀ t
      = oscillation ω ((ω₀ ^ 2 - ω ^ 2 - I * γ * ω) * x₀) t := by
    intro t
    rw [deriv_oscillation, deriv_oscillation]
    simp only [oscillation]
    linear_combination ((ω : ℂ) ^ 2 * x₀ * exp (-(I * ω * t))) * I_sq
  have h' : ∀ t, (q : ℂ) / m * oscillation ω E₀ t = oscillation ω (q / m * E₀) t := by
    intro t
    simp only [oscillation]
    ring
  simp only [h, h']
  rw [forall_mul_oscillation_iff, eq_div_iff (mul_ne_zero hm' hd), div_mul_eq_mul_div,
    eq_div_iff hm']
  constructor <;> intro e <;> linear_combination e

/-- The permittivity `ε(ω) = 1 + ω_p²/(ω₀² - ω² - iγω)` of bound electrons of density `n`. -/
noncomputable def lorentzPermittivity (ωp ω₀ γ ω : ℝ) : ℂ :=
  1 + ωp ^ 2 / (ω₀ ^ 2 - ω ^ 2 - I * γ * ω)

/-- The polarization `n q x` of the steady motion is `(ε(ω) - 1) E` with `ω_p² = nq²/m`. -/
theorem lorentz_polarization {n q m γ ω ω₀ ωp : ℝ} (hωp : ωp ^ 2 = n * q ^ 2 / m) (E₀ : ℂ) :
    n * q * (q * E₀ / (m * (ω₀ ^ 2 - ω ^ 2 - I * γ * ω)))
      = (lorentzPermittivity ωp ω₀ γ ω - 1) * E₀ := by
  have h : (ωp : ℂ) ^ 2 = n * q ^ 2 / m := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hωp
    simpa only [ofReal_pow, ofReal_div, ofReal_mul] using this
  rw [lorentzPermittivity, add_sub_cancel_left, h]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Dispersion and absorption**: the imaginary part of the permittivity. -/
theorem im_lorentzPermittivity (ωp ω₀ γ ω : ℝ) :
    (lorentzPermittivity ωp ω₀ γ ω).im
      = ωp ^ 2 * (γ * ω) / ((ω₀ ^ 2 - ω ^ 2) ^ 2 + (γ * ω) ^ 2) := by
  have h : (ω₀ : ℂ) ^ 2 - ω ^ 2 - I * γ * ω = ⟨ω₀ ^ 2 - ω ^ 2, -(γ * ω)⟩ := by
    apply Complex.ext <;> simp [sq]
  rw [lorentzPermittivity, h, ← ofReal_pow, add_im, one_im, zero_add, div_im, normSq_mk,
    ofReal_re, ofReal_im]
  ring

/-- A damped oscillator absorbs at every positive frequency. -/
theorem im_lorentzPermittivity_pos {ωp ω₀ γ ω : ℝ} (hp : ωp ≠ 0) (hγ : 0 < γ) (hω : 0 < ω) :
    0 < (lorentzPermittivity ωp ω₀ γ ω).im := by
  rw [im_lorentzPermittivity]
  have h : 0 < γ * ω := mul_pos hγ hω
  have h' : 0 < ωp ^ 2 := by positivity
  exact div_pos (mul_pos h' h) (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h 2))

/-! ### Clausius and Mossotti -/

/-- **Clausius–Mossotti**: if `N` molecules per volume with polarizability `α` feel the local field
`E + P/3`, and `P = (ε-1)E` with a nonzero field, then `(ε-1)/(ε+2) = Nα/3`. -/
theorem clausius_mossotti {N α ε E P : ℝ} (hE : E ≠ 0) (hε : ε + 2 ≠ 0)
    (dipoles : P = N * α * (E + P / 3)) (linear : P = (ε - 1) * E) :
    (ε - 1) / (ε + 2) = N * α / 3 := by
  have h : (ε - 1) * E = N * α * (ε + 2) / 3 * E := by
    rw [linear] at dipoles
    linear_combination dipoles
  have h' := mul_right_cancel₀ hE h
  rw [div_eq_div_iff hε three_ne_zero]
  linear_combination 3 * h'

end PhysicsMath.Electromagnetism.Matter
