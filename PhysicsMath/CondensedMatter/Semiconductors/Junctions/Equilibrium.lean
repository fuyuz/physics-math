module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ArsinhBounds

/-!
# The p–n junction without current: Boltzmann's densities and the built-in potential

In one dimension, in the potential `φ` (field `E = -φ'`) the electrons of charge `-e` and the holes
of charge `+e` carry the electric currents

`j_n = e μ_n n E + e D_n n'`, `j_p = e μ_p p E - e D_p p'`,

drift in the field and diffusion. With `u = e φ/T` (`k_B = 1`) there is no current exactly for
Boltzmann's densities `n ∝ e^u`, `p ∝ e^{-u}`, if `D = μ T/e` (**Einstein's relation**, which the
absence of current in equilibrium forces). In general `j_n = e D_n e^u (n e^{-u})'`: the current
measures how far the densities are from equilibrium.

At the two neutral ends of a junction, donors of density `N_d` on the right and acceptors of
density `N_a` on the left, `n - p = N_d` resp. `-N_a`, with `n = n_i e^u`, `p = n_i e^{-u}`; hence
the **built-in potential** `e V_bi = T (u_n - u_p)`, close to `T log (N_a N_d/n_i²)`.

## Physical assumptions
- The equations of drift and diffusion for the currents (van Roosbroeck): an input that describes
  the model.
- Boltzmann's densities `n = n_i e^u`, `p = n_i e^{-u}` at the neutral ends, with all dopants
  ionized (`Ionization.lean`).
- `T > 0`, `e > 0`.

## Main results
- `electronCurrent_eq_zero_iff`, `holeCurrent_eq_zero_iff`: no current means Boltzmann's densities
- `einstein_relation`
- `electronCurrent_eq_mul_deriv`, `holeCurrent_eq_mul_deriv`
- `electron_disturbance`, `hole_disturbance`: the integrated form
- `neutrality_iff_arsinh`, `builtInVoltage_bounds`

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
- W. van Roosbroeck, *Theory of the Flow of Electrons and Holes in Germanium and Other
  Semiconductors*, Bell Syst. Tech. J. **29**, 560 (1950)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set PhysicsMath.Mathematics

/-- The electric current of the electrons, `e μ n E + e D n'` with `E = -φ'`. -/
noncomputable def electronCurrent (e μ D : ℝ) (n φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  e * μ * n x * -deriv φ x + e * D * deriv n x

/-- The electric current of the holes, `e μ p E - e D p'`. -/
noncomputable def holeCurrent (e μ D : ℝ) (p φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  e * μ * p x * -deriv φ x - e * D * deriv p x

/-- The potential in units of `T/e`, `u = e φ/T`. -/
noncomputable def reducedPotential (e T : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := e * φ x / T

variable {e μ D T : ℝ} {n p φ : ℝ → ℝ}

theorem hasDerivAt_reducedPotential {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (reducedPotential e T φ) (e * deriv φ x / T) x :=
  (hφ.hasDerivAt.const_mul e).div_const T

private theorem hasDerivAt_mul_exp_neg_reduced {x : ℝ} (hn : DifferentiableAt ℝ n x)
    (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun y => n y * exp (-reducedPotential e T φ y))
      ((deriv n x - n x * (e * deriv φ x / T)) * exp (-reducedPotential e T φ x)) x :=
  (hn.hasDerivAt.mul (hasDerivAt_reducedPotential (e := e) (T := T) hφ).neg.exp).congr_deriv
    (by simp only [Pi.neg_apply]; ring)

/-- **The current of the electrons is `e D e^u (n e^{-u})'`** if `D = μ T/e`. -/
theorem electronCurrent_eq_mul_deriv (he : e ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e) {x : ℝ}
    (hn : DifferentiableAt ℝ n x) (hφ : DifferentiableAt ℝ φ x) :
    electronCurrent e μ D n φ x = e * D * exp (reducedPotential e T φ x)
      * deriv (fun y => n y * exp (-reducedPotential e T φ y)) x := by
  rw [(hasDerivAt_mul_exp_neg_reduced hn hφ).deriv, electronCurrent, hD, exp_neg]
  field_simp
  ring

/-- **The current of the holes is `-e D e^{-u} (p e^u)'`** if `D = μ T/e`. -/
theorem holeCurrent_eq_mul_deriv (he : e ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e) {x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hφ : DifferentiableAt ℝ φ x) :
    holeCurrent e μ D p φ x = -(e * D) * exp (-reducedPotential e T φ x)
      * deriv (fun y => p y * exp (reducedPotential e T φ y)) x := by
  have h := hp.hasDerivAt.mul (hasDerivAt_reducedPotential (e := e) (T := T) hφ).exp
  change HasDerivAt (fun y => p y * exp (reducedPotential e T φ y)) _ x at h
  rw [h.deriv, holeCurrent, hD, exp_neg]
  field_simp
  ring

private theorem eq_const_mul_exp_iff {f u : ℝ → ℝ}
    (hf : Differentiable ℝ fun y => f y * exp (-u y)) :
    (∀ x, deriv (fun y => f y * exp (-u y)) x = 0) ↔ ∃ C, ∀ x, f x = C * exp (u x) := by
  constructor
  · intro h
    refine ⟨f 0 * exp (-u 0), fun x => ?_⟩
    rw [is_const_of_deriv_eq_zero hf h 0 x, mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
      mul_one]
  · rintro ⟨C, hC⟩ x
    have : (fun y => f y * exp (-u y)) = fun _ => C := by
      funext y
      rw [hC, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    rw [this, deriv_const]

/-- **Without a current the density of electrons is Boltzmann's**, `n = C e^u`, and only then. -/
theorem electronCurrent_eq_zero_iff (he : e ≠ 0) (hμ : μ ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e)
    (hn : Differentiable ℝ n) (hφ : Differentiable ℝ φ) :
    (∀ x, electronCurrent e μ D n φ x = 0)
      ↔ ∃ C, ∀ x, n x = C * exp (reducedPotential e T φ x) := by
  have hD0 : D ≠ 0 := hD ▸ div_ne_zero (mul_ne_zero hμ hT) he
  have diff : Differentiable ℝ fun y => n y * exp (-reducedPotential e T φ y) := fun x =>
    (hasDerivAt_mul_exp_neg_reduced (hn x) (hφ x)).differentiableAt
  rw [← eq_const_mul_exp_iff diff]
  refine forall_congr' fun x => ?_
  rw [electronCurrent_eq_mul_deriv he hT hD (hn x) (hφ x)]
  simp [he, hD0, (exp_pos _).ne']

/-- **Without a current the density of holes is Boltzmann's**, `p = C e^{-u}`, and only then. -/
theorem holeCurrent_eq_zero_iff (he : e ≠ 0) (hμ : μ ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e)
    (hp : Differentiable ℝ p) (hφ : Differentiable ℝ φ) :
    (∀ x, holeCurrent e μ D p φ x = 0)
      ↔ ∃ C, ∀ x, p x = C * exp (-reducedPotential e T φ x) := by
  have hD0 : D ≠ 0 := hD ▸ div_ne_zero (mul_ne_zero hμ hT) he
  have diff : Differentiable ℝ fun y => p y * exp (-(-reducedPotential e T φ y)) := fun x => by
    simp only [neg_neg]
    exact (hp x).mul (hasDerivAt_reducedPotential (hφ x)).exp.differentiableAt
  rw [← eq_const_mul_exp_iff (u := fun y => -reducedPotential e T φ y) diff]
  refine forall_congr' fun x => ?_
  rw [holeCurrent_eq_mul_deriv he hT hD (hp x) (hφ x)]
  simp [he, hD0, (exp_pos _).ne', neg_neg]

/-- **Einstein's relation** `D = μ T/e` is forced by equilibrium: if Boltzmann's density of
electrons in a potential that is not constant carries no current. -/
theorem einstein_relation (he : e ≠ 0) (hT : T ≠ 0) (hφ : Differentiable ℝ φ)
    (hne : ∃ x, deriv φ x ≠ 0) {C : ℝ} (hC : C ≠ 0)
    (h : ∀ x, electronCurrent e μ D (fun y => C * exp (reducedPotential e T φ y)) φ x = 0) :
    D = μ * T / e := by
  obtain ⟨x, hx⟩ := hne
  have d : HasDerivAt (fun y => C * exp (reducedPotential e T φ y))
      (C * (exp (reducedPotential e T φ x) * (e * deriv φ x / T))) x :=
    (hasDerivAt_reducedPotential (hφ x)).exp.const_mul C
  have h0 := h x
  rw [electronCurrent, d.deriv] at h0
  have : e * C * exp (reducedPotential e T φ x) * deriv φ x * (D * e / T - μ) = 0 := by
    linear_combination h0
  have ne : e * C * exp (reducedPotential e T φ x) * deriv φ x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero he hC) (exp_pos _).ne') hx
  have := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ne)
  rw [eq_div_iff he, ← this]
  field_simp

/-- **How far a current disturbs the equilibrium**:
`n e^{-u}` changes from `x₁` to `x₂` by `∫ j_n e^{-u} / (e D)`. -/
theorem electron_disturbance (he : e ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e) (hD0 : D ≠ 0)
    (hn : Differentiable ℝ n) (hφ : Differentiable ℝ φ) {x₁ x₂ : ℝ}
    (hint : IntervalIntegrable
      (fun x => electronCurrent e μ D n φ x * exp (-reducedPotential e T φ x)) volume x₁ x₂) :
    n x₂ * exp (-reducedPotential e T φ x₂) - n x₁ * exp (-reducedPotential e T φ x₁)
      = (∫ x in x₁..x₂, electronCurrent e μ D n φ x * exp (-reducedPotential e T φ x))
        / (e * D) := by
  have d : ∀ x, HasDerivAt (fun y => n y * exp (-reducedPotential e T φ y))
      (electronCurrent e μ D n φ x * exp (-reducedPotential e T φ x) / (e * D)) x := by
    intro x
    have h := hasDerivAt_mul_exp_neg_reduced (e := e) (T := T) (hn x) (hφ x)
    have hc := electronCurrent_eq_mul_deriv he hT hD (hn x) (hφ x)
    rw [h.deriv] at hc
    refine h.congr_deriv ?_
    rw [hc, exp_neg]
    field_simp
  rw [← intervalIntegral.integral_div]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (hint.div_const _)).symm

/-- The same for the holes: `p e^u` changes by `-∫ j_p e^u / (e D)`. -/
theorem hole_disturbance (he : e ≠ 0) (hT : T ≠ 0) (hD : D = μ * T / e) (hD0 : D ≠ 0)
    (hp : Differentiable ℝ p) (hφ : Differentiable ℝ φ) {x₁ x₂ : ℝ}
    (hint : IntervalIntegrable
      (fun x => holeCurrent e μ D p φ x * exp (reducedPotential e T φ x)) volume x₁ x₂) :
    p x₂ * exp (reducedPotential e T φ x₂) - p x₁ * exp (reducedPotential e T φ x₁)
      = -(∫ x in x₁..x₂, holeCurrent e μ D p φ x * exp (reducedPotential e T φ x))
        / (e * D) := by
  have d : ∀ x, HasDerivAt (fun y => p y * exp (reducedPotential e T φ y))
      (-(holeCurrent e μ D p φ x * exp (reducedPotential e T φ x)) / (e * D)) x := by
    intro x
    have h : HasDerivAt (fun y => p y * exp (reducedPotential e T φ y)) _ x :=
      (hp x).hasDerivAt.mul (hasDerivAt_reducedPotential (e := e) (T := T) (hφ x)).exp
    have hc := holeCurrent_eq_mul_deriv he hT hD (hp x) (hφ x)
    rw [h.deriv] at hc
    refine h.congr_deriv ?_
    rw [hc, exp_neg]
    field_simp
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (hint.neg.div_const _)).symm

/-! ### The built-in potential -/

/-- **A neutral end** with the net density `N` of ionized donors: `n - p = N` for Boltzmann's
densities `n = n_i e^u`, `p = n_i e^{-u}` exactly if `sinh u = N/(2 n_i)`. -/
theorem neutrality_iff_arsinh {ni N u : ℝ} (hni : 0 < ni) :
    ni * exp u - ni * exp (-u) = N ↔ u = arsinh (N / (2 * ni)) := by
  have e1 : ni * exp u - ni * exp (-u) = 2 * ni * sinh u := by
    rw [sinh_eq]
    ring
  have h2 : (0 : ℝ) < 2 * ni := by positivity
  rw [e1]
  constructor
  · intro h
    rw [← arsinh_sinh u, ← h, mul_div_cancel_left₀ _ h2.ne']
  · intro h
    rw [h, sinh_arsinh, mul_div_cancel₀ _ h2.ne']

/-- The built-in voltage `V_bi = (T/e) (u_n - u_p)`, with `sinh u_n = N_d/(2 n_i)` on the n side
and `sinh u_p = -N_a/(2 n_i)` on the p side. -/
noncomputable def builtInVoltage (e T ni Nd Na : ℝ) : ℝ :=
  T / e * (arsinh (Nd / (2 * ni)) - arsinh (-Na / (2 * ni)))

/-- **`e V_bi ≈ T log (N_a N_d/n_i²)`**, with an error of at most `T (n_i²/N_d² + n_i²/N_a²)`. -/
theorem builtInVoltage_bounds (he : e ≠ 0) (hT : 0 ≤ T) {ni Nd Na : ℝ} (hni : 0 < ni)
    (hNd : 0 < Nd) (hNa : 0 < Na) :
    e * builtInVoltage e T ni Nd Na - T * log (Na * Nd / ni ^ 2)
      ∈ Icc 0 (T * (ni ^ 2 / Nd ^ 2 + ni ^ 2 / Na ^ 2)) := by
  have hd := arsinh_sub_log_two_mul_mem (div_pos hNd (by positivity : 0 < 2 * ni))
  have ha := arsinh_sub_log_two_mul_mem (div_pos hNa (by positivity : 0 < 2 * ni))
  have key : ∀ N : ℝ, 0 < N → 2 * (N / (2 * ni)) = N / ni ∧
      1 / (4 * (N / (2 * ni)) ^ 2) = ni ^ 2 / N ^ 2 := fun N hN => by
    constructor
    · field_simp
    · field_simp
      ring
  rw [(key Nd hNd).1, (key Nd hNd).2] at hd
  rw [(key Na hNa).1, (key Na hNa).2] at ha
  have e1 : e * builtInVoltage e T ni Nd Na - T * log (Na * Nd / ni ^ 2)
      = T * ((arsinh (Nd / (2 * ni)) - log (Nd / ni))
        + (arsinh (Na / (2 * ni)) - log (Na / ni))) := by
    have l : log (Na * Nd / ni ^ 2) = log (Nd / ni) + log (Na / ni) := by
      rw [← log_mul (by positivity) (by positivity)]
      ring_nf
    rw [builtInVoltage, neg_div, arsinh_neg, l]
    field_simp
    ring
  rw [e1]
  exact ⟨mul_nonneg hT (add_nonneg hd.1 ha.1), mul_le_mul_of_nonneg_left (add_le_add hd.2 ha.2) hT⟩

end PhysicsMath.CondensedMatter.Semiconductors
