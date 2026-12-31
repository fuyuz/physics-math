module

public import PhysicsMath.CondensedMatter.ElectronEmission.Thermionic
public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Diode
public import PhysicsMath.CondensedMatter.Semiconductors.ParabolicBands

/-!
# A metal on a semiconductor: the current over the barrier

At the contact of a metal and an n-type semiconductor the electrons meet a barrier. Two processes
limit the current; `k_B = 1`.

**Thermionic emission.** At the top of the barrier, of the height `Φ` above the chemical potential,
the density of Boltzmann's electrons under the forward voltage `V` is `N_c e^{-(Φ - eV)/T}`. Those
that move towards the metal cross with the mean velocity of one direction, `√(T/(2πm))`; the metal
sends back the flux of `V = 0`. So

`J = A* T² e^{-Φ/T} (e^{eV/T} - 1)`, `A* = em/(2π²ħ³)`:

a rectifier with one kind of carrier. The dependence on `V` is that of Shockley's diode; only the
saturation current differs.

**Diffusion.** In a layer `0 ≤ x ≤ w` with the potential energy `T u(x)` of the electrons the
stationary current obeys `n' + n u' = -j/(eD)` (drift and diffusion), so
`j = eD (n(0) e^{u(0)} - n(w) e^{u(w)})/∫₀ʷ e^u` (Schottky; Wagner). Here `j` is positive if
electrons move towards `+x`, away from the metal at `x = 0`; the forward current is `J = -j`. If
the electrons at the interface leave into the metal with the velocity `v_R`, the two resistances
add (Crowell and Sze): `1/J = 1/J_thermionic + 1/J_diffusion`.

## Physical assumptions
- Boltzmann's electrons of one parabolic band, Maxwell's distribution of velocities at the top of
  the barrier; no reflection, no tunnelling; a given height `Φ` of the barrier: inputs.
- Drift and diffusion with a constant diffusion coefficient and Einstein's relation, a stationary
  current without recombination, an interface velocity `v_R`: inputs.

## Main definitions
- `forwardVelocity`, `barrierCurrent`
- `IsBarrierLayer`

## Main results
- `forwardVelocity_eq`, `barrierCurrent_eq_diodeCurrent`: **thermionic emission over a barrier**
- `IsBarrierLayer.current_mul_integral`: **the current limited by diffusion**
- `exists_isBarrierLayer`
- `IsBarrierLayer.current_of_interface`, `IsBarrierLayer.inv_current_of_interface`: **the
  resistances add**

## Not covered
The image force at the contact (`ElectronEmission/ImageForce.lean`), tunnelling through the
barrier, minority carriers.

## References
- W. Schottky, *Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter*, Z. Phys.
  **113**, 367 (1939), doi 10.1007/BF01340116
- C. R. Crowell, S. M. Sze, *Current transport in metal-semiconductor barriers*, Solid-State
  Electron. **9**, 1035 (1966), doi 10.1016/0038-1101(66)90127-4
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.CondensedMatter.ElectronEmission
open scoped Topology

/-! ### Thermionic emission -/

/-- **The mean velocity of one direction** of Maxwell's distribution `√(m/(2πT)) e^{-mv²/(2T)}`:
`∫₀^∞ v f(v) dv`. -/
noncomputable def forwardVelocity (m T : ℝ) : ℝ :=
  ∫ v in Ioi 0, v * (√(m / (2 * π * T)) * exp (-(m * v ^ 2 / (2 * T))))

/-- It is `√(T/(2πm))`. -/
theorem forwardVelocity_eq {m T : ℝ} (hm : 0 < m) (hT : 0 < T) :
    forwardVelocity m T = √(T / (2 * π * m)) := by
  set N := √(m / (2 * π * T)) with hN
  have d : ∀ v : ℝ, HasDerivAt (fun v => -(T / m) * (N * exp (-(m * v ^ 2 / (2 * T)))))
      (v * (N * exp (-(m * v ^ 2 / (2 * T))))) v := fun v => by
    have h := (((((hasDerivAt_pow 2 v).const_mul m).div_const (2 * T)).neg.exp).const_mul
      N).const_mul (-(T / m))
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    field_simp
  have integrable : IntegrableOn (fun v => v * (N * exp (-(m * v ^ 2 / (2 * T))))) (Ioi 0) := by
    have h := (integrable_mul_exp_neg_mul_sq (show 0 < m / (2 * T) by positivity)).const_mul N
    refine h.integrableOn.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp only
    rw [show -(m / (2 * T)) * v ^ 2 = -(m * v ^ 2 / (2 * T)) by ring]
    ring
  have limit : Tendsto (fun v => -(T / m) * (N * exp (-(m * v ^ 2 / (2 * T))))) atTop
      (𝓝 (-(T / m) * (N * 0))) := by
    refine (((tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul N).const_mul _)
    have c : 0 < m / (2 * T) := by positivity
    refine ((tendsto_pow_atTop two_ne_zero).const_mul_atTop c).congr fun v => ?_
    ring
  have value := integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => d v) integrable limit
  have e : T / m * N = √(T / (2 * π * m)) := by
    have h : T / (2 * π * m) = (T / m) ^ 2 * (m / (2 * π * T)) := by field_simp
    rw [h, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), hN]
  rw [forwardVelocity, ← hN, value, ← e]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, exp_zero]
  ring

/-- **The current over the barrier**: the electrons at its top that move towards the metal, minus
the flux that the metal sends back, which does not depend on the voltage. -/
noncomputable def barrierCurrent (e m ħ T Φ V : ℝ) : ℝ :=
  e * (effectiveDensity m ħ T * exp (-((Φ - e * V) / T))) * forwardVelocity m T
    - e * (effectiveDensity m ħ T * exp (-(Φ / T))) * forwardVelocity m T

/-- `e v̄ N_c = A* T²`. -/
theorem forwardVelocity_mul_effectiveDensity (e : ℝ) {m ħ T : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (hT : 0 < T) :
    e * effectiveDensity m ħ T * forwardVelocity m T = richardsonConstant e m ħ * T ^ 2 := by
  have key : effectiveDensity m ħ T * forwardVelocity m T
      = m * T ^ 2 / (2 * π ^ 2 * ħ ^ 3) := by
    set a := √(m * T / (2 * π * ħ ^ 2)) with ha
    have a2 : a ^ 2 = m * T / (2 * π * ħ ^ 2) := sq_sqrt (by positivity)
    have v : √(T / (2 * π * m)) = ħ / m * a := by
      have h : T / (2 * π * m) = (ħ / m) ^ 2 * (m * T / (2 * π * ħ ^ 2)) := by field_simp
      rw [h, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), ha]
    rw [forwardVelocity_eq hm hT, effectiveDensity, ← ha, v,
      show 2 * a ^ 3 * (ħ / m * a) = 2 * (ħ / m) * (a ^ 2) ^ 2 by ring, a2]
    field_simp
  rw [mul_assoc, key, richardsonConstant]
  ring

/-- **Thermionic emission over the barrier**: Shockley's dependence on the voltage with the
saturation current `A* T² e^{-Φ/T}`. -/
theorem barrierCurrent_eq_diodeCurrent (e : ℝ) {m ħ T : ℝ} (hm : 0 < m) (hħ : 0 < ħ)
    (hT : 0 < T) (Φ V : ℝ) :
    barrierCurrent e m ħ T Φ V
      = diodeCurrent e T (richardsonConstant e m ħ * T ^ 2 * exp (-(Φ / T))) V := by
  have split : exp (-((Φ - e * V) / T)) = exp (-(Φ / T)) * exp (e * V / T) := by
    rw [← exp_add]
    ring_nf
  rw [barrierCurrent, diodeCurrent, split,
    ← forwardVelocity_mul_effectiveDensity e hm hħ hT]
  ring

/-! ### Diffusion over the barrier -/

/-- **The stationary layer** `0 ≤ x ≤ w` between the interface and the bulk: the density `n` of
electrons with the potential energy `T u`, and drift and diffusion with the current density `j`,
`n' + n u' = -j/(eD)`. -/
structure IsBarrierLayer (e D j w : ℝ) (u u' n n' : ℝ → ℝ) : Prop where
  /-- `u'` is the derivative of the potential. -/
  hasDeriv_potential : ∀ x ∈ Icc 0 w, HasDerivWithinAt u (u' x) (Icc 0 w) x
  /-- `n'` is the derivative of the density. -/
  hasDeriv_density : ∀ x ∈ Icc 0 w, HasDerivWithinAt n (n' x) (Icc 0 w) x
  /-- Drift and diffusion carry the same current through every plane. -/
  current : ∀ x ∈ Icc 0 w, n' x + n x * u' x = -(j / (e * D))

variable {e D j w vR neq : ℝ} {u u' n n' : ℝ → ℝ}

theorem IsBarrierLayer.integrable_exp (h : IsBarrierLayer e D j w u u' n n') (hw : 0 ≤ w) :
    IntervalIntegrable (fun x => exp (u x)) volume 0 w := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hw]
  exact fun x hx => (h.hasDeriv_potential x hx).continuousWithinAt.rexp

/-- **The current limited by diffusion**: `j ∫₀ʷ e^u = eD (n(0) e^{u(0)} - n(w) e^{u(w)})`. -/
theorem IsBarrierLayer.current_mul_integral (h : IsBarrierLayer e D j w u u' n n') (he : e ≠ 0)
    (hD : D ≠ 0) (hw : 0 ≤ w) :
    j * ∫ x in (0 : ℝ)..w, exp (u x) = e * D * (n 0 * exp (u 0) - n w * exp (u w)) := by
  have d : ∀ x ∈ Icc 0 w, HasDerivWithinAt (fun x => n x * exp (u x))
      (-(j / (e * D)) * exp (u x)) (Icc 0 w) x := fun x hx => by
    refine ((h.hasDeriv_density x hx).mul (h.hasDeriv_potential x hx).exp).congr_deriv ?_
    rw [← h.current x hx]
    ring
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw
    (f := fun x => n x * exp (u x)) (fun x hx => (d x hx).continuousWithinAt)
    (fun x hx => (d x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    ((h.integrable_exp hw).const_mul (-(j / (e * D))))
  rw [intervalIntegral.integral_const_mul] at ftc
  have eD : e * D ≠ 0 := mul_ne_zero he hD
  have c : j = e * D * (j / (e * D)) := (mul_div_cancel₀ _ eD).symm
  conv_lhs => rw [c]
  linear_combination -(e * D) * ftc

/-- **The layer exists** for every potential with a continuous field, every current and every
density at the interface. -/
theorem exists_isBarrierLayer (e D j n0 : ℝ) (hu : ∀ x, HasDerivAt u (u' x) x) :
    ∃ n n', IsBarrierLayer e D j w u u' n n' ∧ n 0 = n0 := by
  have cont : Continuous fun x => exp (u x) :=
    continuous_iff_continuousAt.2 fun x => (hu x).continuousAt.rexp
  set I := fun x => ∫ t in (0 : ℝ)..x, exp (u t) with hI
  set n := fun x => (n0 * exp (u 0) - j / (e * D) * I x) * exp (-u x) with hn
  have d : ∀ x, HasDerivAt n (-(j / (e * D)) - n x * u' x) x := by
    intro x
    have dI : HasDerivAt I (exp (u x)) x := (cont.integral_hasStrictDerivAt 0 x).hasDerivAt
    refine (((dI.const_mul (j / (e * D))).const_sub (n0 * exp (u 0))).mul
      (hu x).neg.exp).congr_deriv ?_
    have one : exp (u x) * exp (-u x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [hn, Pi.neg_apply]
    linear_combination -(j / (e * D)) * one
  refine ⟨n, fun x => -(j / (e * D)) - n x * u' x,
    ⟨fun x _ => (hu x).hasDerivWithinAt, fun x _ => (d x).hasDerivWithinAt,
      fun x _ => sub_add_cancel _ _⟩, ?_⟩
  simp only [hn, hI, intervalIntegral.integral_same, mul_zero, sub_zero]
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- **The interface lets the electrons out with the velocity `v_R`** (`n_eq` is the density at the
interface in equilibrium with the metal). The forward current `J = -j` obeys
`J (∫ e^u/(eD) + e^{u(0)}/(e v_R)) = n(w) e^{u(w)} - n_eq e^{u(0)}`. -/
theorem IsBarrierLayer.current_of_interface (h : IsBarrierLayer e D j w u u' n n') (he : e ≠ 0)
    (hD : D ≠ 0) (hv : vR ≠ 0) (hw : 0 ≤ w) (interface : -j = e * vR * (n 0 - neq)) :
    -j * ((∫ x in (0 : ℝ)..w, exp (u x)) / (e * D) + exp (u 0) / (e * vR))
      = n w * exp (u w) - neq * exp (u 0) := by
  have main := h.current_mul_integral he hD hw
  have n0 : n 0 = neq + -j / (e * vR) := by
    rw [interface, mul_div_cancel_left₀ _ (mul_ne_zero he hv), add_sub_cancel]
  rw [n0] at main
  field_simp at main ⊢
  linear_combination -main

/-- **The resistances add** (Crowell and Sze): `1/J = 1/J_thermionic + 1/J_diffusion`, where
`J_thermionic = e v_R (n(w) e^{u(w) - u(0)} - n_eq)` is the current with the bulk density carried
up to the interface, and `J_diffusion = eD (n(w) e^{u(w)} - n_eq e^{u(0)})/∫ e^u` is the current
with the equilibrium density at the interface. -/
theorem IsBarrierLayer.inv_current_of_interface (h : IsBarrierLayer e D j w u u' n n')
    (he : e ≠ 0) (hD : D ≠ 0) (hv : vR ≠ 0) (hw : 0 ≤ w)
    (interface : -j = e * vR * (n 0 - neq))
    (drive : n w * exp (u w) ≠ neq * exp (u 0)) :
    (-j)⁻¹ = (e * vR * (n w * exp (u w - u 0) - neq))⁻¹
      + (e * D * (n w * exp (u w) - neq * exp (u 0)) / ∫ x in (0 : ℝ)..w, exp (u x))⁻¹ := by
  have main := h.current_of_interface he hD hv hw interface
  have delta : n w * exp (u w) - neq * exp (u 0) ≠ 0 := sub_ne_zero.2 drive
  have J : -j ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at main
    exact delta main.symm
  have th : n w * exp (u w - u 0) - neq
      = (n w * exp (u w) - neq * exp (u 0)) / exp (u 0) := by
    rw [exp_sub]
    field_simp
  have S : (∫ x in (0 : ℝ)..w, exp (u x)) / (e * D) + exp (u 0) / (e * vR) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at main
    exact delta main.symm
  have sum : (e * vR * ((n w * exp (u w) - neq * exp (u 0)) / exp (u 0)))⁻¹
        + (e * D * (n w * exp (u w) - neq * exp (u 0)) / ∫ x in (0 : ℝ)..w, exp (u x))⁻¹
      = ((∫ x in (0 : ℝ)..w, exp (u x)) / (e * D) + exp (u 0) / (e * vR))
        / (n w * exp (u w) - neq * exp (u 0)) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [th, sum, ← main, div_mul_cancel_right₀ S]

end PhysicsMath.CondensedMatter.Semiconductors
