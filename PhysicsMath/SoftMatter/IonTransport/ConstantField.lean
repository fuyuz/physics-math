module

public import PhysicsMath.Mathematics.ExponentialQuotient
public import PhysicsMath.SoftMatter.IonTransport.NernstPlanck

/-!
# A membrane with a constant field: Goldman

In a membrane `0 ≤ x ≤ L` with the potential `φ(x) = φ(0) - V x / L` the flux of Nernst and Planck
is `J = P (g(zV) c(0) - g(-zV) c(L))`, `P = D/L`, `g(u) = u/(1 - e^{-u})`. The current is not an
odd function of the voltage if the two concentrations differ (rectification).

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Nernst and Planck** (see `NernstPlanck.lean`), stationary, in one dimension.
- **The constant field** (Goldman; an **approximation**): the charges in the membrane do not bend
  the potential.
- The densities `c(0)` and `c(L)` at the two faces of the membrane are given.
- Potentials in units of `k_B T / e`; `V = φ(0) - φ(L)`.

## Main definitions
- `goldmanFlux`

## Main results
- `IsIonProfile.eq_goldmanFlux`, `exists_isIonProfile_goldmanFlux`: **Goldman's flux**
- `goldmanFlux_add_neg`, `goldmanFlux_neg_ne`: **rectification**
- `tendsto_goldmanFlux_div_atTop`, `tendsto_goldmanFlux_div_atBot`: the two limits
- `goldmanFlux_eq_zero_iff`: Nernst's potential
- `goldmanFlux_unidirectional_ratio`: Ussing's ratio

## References
- D. E. Goldman, *Potential, impedance, and rectification in membranes*, J. Gen. Physiol. **27**,
  37 (1943), doi 10.1085/jgp.27.1.37
- H. H. Ussing, *The Distinction by Means of Tracers Between Active Transport and Diffusion*,
  Acta Physiol. Scand. **19**, 43 (1949), doi 10.1111/j.1748-1716.1949.tb00633.x
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.IonTransport

variable {D z J L P V c₀ c₁ φ₀ : ℝ} {φ' c c' : ℝ → ℝ}

/-- **Goldman's flux** `P (g(zV) c₀ - g(-zV) c₁)` through a membrane of the permeability `P` with
the voltage `V`, from the density `c₀` on one side to the density `c₁` on the other. -/
noncomputable def goldmanFlux (P z V c₀ c₁ : ℝ) : ℝ :=
  P * (expQuotient (z * V) * c₀ - expQuotient (-(z * V)) * c₁)

/-- Goldman's flux with the two sides exchanged. -/
theorem goldmanFlux_neg_swap (P z V c₀ c₁ : ℝ) :
    goldmanFlux P z (-V) c₁ c₀ = -goldmanFlux P z V c₀ c₁ := by
  rw [goldmanFlux, goldmanFlux, mul_neg, neg_neg]
  ring

private theorem integral_constantField (hL : L ≠ 0) (φ₀ z V : ℝ) :
    ∫ s in (0 : ℝ)..L, exp (z * (φ₀ - V * s / L))
      = exp (z * φ₀) * L / expQuotient (z * V) := by
  have h : (fun s => exp (z * (φ₀ - V * s / L)))
      = fun s => exp (z * φ₀) * exp (-(z * V * (s / L))) := by
    funext s
    rw [← exp_add]
    ring_nf
  rw [h, intervalIntegral.integral_const_mul,
    integral_comp_div (fun t => exp (-(z * V * t))) hL, zero_div, div_self hL,
    integral_exp_neg_mul, smul_eq_mul]
  ring

/-- **Goldman's equation**: in a constant field the stationary flux is `goldmanFlux` of the
densities at the two faces. -/
theorem IsIonProfile.eq_goldmanFlux
    (h : IsIonProfile D z J L (fun x => φ₀ - V * x / L) φ' c c') (hD : D ≠ 0) (hL : 0 < L) :
    J = goldmanFlux (D / L) z V (c 0) (c L) := by
  have e := h.sub_eq_integral hD hL.le
  rw [integral_constantField hL.ne', mul_zero, zero_div, sub_zero, mul_div_cancel_right₀ _ hL.ne',
    show z * (φ₀ - V) = z * φ₀ + -(z * V) by ring, exp_add] at e
  have hg := (expQuotient_pos (z * V)).ne'
  have e' : (c 0 - c L * exp (-(z * V))) * expQuotient (z * V) * D = J * L := by
    have e'' : c 0 - c L * exp (-(z * V)) = J / D * (L / expQuotient (z * V)) := by
      refine mul_left_cancel₀ (exp_ne_zero (z * φ₀)) ?_
      linear_combination e
    rw [e'']
    field_simp
  rw [goldmanFlux, expQuotient_neg]
  field_simp
  linear_combination -e'

/-- **Existence**: in a constant field there is a stationary profile with any densities at the two
faces. -/
theorem exists_isIonProfile_goldmanFlux (hD : D ≠ 0) (hL : 0 < L) (z V φ₀ c₀ c₁ : ℝ) :
    ∃ c c' : ℝ → ℝ, IsIonProfile D z (goldmanFlux (D / L) z V c₀ c₁) L
      (fun x => φ₀ - V * x / L) (fun _ => -V / L) c c' ∧ c 0 = c₀ ∧ c L = c₁ := by
  have hφ : ∀ x, HasDerivAt (fun x => φ₀ - V * x / L) (-V / L) x := fun x => by
    refine ((((hasDerivAt_id x).const_mul V).div_const L).const_sub φ₀).congr_deriv ?_
    ring
  obtain ⟨c, c', h, h0, h1⟩ := exists_isIonProfile_boundary hD hL hφ z c₀ c₁
  have e := h.eq_goldmanFlux hD hL
  rw [h0, h1] at e
  exact ⟨c, c', e ▸ h, h0, h1⟩

/-! ### Rectification -/

/-- The sum of the fluxes at the voltages `V` and `-V`. -/
theorem goldmanFlux_add_neg (P z V c₀ c₁ : ℝ) :
    goldmanFlux P z V c₀ c₁ + goldmanFlux P z (-V) c₀ c₁
      = P * (expQuotient (z * V) + expQuotient (-(z * V))) * (c₀ - c₁) := by
  rw [goldmanFlux, goldmanFlux, mul_neg, neg_neg]
  ring

/-- **Rectification**: if the densities differ, reversing the voltage does not reverse the flux. -/
theorem goldmanFlux_neg_ne (hP : P ≠ 0) (hc : c₀ ≠ c₁) (z V : ℝ) :
    goldmanFlux P z (-V) c₀ c₁ ≠ -goldmanFlux P z V c₀ c₁ := by
  intro h
  have e := goldmanFlux_add_neg P z V c₀ c₁
  rw [h, add_neg_cancel] at e
  exact mul_ne_zero (mul_ne_zero hP (add_pos (expQuotient_pos _) (expQuotient_pos _)).ne')
    (sub_ne_zero.2 hc) e.symm

private theorem tendsto_expQuotient_neg_div_atTop :
    Tendsto (fun u => expQuotient (-u) / u) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    (tendsto_expQuotient_atBot.comp tendsto_neg_atTop_atBot).mul tendsto_inv_atTop_zero

/-- For a large positive `zV` the flux per `zV` is that of the density `c₀` alone. -/
theorem tendsto_goldmanFlux_div_atTop (hz : 0 < z) (P c₀ c₁ : ℝ) :
    Tendsto (fun V => goldmanFlux P z V c₀ c₁ / (z * V)) atTop (𝓝 (P * c₀)) := by
  have h : Tendsto (fun u => P * (expQuotient u / u * c₀ - expQuotient (-u) / u * c₁)) atTop
      (𝓝 (P * (1 * c₀ - 0 * c₁))) :=
    ((tendsto_expQuotient_div_atTop.mul_const c₀).sub
      (tendsto_expQuotient_neg_div_atTop.mul_const c₁)).const_mul P
  rw [one_mul, zero_mul, sub_zero] at h
  refine (h.comp (tendsto_id.const_mul_atTop hz)).congr fun V => ?_
  simp only [Function.comp_apply, id_eq, goldmanFlux]
  ring

/-- For a large negative `zV` the flux per `zV` is that of the density `c₁` alone. -/
theorem tendsto_goldmanFlux_div_atBot (hz : 0 < z) (P c₀ c₁ : ℝ) :
    Tendsto (fun V => goldmanFlux P z V c₀ c₁ / (z * V)) atBot (𝓝 (P * c₁)) := by
  refine ((tendsto_goldmanFlux_div_atTop hz P c₁ c₀).comp tendsto_neg_atBot_atTop).congr
    fun V => ?_
  rw [Function.comp_apply, goldmanFlux_neg_swap, mul_neg, neg_div_neg_eq]

/-- **Nernst's potential** in Goldman's equation. -/
theorem goldmanFlux_eq_zero_iff (hP : P ≠ 0) (hz : z ≠ 0) (h0 : 0 < c₀) (h1 : 0 < c₁) :
    goldmanFlux P z V c₀ c₁ = 0 ↔ V = log (c₁ / c₀) / z := by
  have e : goldmanFlux P z V c₀ c₁
      = P * expQuotient (z * V) * (c₀ - exp (-(z * V)) * c₁) := by
    rw [goldmanFlux, expQuotient_neg]
    ring
  rw [e, mul_eq_zero_iff_left (mul_ne_zero hP (expQuotient_pos _).ne'), sub_eq_zero,
    eq_div_iff hz, mul_comm V, exp_neg, inv_mul_eq_div, eq_div_iff (exp_ne_zero _)]
  constructor
  · intro h
    rw [← h, mul_div_cancel_left₀ _ h0.ne', log_exp]
  · intro h
    rw [h, exp_log (div_pos h1 h0), mul_div_cancel₀ _ h0.ne']

/-- **Ussing's ratio** of the unidirectional fluxes, `(c₀/c₁) e^{zV}`. -/
theorem goldmanFlux_unidirectional_ratio (hP : P ≠ 0) (h1 : c₁ ≠ 0) (z V c₀ : ℝ) :
    goldmanFlux P z V c₀ 0 / -goldmanFlux P z V 0 c₁ = c₀ / c₁ * exp (z * V) := by
  have e : exp (-(z * V)) * exp (z * V) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hg := (expQuotient_pos (z * V)).ne'
  simp only [goldmanFlux, mul_zero, sub_zero, zero_sub, mul_neg, neg_neg, expQuotient_neg (z * V)]
  field_simp
  linear_combination -c₀ * e

end PhysicsMath.SoftMatter.IonTransport
