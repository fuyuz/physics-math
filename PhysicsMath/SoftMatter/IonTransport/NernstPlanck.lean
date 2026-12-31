module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ions that diffuse and drift: Nernst and Planck

Ions of the charge number `z` move along `0 ≤ x ≤ L` in a potential `φ`, measured in units of
`k_B T / e`, so that an ion has the energy `zφ` in units of `k_B T`. In a stationary state the
flux `J = -D (c' + z c φ')` is the same at all `x`. Exactly, for every potential,
`c(0) e^{zφ(0)} - c(L) e^{zφ(L)} = (J/D) ∫_0^L e^{zφ}`. Hence the ions run from the higher to the
lower electrochemical potential `ln c + zφ`, and there is no flux exactly at Nernst's potential
`φ(0) - φ(L) = ln(c(L)/c(0)) / z`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Nernst and Planck**: the flux of an ion is that of diffusion and of a drift in the field, with
  the mobility given by Einstein's relation. The ions do not act on each other except through the
  potential `φ`, which is given; the solvent does not move.
- One dimension and a stationary state.

## Main definitions
- `ionFlux`, `IsIonProfile`, `ionProfile`

## Main results
- `IsIonProfile.sub_eq_integral`: **the exact identity**
- `IsIonProfile.flux_pos_iff`, `IsIonProfile.flux_eq_zero_iff`,
  `IsIonProfile.flux_eq_zero_iff_nernst`: the direction of the flux and **Nernst's potential**
- `isIonProfile_ionProfile`, `exists_isIonProfile_boundary`, `IsIonProfile.eqOn_ionProfile`:
  existence and uniqueness
- `ussing_flux_ratio`: **Ussing's ratio** of the unidirectional fluxes
- `nernst_potential_tenfold`: a ratio of ten at `310 K` is `61.5 mV`

## Not covered
Time dependence, more than one dimension, the field that the ions produce themselves.

## References
- W. Nernst, *Die elektromotorische Wirksamkeit der Jonen*, Z. Phys. Chem. **4U**, 129 (1889),
  doi 10.1515/zpch-1889-0412
- H. H. Ussing, *The Distinction by Means of Tracers Between Active Transport and Diffusion*,
  Acta Physiol. Scand. **19**, 43 (1949), doi 10.1111/j.1748-1716.1949.tb00633.x
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral

namespace PhysicsMath.SoftMatter.IonTransport

variable {D z J L c₀ x : ℝ} {φ φ' c c' : ℝ → ℝ}

/-- **The flux of Nernst and Planck**, `-D (c' + z c φ')`: diffusion down the gradient of the
density and drift in the field, the potential in units of `k_B T / e`. -/
def ionFlux (D z c c' φ' : ℝ) : ℝ := -D * (c' + z * c * φ')

/-- **A stationary profile** of ions on `0 ≤ x ≤ L`: the flux of Nernst and Planck is `J`
everywhere inside. -/
structure IsIonProfile (D z J L : ℝ) (φ φ' c c' : ℝ → ℝ) : Prop where
  continuousOn_potential : ContinuousOn φ (Icc 0 L)
  continuousOn_density : ContinuousOn c (Icc 0 L)
  hasDerivAt_potential : ∀ x ∈ Ioo 0 L, HasDerivAt φ (φ' x) x
  hasDerivAt_density : ∀ x ∈ Ioo 0 L, HasDerivAt c (c' x) x
  flux : ∀ x ∈ Ioo 0 L, ionFlux D z (c x) (c' x) (φ' x) = J

/-- The identity on a part `[0, x]` of the interval. -/
theorem IsIonProfile.sub_eq_integral_left (h : IsIonProfile D z J L φ φ' c c') (hD : D ≠ 0)
    (hx : x ∈ Icc 0 L) :
    c 0 * exp (z * φ 0) - c x * exp (z * φ x) = J / D * ∫ s in (0 : ℝ)..x, exp (z * φ s) := by
  have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have hsub' : Ioo 0 x ⊆ Ioo 0 L := Ioo_subset_Ioo_right hx.2
  have hw : ContinuousOn (fun s => exp (z * φ s)) (Icc 0 x) :=
    ((h.continuousOn_potential.mono hsub).const_smul z).rexp
  have hd : ∀ s ∈ Ioo 0 x, HasDerivAt (fun s => c s * exp (z * φ s))
      (-(J / D) * exp (z * φ s)) s := fun s hs => by
    refine ((h.hasDerivAt_density s (hsub' hs)).mul
      ((h.hasDerivAt_potential s (hsub' hs)).const_mul z).exp).congr_deriv ?_
    rw [← h.flux s (hsub' hs), ionFlux]
    field_simp
  have hi : IntervalIntegrable (fun s => -(J / D) * exp (z * φ s)) volume 0 x :=
    (continuousOn_const.mul hw).intervalIntegrable_of_Icc hx.1
  have e := integral_eq_sub_of_hasDerivAt_of_le hx.1
    ((h.continuousOn_density.mono hsub).mul hw) hd hi
  rw [intervalIntegral.integral_const_mul] at e
  simp only [Pi.mul_apply] at e
  linear_combination e

/-- **The exact identity** of Nernst and Planck, for every potential:
`c(0) e^{zφ(0)} - c(L) e^{zφ(L)} = (J/D) ∫_0^L e^{zφ}`. -/
theorem IsIonProfile.sub_eq_integral (h : IsIonProfile D z J L φ φ' c c') (hD : D ≠ 0)
    (hL : 0 ≤ L) :
    c 0 * exp (z * φ 0) - c L * exp (z * φ L) = J / D * ∫ s in (0 : ℝ)..L, exp (z * φ s) :=
  h.sub_eq_integral_left hD (right_mem_Icc.2 hL)

/-- The integral of `e^{zφ}` across the interval is positive. -/
theorem integral_exp_potential_pos (hφ : ContinuousOn φ (Icc 0 L)) (hL : 0 < L) (z : ℝ) :
    0 < ∫ s in (0 : ℝ)..L, exp (z * φ s) := by
  have h : ContinuousOn (fun s => exp (z * φ s)) (Icc 0 L) := (hφ.const_smul z).rexp
  exact intervalIntegral_pos_of_pos_on (h.intervalIntegrable_of_Icc hL.le)
    (fun _ _ => exp_pos _) hL

/-- **The ions run from the higher to the lower** value of `c e^{zφ}`, that is, of the
electrochemical potential `ln c + zφ`. -/
theorem IsIonProfile.flux_pos_iff (h : IsIonProfile D z J L φ φ' c c') (hD : 0 < D)
    (hL : 0 < L) : 0 < J ↔ c L * exp (z * φ L) < c 0 * exp (z * φ 0) := by
  have hI := integral_exp_potential_pos h.continuousOn_potential hL z
  rw [← sub_pos (a := c 0 * exp (z * φ 0)), h.sub_eq_integral hD.ne' hL.le,
    mul_pos_iff_of_pos_right hI, div_pos_iff_of_pos_right hD]

/-- There is no flux exactly if `c e^{zφ}` is the same at both ends. -/
theorem IsIonProfile.flux_eq_zero_iff (h : IsIonProfile D z J L φ φ' c c') (hD : D ≠ 0)
    (hL : 0 < L) : J = 0 ↔ c 0 * exp (z * φ 0) = c L * exp (z * φ L) := by
  have hI := (integral_exp_potential_pos h.continuousOn_potential hL z).ne'
  rw [← sub_eq_zero (a := c 0 * exp (z * φ 0)), h.sub_eq_integral hD hL.le,
    mul_eq_zero_iff_right hI, div_eq_zero_iff, or_iff_left hD]

/-- **Nernst's potential**: there is no flux exactly if
`φ(0) - φ(L) = ln(c(L)/c(0)) / z`. -/
theorem IsIonProfile.flux_eq_zero_iff_nernst (h : IsIonProfile D z J L φ φ' c c') (hD : D ≠ 0)
    (hL : 0 < L) (hz : z ≠ 0) (h0 : 0 < c 0) (h1 : 0 < c L) :
    J = 0 ↔ φ 0 - φ L = log (c L / c 0) / z := by
  rw [h.flux_eq_zero_iff hD hL, eq_div_iff hz,
    ← log_injOn_pos.eq_iff (mul_pos h0 (exp_pos _)) (mul_pos h1 (exp_pos _)),
    log_mul h0.ne' (exp_ne_zero _), log_mul h1.ne' (exp_ne_zero _), log_exp, log_exp,
    log_div h1.ne' h0.ne']
  constructor <;> intro e <;> linear_combination e

/-- The density with the flux `J` and the value `c₀` at `x = 0` in the potential `φ`. -/
noncomputable def ionProfile (D z J c₀ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (c₀ * exp (z * φ 0) - J / D * ∫ s in (0 : ℝ)..x, exp (z * φ s)) * exp (-(z * φ x))

/-- The profile has the density `c₀` at `x = 0`. -/
@[simp]
theorem ionProfile_zero (D z J c₀ : ℝ) (φ : ℝ → ℝ) : ionProfile D z J c₀ φ 0 = c₀ := by
  rw [ionProfile, integral_same, mul_zero, sub_zero, mul_assoc, ← exp_add, add_neg_cancel,
    exp_zero, mul_one]

/-- **Existence**: for every differentiable potential, every flux and every density at `x = 0`
there is a stationary profile. -/
theorem isIonProfile_ionProfile (hD : D ≠ 0) (hφ : ∀ x, HasDerivAt φ (φ' x) x) (z J L c₀ : ℝ) :
    IsIonProfile D z J L φ φ' (ionProfile D z J c₀ φ)
      (fun x => -(J / D) - z * ionProfile D z J c₀ φ x * φ' x) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hw : Continuous fun s => exp (z * φ s) := by fun_prop
  have hd : ∀ x, HasDerivAt (ionProfile D z J c₀ φ)
      (-(J / D) - z * ionProfile D z J c₀ φ x * φ' x) x := fun x => by
    refine (((hw.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (J / D)).const_sub _
      |>.mul ((hφ x).const_mul z).neg.exp).congr_deriv ?_
    have e : exp (z * φ x) * exp (-(z * φ x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    simp only [Pi.neg_apply, ionProfile]
    linear_combination -(J / D) * e
  refine ⟨hφc.continuousOn,
    (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn,
    fun x _ => hφ x, fun x _ => hd x, fun x _ => ?_⟩
  rw [ionFlux]
  field_simp
  ring

/-- **Uniqueness**: the flux and the density at `x = 0` determine the profile. -/
theorem IsIonProfile.eqOn_ionProfile (h : IsIonProfile D z J L φ φ' c c') (hD : D ≠ 0) :
    EqOn c (ionProfile D z J (c 0) φ) (Icc 0 L) := fun x hx => by
  have e : exp (z * φ x) * exp (-(z * φ x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [ionProfile, ← h.sub_eq_integral_left hD hx]
  linear_combination -c x * e

/-- **Existence with given densities at both ends**: there is a stationary profile, with the flux
that the exact identity demands. -/
theorem exists_isIonProfile_boundary (hD : D ≠ 0) (hL : 0 < L) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (z c₀ c₁ : ℝ) :
    ∃ c c' : ℝ → ℝ, IsIonProfile D z (D * (c₀ * exp (z * φ 0) - c₁ * exp (z * φ L))
      / ∫ s in (0 : ℝ)..L, exp (z * φ s)) L φ φ' c c' ∧ c 0 = c₀ ∧ c L = c₁ := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hI := (integral_exp_potential_pos (L := L) hφc.continuousOn hL z).ne'
  refine ⟨_, _, isIonProfile_ionProfile hD hφ z _ L c₀, ionProfile_zero .., ?_⟩
  have e : exp (z * φ L) * exp (-(z * φ L)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [ionProfile]
  field_simp
  linear_combination c₁ * e

/-- **Ussing's ratio** of the two unidirectional fluxes, for every potential: compare ions that
come only from the side `x = 0` with ions that come only from the side `x = L`. -/
theorem ussing_flux_ratio {J₁ J₂ : ℝ} {c₁ c₁' c₂ c₂' : ℝ → ℝ}
    (h₁ : IsIonProfile D z J₁ L φ φ' c₁ c₁') (h₂ : IsIonProfile D z J₂ L φ φ' c₂ c₂')
    (hD : D ≠ 0) (hL : 0 ≤ L) (e₁ : c₁ L = 0) (e₂ : c₂ 0 = 0) :
    J₁ * (c₂ L * exp (z * φ L)) = -J₂ * (c₁ 0 * exp (z * φ 0)) := by
  have a := h₁.sub_eq_integral hD hL
  have b := h₂.sub_eq_integral hD hL
  rw [e₁, zero_mul, sub_zero] at a
  rw [e₂, zero_mul, zero_sub] at b
  rw [a, neg_eq_iff_eq_neg.1 b]
  ring

/-- **A tenfold ratio of the concentrations at body temperature**: with the exact values of
Boltzmann's constant and of the elementary charge, Nernst's potential `(k_B T / e) ln 10` of a
monovalent ion at `310 K` is `61.5 mV`. -/
theorem nernst_potential_tenfold :
    (1.380649e-23 : ℝ) * 310 / 1.602176634e-19 * log 10 ∈ Ioo 0.06150 0.06152 := by
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  have h5 := log_five_gt_d9
  have h5' := log_five_lt_d9
  have h : log 10 ∈ Ioo (2.30258 : ℝ) 2.30259 := by
    rw [log_ten_eq]
    constructor <;> linarith
  have a : (1.380649e-23 : ℝ) * 310 / 1.602176634e-19 ∈ Ioo (0.0267117 : ℝ) 0.0267142 := by
    constructor <;> norm_num
  constructor <;> nlinarith [h.1, h.2, a.1, a.2]

end PhysicsMath.SoftMatter.IonTransport
