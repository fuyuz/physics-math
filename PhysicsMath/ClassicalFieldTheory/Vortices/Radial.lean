module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.ClassicalFieldTheory.Vortices.Fields
public import PhysicsMath.Mathematics.PlaneRadialIntegrals
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# Radial vortices: the energy, the flux and the bound of Bogomolny

The fields `φ = f(r) e^{iNθ}`, `A = N (a(r)/r) θ̂` of a vortex with the winding number `N`. Away
from the origin the energy density is
`(f'² + N² (1 - a)² f²/r² + N² a'²/r² + (β/4)(1 - f²)²)/2`, so the energy is
`π ∫ r (…) dr`. A vortex of finite energy with `a(0) = 0` has, at `β = 1`, the energy
`π N + π ∫ r ((f' - N(1 - a) f/r)² + (N a'/r - (1 - f²)/2)²) dr`, hence at least `π N`, with
equality exactly for the first-order equations. No condition at infinity is needed for this: that
`(1 - a)(1 - f²)` tends to zero follows from the finiteness of the energy. Only the value of the
flux, `2π N`, needs `a → 1`.

The condition at the origin is `a(0) = 0` (no flux concentrated in a point); `f(0) = 0` follows.

## Physical assumptions
The energy of the fields (see `Fields.lean`) is an input that describes the system.

## Main definitions
- `vortexField`, `vortexPotential`: the ansatz
- `radialDensity`, `radialEnergy`
- `IsRadialVortex β N f a`: regularity and finite energy

## Main results
- `vortexDensity_vortexField`, `integral_vortexDensity_vortexField`: the reduction to one variable
- `magneticField_vortexPotential`: `B = N a'/r`
- `IsRadialVortex.tendsto_flux`: the flux through a large disc tends to `2π N` if `a → 1`
- `IsRadialVortex.radialEnergy_eq_add`: the decomposition of Bogomolny
- `IsRadialVortex.pi_mul_le_radialEnergy`, `IsRadialVortex.min_mul_pi_mul_le_radialEnergy`
- `IsRadialVortex.radialEnergy_eq_pi_mul_iff`: equality exactly for the first-order equations
- `isRadialVortex_rational`: an example

## Not covered
Existence of solutions of the first-order equations or of the field equations (Taubes).

## References
- H. B. Nielsen, P. Olesen, *Vortex-line models for dual strings*, Nucl. Phys. B **61**, 45 (1973),
  doi 10.1016/0550-3213(73)90350-7
- H. J. de Vega, F. A. Schaposnik, *Classical vortex solution of the Abelian Higgs model*,
  Phys. Rev. D **14**, 1100 (1976), doi 10.1103/PhysRevD.14.1100
- E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. **24**, 449 (1976)
- C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Commun. Math. Phys. **72**, 277 (1980), doi 10.1007/BF01197552
-/

@[expose] public section

open Complex MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ContDiff Real

namespace PhysicsMath.ClassicalFieldTheory.Vortices

variable {N : ℕ} {f a : ℝ → ℝ} {β : ℝ} {x : Fin 2 → ℝ}

/-- The field `φ = f(r) e^{iNθ}`, written as `f(r) ((x_1 + i x_2)/r)^N`. -/
noncomputable def vortexField (N : ℕ) (f : ℝ → ℝ) (x : Fin 2 → ℝ) : ℂ :=
  f (radius x) * ((x 0 + I * x 1) / radius x) ^ N

/-- The potential `A = N (a(r)/r) θ̂ = N (a(r)/r²) (-x_2, x_1)`. -/
noncomputable def vortexPotential (N : ℕ) (a : ℝ → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun j => N * (a (radius x) / radius x ^ 2) * ![-x 1, x 0] j

/-- Twice the energy density of the ansatz:
`f'² + (N (1 - a) f/r)² + (N a'/r)² + (β/4)(1 - f²)²`. -/
noncomputable def radialDensity (β : ℝ) (N : ℕ) (f a : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv f r ^ 2 + (N * (1 - a r) * f r / r) ^ 2 + (N * deriv a r / r) ^ 2
    + β / 4 * (1 - f r ^ 2) ^ 2

/-- The **energy** `π ∫_0^∞ r (…) dr` of the ansatz. It is meaningful if the integrand is
integrable. -/
noncomputable def radialEnergy (β : ℝ) (N : ℕ) (f a : ℝ → ℝ) : ℝ :=
  π * ∫ r in Ioi (0 : ℝ), r * radialDensity β N f a r

/-! ### The reduction of the fields in the plane -/

private noncomputable def coord (j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j

private theorem coord_single (i j : Fin 2) : coord i (Pi.single j 1) = if i = j then 1 else 0 := by
  simp [coord, Pi.single_apply]

private theorem radius_sq_two (x : Fin 2 → ℝ) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [radius_sq, radiusSq, Fin.sum_univ_two]

/-- The unit complex number `(x_1 + i x_2)/r`. -/
private noncomputable def phase (x : Fin 2 → ℝ) : ℂ := (x 0 + I * x 1) / radius x

private theorem normSq_phase (hx : x ≠ 0) : normSq (phase x) = 1 := by
  have hr := (radius_pos hx).ne'
  have h : normSq (x 0 + I * x 1) = radius x ^ 2 := by
    rw [mul_comm, normSq_add_mul_I, radius_sq_two]
  rw [phase, map_div₀, h, normSq_ofReal, sq, div_self (mul_ne_zero hr hr)]

/-- `∂_j u = i e_j u / r²` for `u = (x_1 + i x_2)/r` and `e = (-x_2, x_1)`. -/
private theorem differentiableAt_phase (hx : x ≠ 0) (j : Fin 2) :
    DifferentiableAt ℝ phase x ∧
      partialDeriv j phase x = I * (![-x 1, x 0] j : ℝ) / radius x ^ 2 * phase x := by
  have hr := (radius_pos hx).ne'
  have hz : HasFDerivAt (fun y : Fin 2 → ℝ => (y 0 : ℂ) + I * y 1)
      (ofRealCLM.comp (coord 0) + I • ofRealCLM.comp (coord 1)) x :=
    (ofRealCLM.comp (coord 0)).hasFDerivAt.add
      ((ofRealCLM.comp (coord 1)).hasFDerivAt.const_smul I)
  have hinv : HasFDerivAt (fun y : Fin 2 → ℝ => (((radius y)⁻¹ : ℝ) : ℂ)) (ofRealCLM.comp
      ((-(radius x ^ 2)⁻¹) • ((radius x)⁻¹ • ∑ i, x i • coord i))) x :=
    ofRealCLM.hasFDerivAt.comp x
      ((hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_radius hx))
  have h := hz.mul hinv
  have heq : phase = (fun y : Fin 2 → ℝ => (y 0 : ℂ) + I * y 1)
      * fun y => (((radius y)⁻¹ : ℝ) : ℂ) := by
    funext y
    rw [phase, Pi.mul_apply, ofReal_inv, div_eq_mul_inv]
  refine ⟨heq ▸ h.differentiableAt, ?_⟩
  rw [partialDeriv, heq, h.fderiv]
  have hr' : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hsq : (radius x : ℂ) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by exact_mod_cast radius_sq_two x
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Fin.sum_univ_two, coord_single, ofRealCLM_apply, smul_eq_mul, Pi.mul_apply]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
      add_zero, zero_add, ofReal_neg, ofReal_mul, ofReal_inv, ofReal_pow, ofReal_one,
      ofReal_zero] <;>
    field_simp <;> rw [hsq]
  · linear_combination (x 1 : ℂ) ^ 2 * I_sq
  · linear_combination -((x 0 : ℂ) * x 1) * I_sq

/-- The covariant derivative of the ansatz: `D_jφ = (f' x_j/r + i N (1 - a) f e_j/r²) u^N`. -/
private theorem covDeriv_vortexField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x))
    (j : Fin 2) :
    covDeriv (vortexPotential N a) (vortexField N f) j x
      = ((deriv f (radius x) * (x j / radius x) : ℝ)
          + I * (N * (1 - a (radius x)) * f (radius x) * ![-x 1, x 0] j / radius x ^ 2 : ℝ))
        * phase x ^ N := by
  have hr := (radius_pos hx).ne'
  have hr' : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  obtain ⟨hu, hdu⟩ := differentiableAt_phase hx j
  have hF : HasFDerivAt (fun y : Fin 2 → ℝ => (f (radius y) : ℂ))
      (ofRealCLM.comp (fderiv ℝ (fun y => f (radius y)) x)) x :=
    ofRealCLM.hasFDerivAt.comp x
      (hf.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_radius hx)).differentiableAt.hasFDerivAt
  have h := hF.mul (hu.hasFDerivAt.pow N)
  have hfd : fderiv ℝ (fun y => f (radius y)) x (Pi.single j 1)
      = deriv f (radius x) * (x j / radius x) := partialDeriv_comp_radius hx hf.hasDerivAt j
  have hdu' : fderiv ℝ phase x (Pi.single j 1)
      = I * (![-x 1, x 0] j : ℝ) / radius x ^ 2 * phase x := hdu
  have hd : partialDeriv j (vortexField N f) x
      = f (radius x) * (N * phase x ^ (N - 1) * (I * (![-x 1, x 0] j : ℝ) / radius x ^ 2
          * phase x))
        + phase x ^ N * (deriv f (radius x) * (x j / radius x) : ℝ) := by
    rw [partialDeriv]
    change (fderiv ℝ ((fun y : Fin 2 → ℝ => (f (radius y) : ℂ)) * fun y => phase y ^ N) x)
      (Pi.single j 1) = _
    rw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, hfd, hdu', smul_eq_mul, nsmul_eq_mul]
  have hpow : (N : ℂ) * phase x ^ (N - 1) * phase x = N * phase x ^ N := by
    rcases N with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  have hv : vortexField N f x = f (radius x) * phase x ^ N := rfl
  rw [covDeriv, hd, hv]
  simp only [vortexPotential]
  push_cast
  linear_combination ((f (radius x) : ℂ) * I * (![-x 1, x 0] j : ℝ) / radius x ^ 2) * hpow

/-- **The magnetic field of the ansatz** is `B = N a'/r`. -/
theorem magneticField_vortexPotential (hx : x ≠ 0) (ha : DifferentiableAt ℝ a (radius x)) :
    magneticField (vortexPotential N a) x = N * deriv a (radius x) / radius x := by
  have hr := (radius_pos hx).ne'
  have hg : HasDerivAt (fun r => a r / r ^ 2)
      (deriv a (radius x) / radius x ^ 2 - 2 * a (radius x) / radius x ^ 3) (radius x) := by
    refine (ha.hasDerivAt.fun_div (hasDerivAt_pow 2 (radius x)) (pow_ne_zero 2 hr)).congr_deriv ?_
    push_cast
    field_simp
  have h := hg.comp_hasFDerivAt x (hasFDerivAt_radius hx)
  have h0 := ((h.const_mul (N : ℝ)).mul (coord 1).hasFDerivAt.neg).fderiv
  have h1 := ((h.const_mul (N : ℝ)).mul (coord 0).hasFDerivAt).fderiv
  have e0 : (fun y => vortexPotential N a y 0)
      = (fun y => (N : ℝ) * (a (radius y) / radius y ^ 2)) * fun y => -coord 1 y := rfl
  have e1 : (fun y => vortexPotential N a y 1)
      = (fun y => (N : ℝ) * (a (radius y) / radius y ^ 2)) * fun y => coord 0 y := rfl
  have hsq := radius_sq_two x
  simp only [Function.comp_def] at h0 h1
  rw [magneticField, partialDeriv, partialDeriv, e0, e1]
  erw [h0, h1]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply,
    Fin.sum_univ_two, smul_eq_mul, Pi.neg_apply]
  simp [coord]
  field_simp
  linear_combination N * (2 * a (radius x) - deriv a (radius x) * radius x) * hsq

/-- **The energy density of the ansatz** away from the origin. -/
theorem vortexDensity_vortexField (β : ℝ) (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x))
    (ha : DifferentiableAt ℝ a (radius x)) :
    vortexDensity β (vortexPotential N a) (vortexField N f) x
      = radialDensity β N f a (radius x) / 2 := by
  have hr := (radius_pos hx).ne'
  have hn : normSq (vortexField N f x) = f (radius x) ^ 2 := by
    have h : vortexField N f x = f (radius x) * phase x ^ N := rfl
    rw [h, map_mul, map_pow, normSq_phase hx, one_pow, mul_one, normSq_ofReal, sq]
  have hsq := radius_sq_two x
  rw [vortexDensity, magneticField_vortexPotential hx ha, hn, Fin.sum_univ_two,
    covDeriv_vortexField hx hf, covDeriv_vortexField hx hf, map_mul, map_mul, map_pow,
    normSq_phase hx, one_pow, mul_one, mul_comm I, mul_comm I, normSq_add_mul_I,
    normSq_add_mul_I, radialDensity]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
  have key : ∀ F G r : ℝ, (F * (x 0 / r)) ^ 2 + (G * -x 1 / r ^ 2) ^ 2
      + ((F * (x 1 / r)) ^ 2 + (G * x 0 / r ^ 2) ^ 2)
      = (F ^ 2 / r ^ 2 + G ^ 2 / r ^ 4) * (x 0 ^ 2 + x 1 ^ 2) := fun F G r => by ring
  rw [key, ← hsq]
  field_simp
  ring

/-- **The reduction of the energy**: the integral of the energy density of the ansatz over the
plane is `radialEnergy`. -/
theorem integral_vortexDensity_vortexField (β : ℝ)
    (hf : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f r)
    (ha : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ a r) :
    ∫ x, vortexDensity β (vortexPotential N a) (vortexField N f) x = radialEnergy β N f a := by
  have h : (fun x => vortexDensity β (vortexPotential N a) (vortexField N f) x)
      =ᵐ[volume] fun x => radialDensity β N f a (radius x) / 2 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin 2 → ℝ))] with x hx
    have hx0 : x ≠ 0 := hx
    exact vortexDensity_vortexField β hx0 (hf _ (radius_pos hx0)) (ha _ (radius_pos hx0))
  rw [integral_congr_ae h,
    integral_comp_radius_fin_two fun r => radialDensity β N f a r / 2, radialEnergy,
    smul_eq_mul]
  simp only [smul_eq_mul, mul_div_assoc', integral_div]
  ring

/-! ### Vortices of finite energy -/

/-- A radial configuration of **finite energy**: the profiles are continuous on `[0, ∞)` and
continuously differentiable for `r > 0`, there is no flux in the origin, and the energy density is
integrable. -/
structure IsRadialVortex (β : ℝ) (N : ℕ) (f a : ℝ → ℝ) : Prop where
  continuousOn_f : ContinuousOn f (Ici 0)
  continuousOn_a : ContinuousOn a (Ici 0)
  contDiffOn_f : ContDiffOn ℝ 1 f (Ioi 0)
  contDiffOn_a : ContDiffOn ℝ 1 a (Ioi 0)
  a_zero : a 0 = 0
  integrableOn : IntegrableOn (fun r => r * radialDensity β N f a r) (Ioi 0)

namespace IsRadialVortex

variable (h : IsRadialVortex β N f a)
include h

theorem hasDerivAt_f {r : ℝ} (hr : 0 < r) : HasDerivAt f (deriv f r) r :=
  ((h.contDiffOn_f.differentiableOn one_ne_zero r hr).differentiableAt
    (Ioi_mem_nhds hr)).hasDerivAt

theorem hasDerivAt_a {r : ℝ} (hr : 0 < r) : HasDerivAt a (deriv a r) r :=
  ((h.contDiffOn_a.differentiableOn one_ne_zero r hr).differentiableAt
    (Ioi_mem_nhds hr)).hasDerivAt

theorem continuousOn_deriv_f : ContinuousOn (deriv f) (Ioi 0) :=
  h.contDiffOn_f.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

theorem continuousOn_deriv_a : ContinuousOn (deriv a) (Ioi 0) :=
  h.contDiffOn_a.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

private theorem continuousOn_f' : ContinuousOn f (Ioi 0) :=
  h.continuousOn_f.mono Ioi_subset_Ici_self

private theorem continuousOn_a' : ContinuousOn a (Ioi 0) :=
  h.continuousOn_a.mono Ioi_subset_Ici_self

/-- `a'²/r` is integrable if the winding number is not zero. -/
theorem integrableOn_deriv_sq_div (hβ : 0 ≤ β) (hN : N ≠ 0) :
    IntegrableOn (fun r => deriv a r ^ 2 / r) (Ioi 0) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hc : ContinuousOn (fun r => deriv a r ^ 2 / r) (Ioi 0) :=
    (h.continuousOn_deriv_a.pow 2).div continuousOn_id fun r hr => hr.out.ne'
  refine h.integrableOn.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hr.le)]
  have h1 : deriv a r ^ 2 / r = r * (deriv a r / r) ^ 2 := by field_simp
  have h2 : (deriv a r / r) ^ 2 ≤ (N * deriv a r / r) ^ 2 := by
    rw [mul_div_assoc, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hN')
  have h3 : 0 ≤ β / 4 * (1 - f r ^ 2) ^ 2 := by positivity
  rw [h1, radialDensity]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  linarith [sq_nonneg (deriv f r), sq_nonneg (N * (1 - a r) * f r / r)]

/-- **The field vanishes in the centre** of a vortex of finite energy. -/
theorem f_zero (hβ : 0 ≤ β) (hN : N ≠ 0) : f 0 = 0 := by
  by_contra h0
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  have hlim : Tendsto (fun r => ((1 - a r) * f r) ^ 2) (𝓝[≥] 0) (𝓝 (f 0 ^ 2)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h.continuousOn_a 0 self_mem_Ici)).mul
      (h.continuousOn_f 0 self_mem_Ici)
    simpa [h.a_zero] using h1.pow 2
  have hpos : 0 < f 0 ^ 2 := by positivity
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (hlim.eventually (lt_mem_nhds (half_lt_self hpos)))
  have hδ0 : (0 : ℝ) < δ := hδ
  have hint : IntegrableOn (fun r : ℝ => f 0 ^ 2 / 2 * r⁻¹) (Ioc 0 δ) := by
    refine (h.integrableOn.mono_set Ioc_subset_Ioi_self).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : f 0 ^ 2 / 2 ≤ ((1 - a r) * f r) ^ 2 := (hsub ⟨hr0.le, hr.2⟩).out.le
    have h2 : ((1 - a r) * f r) ^ 2 ≤ (N * ((1 - a r) * f r)) ^ 2 := by
      rw [mul_pow (N : ℝ)]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hN')
    have h3 : r * (N * (1 - a r) * f r / r) ^ 2 = (N * ((1 - a r) * f r)) ^ 2 * r⁻¹ := by
      field_simp
    refine (mul_le_mul_of_nonneg_right (h1.trans h2) (inv_nonneg.2 hr0.le)).trans ?_
    rw [← h3, radialDensity]
    have h4 : 0 ≤ β / 4 * (1 - f r ^ 2) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    linarith [sq_nonneg (deriv f r), sq_nonneg (N * deriv a r / r)]
  have h1 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
    refine IntegrableOn.congr_fun (hint.const_mul (f 0 ^ 2 / 2)⁻¹) (fun r _ => ?_)
      measurableSet_Ioc
    rw [inv_mul_cancel_left₀ (by positivity)]
  rcases intervalIntegrable_inv_iff.1 h1 with h2 | h2
  · exact hδ0.ne h2
  · exact h2 left_mem_uIcc

private theorem intervalIntegrable_deriv_a (hβ : 0 ≤ β) (hN : N ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (deriv a) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have h1 := (h.integrableOn_deriv_sq_div hβ hN).mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0)
  have h2 : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) := continuous_id.integrableOn_Ioc
  refine ((h1.add h2).div_const 2).mono'
    ((h.continuousOn_deriv_a.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
  have hr0 : 0 < r := hr.1
  rw [Real.norm_eq_abs, Pi.add_apply, le_div_iff₀ two_pos, div_add' _ _ _ hr0.ne',
    le_div_iff₀ hr0]
  nlinarith [sq_nonneg (|deriv a r| - r), sq_abs (deriv a r)]

/-- `∫_0^R a' = a(R)`: the profile of the potential is the flux inside the radius `R`, in units
of `2π N`. -/
theorem integral_deriv_a (hβ : 0 ≤ β) (hN : N ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∫ r in (0)..R, deriv a r = a R := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (h.continuousOn_a.mono Icc_subset_Ici_self) (fun r hr => h.hasDerivAt_a hr.1)
    (h.intervalIntegrable_deriv_a hβ hN hR), h.a_zero, sub_zero]

/-- **The flux through a disc** of radius `R` is `2π N a(R)`. -/
theorem integral_disc_magneticField (hβ : 0 ≤ β) (hN : N ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in {x : Fin 2 → ℝ | radius x ≤ R}, magneticField (vortexPotential N a) x
      = 2 * π * N * a R := by
  have hm : MeasurableSet {x : Fin 2 → ℝ | radius x ≤ R} :=
    measurableSet_le continuous_radius.measurable measurable_const
  have hae : {x : Fin 2 → ℝ | radius x ≤ R}.indicator (magneticField (vortexPotential N a))
      =ᵐ[volume] fun x => (Iic R).indicator (fun r => N * deriv a r / r) (radius x) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Fin 2 → ℝ))] with x hx
    have hx0 : x ≠ 0 := hx
    by_cases hR' : radius x ≤ R
    · rw [indicator_of_mem (show x ∈ {x : Fin 2 → ℝ | radius x ≤ R} from hR'),
        indicator_of_mem (show radius x ∈ Iic R from hR'),
        magneticField_vortexPotential hx0 (h.hasDerivAt_a (radius_pos hx0)).differentiableAt]
    · rw [indicator_of_notMem (show x ∉ {x : Fin 2 → ℝ | radius x ≤ R} from hR'),
        indicator_of_notMem (show radius x ∉ Iic R from hR')]
  have hr : ∫ r in Ioi (0 : ℝ), r • (Iic R).indicator (fun r => N * deriv a r / r) r
      = ∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun r => N * deriv a r) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    by_cases hrR : r ∈ Iic R
    · simp only [indicator_of_mem hrR, smul_eq_mul]
      field_simp
    · simp only [indicator_of_notMem hrR, smul_zero]
  rw [← integral_indicator hm, integral_congr_ae hae,
    integral_comp_radius_fin_two ((Iic R).indicator fun r => N * deriv a r / r), hr,
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
    h.integral_deriv_a hβ hN hR, smul_eq_mul]
  ring

/-- **The flux of a vortex is `2π N`**: if `a → 1`, the flux through a large disc tends to
`2π N`. -/
theorem tendsto_flux (hβ : 0 ≤ β) (hN : N ≠ 0) (ha : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun R => ∫ x in {x : Fin 2 → ℝ | radius x ≤ R},
      magneticField (vortexPotential N a) x) atTop (𝓝 (2 * π * N)) := by
  have h1 := ha.const_mul (2 * π * N)
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [h.integral_disc_magneticField hβ hN hR]

/-! ### The bound of Bogomolny -/

/-- The boundary term `(1 - a)(1 - f²)` tends to zero at infinity: this follows from the finiteness
of the energy. -/
private theorem tendsto_boundary (hβ : 0 < β) (hN : N ≠ 0) {L : ℝ}
    (hL : Tendsto (fun r => (1 - a r) * (1 - f r ^ 2)) atTop (𝓝 L)) : L = 0 := by
  by_contra h0
  set E := ∫ r in Ioi (0 : ℝ), deriv a r ^ 2 / r with hE
  have hint := h.integrableOn_deriv_sq_div hβ.le hN
  have hE0 : 0 ≤ E := setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) => by positivity
  have hgrowth : ∀ R, 1 ≤ R → |1 - a R| ≤ (E / 2 + 2) * R := by
    intro R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have h1 := (hint.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) R ⊆ Ioi 0))
    have h2 : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) := continuous_id.integrableOn_Ioc
    have hle : |a R| ≤ ∫ r in (0)..R, (R * (deriv a r ^ 2 / r) + r / R) / 2 := by
      rw [← h.integral_deriv_a hβ.le hN hR0.le, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hR0.le
        (Eventually.of_forall fun r hr => ?_) ?_
      · have hr0 : 0 < r := hr.1
        have key : (R * (deriv a r ^ 2 / r) + r / R) / 2 - |deriv a r|
            = (R * |deriv a r| - r) ^ 2 / (2 * r * R) := by
          rw [← sq_abs (deriv a r)]
          field_simp
          ring
        have : 0 ≤ (R * |deriv a r| - r) ^ 2 / (2 * r * R) := by positivity
        rw [Real.norm_eq_abs]
        linarith
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le]
        exact ((h1.const_mul R).add (h2.div_const R)).div_const 2
    have hI : ∫ r in (0)..R, (R * (deriv a r ^ 2 / r) + r / R) / 2
        = (R * (∫ r in Ioc 0 R, deriv a r ^ 2 / r) + R / 2) / 2 := by
      have i1 : IntervalIntegrable (fun r => deriv a r ^ 2 / r) volume 0 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0.le).2 h1
      have i2 : IntervalIntegrable (fun r : ℝ => r / R) volume 0 R :=
        (continuous_id.div_const R).intervalIntegrable _ _
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (i1.const_mul R) i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id,
        intervalIntegral.integral_of_le hR0.le]
      field_simp
      ring
    have hmono : ∫ r in Ioc 0 R, deriv a r ^ 2 / r ≤ E :=
      setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => by
          exact div_nonneg (sq_nonneg _) hr.le)
        (Eventually.of_forall fun r (hr : r ∈ Ioc 0 R) => hr.1)
    have h3 := mul_le_mul_of_nonneg_left hmono hR0.le
    have h4 : |1 - a R| ≤ 1 + |a R| := (abs_sub _ _).trans_eq (by rw [abs_one])
    nlinarith
  have hev : ∀ᶠ r in atTop, |L| / 2 ≤ |(1 - a r) * (1 - f r ^ 2)| :=
    (hL.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.2 h0)))).mono fun r hr => hr.le
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  have hR1 : 1 ≤ R := (hR R le_rfl).2
  set c := β / 4 * (L / 2 / (E / 2 + 2)) ^ 2 with hc
  have hc0 : 0 < c := by
    have : L / 2 / (E / 2 + 2) ≠ 0 := div_ne_zero (div_ne_zero h0 two_ne_zero) (by positivity)
    positivity
  have hcr : IntegrableOn (fun r : ℝ => c * r⁻¹) (Ioi R) := by
    refine (h.integrableOn.mono_set (Ioi_subset_Ioi (zero_le_one.trans hR1))).mono'
      (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : R < r) => ?_)
    obtain ⟨h1, hr1⟩ := hR r hr.le
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : |L| / 2 ≤ (E / 2 + 2) * r * |1 - f r ^ 2| := by
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hgrowth r hr1) (abs_nonneg _))
    have h3 : |L / 2 / (E / 2 + 2)| ≤ r * |1 - f r ^ 2| := by
      rw [abs_div, abs_div, abs_two, abs_of_pos (show 0 < E / 2 + 2 by positivity),
        div_le_iff₀ (by positivity)]
      linarith
    have h4 : (L / 2 / (E / 2 + 2)) ^ 2 ≤ (r * (1 - f r ^ 2)) ^ 2 := by
      rw [sq_le_sq, abs_mul r, abs_of_pos hr0]
      exact h3
    have h5 : c * r⁻¹ ≤ r * (β / 4 * (1 - f r ^ 2) ^ 2) := by
      rw [mul_inv_le_iff₀ hr0, hc]
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ β / 4 by positivity)
      refine this.trans_eq (by ring)
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ hr0.le)
    rw [radialDensity]
    linarith [sq_nonneg (deriv f r), sq_nonneg (N * deriv a r / r),
      sq_nonneg (N * (1 - a r) * f r / r)]
  refine not_integrableOn_Ioi_inv (a := R) ?_
  refine IntegrableOn.congr_fun (hcr.const_mul c⁻¹) (fun r _ => ?_) measurableSet_Ioi
  rw [inv_mul_cancel_left₀ hc0.ne']

omit h in
/-- **The decomposition of Bogomolny** for a radial vortex of finite energy at `β = 1`:
`E = π N + π ∫ r ((f' - N(1 - a) f/r)² + (N a'/r - (1 - f²)/2)²) dr`, and the integral
converges. -/
theorem radialEnergy_eq_add (h : IsRadialVortex 1 N f a) :
    IntegrableOn (fun r => r * ((deriv f r - N * (1 - a r) * f r / r) ^ 2
      + (N * deriv a r / r - (1 - f r ^ 2) / 2) ^ 2)) (Ioi 0) ∧
    radialEnergy 1 N f a = π * N + π * ∫ r in Ioi (0 : ℝ),
      r * ((deriv f r - N * (1 - a r) * f r / r) ^ 2
        + (N * deriv a r / r - (1 - f r ^ 2) / 2) ^ 2) := by
  set g' : ℝ → ℝ := fun r => N * (deriv a r * (1 - f r ^ 2) + 2 * (1 - a r) * f r * deriv f r)
    with hg'
  set S : ℝ → ℝ := fun r => r * ((deriv f r - N * (1 - a r) * f r / r) ^ 2
    + (N * deriv a r / r - (1 - f r ^ 2) / 2) ^ 2) with hS
  have hsplit : ∀ r, 0 < r → r * radialDensity 1 N f a r = S r + g' r := by
    intro r hr
    simp only [radialDensity, hS, hg']
    field_simp
    ring
  have hgc : ContinuousOn g' (Ioi 0) := by
    have := h.continuousOn_f'
    have := h.continuousOn_a'
    have := h.continuousOn_deriv_f
    have := h.continuousOn_deriv_a
    fun_prop
  have hgi : IntegrableOn g' (Ioi 0) := by
    refine h.integrableOn.mono' (hgc.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
    have e : g' r = r * (N * deriv a r / r * (1 - f r ^ 2)
        + 2 * (N * (1 - a r) * f r / r) * deriv f r) := by
      simp only [hg']
      field_simp
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hr, radialDensity]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hr.le
    · nlinarith [sq_nonneg (N * deriv a r / r + (1 - f r ^ 2) / 2),
        sq_nonneg (N * (1 - a r) * f r / r + deriv f r)]
    · nlinarith [sq_nonneg (N * deriv a r / r - (1 - f r ^ 2) / 2),
        sq_nonneg (N * (1 - a r) * f r / r - deriv f r)]
  have hSi : IntegrableOn S (Ioi 0) := by
    refine (h.integrableOn.sub hgi).congr_fun (fun r hr => ?_) measurableSet_Ioi
    rw [Pi.sub_apply, hsplit r hr, add_sub_cancel_right]
  have hg : ∫ r in Ioi (0 : ℝ), g' r = N := by
    rcases eq_or_ne N 0 with hN | hN
    · simp [hg', hN]
    set g : ℝ → ℝ := fun r => -(N * ((1 - a r) * (1 - f r ^ 2))) with hgdef
    have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g (g' r) r := by
      intro r hr
      refine ((((h.hasDerivAt_a hr).const_sub 1).mul
        (((h.hasDerivAt_f hr).fun_pow 2).const_sub 1)).const_mul (N : ℝ)).neg.congr_deriv ?_
      simp only [hg']
      push_cast
      ring
    have hgc0 : ContinuousWithinAt g (Ici 0) 0 := by
      have h1 := h.continuousOn_a 0 self_mem_Ici
      have h2 := h.continuousOn_f 0 self_mem_Ici
      exact (continuousWithinAt_const.mul
        ((continuousWithinAt_const.sub h1).mul (continuousWithinAt_const.sub (h2.pow 2)))).neg
    have hlim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (a := (0 : ℝ)) hd hgi
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hz : limUnder atTop g = 0 := by
      have h1 : Tendsto (fun r => (1 - a r) * (1 - f r ^ 2)) atTop
          (𝓝 (-limUnder atTop g / N)) := by
        refine (hlim.neg.div_const (N : ℝ)).congr fun r => ?_
        rw [hgdef]
        field_simp
      have h2 := h.tendsto_boundary one_pos hN h1
      rwa [div_eq_zero_iff, neg_eq_zero, or_iff_left hN'] at h2
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hgc0 hd hgi (hz ▸ hlim), hgdef]
    simp [h.a_zero, h.f_zero zero_le_one hN]
  refine ⟨hSi, ?_⟩
  rw [radialEnergy, setIntegral_congr_fun measurableSet_Ioi fun r hr => hsplit r hr,
    integral_add hSi hgi, hg]
  ring

omit h in
/-- **The bound of Bogomolny**: at `β = 1` a vortex with the winding number `N` has at least the
energy `π N`. -/
theorem pi_mul_le_radialEnergy (h : IsRadialVortex 1 N f a) : π * N ≤ radialEnergy 1 N f a := by
  rw [h.radialEnergy_eq_add.2]
  refine le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le ?_)
  refine setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) => ?_
  exact mul_nonneg hr.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

omit h in
/-- **Equality in the bound of Bogomolny** holds exactly for the first-order equations
`f' = N (1 - a) f/r`, `N a'/r = (1 - f²)/2`. -/
theorem radialEnergy_eq_pi_mul_iff (h : IsRadialVortex 1 N f a) :
    radialEnergy 1 N f a = π * N ↔ ∀ r, 0 < r →
      deriv f r = N * (1 - a r) * f r / r ∧ N * deriv a r / r = (1 - f r ^ 2) / 2 := by
  obtain ⟨hSi, heq⟩ := h.radialEnergy_eq_add
  set S : ℝ → ℝ := fun r => r * ((deriv f r - N * (1 - a r) * f r / r) ^ 2
    + (N * deriv a r / r - (1 - f r ^ 2) / 2) ^ 2) with hS
  have hSnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] S :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) =>
      mul_nonneg hr.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hSc : ContinuousOn S (Ioi 0) := by
    have := h.continuousOn_f'
    have := h.continuousOn_a'
    have := h.continuousOn_deriv_f
    have := h.continuousOn_deriv_a
    have h0 : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun r hr => hr.out.ne'
    refine continuousOn_id.mul (ContinuousOn.add (ContinuousOn.pow ?_ 2) (ContinuousOn.pow ?_ 2))
    · exact h.continuousOn_deriv_f.sub (ContinuousOn.div (by fun_prop) continuousOn_id h0)
    · exact (ContinuousOn.div (by fun_prop) continuousOn_id h0).sub (by fun_prop)
  rw [heq, add_eq_left, mul_eq_zero, or_iff_right Real.pi_pos.ne',
    integral_eq_zero_iff_of_nonneg_ae hSnn hSi]
  have hzero : ∀ r, 0 < r → (S r = 0 ↔
      deriv f r = N * (1 - a r) * f r / r ∧ N * deriv a r / r = (1 - f r ^ 2) / 2) := by
    intro r hr
    simp only [hS]
    rw [mul_eq_zero, or_iff_right hr.ne', add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  constructor
  · intro h0 r hr
    exact (hzero r hr).1
      (Measure.eqOn_open_of_ae_eq h0 isOpen_Ioi hSc continuousOn_const hr)
  · intro h0
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hzero r hr).2 (h0 r hr)

/-- **For every coupling `β > 0`** the energy is at least `min(1, β) π N`. -/
theorem min_mul_pi_mul_le_radialEnergy (hβ : 0 < β) :
    min 1 β * (π * N) ≤ radialEnergy β N f a := by
  have hle : ∀ r, 0 < r → min 1 β * (r * radialDensity 1 N f a r) ≤ r * radialDensity β N f a r := by
    intro r hr
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have h1 : min 1 β ≤ 1 := min_le_left _ _
    have h2 : min 1 β ≤ β := min_le_right _ _
    have h3 : 0 ≤ deriv f r ^ 2 + (N * (1 - a r) * f r / r) ^ 2 + (N * deriv a r / r) ^ 2 := by
      positivity
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (1 - f r ^ 2) ^ 2 / 4 by positivity)
    have h5 := mul_le_mul_of_nonneg_right h1 h3
    simp only [radialDensity]
    linear_combination h5 + h4
  have hmin : 0 < min 1 β := lt_min one_pos hβ
  have hdc : ContinuousOn (fun r => r * radialDensity 1 N f a r) (Ioi 0) := by
    have := h.continuousOn_f'
    have := h.continuousOn_a'
    have := h.continuousOn_deriv_f
    have := h.continuousOn_deriv_a
    have h0 : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun r hr => hr.out.ne'
    refine continuousOn_id.mul (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
      (h.continuousOn_deriv_f.pow 2) (ContinuousOn.pow ?_ 2)) (ContinuousOn.pow ?_ 2))
      (by fun_prop))
    · exact ContinuousOn.div (by fun_prop) continuousOn_id h0
    · exact ContinuousOn.div (by fun_prop) continuousOn_id h0
  have hint : IntegrableOn (fun r => r * radialDensity 1 N f a r) (Ioi 0) := by
    refine (h.integrableOn.const_mul (min 1 β)⁻¹).mono' (hdc.aestronglyMeasurable
      measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
    have h0 : 0 ≤ radialDensity 1 N f a r := by unfold radialDensity; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hr.le h0), le_inv_mul_iff₀ hmin]
    exact hle r hr
  have h1 : IsRadialVortex 1 N f a :=
    ⟨h.continuousOn_f, h.continuousOn_a, h.contDiffOn_f, h.contDiffOn_a, h.a_zero, hint⟩
  refine (mul_le_mul_of_nonneg_left h1.pi_mul_le_radialEnergy hmin.le).trans ?_
  rw [radialEnergy, radialEnergy, mul_left_comm, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  exact setIntegral_mono_on (hint.const_mul _) h.integrableOn measurableSet_Ioi
    fun r hr => hle r hr

end IsRadialVortex

/-! ### An example -/

/-- The profiles `f = r/√(1 + r²)`, `a = r²/(1 + r²)` give a vortex of finite energy, for every
winding number and every `β ≥ 0`. -/
theorem isRadialVortex_rational (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    IsRadialVortex β N (fun r => r / √(1 + r ^ 2)) fun r => r ^ 2 / (1 + r ^ 2) := by
  have h1 : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hs : ∀ r : ℝ, √(1 + r ^ 2) ≠ 0 := fun r => (Real.sqrt_pos.2 (h1 r)).ne'
  have hf : ContDiff ℝ 1 fun r : ℝ => r / √(1 + r ^ 2) :=
    contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r => (h1 r).ne') hs
  have ha : ContDiff ℝ 1 fun r : ℝ => r ^ 2 / (1 + r ^ 2) :=
    (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun r => (h1 r).ne'
  refine ⟨hf.continuous.continuousOn, ha.continuous.continuousOn, hf.contDiffOn, ha.contDiffOn,
    by simp, ?_⟩
  have hdf : ∀ r : ℝ, deriv (fun r => r / √(1 + r ^ 2)) r = (√(1 + r ^ 2) ^ 3)⁻¹ := by
    intro r
    have h := (hasDerivAt_id r).fun_div (((hasDerivAt_pow 2 r).const_add 1).sqrt (h1 r).ne') (hs r)
    refine (h.congr_deriv ?_).deriv
    have h2 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (h1 r).le
    have := hs r
    simp only [id_eq, one_mul]
    push_cast
    field_simp
    linear_combination h2
  have hda : ∀ r : ℝ, deriv (fun r => r ^ 2 / (1 + r ^ 2)) r = 2 * r / (1 + r ^ 2) ^ 2 := by
    intro r
    have h := (hasDerivAt_pow 2 r).fun_div ((hasDerivAt_pow 2 r).const_add 1) (h1 r).ne'
    refine (h.congr_deriv ?_).deriv
    push_cast
    ring
  have hbound : IntegrableOn (fun r : ℝ => (1 + 5 * (N : ℝ) ^ 2 + β / 4) * (r / (1 + r ^ 2) ^ 2))
      (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(1 + r ^ 2)⁻¹ / 2)
        (r / (1 + r ^ 2) ^ 2) r := by
      intro r _
      refine ((((hasDerivAt_pow 2 r).const_add 1).fun_inv (h1 r).ne').neg.div_const 2).congr_deriv ?_
      push_cast
      ring
    have hlim : Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹ / 2) atTop (𝓝 (-0 / 2)) :=
      ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop.neg
        ).div_const 2
    exact integrableOn_Ioi_deriv_of_nonneg' hd (fun r (hr : 0 < r) => by positivity) hlim
  refine hbound.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) => ?_)
  · have hc : ContinuousOn (fun r : ℝ => r * ((√(1 + r ^ 2) ^ 3)⁻¹ ^ 2
        + (N * (1 - r ^ 2 / (1 + r ^ 2)) * (r / √(1 + r ^ 2)) / r) ^ 2
        + (N * (2 * r / (1 + r ^ 2) ^ 2) / r) ^ 2
        + β / 4 * (1 - (r / √(1 + r ^ 2)) ^ 2) ^ 2)) (Ioi 0) := by
      have h0 : ∀ r ∈ Ioi (0 : ℝ), r ≠ 0 := fun r hr => hr.out.ne'
      have c1 : Continuous fun r : ℝ => (√(1 + r ^ 2) ^ 3)⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun r => pow_ne_zero 3 (hs r)
      have c2 : Continuous fun r : ℝ => N * (1 - r ^ 2 / (1 + r ^ 2)) * (r / √(1 + r ^ 2)) :=
        (continuous_const.mul (continuous_const.sub ha.continuous)).mul hf.continuous
      have c3 : Continuous fun r : ℝ => N * (2 * r / (1 + r ^ 2) ^ 2) :=
        continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop)
          fun r => pow_ne_zero 2 (h1 r).ne')
      have c4 : Continuous fun r : ℝ => β / 4 * (1 - (r / √(1 + r ^ 2)) ^ 2) ^ 2 :=
        continuous_const.mul ((continuous_const.sub (hf.continuous.pow 2)).pow 2)
      exact continuousOn_id.mul ((((c1.pow 2).continuousOn.add
        ((c2.continuousOn.div continuousOn_id h0).pow 2)).add
        ((c3.continuousOn.div continuousOn_id h0).pow 2)).add c4.continuousOn)
    refine (hc.aestronglyMeasurable measurableSet_Ioi).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    simp only [radialDensity, hdf, hda]
  · have h0 : 0 ≤ radialDensity β N (fun r => r / √(1 + r ^ 2)) (fun r => r ^ 2 / (1 + r ^ 2)) r := by
      unfold radialDensity
      positivity
    rw [Real.norm_of_nonneg (mul_nonneg hr.le h0), radialDensity, hdf, hda]
    set u := (1 + r ^ 2)⁻¹ with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg r])
    have hsq : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (h1 r).le
    have e1 : (√(1 + r ^ 2) ^ 3)⁻¹ ^ 2 = u ^ 3 := by
      rw [inv_pow, ← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, hsq, hu, inv_pow]
    have e2 : (r / √(1 + r ^ 2)) ^ 2 = 1 - u := by
      rw [div_pow, hsq, hu]
      have := (h1 r).ne'
      field_simp
      ring
    have e3 : 1 - r ^ 2 / (1 + r ^ 2) = u := by
      rw [hu]
      have := (h1 r).ne'
      field_simp
      ring
    have e4 : (N * u * (r / √(1 + r ^ 2)) / r) ^ 2 = (N : ℝ) ^ 2 * u ^ 3 := by
      have := hs r
      have := hr.ne'
      rw [show N * u * (r / √(1 + r ^ 2)) / r = N * u / √(1 + r ^ 2) by field_simp,
        div_pow, hsq, hu]
      ring
    have e5 : (N * (2 * r / (1 + r ^ 2) ^ 2) / r) ^ 2 = 4 * (N : ℝ) ^ 2 * u ^ 4 := by
      have := hr.ne'
      have := (h1 r).ne'
      rw [hu]
      field_simp
      ring
    have e6 : r / (1 + r ^ 2) ^ 2 = r * u ^ 2 := by rw [hu, inv_pow, div_eq_mul_inv]
    rw [e1, e3, e4, e5, e2, e6]
    have h3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have h4 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (N : ℝ))
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (N : ℝ))
    rw [show (1 - (1 - u)) = u by ring]
    linear_combination h3 + h5 + 4 * h6

end PhysicsMath.ClassicalFieldTheory.Vortices
