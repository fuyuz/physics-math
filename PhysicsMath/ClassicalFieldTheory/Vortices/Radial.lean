module

public import PhysicsMath.ClassicalFieldTheory.Vortices.Fields
public import PhysicsMath.Mathematics.PlaneRadialIntegrals
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# Radial vortices: the ansatz and the reduction of the energy

The fields `φ = f(r) e^{iNθ}`, `A = N (a(r)/r) θ̂` of a vortex with the winding number `N`. Away
from the origin the energy density is
`(f'² + N² (1 - a)² f²/r² + N² a'²/r² + (β/4)(1 - f²)²)/2`, so the energy is `π ∫ r (…) dr`.

## Physical assumptions
The energy of the fields (see `Fields.lean`) is an input that describes the system.

## Main definitions
- `vortexField`, `vortexPotential`: the ansatz
- `radialDensity`, `radialEnergy`

## Main results
- `vortexDensity_vortexField`, `integral_vortexDensity_vortexField`: the reduction to one variable
- `magneticField_vortexPotential`: `B = N a'/r`

## References
- H. B. Nielsen, P. Olesen, *Vortex-line models for dual strings*, Nucl. Phys. B **61**, 45 (1973),
  doi 10.1016/0550-3213(73)90350-7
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
noncomputable def phase (x : Fin 2 → ℝ) : ℂ := (x 0 + I * x 1) / radius x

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
theorem covDeriv_vortexField (hx : x ≠ 0) (hf : DifferentiableAt ℝ f (radius x))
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

end PhysicsMath.ClassicalFieldTheory.Vortices
