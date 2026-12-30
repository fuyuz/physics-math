module

public import PhysicsMath.Electromagnetism.Matter.Response
public import PhysicsMath.Mathematics.KelvinHarmonic
public import PhysicsMath.Optics.SurfaceWaves.Plasmon

/-!
# The plasmons of a small ball

For a ball much smaller than the wavelength, retardation is neglected and the potential obeys
Laplace's equation. With a solid harmonic `P` of degree `l` the potential `α P` inside and
`β P/r^{2l+1}` outside describes a mode exactly if `ε = -(l+1)/l`: for a metal without friction
`ω_l = ω_p √(l/(2l+1))`. With friction the factor `(ε-1)/(ε+2)` of the dipole is a Lorentz line at
`ω_p/√3` with the width `γ`.

## Physical assumptions
- **The quasi-static approximation** for a ball much smaller than the wavelength.
- No free charge, the potential continuous and the normal component of `D` continuous on the
  sphere; vacuum outside.
- Drude's permittivity, an input that describes the metal.

## Main definitions
- `ballPotential α p`, `outerPotential β l p`, `IsBallMode ε a l p α β`

## Main results
- `exists_isBallMode_iff`, `exists_isBallMode_plasma_iff`
- `dipole_factor_drude`: `(ε-1)/(ε+2)` is the response of an oscillator

Both potentials are harmonic: `IsSolidHarmonic` inside, `exists_hasDerivAt_kelvin` outside.

## Not covered
That these are all the modes (completeness of the spherical harmonics), retardation (Mie's theory)
and the absorption cross section of the ball; the colour of gold in glass is the qualitative
reading of the line.

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open Real MvPolynomial PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Matter

namespace PhysicsMath.Optics.SurfaceWaves

variable {ε a : ℝ} {l : ℕ} {p : MvPolynomial (Fin 3) ℂ} {α β : ℂ}

/-- The potential `α P(x)` inside the ball. -/
noncomputable def ballPotential (α : ℂ) (p : MvPolynomial (Fin 3) ℂ) (x : ℝ³) : ℂ :=
  α * polyFun p x

/-- The potential `β P(x)/|x|^{2l+1}` outside the ball. -/
noncomputable def outerPotential (β : ℂ) (l : ℕ) (p : MvPolynomial (Fin 3) ℂ) (x : ℝ³) : ℂ :=
  β * (polyFun p x * (((‖x‖ ^ (2 * l + 1))⁻¹ : ℝ) : ℂ))

/-- The two potentials join on the sphere of radius `a` as the field of a mode: the potential is
continuous and so is the radial component of `D = -ε∇φ`. -/
structure IsBallMode (ε a : ℝ) (l : ℕ) (p : MvPolynomial (Fin 3) ℂ) (α β : ℂ) : Prop where
  continuity : ∀ x : ℝ³, ‖x‖ = a → ballPotential α p x = outerPotential β l p x
  /-- `ε x·∇φ_in = x·∇φ_out`, the derivative along the ray. -/
  normal : ∀ x : ℝ³, ‖x‖ = a →
    (ε : ℂ) * deriv (fun s : ℝ => ballPotential α p (s • x)) 1
      = deriv (fun s : ℝ => outerPotential β l p (s • x)) 1

private theorem hasDerivAt_ball (hp : p.IsHomogeneous l) (α : ℂ) (x : ℝ³) :
    HasDerivAt (fun s : ℝ => ballPotential α p (s • x)) (α * (l * polyFun p x)) 1 := by
  have e : (fun s : ℝ => ballPotential α p (s • x))
      = fun s : ℝ => α * ((s : ℂ) ^ l * polyFun p x) :=
    funext fun s => by rw [ballPotential, polyFun_smul hp]
  rw [e]
  refine ((((hasDerivAt_pow l (1 : ℝ)).ofReal_comp).mul_const (polyFun p x)).const_mul
    α).congr_deriv ?_ |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · push_cast
    rw [one_pow, mul_one]
  · simp only [Complex.ofReal_pow]

private theorem hasDerivAt_outer (hp : p.IsHomogeneous l) (β : ℂ) (x : ℝ³) :
    HasDerivAt (fun s : ℝ => outerPotential β l p (s • x))
      (β * (-(l + 1 : ℂ) * (polyFun p x * (((‖x‖ ^ (2 * l + 1))⁻¹ : ℝ) : ℂ)))) 1 := by
  have e : (fun s : ℝ => outerPotential β l p (s • x)) =ᶠ[nhds 1]
      fun s => β * (polyFun p x * (((‖x‖ ^ (2 * l + 1))⁻¹ : ℝ) : ℂ))
        * (((s ^ (l + 1))⁻¹ : ℝ) : ℂ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    rw [outerPotential, polyFun_smul hp, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    rw [show 2 * l + 1 = l + (l + 1) by omega, pow_add (s : ℂ) l (l + 1), mul_inv, mul_inv]
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have h := ((hasDerivAt_pow (l + 1) (1 : ℝ)).inv (by rw [one_pow]; exact one_ne_zero)).ofReal_comp
  refine (h.const_mul (β * (polyFun p x
    * (((‖x‖ ^ (2 * l + 1))⁻¹ : ℝ) : ℂ)))).congr_deriv ?_
  simp only [one_pow, mul_one, div_one, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

/-- **The modes of a ball**: for a solid harmonic `p ≠ 0` of degree `l ≥ 1` there is a mode with a
nonzero potential exactly if `ε = -(l+1)/l`. -/
theorem exists_isBallMode_iff (hp : IsSolidHarmonic l p) (hp0 : p ≠ 0) (hl : l ≠ 0)
    (ha : 0 < a) : (∃ α β, IsBallMode ε a l p α β ∧ α ≠ 0) ↔ ε = -((l + 1) / l) := by
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have han : (a : ℂ) ^ (2 * l + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  have heq : ε = -((l + 1) / l) ↔ (ε : ℂ) * l + (l + 1) = 0 := by
    have h : ε = -((l + 1) / l) ↔ ε * l + (l + 1) = 0 := by
      rw [← neg_div, eq_div_iff hl']
      constructor <;> intro h <;> linear_combination h
    rw [h]
    exact_mod_cast Iff.rfl
  obtain ⟨x, hx, hne⟩ := exists_norm_eq_polyFun_ne_zero hp.isHomogeneous hp0 hl ha
  rw [heq]
  constructor
  · rintro ⟨α, β, h, hα⟩
    have h1 : α = β / (a : ℂ) ^ (2 * l + 1) := by
      have h2 := h.continuity x hx
      rw [ballPotential, outerPotential, hx] at h2
      push_cast at h2
      refine mul_right_cancel₀ hne ?_
      rw [h2]
      ring
    have h3 := h.normal x hx
    rw [(hasDerivAt_ball hp.isHomogeneous α x).deriv,
      (hasDerivAt_outer hp.isHomogeneous β x).deriv, hx] at h3
    have h4 : (α * polyFun p x) * ((ε : ℂ) * l + (l + 1)) = 0 := by
      have h5 : β * (-(l + 1 : ℂ) * (polyFun p x * (((a ^ (2 * l + 1))⁻¹ : ℝ) : ℂ)))
          = -(l + 1) * (α * polyFun p x) := by
        rw [h1]
        push_cast
        ring
      rw [h5] at h3
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero hα hne)
  · intro h
    refine ⟨1, (a : ℂ) ^ (2 * l + 1), ⟨fun y hy => ?_, fun y hy => ?_⟩, one_ne_zero⟩
    · rw [ballPotential, outerPotential, hy]
      push_cast
      field_simp
    · rw [(hasDerivAt_ball hp.isHomogeneous _ y).deriv,
        (hasDerivAt_outer hp.isHomogeneous _ y).deriv, hy]
      have h1 : (a : ℂ) ^ (2 * l + 1) * (((a ^ (2 * l + 1))⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast
        exact mul_inv_cancel₀ han
      linear_combination polyFun p y * h + (l + 1 : ℂ) * polyFun p y * h1

/-- **The plasmons of a metal ball**: `ω_l² = ω_p² l/(2l+1)`, that is `ω_p/√3` for the dipole,
and close to `ω_p/√2` for large `l`. -/
theorem exists_isBallMode_plasma_iff {ωp ω : ℝ} (hω : 0 < ω) (hp : IsSolidHarmonic l p)
    (hp0 : p ≠ 0) (hl : l ≠ 0) (ha : 0 < a) :
    (∃ α β, IsBallMode (plasmaPermittivity ωp ω) a l p α β ∧ α ≠ 0) ↔
      ω ^ 2 = ωp ^ 2 * (l / (2 * l + 1)) := by
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have h2 : (2 * l + 1 : ℝ) ≠ 0 := by positivity
  have hω2 : ω ^ 2 ≠ 0 := (pow_pos hω 2).ne'
  rw [exists_isBallMode_iff hp hp0 hl ha, plasmaPermittivity, ← sub_eq_zero]
  have e : 1 - ωp ^ 2 / ω ^ 2 - -((l + 1) / l)
      = (2 * l + 1) / (l * ω ^ 2) * (ω ^ 2 - ωp ^ 2 * (l / (2 * l + 1))) := by
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right (div_ne_zero h2 (mul_ne_zero hl' hω2)), sub_eq_zero]

/-- **The dipole line**: with Drude's permittivity `ε = 1 - ω_p²/(ω² + iγω)` the factor
`(ε-1)/(ε+2)` of the dipole moment of a ball is the susceptibility of an oscillator with the
frequency `ω_p/√3`, the strength `ω_p²/3` and the friction `γ`. -/
theorem dipole_factor_drude {ωp ω γ : ℝ} (hω : ω ≠ 0) (hγ : γ ≠ 0) :
    let ε : ℂ := 1 - (ωp : ℂ) ^ 2 / (ω ^ 2 + Complex.I * γ * ω)
    (ε - 1) / (ε + 2) = lorentzPermittivity (ωp / √3) (ωp / √3) γ ω - 1 := by
  intro ε
  have hD : (ω : ℂ) ^ 2 + Complex.I * γ * ω ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    simp [sq] at h1
    exact h1.elim hγ hω
  have h3 : ((ωp / √3 : ℝ) : ℂ) ^ 2 = (ωp : ℂ) ^ 2 / 3 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    push_cast
    ring
  have e : ((ωp / √3 : ℝ) : ℂ) ^ 2 - ω ^ 2 - Complex.I * γ * ω
      = -(3 * (ω ^ 2 + Complex.I * γ * ω) - ωp ^ 2) / 3 := by
    rw [h3]
    ring
  have e1 : ε - 1 = -(ωp : ℂ) ^ 2 / (ω ^ 2 + Complex.I * γ * ω) := by
    simp only [ε]
    ring
  have e2 : ε + 2 = (3 * (ω ^ 2 + Complex.I * γ * ω) - ωp ^ 2) / (ω ^ 2 + Complex.I * γ * ω) := by
    have hw := div_mul_cancel₀ ((ωp : ℂ) ^ 2) hD
    rw [eq_div_iff hD]
    simp only [ε]
    linear_combination -hw
  rw [lorentzPermittivity, add_sub_cancel_left, e, h3, e1, e2, div_div_div_cancel_right₀ hD,
    neg_div (3 : ℂ), div_neg, div_div_div_cancel_right₀ (three_ne_zero), neg_div]

/-- The absorption `ω Im((ε-1)/(ε+2))` of the dipole is positive. -/
theorem mul_im_dipole_factor_pos {ωp ω γ : ℝ} (hp : ωp ≠ 0) (hω : 0 < ω) (hγ : 0 < γ) :
    let ε : ℂ := 1 - (ωp : ℂ) ^ 2 / (ω ^ 2 + Complex.I * γ * ω)
    0 < ω * ((ε - 1) / (ε + 2)).im := by
  intro ε
  have h := im_lorentzPermittivity_pos (ω₀ := ωp / √3) (ωp := ωp / √3)
    (div_ne_zero hp (Real.sqrt_ne_zero'.mpr (by norm_num))) hγ hω
  rw [dipole_factor_drude hω.ne' hγ.ne', Complex.sub_im, Complex.one_im, sub_zero]
  exact mul_pos hω h

end PhysicsMath.Optics.SurfaceWaves
