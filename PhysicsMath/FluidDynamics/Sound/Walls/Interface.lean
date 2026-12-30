module

public import PhysicsMath.Electromagnetism.GuidedWaves.Load
public import PhysicsMath.FluidDynamics.Sound.Acoustics
public import PhysicsMath.Mathematics.PlaneEmbedding

/-!
# Sound at the surface between two media

A harmonic sound wave along one axis has the amplitudes `p(z)` of the pressure and `u(z)` of the
velocity with `p' = iωρu`, `u' = iω p/(ρc²)`. These are the equations of a transmission line with
`L = ρ`, `C = 1/(ρc²)`, so its general solution applies, with the impedance `Z = ρc`. At a surface
between two media pressure and velocity are continuous: the part `(Z₂ - Z₁)/(Z₂ + Z₁)` of the
amplitude is reflected and `4Z₁Z₂/(Z₁ + Z₂)²` of the intensity passes, about `0.1 %` between air
and water.

For oblique incidence the wave numbers along the surface agree (Snell), and beyond a critical angle
the wave is reflected completely.

## Physical assumptions
- The linear equations of sound (`Acoustics.lean`), an approximation.
- At the surface the pressure and the normal velocity are continuous (the surface carries no mass
  and no surface tension, and the media stay in contact).
- No wave comes from the far side.

## Main definitions
- `IsSoundPhasor ρ c ω p u`, `IsInterface ...`, `obliqueReflection`

## Main results
- `IsSoundPhasor.solvesAcousticsOn`, `IsSoundPhasor.eq_waves`
- `IsInterface.reflected`, `IsInterface.transmitted`, `IsInterface.intensity_ratio`,
  `air_water_transmission`, `exists_isInterface`
- `oblique_boundary`, `norm_obliqueReflection_eq_one`, `oblique_total_reflection`
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Electromagnetism.GuidedWaves
open scoped ComplexConjugate

namespace PhysicsMath.FluidDynamics.Sound

/-- The amplitudes of a harmonic sound wave along one axis in a medium with the density `ρ` and
the speed of sound `c`: `p' = iωρu` and `u' = iω p/(ρc²)`. -/
def IsSoundPhasor (ρ c ω : ℝ) (p u : ℝ → ℂ) : Prop := IsPhasor ρ (1 / (ρ * c ^ 2)) ω p u

variable {ρ c ω : ℝ} {p u : ℝ → ℂ}

/-- The fields `Re (p(x) e^{-iωt})`, `Re (u(x) e^{-iωt})` along the first axis solve the
**equations of sound**. -/
theorem IsSoundPhasor.solvesAcousticsOn (h : IsSoundPhasor ρ c ω p u) (hρ : ρ ≠ 0)
    (hc : c ≠ 0) :
    SolvesAcousticsOn ρ c Set.univ (fun x => (p (x 1) * exp (-(I * ω * x 0))).re)
      (fun x => ![(u (x 1) * exp (-(I * ω * x 0))).re, 0, 0]) := by
  -- differentiability and derivatives of a field `Re (f(x) e^{-iωt})`
  have hd : ∀ (f : ℝ → ℂ) (f' : ℂ) (y : Event), HasDerivAt f f' (y 1) →
      DifferentiableAt ℝ (fun z : Event => (f (z 1) * exp (-(I * ω * z 0))).re) y ∧
      partialDeriv 0 (fun z : Event => (f (z 1) * exp (-(I * ω * z 0))).re) y
        = (-(I * ω) * f (y 1) * exp (-(I * ω * y 0))).re ∧
      partialDeriv 1 (fun z : Event => (f (z 1) * exp (-(I * ω * z 0))).re) y
        = (f' * exp (-(I * ω * y 0))).re ∧
      partialDeriv 2 (fun z : Event => (f (z 1) * exp (-(I * ω * z 0))).re) y = 0 ∧
      partialDeriv 3 (fun z : Event => (f (z 1) * exp (-(I * ω * z 0))).re) y = 0 := by
    intro f f' y hf
    set g : ℝ → ℝ → ℝ := fun t x => (f x * exp (-(I * ω * t))).re with hg
    have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-(I * ω * t)))
        (-(I * ω) * exp (-(I * ω * t))) t := fun t => by
      refine (((hasDerivAt_id' t).ofReal_comp.const_mul (I * ω)).neg.cexp).congr_deriv ?_
      simp only [Pi.neg_apply, ofReal_one, mul_one]
      ring
    have hgd : DifferentiableAt ℝ ↿g (y 0, y 1) := by
      have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.2) (y 0, y 1) :=
        hf.differentiableAt.comp (y 0, y 1) differentiableAt_snd
      have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => exp (-(I * ω * q.1))) (y 0, y 1) :=
        (he (y 0)).differentiableAt.comp (y 0, y 1) (f := Prod.fst) differentiableAt_fst
      exact reCLM.differentiableAt.comp (y 0, y 1) (h1.mul h2)
    have ht : deriv (fun τ => g τ (y 1)) (y 0)
        = (-(I * ω) * f (y 1) * exp (-(I * ω * y 0))).re := by
      have h := reCLM.hasFDerivAt.comp_hasDerivAt (y 0) ((he (y 0)).const_mul (f (y 1)))
      refine h.deriv.trans ?_
      rw [reCLM_apply]
      ring_nf
    have hx : deriv (g (y 0)) (y 1) = (f' * exp (-(I * ω * y 0))).re :=
      (reCLM.hasFDerivAt.comp_hasDerivAt (y 1) (hf.mul_const _)).deriv
    refine ⟨DifferentiableAt.comp (g := ↿g) (f := fun z : Event => (z 0, z 1)) y hgd
      ((differentiableAt_pi.1 differentiableAt_fun_id 0).prodMk
        (differentiableAt_pi.1 differentiableAt_fun_id 1)), ?_, ?_, ?_, ?_⟩
    · rw [partialDeriv_plane (f := g) hgd, ite_eq_left rfl, ht]
    · rw [partialDeriv_plane (f := g) hgd, ite_eq_right (by decide), ite_eq_left rfl, hx]
    · rw [partialDeriv_plane (f := g) hgd, ite_eq_right (by decide), ite_eq_right (by decide)]
    · rw [partialDeriv_plane (f := g) hgd, ite_eq_right (by decide), ite_eq_right (by decide)]
  refine ⟨fun x _ => (hd p _ x (h (x 1)).1).1,
    fun x _ => differentiableAt_pi.2 fun i => ?_, fun x _ => ?_, fun x _ i => ?_⟩
  · fin_cases i
    · exact (hd u _ x (h (x 1)).2).1
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  · simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, Matrix.cons_val, partialDeriv_const, add_zero]
    rw [(hd p _ x (h (x 1)).1).2.1, (hd u _ x (h (x 1)).2).2.2.1, ← re_ofReal_mul, ← add_re,
      ← zero_re]
    congr 1
    have h1 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
    have h2 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
    push_cast
    field_simp
    ring
  · fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val, Fin.succ_zero_eq_one]
      rw [(hd u _ x (h (x 1)).2).2.1, (hd p _ x (h (x 1)).1).2.2.1, ← re_ofReal_mul, ← neg_re]
      congr 1
      ring
    · simp only [Fin.mk_one, Matrix.cons_val, Fin.succ_one_eq_two, partialDeriv_const, mul_zero]
      rw [(hd p _ x (h (x 1)).1).2.2.2.1, neg_zero]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, show (2 : Fin 3).succ = 3 from rfl,
        partialDeriv_const, mul_zero]
      rw [(hd p _ x (h (x 1)).1).2.2.2.2, neg_zero]

private theorem impedance_sound (hρ : 0 < ρ) (hc : 0 < c) :
    impedance ρ (1 / (ρ * c ^ 2)) = ρ * c := by
  rw [impedance, show ρ / (1 / (ρ * c ^ 2)) = (ρ * c) ^ 2 by field_simp,
    Real.sqrt_sq (mul_pos hρ hc).le]

private theorem wavenumber_sound (hρ : 0 < ρ) (hc : 0 < c) :
    lineWavenumber ρ (1 / (ρ * c ^ 2)) ω = ω / c := by
  rw [lineWavenumber, show ρ * (1 / (ρ * c ^ 2)) = c⁻¹ ^ 2 by field_simp,
    Real.sqrt_sq (inv_pos.2 hc).le, div_eq_mul_inv]

/-- **The general solution**: two waves `e^{±ikz}`, `k = ω/c`, with `p = ±Zu`, `Z = ρc`. -/
theorem IsSoundPhasor.eq_waves (h : IsSoundPhasor ρ c ω p u) (hρ : 0 < ρ) (hc : 0 < c) (z : ℝ) :
    p z = (p 0 + (ρ * c : ℝ) * u 0) / 2 * exp (I * (ω / c : ℝ) * z)
        + (p 0 - (ρ * c : ℝ) * u 0) / 2 * exp (-(I * (ω / c : ℝ) * z)) ∧
      (ρ * c : ℝ) * u z = (p 0 + (ρ * c : ℝ) * u 0) / 2 * exp (I * (ω / c : ℝ) * z)
        - (p 0 - (ρ * c : ℝ) * u 0) / 2 * exp (-(I * (ω / c : ℝ) * z)) := by
  have h' := IsPhasor.eq_waves hρ (by positivity : 0 < 1 / (ρ * c ^ 2)) h z
  rwa [impedance_sound hρ hc, wavenumber_sound hρ hc] at h'

/-- Two waves `A e^{ikz}` and `B e^{-ikz}` are a solution. -/
theorem isSoundPhasor_waves (hρ : ρ ≠ 0) (hc : c ≠ 0) (A B : ℂ) :
    IsSoundPhasor ρ c ω
      (fun z => A * exp (I * (ω / c : ℝ) * z) + B * exp (-(I * (ω / c : ℝ) * z)))
      (fun z => (A * exp (I * (ω / c : ℝ) * z) - B * exp (-(I * (ω / c : ℝ) * z)))
        / (ρ * c : ℝ)) := by
  intro z
  have h0 := (hasDerivAt_id' z).ofReal_comp.const_mul (I * (ω / c : ℝ))
  have h1 := (h0.cexp.const_mul A)
  have h2 := (h0.neg.cexp.const_mul B)
  have h1' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  have h2' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  constructor
  · refine (h1.add h2).congr_deriv ?_
    simp only [Pi.neg_apply, ofReal_one, mul_one]
    push_cast
    field_simp
    ring
  · refine ((h1.sub h2).div_const _).congr_deriv ?_
    simp only [Pi.neg_apply, ofReal_one, mul_one]
    push_cast
    field_simp
    ring

/-! ### A surface between two media -/

/-- A wave with the amplitude `a` falls from the medium `1` on the surface `z = 0` to the medium
`2`, from which no wave comes. The amplitudes of the medium `j` are used on its side only. -/
structure IsInterface (ρ₁ c₁ ρ₂ c₂ ω : ℝ) (a : ℂ) (p₁ u₁ p₂ u₂ : ℝ → ℂ) : Prop where
  medium₁ : IsSoundPhasor ρ₁ c₁ ω p₁ u₁
  medium₂ : IsSoundPhasor ρ₂ c₂ ω p₂ u₂
  pressure_continuous : p₁ 0 = p₂ 0
  velocity_continuous : u₁ 0 = u₂ 0
  /-- The wave that runs towards the surface has the amplitude `a`. -/
  incident : (p₁ 0 + (ρ₁ * c₁ : ℝ) * u₁ 0) / 2 = a
  /-- No wave runs towards the surface from the far side. -/
  outgoing : p₂ 0 - (ρ₂ * c₂ : ℝ) * u₂ 0 = 0

variable {ρ₁ c₁ ρ₂ c₂ : ℝ} {a : ℂ} {p₁ u₁ p₂ u₂ : ℝ → ℂ}

private theorem sum_ne_zero (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂) :
    ((ρ₂ * c₂ : ℝ) : ℂ) + ((ρ₁ * c₁ : ℝ) : ℂ) ≠ 0 := by
  rw [← ofReal_add, ofReal_ne_zero]
  positivity

/-- **The reflected amplitude** is `(Z₂ - Z₁)/(Z₂ + Z₁)` times the incident one. -/
theorem IsInterface.reflected (h : IsInterface ρ₁ c₁ ρ₂ c₂ ω a p₁ u₁ p₂ u₂) (hρ₁ : 0 < ρ₁)
    (hc₁ : 0 < c₁) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂) :
    (p₁ 0 - (ρ₁ * c₁ : ℝ) * u₁ 0) / 2
      = ((ρ₂ * c₂ : ℝ) - (ρ₁ * c₁ : ℝ)) / ((ρ₂ * c₂ : ℝ) + (ρ₁ * c₁ : ℝ)) * a := by
  have hs := sum_ne_zero hρ₁ hc₁ hρ₂ hc₂
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  have e1 := h.incident
  have e2 := h.outgoing
  rw [← h.pressure_continuous, ← h.velocity_continuous] at e2
  linear_combination ((ρ₂ * c₂ : ℝ) - ((ρ₁ * c₁ : ℝ) : ℂ)) * e1 + ((ρ₁ * c₁ : ℝ) : ℂ) * e2

/-- **The transmitted amplitude** of the pressure is `2Z₂/(Z₂ + Z₁)` times the incident one. -/
theorem IsInterface.transmitted (h : IsInterface ρ₁ c₁ ρ₂ c₂ ω a p₁ u₁ p₂ u₂) (hρ₁ : 0 < ρ₁)
    (hc₁ : 0 < c₁) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂) :
    p₂ 0 = 2 * (ρ₂ * c₂ : ℝ) / ((ρ₂ * c₂ : ℝ) + (ρ₁ * c₁ : ℝ)) * a := by
  have hs := sum_ne_zero hρ₁ hc₁ hρ₂ hc₂
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  have e1 := h.incident
  have e2 := h.outgoing
  rw [← h.pressure_continuous, ← h.velocity_continuous] at e2
  rw [← h.pressure_continuous]
  linear_combination 2 * ((ρ₂ * c₂ : ℝ) : ℂ) * e1 + ((ρ₁ * c₁ : ℝ) : ℂ) * e2

/-- The problem of the surface has a solution for every incident amplitude. -/
theorem exists_isInterface (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂)
    (ω : ℝ) (a : ℂ) : ∃ p₁ u₁ p₂ u₂, IsInterface ρ₁ c₁ ρ₂ c₂ ω a p₁ u₁ p₂ u₂ := by
  have hs := sum_ne_zero hρ₁ hc₁ hρ₂ hc₂
  have hZ1 : ((ρ₁ * c₁ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hρ₁ hc₁).ne'
  have hZ2 : ((ρ₂ * c₂ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hρ₂ hc₂).ne'
  set r : ℂ := ((ρ₂ * c₂ : ℝ) - (ρ₁ * c₁ : ℝ)) / ((ρ₂ * c₂ : ℝ) + (ρ₁ * c₁ : ℝ)) with hr
  refine ⟨_, _, _, _, isSoundPhasor_waves hρ₁.ne' hc₁.ne' a (r * a),
    isSoundPhasor_waves hρ₂.ne' hc₂.ne' ((1 + r) * a) 0, ?_, ?_, ?_, ?_⟩
  all_goals simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
    add_zero, sub_zero]
  · ring
  · rw [div_eq_div_iff hZ1 hZ2, hr]
    field_simp
    ring
  · rw [mul_div_cancel₀ _ hZ1]
    ring
  · rw [mul_div_cancel₀ _ hZ2, sub_self]

/-- **The transmitted intensity**: the mean flux `Re (p ū)/2` behind the surface is
`4Z₁Z₂/(Z₁ + Z₂)²` times the incident flux `|a|²/(2Z₁)`. -/
theorem IsInterface.intensity_ratio (h : IsInterface ρ₁ c₁ ρ₂ c₂ ω a p₁ u₁ p₂ u₂)
    (hρ₁ : 0 < ρ₁) (hc₁ : 0 < c₁) (hρ₂ : 0 < ρ₂) (hc₂ : 0 < c₂) :
    (p₂ 0 * conj (u₂ 0)).re / 2
      = 4 * (ρ₁ * c₁) * (ρ₂ * c₂) / (ρ₁ * c₁ + ρ₂ * c₂) ^ 2
        * (‖a‖ ^ 2 / (2 * (ρ₁ * c₁))) := by
  have hZ1 : 0 < ρ₁ * c₁ := mul_pos hρ₁ hc₁
  have hZ2 : 0 < ρ₂ * c₂ := mul_pos hρ₂ hc₂
  have hp := h.transmitted hρ₁ hc₁ hρ₂ hc₂
  have hu : u₂ 0 = p₂ 0 / (ρ₂ * c₂ : ℝ) := by
    rw [eq_div_iff (ofReal_ne_zero.2 hZ2.ne'), mul_comm]
    exact (sub_eq_zero.1 h.outgoing).symm
  set t : ℝ := 2 * (ρ₂ * c₂) / (ρ₂ * c₂ + ρ₁ * c₁) with ht
  have hpt : p₂ 0 = (t : ℂ) * a := by
    rw [hp, ht]
    push_cast
    ring
  have e : p₂ 0 * conj (u₂ 0) = ((t ^ 2 * ‖a‖ ^ 2 / (ρ₂ * c₂) : ℝ) : ℂ) := by
    have haa : a * conj a = (‖a‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
    rw [hu, map_div₀, conj_ofReal, hpt, map_mul, conj_ofReal]
    push_cast at haa ⊢
    linear_combination ((t : ℂ) ^ 2 / ((ρ₂ : ℂ) * c₂)) * haa
  rw [e, ofReal_re, ht]
  have h1 := hZ1.ne'
  have h2 := hZ2.ne'
  have h3 : ρ₁ * c₁ + ρ₂ * c₂ ≠ 0 := (add_pos hZ1 hZ2).ne'
  rw [add_comm (ρ₂ * c₂)]
  field_simp
  ring

/-- **Between air and water** (`Z = 413` and `1.48·10⁶` in SI units) between `0.1 %` and `0.12 %`
of the intensity pass. -/
theorem air_water_transmission :
    (0.001 : ℝ) < 4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 ∧
      4 * 413 * 1.48e6 / (413 + 1.48e6) ^ 2 < (0.0012 : ℝ) := by
  norm_num

/-! ### Oblique incidence

The pressure is `e^{iκx}` times a function of `z`, with the same `κ` on both sides (the conditions
at `z = 0` hold for all `x`): `κ = ω sin θ₁/c₁ = ω sin θ₂/c₂`, the law of Snell. -/

/-- The reflected amplitude `(ρ₂k₁ - ρ₁k₂)/(ρ₂k₁ + ρ₁k₂)` for the normal wave numbers `k₁`, `k₂`
in the two media. -/
noncomputable def obliqueReflection (ρ₁ ρ₂ : ℝ) (k₁ k₂ : ℂ) : ℂ :=
  (ρ₂ * k₁ - ρ₁ * k₂) / (ρ₂ * k₁ + ρ₁ * k₂)

/-- **The waves at a surface for oblique incidence**: with `r = obliqueReflection` the pressures
`e^{ik₁z} + r e^{-ik₁z}` and `(1 + r) e^{ik₂z}` and the normal velocities `∂_z p/(iωρ)` are
continuous at `z = 0`. -/
theorem oblique_boundary {ρ₁ ρ₂ : ℝ} {k₁ k₂ : ℂ} (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (h : (ρ₂ : ℂ) * k₁ + ρ₁ * k₂ ≠ 0) :
    let r := obliqueReflection ρ₁ ρ₂ k₁ k₂
    let p₁ := fun z : ℝ => exp (I * k₁ * z) + r * exp (-(I * k₁ * z))
    let p₂ := fun z : ℝ => (1 + r) * exp (I * k₂ * z)
    p₁ 0 = p₂ 0 ∧ deriv p₁ 0 / ρ₁ = deriv p₂ 0 / ρ₂ := by
  intro r p₁ p₂
  have he : ∀ k : ℂ, HasDerivAt (fun z : ℝ => exp (I * k * z)) (I * k) 0 := fun k => by
    refine (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (I * k)).cexp).congr_deriv ?_
    simp
  have hm : HasDerivAt (fun z : ℝ => exp (-(I * k₁ * z))) (-(I * k₁)) 0 := by
    refine (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (I * k₁)).neg.cexp).congr_deriv ?_
    simp
  have h1 : HasDerivAt p₁ (I * k₁ + r * -(I * k₁)) 0 := (he k₁).add (hm.const_mul r)
  have h2 : HasDerivAt p₂ ((1 + r) * (I * k₂)) 0 := (he k₂).const_mul _
  refine ⟨by simp [p₁, p₂], ?_⟩
  rw [h1.deriv, h2.deriv, div_eq_div_iff (ofReal_ne_zero.2 hρ₁) (ofReal_ne_zero.2 hρ₂)]
  have e : r * (ρ₂ * k₁ + ρ₁ * k₂) = ρ₂ * k₁ - ρ₁ * k₂ := by
    simp only [r, obliqueReflection]
    rw [div_mul_cancel₀ _ h]
  linear_combination (-I) * e

/-- **The wave equation fixes the normal wave number**: `e^{i(κx + kz - ωt)}` solves it exactly if
`κ² + k² = (ω/c)²`, here as the equation of Helmholtz `∂_x²p + ∂_z²p = -(ω/c)²p`. -/
theorem helmholtz_plane_iff (κ k : ℂ) (ω c x z : ℝ) :
    deriv (deriv fun x : ℝ => exp (I * κ * x) * exp (I * k * z)) x
        + deriv (deriv fun z : ℝ => exp (I * κ * x) * exp (I * k * z)) z
      = -((ω / c : ℝ) : ℂ) ^ 2 * (exp (I * κ * x) * exp (I * k * z))
      ↔ κ ^ 2 + k ^ 2 = ((ω / c : ℝ) : ℂ) ^ 2 := by
  have he : ∀ (q : ℂ) (y : ℝ),
      HasDerivAt (fun y : ℝ => exp (I * q * y)) (I * q * exp (I * q * y)) y := fun q y => by
    refine (((hasDerivAt_id' y).ofReal_comp.const_mul (I * q)).cexp).congr_deriv ?_
    push_cast
    ring
  have h1 : deriv (deriv fun x : ℝ => exp (I * κ * x) * exp (I * k * z)) x
      = I * κ * (I * κ * exp (I * κ * x)) * exp (I * k * z) := by
    rw [show deriv (fun x : ℝ => exp (I * κ * x) * exp (I * k * z))
        = fun x : ℝ => I * κ * exp (I * κ * x) * exp (I * k * z) from
      funext fun y => ((he κ y).mul_const _).deriv]
    exact (((he κ x).const_mul _).mul_const _).deriv
  have h2 : deriv (deriv fun z : ℝ => exp (I * κ * x) * exp (I * k * z)) z
      = exp (I * κ * x) * (I * k * (I * k * exp (I * k * z))) := by
    rw [show deriv (fun z : ℝ => exp (I * κ * x) * exp (I * k * z))
        = fun z : ℝ => exp (I * κ * x) * (I * k * exp (I * k * z)) from
      funext fun y => ((he k y).const_mul _).deriv]
    exact (((he k z).const_mul _).const_mul _).deriv
  have hne : exp (I * κ * x) * exp (I * k * z) ≠ 0 :=
    mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  rw [h1, h2, show I * κ * (I * κ * exp (I * κ * x)) * exp (I * k * z)
      + exp (I * κ * x) * (I * k * (I * k * exp (I * k * z)))
      = -(κ ^ 2 + k ^ 2) * (exp (I * κ * x) * exp (I * k * z)) by
    linear_combination (κ ^ 2 + k ^ 2) * (exp (I * κ * x) * exp (I * k * z)) * I_sq,
    mul_left_inj' hne, neg_inj]

/-- **Total reflection**: if the wave behind the surface dies out, `k₂ = iq`, the reflected wave
has the same strength as the incident one. -/
theorem norm_obliqueReflection_eq_one {ρ₁ ρ₂ k₁ q : ℝ} (h1 : ρ₂ * k₁ ≠ 0) :
    ‖obliqueReflection ρ₁ ρ₂ k₁ (I * q)‖ = 1 := by
  set a := ρ₂ * k₁ with ha
  set b := ρ₁ * q with hb
  have e1 : (ρ₂ : ℂ) * k₁ - ρ₁ * (I * q) = conj ((a : ℂ) + b * I) := by
    simp only [ha, hb, map_add, map_mul, conj_ofReal, conj_I]
    push_cast
    ring
  have e2 : (ρ₂ : ℂ) * k₁ + ρ₁ * (I * q) = (a : ℂ) + b * I := by
    simp only [ha, hb]
    push_cast
    ring
  have hne : (a : ℂ) + b * I ≠ 0 := fun h => h1 (by simpa using congrArg re h)
  rw [obliqueReflection, e1, e2, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hne)]

/-- **Beyond the critical angle** (`sin θ₁ > c₁/c₂`) the wave number along the surface is too
large for the second medium: its normal wave number is imaginary, `k² = -q²` with `q ≠ 0`. -/
theorem oblique_total_reflection {ω c₁ c₂ θ : ℝ} (hω : ω ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : c₁ / c₂ < Real.sin θ) : (ω / c₂) ^ 2 < (ω * Real.sin θ / c₁) ^ 2 := by
  have h1 : 1 / c₂ < Real.sin θ / c₁ := by
    rw [lt_div_iff₀ hc₁, one_div_mul_eq_div]
    exact h
  have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have h3 := mul_lt_mul_of_pos_left h2 (pow_two_pos_of_ne_zero hω)
  calc (ω / c₂) ^ 2 = ω ^ 2 * (1 / c₂) ^ 2 := by ring
    _ < ω ^ 2 * (Real.sin θ / c₁) ^ 2 := h3
    _ = (ω * Real.sin θ / c₁) ^ 2 := by ring

end PhysicsMath.FluidDynamics.Sound
