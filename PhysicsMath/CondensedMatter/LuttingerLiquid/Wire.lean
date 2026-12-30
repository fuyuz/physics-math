module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The conductance of a wire of a Luttinger liquid

The phase field of a Luttinger liquid with position dependent `u(x)`, `K(x)` obeys
`∂ₓ((u/K) ∂ₓφ) = (1/(uK)) ∂_t²φ`; the particle current is `∂_tφ/π`. A voltage step `V` at one point
of an infinite homogeneous wire drives, at low frequency, the current `K V/2π`: the conductance is
`K e²/h` (units `e = ħ = 1`). If the wire of length `d` lies between leads with `K = 1`, `u = 1`, a
wave of frequency `ω` passes it with the amplitude
`1/(cos(ωd/u) - (i/2)(K + 1/K) sin(ωd/u))`, which tends to `1` for `ω → 0`: **at low frequency the
conductance is `e²/h`, whatever the interaction in the wire** (Maslov and Stone; Safi and Schulz).

## Physical assumptions
- The Hamiltonian density `(1/2π)[uK (πΠ)² + (u/K)(∂ₓφ)²]` of the phase field with the canonical
  momentum `Π` (an input; it is the long wavelength form of the liquid of `Liquid.lean`).
- The particle current is `∂_tφ/π` (the density is `-∂ₓφ/π`), with the time dependence `e^{-iωt}`;
  a voltage source drives waves which leave it: inputs.
- A wire between leads is described by `u(x)`, `K(x)` which jump at its ends, without any
  backscattering there: an input (an approximation).
- The **conditions at a jump**: `φ` and `(u/K) ∂ₓφ` are continuous (and jump by the applied voltage
  at a source), as the equation requires for a solution across the jump.

## Main results
- `phase_wave_equation`: Hamilton's equations give the wave equation
- `isSourceWave_iff`, `tendsto_current_sourceWave`: the infinite wire conducts `K e²/h`
- `isWireWave_iff`, `exists_isWireWave`: the scattering at the wire between leads
- `tendsto_transmission`, `tendsto_current_wire`: the conductance `e²/h`

## Not covered
The linear response theory (Kubo's formula) which turns the voltage into the source term; finite
temperature; impurities (see `Impurity.lean`).

## References
- D. L. Maslov, M. Stone, *Landauer conductance of Luttinger liquids with leads*, Phys. Rev. B
  **52**, R5539 (1995)
- I. Safi, H. J. Schulz, *Transport in an inhomogeneous interacting one-dimensional system*,
  Phys. Rev. B **52**, R17040 (1995)
- C. L. Kane, M. P. A. Fisher, *Transport in a one-channel Luttinger liquid*, Phys. Rev. Lett.
  **68**, 1220 (1992)
-/

@[expose] public section

open Complex Filter
open scoped Topology Real

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {K u d ω V : ℝ} {R a b T A B : ℂ}

/-- **The wave equation of the phase field**: from Hamilton's equations `∂_tφ = uKπΠ` and
`∂_tΠ = ∂ₓ((u/K)∂ₓφ)/π` with position dependent `u`, `K` follows
`∂ₓ((u/K)∂ₓφ) = (1/(uK)) ∂_t²φ`. Here `φ t x`, and `F t x` is the derivative of `(u/K)∂ₓφ`. -/
theorem phase_wave_equation {u K : ℝ → ℝ} {φ P F : ℝ → ℝ → ℝ} {t x : ℝ} (hu : u x ≠ 0)
    (hK : K x ≠ 0) (hφ : ∀ s, HasDerivAt (fun s => φ s x) (u x * K x * π * P s x) s)
    (hP : HasDerivAt (fun s => P s x) (F t x / π) t) :
    F t x = 1 / (u x * K x) * deriv (deriv fun s => φ s x) t := by
  have h : deriv (fun s => φ s x) = fun s => u x * K x * π * P s x :=
    funext fun s => (hφ s).deriv
  rw [h, (hP.const_mul _).deriv]
  have := Real.pi_ne_zero
  field_simp

/-- A plane wave `z e^{iκx}`. -/
noncomputable def planeWave (z : ℂ) (κ x : ℝ) : ℂ := z * exp (I * (κ * x : ℝ))

theorem hasDerivAt_planeWave (z : ℂ) (κ x : ℝ) :
    HasDerivAt (planeWave z κ) (I * κ * planeWave z κ x) x := by
  have h : HasDerivAt (fun y : ℝ => I * (κ * y : ℝ)) (I * κ) x := by
    simpa using (((hasDerivAt_id x).const_mul κ).ofReal_comp).const_mul I
  refine (h.cexp.const_mul z).congr_deriv ?_
  rw [planeWave]
  ring

theorem deriv_planeWave (z : ℂ) (κ : ℝ) :
    deriv (planeWave z κ) = planeWave (I * κ * z) κ := by
  funext x
  rw [(hasDerivAt_planeWave z κ x).deriv, planeWave, planeWave]
  ring

/-- A wave with the wave number `±ω/u` solves the equation of the frequency `ω`,
`(u/K) f'' = -(ω²/(uK)) f`. -/
theorem planeWave_helmholtz (hu : u ≠ 0) (K : ℝ) (z : ℂ) {κ : ℝ} (hκ : κ ^ 2 = (ω / u) ^ 2)
    (x : ℝ) :
    ((u / K : ℝ) : ℂ) * deriv (deriv (planeWave z κ)) x
      = -((ω ^ 2 / (u * K) : ℝ) : ℂ) * planeWave z κ x := by
  have h : (u / K) * κ ^ 2 = ω ^ 2 / (u * K) := by
    rw [hκ]
    field_simp
  rw [deriv_planeWave, deriv_planeWave, ← h]
  simp only [planeWave]
  push_cast
  linear_combination ((u : ℂ) / K) * (κ : ℂ) ^ 2 * z * exp (I * (κ * x)) * I_mul_I

/-! ### The infinite wire -/

/-- A wave of frequency `ω` driven by a voltage step `V` at `x = 0` which leaves it on both sides:
`B e^{-iωx/u}` to the left and `A e^{iωx/u}` to the right, continuous, and with
`-(u/K)[∂ₓφ] = V` at the source. -/
structure IsSourceWave (K u ω V : ℝ) (A B : ℂ) : Prop where
  /-- `φ` is continuous. -/
  continuous : planeWave B (-(ω / u)) 0 = planeWave A (ω / u) 0
  /-- The jump of `(u/K)∂ₓφ` is the applied voltage. -/
  jump : -((u / K : ℝ) : ℂ)
    * (deriv (planeWave A (ω / u)) 0 - deriv (planeWave B (-(ω / u))) 0) = V

/-- The driven wave is `φ = (iKV/2ω) e^{iω|x|/u}`. -/
theorem isSourceWave_iff (hK : K ≠ 0) (hu : u ≠ 0) (hω : ω ≠ 0) :
    IsSourceWave K u ω V A B ↔ A = I * K * V / (2 * ω) ∧ B = I * K * V / (2 * ω) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have e0 : ∀ (z : ℂ) (κ : ℝ), planeWave z κ 0 = z := fun z κ => by
    simp [planeWave]
  have key : ∀ z : ℂ, -((u / K : ℝ) : ℂ)
      * (I * ((ω / u : ℝ) : ℂ) * z - I * ((-(ω / u) : ℝ) : ℂ) * z) = V
      ↔ z = I * K * V / (2 * ω) := by
    intro z
    have e : -((u / K : ℝ) : ℂ) * (I * ((ω / u : ℝ) : ℂ) * z - I * ((-(ω / u) : ℝ) : ℂ) * z)
        = -(2 * I * ω / K) * z := by
      push_cast
      field_simp
      ring
    have h0 : -(2 * I * ω / K) ≠ 0 := by
      simp [hK', hω']
    have hz : -(2 * I * ω / K) * (I * K * V / (2 * ω)) = V := by
      field_simp
      linear_combination (-(V : ℂ)) * I_mul_I
    rw [e]
    exact ⟨fun h => mul_left_cancel₀ h0 (h.trans hz.symm), fun h => h ▸ hz⟩
  constructor
  · rintro ⟨hc, hj⟩
    rw [e0, e0] at hc
    subst hc
    rw [deriv_planeWave, deriv_planeWave, e0, e0, key] at hj
    exact ⟨hj, hj⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by rw [e0, e0], ?_⟩
    rw [deriv_planeWave, deriv_planeWave, e0, e0, key]

/-- **The infinite wire has the conductance `K e²/h`**: the amplitude of the current `∂_tφ/π`,
that is `-iω φ/π`, tends to `K V/2π` for `ω → 0` at every point to the right of the source. -/
theorem tendsto_current_sourceWave (K u V x : ℝ) :
    Tendsto (fun ω : ℝ => -(I * ω) / π * planeWave (I * K * V / (2 * ω)) (ω / u) x)
      (𝓝[≠] 0) (𝓝 (K * V / (2 * π) : ℝ)) := by
  have h : Tendsto (fun ω : ℝ => ((K * V / (2 * π) : ℝ) : ℂ) * exp (I * (ω / u * x : ℝ)))
      (𝓝[≠] 0) (𝓝 (((K * V / (2 * π) : ℝ) : ℂ) * exp (I * ((0 : ℝ) / u * x : ℝ)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [zero_div, zero_mul, ofReal_zero, mul_zero, exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [planeWave]
  push_cast
  field_simp
  linear_combination (K : ℂ) * V * I_mul_I

/-! ### The wire between two leads -/

/-- A wave of frequency `ω` coming from the left with amplitude `1`, on a wire of length `d` with
the constants `u`, `K` between leads with `u = K = 1`: `e^{iωx} + R e^{-iωx}` for `x < 0`,
`a e^{iωx/u} + b e^{-iωx/u}` inside, `T e^{iω(x-d)}` for `x > d`, with `φ` and `(u/K)∂ₓφ`
continuous at both ends. -/
structure IsWireWave (K u d ω : ℝ) (R a b T : ℂ) : Prop where
  /-- `φ` is continuous at `x = 0`. -/
  left : planeWave 1 ω 0 + planeWave R (-ω) 0 = planeWave a (ω / u) 0 + planeWave b (-(ω / u)) 0
  /-- `(u/K)∂ₓφ` is continuous at `x = 0`. -/
  left_deriv : deriv (planeWave 1 ω) 0 + deriv (planeWave R (-ω)) 0
    = ((u / K : ℝ) : ℂ) * (deriv (planeWave a (ω / u)) 0 + deriv (planeWave b (-(ω / u))) 0)
  /-- `φ` is continuous at `x = d`. -/
  right : planeWave a (ω / u) d + planeWave b (-(ω / u)) d = planeWave T ω (d - d)
  /-- `(u/K)∂ₓφ` is continuous at `x = d`. -/
  right_deriv : ((u / K : ℝ) : ℂ)
      * (deriv (planeWave a (ω / u)) d + deriv (planeWave b (-(ω / u))) d)
    = deriv (planeWave T ω) (d - d)

/-- The transmission amplitude `1/(cos(ωd/u) - (i/2)(K + 1/K) sin(ωd/u))`. -/
noncomputable def wireTransmission (K u d ω : ℝ) : ℂ :=
  (Real.cos (ω * d / u) - I / 2 * (K + K⁻¹ : ℝ) * Real.sin (ω * d / u))⁻¹

/-- The denominator of the transmission amplitude does not vanish. -/
theorem wireTransmission_denom_ne_zero (hK : K ≠ 0) (u d ω : ℝ) :
    (Real.cos (ω * d / u) - I / 2 * (K + K⁻¹ : ℝ) * Real.sin (ω * d / u) : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg re h
  have him := congrArg im h
  simp only [sub_re, sub_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im, I_re, I_im, ofReal_re,
    ofReal_im, zero_re, zero_im] at hre him
  have hc : Real.cos (ω * d / u) = 0 := by linear_combination hre
  have hKK : K + K⁻¹ ≠ 0 := by
    have : K + K⁻¹ = (K ^ 2 + 1) / K := by
      field_simp
    rw [this]
    exact div_ne_zero (by positivity) hK
  have hs : Real.sin (ω * d / u) = 0 := by
    have : (K + K⁻¹) * Real.sin (ω * d / u) = 0 := by linear_combination (-2 : ℝ) * him
    exact (mul_eq_zero.1 this).resolve_left hKK
  have h1 := Real.sin_sq_add_cos_sq (ω * d / u)
  rw [hs, hc] at h1
  norm_num at h1

/-- The four conditions in terms of the amplitudes, with `E = e^{iωd/u}`. -/
private theorem isWireWave_iff_amplitudes (hK : K ≠ 0) (hu : u ≠ 0) (hω : ω ≠ 0) :
    IsWireWave K u d ω R a b T ↔
      1 + R = a + b ∧ (K : ℂ) * (1 - R) = a - b
        ∧ a * exp (I * (ω / u * d : ℝ)) + b * (exp (I * (ω / u * d : ℝ)))⁻¹ = T
        ∧ a * exp (I * (ω / u * d : ℝ)) - b * (exp (I * (ω / u * d : ℝ)))⁻¹ = K * T := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu
  have hω' : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hω)
  have e0 : ∀ (z : ℂ) (κ : ℝ), planeWave z κ 0 = z := fun z κ => by
    simp [planeWave]
  have en : exp (I * (-(ω / u) * d : ℝ)) = (exp (I * (ω / u * d : ℝ)))⁻¹ := by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  have l : (I * (ω : ℂ) * 1 + I * ((-ω : ℝ) : ℂ) * R
        = ((u / K : ℝ) : ℂ) * (I * ((ω / u : ℝ) : ℂ) * a + I * ((-(ω / u) : ℝ) : ℂ) * b))
      ↔ (K : ℂ) * (1 - R) = a - b := by
    have e1 : I * (ω : ℂ) * 1 + I * ((-ω : ℝ) : ℂ) * R = I * ω * (1 - R) := by
      push_cast
      ring
    have e2 : ((u / K : ℝ) : ℂ) * (I * ((ω / u : ℝ) : ℂ) * a + I * ((-(ω / u) : ℝ) : ℂ) * b)
        = I * ω * ((a - b) / K) := by
      push_cast
      field_simp
      ring
    rw [e1, e2, mul_right_inj' hω', eq_div_iff hK', mul_comm (1 - R)]
  have r : ∀ X Y : ℂ, (((u / K : ℝ) : ℂ)
        * (I * ((ω / u : ℝ) : ℂ) * (a * X) + I * ((-(ω / u) : ℝ) : ℂ) * (b * Y)) = I * ω * T)
      ↔ a * X - b * Y = K * T := by
    intro X Y
    have e2 : ((u / K : ℝ) : ℂ)
        * (I * ((ω / u : ℝ) : ℂ) * (a * X) + I * ((-(ω / u) : ℝ) : ℂ) * (b * Y))
        = I * ω * ((a * X - b * Y) / K) := by
      push_cast
      field_simp
      ring
    rw [e2, mul_right_inj' hω', div_eq_iff hK', mul_comm T]
  have hd : ∀ (z : ℂ) (κ x : ℝ), deriv (planeWave z κ) x = I * κ * (z * exp (I * (κ * x : ℝ))) :=
    fun z κ x => (hasDerivAt_planeWave z κ x).deriv
  have pw : ∀ (z : ℂ) (κ x : ℝ), planeWave z κ x = z * exp (I * (κ * x : ℝ)) := fun _ _ _ => rfl
  have z0 : exp (I * (0 : ℂ)) = 1 := by rw [mul_zero, Complex.exp_zero]
  have hrd : ((u / K : ℝ) : ℂ)
        * (deriv (planeWave a (ω / u)) d + deriv (planeWave b (-(ω / u))) d)
        = deriv (planeWave T ω) (d - d)
      ↔ a * exp (I * (ω / u * d : ℝ)) - b * (exp (I * (ω / u * d : ℝ)))⁻¹ = K * T := by
    rw [hd, hd, hd, en, sub_self, mul_zero, ofReal_zero, z0, mul_one]
    exact r _ _
  have hld : deriv (planeWave 1 ω) 0 + deriv (planeWave R (-ω)) 0
        = ((u / K : ℝ) : ℂ) * (deriv (planeWave a (ω / u)) 0 + deriv (planeWave b (-(ω / u))) 0)
      ↔ (K : ℂ) * (1 - R) = a - b := by
    rw [hd, hd, hd, hd]
    simp only [mul_zero, ofReal_zero, Complex.exp_zero, mul_one]
    rw [← l, mul_one]
  have hr : planeWave a (ω / u) d + planeWave b (-(ω / u)) d = planeWave T ω (d - d)
      ↔ a * exp (I * (ω / u * d : ℝ)) + b * (exp (I * (ω / u * d : ℝ)))⁻¹ = T := by
    rw [pw, pw, pw, en, sub_self, mul_zero, ofReal_zero, z0, mul_one]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [e0, e0, e0, e0] at h1
    exact ⟨h1, hld.1 h2, hr.1 h3, hrd.1 h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by rwa [e0, e0, e0, e0], hld.2 h2, hr.2 h3, hrd.2 h4⟩

private theorem transmission_denom (hK : K ≠ 0) (u d ω : ℝ) :
    ((1 + K : ℂ) ^ 2 * (exp (I * (ω / u * d : ℝ)))⁻¹
        - (1 - K) ^ 2 * exp (I * (ω / u * d : ℝ))) * wireTransmission K u d ω = 4 * K := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK
  have hD := wireTransmission_denom_ne_zero hK u d ω
  have hE : exp (I * (ω / u * d : ℝ))
      = Real.cos (ω * d / u) + Real.sin (ω * d / u) * I := by
    rw [mul_comm I, exp_mul_I, ofReal_cos, ofReal_sin]
    congr 2 <;> push_cast <;> ring_nf
  have hEi : (exp (I * (ω / u * d : ℝ)))⁻¹
      = Real.cos (ω * d / u) - Real.sin (ω * d / u) * I := by
    refine inv_eq_of_mul_eq_one_right ?_
    have h1 : (Real.cos (ω * d / u) : ℂ) ^ 2 + (Real.sin (ω * d / u) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (ω * d / u)
    rw [hE]
    linear_combination h1 - (Real.sin (ω * d / u) : ℂ) ^ 2 * I_mul_I
  rw [wireTransmission, mul_inv_eq_iff_eq_mul₀ hD, hE, ← hE, hEi, hE]
  push_cast
  field_simp
  ring

/-- **The scattering at the wire**: the conditions determine `T` (and `a`, `b`, `R`). -/
theorem isWireWave_iff (hK : 0 < K) (hu : u ≠ 0) (hω : ω ≠ 0) :
    IsWireWave K u d ω R a b T ↔
      T = wireTransmission K u d ω
        ∧ a = (1 + K) / 2 * T * (exp (I * (ω / u * d : ℝ)))⁻¹
        ∧ b = (1 - K) / 2 * T * exp (I * (ω / u * d : ℝ))
        ∧ R = a + b - 1 := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK.ne'
  have hD := transmission_denom hK.ne' u d ω
  rw [isWireWave_iff_amplitudes hK.ne' hu hω]
  set E := exp (I * (ω / u * d : ℝ)) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hbr : (1 + K : ℂ) ^ 2 * E⁻¹ - (1 - K) ^ 2 * E ≠ 0 := fun h => by
    rw [h, zero_mul] at hD
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hK' hD.symm
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have ha : a = (1 + K) / 2 * T * E⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hE0).2 (by linear_combination (h3 + h4) / 2)
    have hb : b = (1 - K) / 2 * T * E :=
      (mul_inv_eq_iff_eq_mul₀ hE0).1 (by linear_combination (h3 - h4) / 2)
    have hR : R = a + b - 1 := by linear_combination h1
    refine ⟨?_, ha, hb, hR⟩
    have h5 : ((1 + K : ℂ) ^ 2 * E⁻¹ - (1 - K) ^ 2 * E) * T = 4 * K := by
      rw [hR, ha, hb] at h2
      linear_combination (-2 : ℂ) * h2
    exact mul_left_cancel₀ hbr (h5.trans hD.symm)
  · rintro ⟨hT, ha, hb, hR⟩
    rw [← hT] at hD
    refine ⟨by rw [hR]; ring, ?_, ?_, ?_⟩
    · rw [hR, ha, hb]
      linear_combination (-1 / 2 : ℂ) * hD
    · rw [ha, hb]
      field_simp
      ring
    · rw [ha, hb]
      field_simp
      ring

/-- The scattering solution exists. -/
theorem exists_isWireWave (hK : 0 < K) (hu : u ≠ 0) (hω : ω ≠ 0) (d : ℝ) :
    ∃ R a b, IsWireWave K u d ω R a b (wireTransmission K u d ω) :=
  ⟨_, _, _, (isWireWave_iff hK hu hω).2 ⟨rfl, rfl, rfl, rfl⟩⟩

/-- **At low frequency the wire is transparent**: `T → 1` for `ω → 0`. -/
theorem tendsto_transmission (K u d : ℝ) :
    Tendsto (wireTransmission K u d) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (wireTransmission K u d) 0 := by
    refine ContinuousAt.inv₀ (by fun_prop) ?_
    simp
  have e : wireTransmission K u d 0 = 1 := by simp [wireTransmission]
  exact e ▸ h.tendsto

/-- **The conductance between leads is `e²/h`.** A voltage step `V` at `x₀ < 0` in the left lead
sends the wave `(iV/2ω) e^{iω(x - x₀)}` towards the wire (`isSourceWave_iff` with `K = 1`); the
wave behind the wire is this amplitude times `T`, and the current `-iωφ/π` there tends to `V/2π`,
independently of `K`, `u`, `d`. -/
theorem tendsto_current_wire (K u d V x₀ x : ℝ) :
    Tendsto (fun ω : ℝ => -(I * ω) / π
        * planeWave (planeWave (I * V / (2 * ω)) ω (-x₀) * wireTransmission K u d ω) ω (x - d))
      (𝓝[≠] 0) (𝓝 (V / (2 * π) : ℝ)) := by
  have h : Tendsto (fun ω : ℝ => ((V / (2 * π) : ℝ) : ℂ) * exp (I * (ω * -x₀ : ℝ))
        * wireTransmission K u d ω * exp (I * (ω * (x - d) : ℝ)))
      (𝓝[≠] 0) (𝓝 (((V / (2 * π) : ℝ) : ℂ) * exp (I * ((0 : ℝ) * -x₀ : ℝ)) * 1
        * exp (I * ((0 : ℝ) * (x - d) : ℝ)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (((Continuous.tendsto (by fun_prop) 0).mul (tendsto_transmission K u d)).mul
      (Continuous.tendsto (by fun_prop) 0))
  rw [zero_mul, zero_mul, ofReal_zero, mul_zero, exp_zero, mul_one, mul_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((V / (2 * π) : ℝ) : ℂ) = -(I * ω) / π * (I * V / (2 * ω)) := by
    push_cast
    field_simp
    linear_combination (V : ℂ) * I_mul_I
  rw [e]
  simp only [planeWave]
  ring

end PhysicsMath.CondensedMatter.LuttingerLiquid
