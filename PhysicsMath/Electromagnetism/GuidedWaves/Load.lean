module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Electromagnetism.GuidedWaves.Line

/-!
# A line that ends in a resistance

A wave that runs along a line without losses into a resistance `R_L` at `z = 0` is reflected
with the factor `Γ = (R_L - Z)/(R_L + Z)`: nothing comes back from a matched end, `R_L = Z`.
For monochromatic waves a piece of line of length `ℓ` transforms the resistance into the input
impedance `Z (R_L cos kℓ - i Z sin kℓ)/(Z cos kℓ - i R_L sin kℓ)`, `k = ω√(LC)`; a quarter of a
wavelength transforms `R_L` into `Z²/R_L`.

## Physical assumptions
- **The equations of the line** (`Line.lean`) without losses.
- **The load** is a resistance: `V = R_L I` at the end `z = 0`, an input that describes the system.

Monochromatic quantities are `Re (v(z) e^{-iωt})`.

## Main definitions
- `IsPhasor L C ω v i`: the equations for the complex amplitudes

## Main results
- `IsLine.reflection`: the reflected wave
- `IsPhasor.isLine`: the amplitudes give solutions of the line
- `IsPhasor.eq_waves`: the general solution for the amplitudes
- `IsPhasor.input_impedance`, `IsPhasor.quarter_wave`

## References
- J. D. Jackson, *Classical Electrodynamics*, §8
-/

@[expose] public section

open PhysicsMath.Mathematics Complex

namespace PhysicsMath.Electromagnetism.GuidedWaves

variable {L C R_L ω : ℝ} {V I₀ : (Fin 2 → ℝ) → ℝ} {v i : ℝ → ℂ}

/-- **Reflection at a resistance**: every solution of the line with `V = R_L I` at `z = 0` is a
wave that runs to the end and `Γ = (R_L - Z)/(R_L + Z)` times the mirrored wave running back. -/
theorem IsLine.reflection (hL : 0 < L) (hC : 0 < C) (h : IsLine L C 0 0 V I₀)
    (hR : 0 ≤ R_L) (load : ∀ t, V ![t, 0] = R_L * I₀ ![t, 0]) :
    ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ ∀ x,
      V x = F (x 1 - speed L C * x 0)
          + (R_L - impedance L C) / (R_L + impedance L C) * F (-(x 1 + speed L C * x 0)) ∧
      I₀ x = (F (x 1 - speed L C * x 0)
          - (R_L - impedance L C) / (R_L + impedance L C) * F (-(x 1 + speed L C * x 0)))
          / impedance L C := by
  obtain ⟨F, B, hF, -, hV, hI⟩ := h.exists_waves hL hC
  have hZ := impedance_pos hL hC
  have hv := (speed_pos hL hC).ne'
  have key : ∀ u, B u = (R_L - impedance L C) / (R_L + impedance L C) * F (-u) := by
    intro u
    have l := load (u / speed L C)
    rw [hV, hI] at l
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, zero_add,
      mul_div_cancel₀ _ hv] at l
    have : R_L + impedance L C ≠ 0 := (add_pos_of_nonneg_of_pos hR hZ).ne'
    field_simp at l ⊢
    linear_combination l
  exact ⟨F, hF, fun x => ⟨by rw [hV, key], by rw [hI, key]⟩⟩

/-- The complex amplitudes `v(z)`, `i(z)` of voltage and current of the angular frequency `ω` on a
line without losses: `v' = iωL i` and `i' = iωC v`. -/
def IsPhasor (L C ω : ℝ) (v i : ℝ → ℂ) : Prop :=
  ∀ z, HasDerivAt v (I * ω * L * i z) z ∧ HasDerivAt i (I * ω * C * v z) z

private theorem partialDeriv_re_phasor {f : ℝ → ℂ} {f' : ℂ} (ω : ℝ) {x : Fin 2 → ℝ}
    (hf : HasDerivAt f f' (x 1)) :
    DifferentiableAt ℝ (fun y => (f (y 1) * cexp (-(I * ω * y 0))).re) x ∧
    partialDeriv 0 (fun y => (f (y 1) * cexp (-(I * ω * y 0))).re) x
      = (-(I * ω) * f (x 1) * cexp (-(I * ω * x 0))).re ∧
    partialDeriv 1 (fun y => (f (y 1) * cexp (-(I * ω * y 0))).re) x
      = (f' * cexp (-(I * ω * x 0))).re := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have hf1 := hf.hasFDerivAt.comp x h1
  have he := ((ofRealCLM.hasFDerivAt.comp x h0).const_mul (I * ω)).neg.cexp
  have h : HasFDerivAt (fun y : Fin 2 → ℝ => (f (y 1) * cexp (-(I * ω * y 0))).re) _ x :=
    reCLM.hasFDerivAt.comp x (hf1.mul he)
  refine ⟨h.differentiableAt, ?_, ?_⟩
  all_goals
    rw [partialDeriv, h.fderiv]
    simp [mul_re, mul_im]
    ring

/-- **The amplitudes give solutions of the line**: `V = Re (v e^{-iωt})`, `I = Re (i e^{-iωt})`. -/
theorem IsPhasor.isLine (h : IsPhasor L C ω v i) :
    IsLine L C 0 0 (fun x => (v (x 1) * cexp (-(I * ω * x 0))).re)
      (fun x => (i (x 1) * cexp (-(I * ω * x 0))).re) := by
  have dv := fun x : Fin 2 → ℝ => partialDeriv_re_phasor ω (x := x) (h (x 1)).1
  have di := fun x : Fin 2 → ℝ => partialDeriv_re_phasor ω (x := x) (h (x 1)).2
  refine ⟨fun x => (dv x).1, fun x => (di x).1, fun x => ?_, fun x => ?_⟩
  · rw [(dv x).2.2, (di x).2.1]
    simp [mul_re, mul_im]
    ring
  · rw [(di x).2.2, (dv x).2.1]
    simp [mul_re, mul_im]
    ring

/-- The wave number `k = ω√(LC)`. -/
noncomputable def lineWavenumber (L C ω : ℝ) : ℝ := ω * √(L * C)

private theorem eq_mul_cexp_of_hasDerivAt {f : ℝ → ℂ} {c : ℂ}
    (hf : ∀ z, HasDerivAt f (c * f z) z) (z : ℝ) : f z = f 0 * cexp (c * z) := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => f z * cexp (-(c * z))) 0 z := fun z => by
    have he := (((hasDerivAt_id z).ofReal_comp).const_mul c).neg.cexp
    refine ((hf z).mul he).congr_deriv ?_
    simp only [id, Pi.neg_apply]
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv)
    z 0
  simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **The general solution for the amplitudes**: `v = a e^{ikz} + b e^{-ikz}` and
`Z i = a e^{ikz} - b e^{-ikz}`. -/
theorem IsPhasor.eq_waves (hL : 0 < L) (hC : 0 < C) (h : IsPhasor L C ω v i) (z : ℝ) :
    v z = (v 0 + impedance L C * i 0) / 2 * cexp (I * lineWavenumber L C ω * z)
        + (v 0 - impedance L C * i 0) / 2 * cexp (-(I * lineWavenumber L C ω * z)) ∧
    impedance L C * i z = (v 0 + impedance L C * i 0) / 2 * cexp (I * lineWavenumber L C ω * z)
        - (v 0 - impedance L C * i 0) / 2 * cexp (-(I * lineWavenumber L C ω * z)) := by
  set Z := impedance L C with hZ
  set k := lineWavenumber L C ω with hk
  have hs : ω * L = k * Z ∧ k = ω * C * Z := by
    have hLs := Real.mul_self_sqrt hL.le
    have hCs := Real.mul_self_sqrt hC.le
    have hC0 := (Real.sqrt_pos.2 hC).ne'
    rw [hk, hZ, lineWavenumber, impedance, Real.sqrt_mul hL.le, Real.sqrt_div hL.le]
    constructor
    · field_simp
      linear_combination -(ω : ℝ) * hLs
    · field_simp
      linear_combination (ω : ℝ) * hCs
  have e1 : (ω : ℂ) * L = k * Z := by exact_mod_cast hs.1
  have e2 : (k : ℂ) = ω * C * Z := by exact_mod_cast hs.2
  have a := eq_mul_cexp_of_hasDerivAt (f := fun z => v z + Z * i z) (c := I * k)
    (fun z => ((h z).1.add ((h z).2.const_mul (Z : ℂ))).congr_deriv (by
      linear_combination I * i z * e1 - I * v z * e2)) z
  have b := eq_mul_cexp_of_hasDerivAt (f := fun z => v z - Z * i z) (c := -(I * k))
    (fun z => ((h z).1.sub ((h z).2.const_mul (Z : ℂ))).congr_deriv (by
      linear_combination I * i z * e1 + I * v z * e2)) z
  rw [neg_mul] at b
  constructor
  · linear_combination a / 2 + b / 2
  · linear_combination a / 2 - b / 2

/-- The fields at the distance `ℓ` before a load `v(0) = R_L i(0)`. -/
theorem IsPhasor.before_load (hL : 0 < L) (hC : 0 < C) (h : IsPhasor L C ω v i)
    (load : v 0 = R_L * i 0) (ℓ : ℝ) :
    v (-ℓ) = i 0 * (R_L * Real.cos (lineWavenumber L C ω * ℓ)
        - I * impedance L C * Real.sin (lineWavenumber L C ω * ℓ)) ∧
    impedance L C * i (-ℓ) = i 0 * (impedance L C * Real.cos (lineWavenumber L C ω * ℓ)
        - I * R_L * Real.sin (lineWavenumber L C ω * ℓ)) := by
  have w := h.eq_waves hL hC (-ℓ)
  set k := lineWavenumber L C ω
  have e1 : cexp (I * k * (-ℓ : ℝ)) = Real.cos (k * ℓ) - I * Real.sin (k * ℓ) := by
    rw [show I * k * (-ℓ : ℝ) = ((-(k * ℓ) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]
    ring
  have e2 : cexp (-(I * k * (-ℓ : ℝ))) = Real.cos (k * ℓ) + I * Real.sin (k * ℓ) := by
    rw [show -(I * k * (-ℓ : ℝ)) = ((k * ℓ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin]
    ring
  rw [e1, e2, load] at w
  exact ⟨w.1.trans (by ring), w.2.trans (by ring)⟩

/-- **Input impedance** of a piece of line of length `ℓ` that ends in the resistance `R_L`:
`v (Z cos kℓ - i R_L sin kℓ) = Z (R_L cos kℓ - i Z sin kℓ) i` at its beginning. -/
theorem IsPhasor.input_impedance (hL : 0 < L) (hC : 0 < C) (h : IsPhasor L C ω v i)
    (load : v 0 = R_L * i 0) (ℓ : ℝ) :
    v (-ℓ) * (impedance L C * Real.cos (lineWavenumber L C ω * ℓ)
        - I * R_L * Real.sin (lineWavenumber L C ω * ℓ))
      = impedance L C * (R_L * Real.cos (lineWavenumber L C ω * ℓ)
        - I * impedance L C * Real.sin (lineWavenumber L C ω * ℓ)) * i (-ℓ) := by
  obtain ⟨h1, h2⟩ := h.before_load hL hC load ℓ
  linear_combination (impedance L C * Real.cos (lineWavenumber L C ω * ℓ)
      - I * R_L * Real.sin (lineWavenumber L C ω * ℓ)) * h1
    - (R_L * Real.cos (lineWavenumber L C ω * ℓ)
      - I * impedance L C * Real.sin (lineWavenumber L C ω * ℓ)) * h2

/-- **The quarter wave transformer**: at the distance `kℓ = π/2` before the load the input
impedance is `Z²/R_L`. -/
theorem IsPhasor.quarter_wave (hL : 0 < L) (hC : 0 < C) (h : IsPhasor L C ω v i)
    (load : v 0 = R_L * i 0) (hR : R_L ≠ 0) (hi : i 0 ≠ 0) {ℓ : ℝ}
    (hℓ : lineWavenumber L C ω * ℓ = Real.pi / 2) :
    v (-ℓ) / i (-ℓ) = impedance L C ^ 2 / R_L := by
  obtain ⟨h1, h2⟩ := h.before_load hL hC load ℓ
  rw [hℓ, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1 h2
  simp only [ofReal_zero, mul_zero, zero_sub, ofReal_one, mul_one] at h1 h2
  have hZ : (impedance L C : ℂ) ≠ 0 := ofReal_ne_zero.2 (impedance_pos hL hC).ne'
  have hR' : (R_L : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
  have h3 : i (-ℓ) = -(i 0 * I * R_L) / impedance L C := by
    rw [eq_div_iff hZ]
    linear_combination h2
  rw [h1, h3]
  field_simp

end PhysicsMath.Electromagnetism.GuidedWaves
