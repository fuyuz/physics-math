module

public import PhysicsMath.Mathematics.LosslessMatrix
public import PhysicsMath.Optics.Interfaces.Energy
public import PhysicsMath.Optics.Layers.Basic

/-!
# Reflection and transmission by a stack of layers

A wave of amplitude `a` comes from the half space below the stack. Above it there is only the
outgoing wave. With the transfer matrix `m` of the stack and the admittances `Y₀` below and
`Y_s` above, the reflected and transmitted amplitudes are `r a` and `t a` with
`r = (Y₀ (m₁₁ + m₁₂ Y_s) - (m₂₁ + m₂₂ Y_s))/D`, `t = 2 Y₀/D`,
`D = Y₀ (m₁₁ + m₁₂ Y_s) + (m₂₁ + m₂₂ Y_s)`. The transmission amplitude is referred to the upper
surface of the stack.

## Physical assumptions
- Those of `Basic.lean`.
- Nothing comes in from the half space above the stack.
- For energy conservation and `D ≠ 0`, both half spaces carry propagating waves (`p > 0`) and
  `ω > 0`. The media of the model are transparent, so no layer absorbs.

## Main results
- `joins_iff_reflection`: **the formulas for `r` and `t`**
- `flux_bottom_eq_flux_top`: the energy flux through both surfaces of a stack is the same
- `normSq_reflection_add_transmission`: `|r|² + (Y_s/Y₀) |t|² = 1`

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix ComplexConjugate

namespace PhysicsMath.Optics.Layers

variable {ω q : ℝ}

/-- The region carries waves that propagate away from the layers: `p` is real and positive. -/
structure Region.Propagating (R : Region ω q) : Prop where
  /-- `p` is real. -/
  im_eq_zero : R.p.im = 0
  /-- `p` is positive. -/
  re_pos : 0 < R.p.re

theorem Region.Propagating.p_eq {R : Region ω q} (h : R.Propagating) : R.p = R.p.re :=
  Complex.ext rfl (by simp [h.im_eq_zero])

/-- The admittance of a propagating region is real and positive. -/
theorem admittance_propagating (hω : 0 < ω) (σ : Polarization) {R : Region ω q}
    (h : R.Propagating) : ∃ y : ℝ, 0 < y ∧ admittance σ R = y := by
  cases σ
  · refine ⟨R.p.re / (ω * R.M.μ), div_pos h.re_pos (mul_pos hω R.M.μ_pos), ?_⟩
    rw [admittance, ofReal_div, ofReal_mul, ← h.p_eq]
  · refine ⟨R.p.re / (ω * R.M.ε), div_pos h.re_pos (mul_pos hω R.M.ε_pos), ?_⟩
    rw [admittance, ofReal_div, ofReal_mul, ← h.p_eq]

/-! ### The stack is lossless -/

theorem isLossless_layerMatrix (hω : ω ≠ 0) (σ : Polarization) (L : Layer ω q) :
    IsLossless (layerMatrix σ L) := by
  -- `p²` is real, so `p` is real or imaginary.
  have hp : conj L.p = L.p ∨ conj L.p = -L.p := by
    have h : conj (L.p ^ 2) = L.p ^ 2 := by
      rw [eq_sub_of_add_eq' L.dispersion]
      simp
    rw [map_pow] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h
  have hφ : conj (L.p * L.d) = conj L.p * L.d := by rw [map_mul, conj_ofReal]
  have hY : ∃ w : ℝ, admittance σ L.toRegion = L.p / w := by
    cases σ
    · exact ⟨ω * L.M.μ, by rw [admittance, ofReal_mul]⟩
    · exact ⟨ω * L.M.ε, by rw [admittance, ofReal_mul]⟩
  obtain ⟨w, hw⟩ := hY
  have hcos : conj (cos (L.p * L.d)) = cos (L.p * L.d) := by
    rw [← cos_conj, hφ]
    rcases hp with h | h <;> simp [h, cos_neg]
  have hdiv : conj (sin (L.p * L.d) / admittance σ L.toRegion)
      = sin (L.p * L.d) / admittance σ L.toRegion := by
    rw [map_div₀, ← sin_conj, hφ, hw, map_div₀, conj_ofReal]
    rcases hp with h | h <;> simp [h, sin_neg, neg_div, div_neg]
  have hmul : conj (admittance σ L.toRegion * sin (L.p * L.d))
      = admittance σ L.toRegion * sin (L.p * L.d) := by
    rw [map_mul, ← sin_conj, hφ, hw, map_div₀, conj_ofReal]
    rcases hp with h | h <;> simp [h, sin_neg, neg_div]
  have him : ∀ z : ℂ, conj z = z → z.im = 0 := fun z h => conj_eq_iff_im.1 h
  have hre : ∀ z : ℂ, conj z = z → (-(I * z)).re = 0 := fun z h => by simp [him z h]
  have h01 : layerMatrix σ L 0 1 = -(I * (sin (L.p * L.d) / admittance σ L.toRegion)) := by
    simp [layerMatrix, transferMatrix, mul_div_assoc]
  have h10 : layerMatrix σ L 1 0 = -(I * (admittance σ L.toRegion * sin (L.p * L.d))) := by
    simp [layerMatrix, transferMatrix, mul_assoc]
  have hdiag : layerMatrix σ L 0 0 = cos (L.p * L.d) ∧ layerMatrix σ L 1 1 = cos (L.p * L.d) := by
    simp [layerMatrix, transferMatrix]
  refine ⟨?_, ?_, ?_, ?_, det_layerMatrix hω σ L⟩
  · rw [hdiag.1]
    exact him _ hcos
  · rw [hdiag.2]
    exact him _ hcos
  · rw [h01]
    exact hre _ hdiv
  · rw [h10]
    exact hre _ hmul

/-- The matrix of a stack has real diagonal, imaginary off-diagonal entries and determinant `1`. -/
theorem isLossless_stackMatrix (hω : ω ≠ 0) (σ : Polarization) (l : List (Layer ω q)) :
    IsLossless (stackMatrix σ l) := by
  refine IsLossless.prod fun m hm => ?_
  obtain ⟨L, _, rfl⟩ := List.mem_map.1 hm
  exact isLossless_layerMatrix hω σ L

/-! ### Reflection and transmission -/

/-- `m₁₁ + m₁₂ Y_s`: the value of `u` below the stack for `u = 1` above it. -/
noncomputable def inputU (m : Matrix (Fin 2) (Fin 2) ℂ) (Ys : ℂ) : ℂ :=
  m 0 0 + m 0 1 * Ys

/-- `m₂₁ + m₂₂ Y_s`: the value of `v` below the stack for `u = 1` above it. -/
noncomputable def inputV (m : Matrix (Fin 2) (Fin 2) ℂ) (Ys : ℂ) : ℂ :=
  m 1 0 + m 1 1 * Ys

/-- The denominator `D = Y₀ (m₁₁ + m₁₂ Y_s) + (m₂₁ + m₂₂ Y_s)`. -/
noncomputable def denominator (σ : Polarization) (l : List (Layer ω q)) (R S : Region ω q) : ℂ :=
  admittance σ R * inputU (stackMatrix σ l) (admittance σ S)
    + inputV (stackMatrix σ l) (admittance σ S)

/-- The reflection amplitude `r` of the stack `l` between the half spaces `R` and `S`. -/
noncomputable def reflectionAmplitude (σ : Polarization) (l : List (Layer ω q))
    (R S : Region ω q) : ℂ :=
  (admittance σ R * inputU (stackMatrix σ l) (admittance σ S)
    - inputV (stackMatrix σ l) (admittance σ S)) / denominator σ l R S

/-- The transmission amplitude `t = 2 Y₀/D`. -/
noncomputable def transmissionAmplitude (σ : Polarization) (l : List (Layer ω q))
    (R S : Region ω q) : ℂ :=
  2 * admittance σ R / denominator σ l R S

theorem mulVec_state_top (m : Matrix (Fin 2) (Fin 2) ℂ) (x Ys : ℂ) :
    m *ᵥ ![x, Ys * x] = ![inputU m Ys * x, inputV m Ys * x] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inputU, inputV] <;> ring

/-- A field with the incident amplitude `a`, the reflected amplitude `r a` and only an outgoing
wave with amplitude `t a` at the upper surface above the stack. -/
def Scatters (σ : Polarization) (l : List (Layer ω q)) (R S : Region ω q) (a r t : ℂ) : Prop :=
  Joins σ 0 R (a, r * a) l S (t * a * exp (-(I * S.p * depth l)), 0)

theorem state_bottom (σ : Polarization) (R : Region ω q) (a r : ℂ) :
    state σ R (a, r * a) 0 = ![a * (1 + r), admittance σ R * (a * (1 - r))] := by
  simp only [state, moved, ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one]
  congr 1
  · ring
  · congr 2
    ring

theorem state_top (σ : Polarization) (S : Region ω q) (x : ℂ) (D : ℝ) :
    state σ S (x * exp (-(I * S.p * D)), 0) D = ![x, admittance σ S * x] := by
  have h : exp (-(I * S.p * D)) * exp (I * S.p * D) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [state, moved, zero_mul, add_zero, sub_zero, mul_assoc x, h, mul_one]

/-- The boundary conditions of the whole stack as two linear equations. -/
theorem scatters_iff_linear (hω : ω ≠ 0) (σ : Polarization) (l : List (Layer ω q))
    (R S : Region ω q) (a r t : ℂ) :
    Scatters σ l R S a r t ↔
      a * (1 + r) = inputU (stackMatrix σ l) (admittance σ S) * (t * a) ∧
      admittance σ R * (a * (1 - r)) = inputV (stackMatrix σ l) (admittance σ S) * (t * a) := by
  rw [Scatters, joins_iff_state hω, zero_add, state_bottom, state_top, mulVec_state_top]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- **Reflection and transmission by a stack**: for an incident wave of nonzero amplitude the
fields with only an outgoing wave above the stack have `r = (Y₀ B - C)/(Y₀ B + C)` and
`t = 2 Y₀/(Y₀ B + C)`, and there is such a field. -/
theorem scatters_iff (hω : ω ≠ 0) (σ : Polarization) (l : List (Layer ω q))
    (R S : Region ω q) {a : ℂ} (ha : a ≠ 0) (hD : denominator σ l R S ≠ 0) (r t : ℂ) :
    Scatters σ l R S a r t ↔
      r = reflectionAmplitude σ l R S ∧ t = transmissionAmplitude σ l R S := by
  have hY := admittance_ne_zero hω σ R
  rw [scatters_iff_linear hω, reflectionAmplitude, transmissionAmplitude]
  unfold denominator at hD ⊢
  set B := inputU (stackMatrix σ l) (admittance σ S) with hB
  set C := inputV (stackMatrix σ l) (admittance σ S) with hC
  set Y := admittance σ R with hYdef
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 1 + r = B * t := mul_left_cancel₀ ha (by linear_combination h1)
    have h2' : Y * (1 - r) = C * t := mul_left_cancel₀ ha (by linear_combination h2)
    have ht : t * (Y * B + C) = 2 * Y := by linear_combination (-Y) * h1' - h2'
    have ht' : t = 2 * Y / (Y * B + C) := by rw [eq_div_iff hD, ht]
    refine ⟨?_, ht'⟩
    rw [eq_div_iff hD]
    linear_combination (Y * B + C) * h1' + B * ht
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-! ### Energy -/

/-- The flux of the field in a region through a plane is `Re (u v*)/2`. -/
theorem normalFlux_field (hω : ω ≠ 0) (σ : Polarization) (R : Region ω q) (c : ℂ × ℂ) (z : ℝ)
    {x : FourVector} (hx : x 3 = 0) :
    normalFlux R.M.μ (shift z (fieldE σ R c) x) (shift z (fieldB σ R c) x)
      = (state σ R c z 0 * conj (state σ R c z 1)).re / 2 := by
  rw [shift_fieldE, shift_fieldB, ← state_moved]
  set c' := moved R z c
  have he : normSq (exp (I * (q * x 1 - ω * x 0))) = 1 := by
    have : I * (q * x 1 - ω * x 0) = ((q * x 1 - ω * x 0 : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [this, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hph : ∀ k₂ a, phase (wave σ R k₂ a).k (wave σ R k₂ a).ω x
      = exp (I * (q * x 1 - ω * x 0)) := by
    intro k₂ a
    have hk : (wave σ R k₂ a).k = ![(q : ℂ), 0, k₂] := by cases σ <;> rfl
    have hω : (wave σ R k₂ a).ω = ω := by cases σ <;> rfl
    rw [phase, phaseExponent_apply, hk, hω, hx]
    simp
  set ph := exp (I * (q * x 1 - ω * x 0))
  have hph' : ph * conj ph = 1 := by rw [mul_conj, he, ofReal_one]
  have key : ∀ (e b : Fin 3 → ℂ),
      normalFlux R.M.μ (fun i => e i * ph) (fun i => b i * ph) = normalFlux R.M.μ e b := by
    intro e b
    have h : ∀ u v : ℂ, u * ph * conj (v * ph / R.M.μ) = u * conj (v / R.M.μ) := by
      intro u v
      rw [mul_div_right_comm, map_mul]
      linear_combination u * conj (v / R.M.μ) * hph'
    simp only [normalFlux, h]
  have hE : fieldE σ R c' x = fun i => ((wave σ R R.p c'.1).e i
      + (wave σ R (-R.p) c'.2).e i) * ph := by
    funext i
    simp only [fieldE, Wave.E, Pi.add_apply, planeWave, hph, add_mul]
  have hB : fieldB σ R c' x = fun i => ((wave σ R R.p c'.1).b i
      + (wave σ R (-R.p) c'.2).b i) * ph := by
    funext i
    simp only [fieldB, Wave.B, Pi.add_apply, planeWave, hph, add_mul]
  rw [hE, hB, key]
  have hμ : (R.M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 R.M.μ_pos.ne'
  have hε : (R.M.ε : ℂ) ≠ 0 := ofReal_ne_zero.2 R.M.ε_pos.ne'
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  cases σ
  · have h : ∀ (u v : ℂ), ((u * 0) - (u * 0)) = 0 := fun u v => by ring
    have e0 : (wave .s R R.p c'.1).e 0 + (wave .s R (-R.p) c'.2).e 0 = 0 := by
      simp [wave, polarizedWave]
    have e1 : (wave .s R R.p c'.1).e 1 + (wave .s R (-R.p) c'.2).e 1
        = state .s R c' 0 0 := by simp [wave, polarizedWave, state, moved]
    have b0 : ((wave .s R R.p c'.1).b 0 + (wave .s R (-R.p) c'.2).b 0) / R.M.μ
        = -state .s R c' 0 1 := by
      simp [wave, polarizedWave, state, moved, admittance]
      field_simp
      ring
    simp only [normalFlux, e0, e1, b0, zero_mul, zero_sub, map_neg, mul_neg, neg_neg]
  · have e1 : (wave .p R R.p c'.1).e 1 + (wave .p R (-R.p) c'.2).e 1 = 0 := by
      simp [wave, polarizedWave]
    have e0 : (wave .p R R.p c'.1).e 0 + (wave .p R (-R.p) c'.2).e 0
        = state .p R c' 0 1 := by
      simp [wave, polarizedWave, state, moved, admittance]
      field_simp
      ring
    have b1 : ((wave .p R R.p c'.1).b 1 + (wave .p R (-R.p) c'.2).b 1) / R.M.μ
        = state .p R c' 0 0 := by
      simp [wave, polarizedWave, state, moved]
      field_simp
    have hcomm : (state .p R c' 0 1 * conj (state .p R c' 0 0)).re
        = (state .p R c' 0 0 * conj (state .p R c' 0 1)).re := by
      rw [← conj_re, map_mul, conj_conj, mul_comm]
    simp only [normalFlux, e0, e1, b1, zero_mul, sub_zero, hcomm]

/-- **No energy is lost in a stack**: the flux through the plane below equals the flux through the
plane above. -/
theorem flux_bottom_eq_flux_top (hω : ω ≠ 0) {σ : Polarization} {l : List (Layer ω q)}
    {R S : Region ω q} {c b : ℂ × ℂ} (h : Joins σ 0 R c l S b) {x : FourVector} (hx : x 3 = 0) :
    normalFlux R.M.μ (fieldE σ R c x) (fieldB σ R c x)
      = normalFlux S.M.μ (shift (depth l) (fieldE σ S b) x)
          (shift (depth l) (fieldB σ S b) x) := by
  have h0 : ∀ F : VectorField ℂ, shift 0 F = F := fun F => by
    funext y
    simp [shift]
  have h1 := normalFlux_field hω σ R c 0 hx
  rw [h0, h0] at h1
  rw [h1, normalFlux_field hω σ S b (depth l) hx, (joins_iff_state hω σ l 0 R S c b).1 h,
    zero_add, (isLossless_stackMatrix hω σ l).re_mul_conj_mulVec]

/-- `Re (B C*) = Y_s` for a lossless stack below a propagating half space. -/
private theorem re_input {m : Matrix (Fin 2) (Fin 2) ℂ} (h : IsLossless m) (y : ℝ) :
    (inputU m y * conj (inputV m y)).re = y := by
  have h1 := h.re_mul_conj_mulVec ![1, (y : ℂ) * 1]
  rw [mulVec_state_top] at h1
  simpa using h1

/-- The denominator of `r` and `t` does not vanish. -/
theorem denominator_ne_zero (hω : 0 < ω) (σ : Polarization) (l : List (Layer ω q))
    {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating) : denominator σ l R S ≠ 0 := by
  obtain ⟨y0, hy0, e0⟩ := admittance_propagating hω σ hR
  obtain ⟨ys, hys, es⟩ := admittance_propagating hω σ hS
  intro h
  have h1 := re_input (isLossless_stackMatrix hω.ne' σ l) ys
  rw [denominator, e0, es] at h
  set B := inputU (stackMatrix σ l) ys
  rw [eq_neg_of_add_eq_zero_right h, map_neg, mul_neg, map_mul, conj_ofReal, neg_re,
    mul_left_comm, re_ofReal_mul, mul_conj, ofReal_re] at h1
  linarith [mul_nonneg hy0.le (normSq_nonneg B)]

/-- **Conservation of energy** `|r|² + (Y_s/Y₀) |t|² = 1`. -/
theorem normSq_reflection_add_transmission (hω : 0 < ω) (σ : Polarization)
    (l : List (Layer ω q)) {R S : Region ω q} (hR : R.Propagating) (hS : S.Propagating) :
    normSq (reflectionAmplitude σ l R S)
      + (admittance σ S / admittance σ R).re * normSq (transmissionAmplitude σ l R S) = 1 := by
  obtain ⟨y0, hy0, e0⟩ := admittance_propagating hω σ hR
  obtain ⟨ys, hys, es⟩ := admittance_propagating hω σ hS
  set r := reflectionAmplitude σ l R S with hr
  set t := transmissionAmplitude σ l R S with ht
  have h := (scatters_iff hω.ne' σ l R S one_ne_zero (denominator_ne_zero hω σ l hR hS) r t).2
    ⟨hr, ht⟩
  rw [Scatters, joins_iff_state hω.ne', zero_add, state_bottom, state_top] at h
  have h1 := (isLossless_stackMatrix hω.ne' σ l).re_mul_conj_mulVec
    ![t * 1, admittance σ S * (t * 1)]
  rw [← h] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e0, es,
    one_mul, mul_one, map_mul, conj_ofReal] at h1
  have e1 : ((1 + r) * ((y0 : ℂ) * conj (1 - r))).re = y0 * (1 - normSq r) := by
    simp [normSq_apply]
    ring
  have e2 : (t * ((ys : ℂ) * conj t)).re = ys * normSq t := by
    rw [mul_left_comm, mul_conj, re_ofReal_mul, ofReal_re]
  rw [e1, e2] at h1
  rw [e0, es, ← ofReal_div, ofReal_re]
  field_simp
  linear_combination -h1

end PhysicsMath.Optics.Layers
