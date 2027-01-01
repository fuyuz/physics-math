module

public import PhysicsMath.Optics.Beams.Gaussian

/-!
# Ray matrices: lenses, imaging and resonators

A paraxial optical element is a real matrix `[[A, B], [C, D]]` of determinant one. It acts on rays
`(x, θ)` by multiplication and on Gaussian beams by `q ↦ (Aq + B)/(Cq + D)`. Two spherical mirrors
of radii `R₁`, `R₂` at the distance `L` keep a Gaussian beam if and only if `0 < g₁g₂ < 1`,
`g_i = 1 - L/R_i`, or `g₁ = g₂ = 0` (the confocal resonator, which keeps every beam).

## Physical assumptions
Those of `Gaussian.lean`. A thin lens of focal length `f` multiplies the field by the phase
`e^{-ik(x² + y²)/(2f)}`, and a mirror of radius `R` acts as a lens with `f = R/2`; both describe
the element, and apertures and aberrations are absent.

## Main results
- `gaussianBeam_freePath`, `gaussianProfile_mul_lensPhase`: the matrices of free paths and lenses
  are what happens to the beam
- `im_beamMap`: a beam stays a beam
- `focus_of_collimated`: **the focus** of a lens, waist `(λf/(πw))/√(1 + (f/z_R)²)`
- `imaging_iff`: **imaging** `1/a + 1/b = 1/f`
- `exists_mode_iff`: a beam reproduces itself iff `|A + D| < 2` or the matrix is `±1`
- `exists_resonator_mode_iff`: **the stability of a resonator**

## References
- H. Kogelnik, T. Li, *Laser Beams and Resonators*, Appl. Opt. 5, 1550 (1966)
-/

@[expose] public section

open Complex Matrix
open scoped Real

namespace PhysicsMath.Optics.Beams

/-- A **free path** of length `L`. -/
def freePath (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, L; 0, 1]

/-- A **thin lens** of focal length `f`. -/
noncomputable def thinLens (f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -f⁻¹, 1]

/-- A **spherical mirror** of radius `R`: a lens of focal length `R/2`. Since `1/0 = 0`, `R = 0`
stands for a flat mirror. -/
noncomputable def sphericalMirror (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  thinLens (R / 2)

theorem det_freePath (L : ℝ) : (freePath L).det = 1 := by
  simp [freePath, det_fin_two_of]

theorem det_thinLens (f : ℝ) : (thinLens f).det = 1 := by
  simp [thinLens, det_fin_two_of]

/-- The action `q ↦ (Aq + B)/(Cq + D)` on the beam parameter. -/
noncomputable def beamMap (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℂ) : ℂ :=
  (M 0 0 * q + M 0 1) / (M 1 0 * q + M 1 1)

theorem beamMap_denom_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) {q : ℂ}
    (hq : q.im ≠ 0) : (M 1 0 : ℂ) * q + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg im h
  have h2 := congrArg re h
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at h1
  have hC : M 1 0 = 0 := (mul_eq_zero.1 h1).resolve_right hq
  simp only [hC, ofReal_zero, zero_mul, zero_add, ofReal_re, zero_re] at h2
  rw [det_fin_two, hC, h2] at hM
  simp at hM

/-- **A beam stays a beam**: `Im q' = Im q/|Cq + D|²`. -/
theorem im_beamMap {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) (q : ℂ) :
    (beamMap M q).im = q.im / normSq (M 1 0 * q + M 1 1) := by
  rw [det_fin_two] at hM
  rw [beamMap, div_im, ← sub_div]
  congr 1
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination q.im * hM

/-- Elements one behind the other: the matrices are multiplied. -/
theorem beamMap_mul {M N : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 1) {q : ℂ} (hq : q.im ≠ 0) :
    beamMap (M * N) q = beamMap M (beamMap N q) := by
  have h := beamMap_denom_ne_zero hN hq
  simp only [beamMap, Matrix.mul_apply, Fin.sum_univ_two, ofReal_add, ofReal_mul]
  rw [mul_div_assoc', mul_div_assoc', div_add' _ _ _ h, div_add' _ _ _ h,
    div_div_div_cancel_right₀ h]
  congr 1 <;> ring

theorem beamMap_freePath (L : ℝ) (q : ℂ) : beamMap (freePath L) q = q + L := by
  simp [beamMap, freePath]

theorem beamMap_thinLens (f : ℝ) (q : ℂ) : beamMap (thinLens f) q = q / (1 - q / f) := by
  simp only [beamMap, thinLens, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, ofReal_one, one_mul, ofReal_zero, add_zero, ofReal_neg, ofReal_inv]
  ring

/-! ### The matrices and the beams -/

/-- A free path: the Gaussian beam at `z + L` is the beam of the parameter `q + L`. -/
theorem gaussianBeam_freePath (k : ℝ) {q₀ : ℂ} (hq : q₀.im ≠ 0) (L x y : ℝ) :
    gaussianBeam k q₀ ![x, y, L]
      = q₀ / beamMap (freePath L) q₀ * gaussianBeam k (beamMap (freePath L) q₀) ![x, y, 0] := by
  have h : q₀ + (L : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg im h
    rw [add_im, ofReal_im, add_zero, zero_im] at h'
    exact hq h'
  rw [beamMap_freePath]
  simp only [gaussianBeam, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons,
    ofReal_zero, add_zero]
  simp only [div_eq_mul_inv, mul_inv_cancel₀ h, one_mul]

/-- The profile `e^{ik(x² + y²)/(2q)}` of a Gaussian beam across the axis. -/
noncomputable def gaussianProfile (k : ℝ) (q : ℂ) (x y : ℝ) : ℂ :=
  exp (I * k / 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * q⁻¹)

/-- **A thin lens**: the phase `e^{-ik(x² + y²)/(2f)}` turns the profile of the parameter `q` into
that of `q/(1 - q/f)`. -/
theorem gaussianProfile_mul_lensPhase (k f : ℝ) {q : ℂ} (hq : q.im ≠ 0) (x y : ℝ) :
    gaussianProfile k q x y * exp (-(I * k / 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) * (f : ℂ)⁻¹))
      = gaussianProfile k (beamMap (thinLens f) q) x y := by
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, zero_im])
  have e : (beamMap (thinLens f) q)⁻¹ = q⁻¹ - (f : ℂ)⁻¹ := by
    rw [beamMap_thinLens, inv_div, sub_div, one_div, div_div_cancel_left₀ hq0]
  rw [gaussianProfile, gaussianProfile, ← exp_add, e]
  ring_nf

/-! ### The focus of a lens -/

/-- **The focus**: a beam with its waist `w` at a lens of focal length `f`, `q = -i z_R`, has
behind the lens the waist at the distance `d = f z_R²/(f² + z_R²)`, with the Rayleigh length
`z_R f²/(f² + z_R²)`. -/
theorem focus_of_collimated {zR f : ℝ} (hf : f ≠ 0) :
    beamMap (freePath (f * zR ^ 2 / (f ^ 2 + zR ^ 2)) * thinLens f) (-(I * zR))
      = -(I * (zR * f ^ 2 / (f ^ 2 + zR ^ 2) : ℝ)) := by
  rcases eq_or_ne zR 0 with rfl | hz
  · simp [beamMap, freePath, thinLens, Matrix.mul_apply, Fin.sum_univ_two]
  have hq : (-(I * zR)).im ≠ 0 := by simpa using hz
  have hs : f ^ 2 + zR ^ 2 ≠ 0 := by positivity
  have hs' : (f : ℂ) ^ 2 + (zR : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hs
  have hf' : (f : ℂ) ≠ 0 := ofReal_ne_zero.2 hf
  have hd : 1 - -(I * zR) / (f : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg re h
    simp [div_ofReal_re] at h'
  have hd' : (f : ℂ) + I * zR ≠ 0 := by
    intro h
    have h' := congrArg re h
    simp [hf] at h'
  rw [beamMap_mul (det_thinLens f) hq, beamMap_freePath, beamMap_thinLens]
  have e : -(I * zR) / (1 - -(I * zR) / (f : ℂ)) = -(I * zR) * f / (f + I * zR) := by
    rw [div_eq_div_iff hd hd']
    field_simp
    ring
  rw [e]
  push_cast
  rw [div_add_div _ _ hd' hs', ← mul_div_assoc, ← neg_div, div_eq_div_iff
    (mul_ne_zero hd' hs') hs']
  linear_combination ((f : ℂ) ^ 2 * zR ^ 2 * (f ^ 2 + zR ^ 2)) * I_sq

/-- The waist at the focus of a beam of wavelength `l` and waist `w` at the lens:
`(lf/(πw))/√(1 + (f/z_R)²)`. -/
theorem focus_waist {l w f : ℝ} (hl : 0 < l) (hw : 0 < w) (hf : 0 ≤ f) :
    √(2 * (π * w ^ 2 / l * f ^ 2 / (f ^ 2 + (π * w ^ 2 / l) ^ 2)) / (2 * π / l))
      = l * f / (π * w) / √(1 + (f / (π * w ^ 2 / l)) ^ 2) := by
  have hπ := Real.pi_pos
  have h : 2 * (π * w ^ 2 / l * f ^ 2 / (f ^ 2 + (π * w ^ 2 / l) ^ 2)) / (2 * π / l)
      = (l * f / (π * w)) ^ 2 / (1 + (f / (π * w ^ 2 / l)) ^ 2) := by
    field_simp
    ring
  rw [h, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-! ### Imaging -/

/-- **Imaging**: the rays from a point at the distance `a` in front of a lens meet at the distance
`b` behind it, whatever their angle, exactly if `1/a + 1/b = 1/f`. -/
theorem imaging_iff {a b f : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hf : f ≠ 0) :
    (∀ x θ θ' : ℝ, ((freePath b * thinLens f * freePath a) *ᵥ ![x, θ]) 0
        = ((freePath b * thinLens f * freePath a) *ᵥ ![x, θ']) 0)
      ↔ a⁻¹ + b⁻¹ = f⁻¹ := by
  have hB : (freePath b * thinLens f * freePath a) 0 1 = a + b - a * b / f := by
    simp [freePath, thinLens, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have h1 : (∀ x θ θ' : ℝ, ((freePath b * thinLens f * freePath a) *ᵥ ![x, θ]) 0
      = ((freePath b * thinLens f * freePath a) *ᵥ ![x, θ']) 0)
      ↔ (freePath b * thinLens f * freePath a) 0 1 = 0 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    constructor
    · intro h
      simpa using h 0 1 0
    · intro h x θ θ'
      rw [h, zero_mul, zero_mul]
  have e : a⁻¹ + b⁻¹ - f⁻¹ = (a + b - a * b / f) / (a * b) := by
    field_simp
    ring
  rw [h1, hB, ← sub_eq_zero (a := a⁻¹ + b⁻¹), e, div_eq_zero_iff, or_iff_left (mul_ne_zero ha hb)]

/-! ### Modes of a resonator -/

/-- **A beam reproduces itself** under a ray matrix `M` of determinant one exactly if
`|A + D| < 2` or `M = ±1`. -/
theorem exists_mode_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) :
    (∃ q : ℂ, q.im < 0 ∧ beamMap M q = q) ↔ |M.trace| < 2 ∨ M = 1 ∨ M = -1 := by
  rw [det_fin_two] at hM
  have htr : M.trace = M 0 0 + M 1 1 := by rw [trace_fin_two]
  have hdet : M.det = 1 := by rw [det_fin_two]; exact hM
  -- the fixed points solve a quadratic equation
  have hfix : ∀ q : ℂ, q.im ≠ 0 → (beamMap M q = q
      ↔ (M 1 0 : ℂ) * q ^ 2 + (M 1 1 - M 0 0) * q - M 0 1 = 0) := by
    intro q hq
    rw [beamMap, div_eq_iff (beamMap_denom_ne_zero hdet hq)]
    constructor <;> intro h <;> linear_combination -h
  have hparts : ∀ q : ℂ, (M 1 0 : ℂ) * q ^ 2 + (M 1 1 - M 0 0) * q - M 0 1 = 0
      ↔ M 1 0 * (q.re ^ 2 - q.im ^ 2) + (M 1 1 - M 0 0) * q.re - M 0 1 = 0
        ∧ q.im * (2 * M 1 0 * q.re + (M 1 1 - M 0 0)) = 0 := by
    intro q
    have h1 : ((M 1 0 : ℂ) * q ^ 2 + (M 1 1 - M 0 0) * q - M 0 1).re
        = M 1 0 * (q.re ^ 2 - q.im ^ 2) + (M 1 1 - M 0 0) * q.re - M 0 1 := by
      simp only [sq, add_re, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    have h2 : ((M 1 0 : ℂ) * q ^ 2 + (M 1 1 - M 0 0) * q - M 0 1).im
        = q.im * (2 * M 1 0 * q.re + (M 1 1 - M 0 0)) := by
      simp only [sq, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
      ring
    rw [Complex.ext_iff, h1, h2, zero_re, zero_im]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨h1, h2⟩ := (hparts q).1 ((hfix q hq.ne).1 h)
    have h3 : 2 * M 1 0 * q.re + (M 1 1 - M 0 0) = 0 := (mul_eq_zero.1 h2).resolve_left hq.ne
    by_cases hC : M 1 0 = 0
    · rw [hC, mul_zero, zero_mul, zero_add] at h3
      have hD : M 1 1 = M 0 0 := by linarith
      have hB : M 0 1 = 0 := by
        rw [hC, hD] at h1
        linarith
      rw [hC, hD, hB] at hM
      have hA : (M 0 0 - 1) * (M 0 0 + 1) = 0 := by linear_combination hM
      refine Or.inr ?_
      rcases mul_eq_zero.1 hA with h | h
      · refine Or.inl ?_
        have h' : M 0 0 = 1 := by linarith
        rw [eta_fin_two M, hB, hC, hD, h', one_fin_two]
      · refine Or.inr ?_
        have h' : M 0 0 = -1 := by linarith
        rw [eta_fin_two M, hB, hC, hD, h', one_fin_two]
        simp
    · refine Or.inl ?_
      have h4 : (M 0 0 + M 1 1) ^ 2 - 4 = -(4 * (M 1 0) ^ 2 * q.im ^ 2) := by
        linear_combination (2 * M 1 0 * q.re + (M 1 1 - M 0 0)) * h3 + 4 * hM
          - 4 * M 1 0 * h1
      have h5 : 0 < 4 * (M 1 0) ^ 2 * q.im ^ 2 := by
        have := pow_two_pos_of_ne_zero hC
        have := pow_two_pos_of_ne_zero hq.ne
        positivity
      rw [htr]
      exact abs_lt_of_sq_lt_sq (by linarith) two_pos.le
  · rintro (h | h | h)
    · rw [htr] at h
      have h4 : (M 0 0 + M 1 1) ^ 2 < 4 := by
        have := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
        linarith
      have hC : M 1 0 ≠ 0 := by
        intro hC
        rw [hC, mul_zero, sub_zero] at hM
        nlinarith [sq_nonneg (M 0 0 - M 1 1)]
      set s := √(4 - (M 0 0 + M 1 1) ^ 2) with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
      have hs2 : s ^ 2 = 4 - (M 0 0 + M 1 1) ^ 2 := Real.sq_sqrt (by linarith)
      set q : ℂ := ((M 0 0 - M 1 1) / (2 * M 1 0) : ℝ) - I * ((s / (2 * |M 1 0|) : ℝ) : ℂ) with hq
      have hre : q.re = (M 0 0 - M 1 1) / (2 * M 1 0) := by
        rw [hq, sub_re, ofReal_re, I_mul_re, ofReal_im, neg_zero, sub_zero]
      have him : q.im = -(s / (2 * |M 1 0|)) := by
        rw [hq, sub_im, ofReal_im, I_mul_im, ofReal_re, zero_sub]
      have hq0 : q.im < 0 := by
        rw [him, neg_lt_zero]
        exact div_pos hs0 (mul_pos two_pos (abs_pos.2 hC))
      refine ⟨q, hq0, (hfix q hq0.ne).2 ((hparts q).2 ?_)⟩
      have him2 : q.im ^ 2 = s ^ 2 / (4 * M 1 0 ^ 2) := by
        rw [him, neg_sq, div_pow, mul_pow, sq_abs]
        ring
      constructor
      · have e : M 1 0 * (q.re ^ 2 - q.im ^ 2) + (M 1 1 - M 0 0) * q.re - M 0 1
            = (M 0 0 * M 1 1 - M 0 1 * M 1 0 - 1) / M 1 0 := by
          rw [him2, hre, hs2]
          field_simp
          ring
        rw [e, hM, sub_self, zero_div]
      · rw [hre]
        have : 2 * M 1 0 * ((M 0 0 - M 1 1) / (2 * M 1 0)) + (M 1 1 - M 0 0) = 0 := by
          field_simp
          ring
        rw [this, mul_zero]
    · exact ⟨-I, by simp, by simp [h, beamMap]⟩
    · exact ⟨-I, by simp, by simp [h, beamMap, div_neg]⟩

/-- The round trip of a resonator: to the second mirror, reflected there, back, and reflected at
the first. -/
noncomputable def roundTrip (R₁ R₂ L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sphericalMirror R₁ * freePath L * sphericalMirror R₂ * freePath L

theorem det_roundTrip (R₁ R₂ L : ℝ) : (roundTrip R₁ R₂ L).det = 1 := by
  simp [roundTrip, sphericalMirror, det_freePath, det_thinLens]

/-- The round trip in terms of `g_i = 1 - L/R_i`. -/
theorem roundTrip_eq {R₁ R₂ L g₁ g₂ : ℝ} (hL : L ≠ 0) (h₁ : g₁ = 1 - L / R₁)
    (h₂ : g₂ = 1 - L / R₂) :
    roundTrip R₁ R₂ L = !![2 * g₂ - 1, 2 * g₂ * L;
      2 * (2 * g₁ * g₂ - g₁ - g₂) / L, 4 * g₁ * g₂ - 2 * g₂ - 1] := by
  have e₁ : -(R₁ / 2)⁻¹ = 2 * (g₁ - 1) / L := by
    rw [h₁, inv_div]
    field_simp
    ring
  have e₂ : -(R₂ / 2)⁻¹ = 2 * (g₂ - 1) / L := by
    rw [h₂, inv_div]
    field_simp
    ring
  rw [roundTrip, sphericalMirror, sphericalMirror, thinLens, thinLens, e₁, e₂, freePath]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- **Stability of a resonator**: two mirrors of radii `R₁`, `R₂` at the distance `L` have a
Gaussian mode exactly if `0 < g₁g₂ < 1` or `g₁ = g₂ = 0`. -/
theorem exists_resonator_mode_iff {R₁ R₂ L g₁ g₂ : ℝ} (hL : L ≠ 0) (h₁ : g₁ = 1 - L / R₁)
    (h₂ : g₂ = 1 - L / R₂) :
    (∃ q : ℂ, q.im < 0 ∧ beamMap (roundTrip R₁ R₂ L) q = q)
      ↔ (0 < g₁ * g₂ ∧ g₁ * g₂ < 1) ∨ (g₁ = 0 ∧ g₂ = 0) := by
  have htr : (roundTrip R₁ R₂ L).trace = 4 * (g₁ * g₂) - 2 := by
    rw [roundTrip_eq hL h₁ h₂, trace_fin_two_of]
    ring
  rw [exists_mode_iff (det_roundTrip _ _ _), htr, abs_lt]
  refine or_congr ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩ ?_
  rw [roundTrip_eq hL h₁ h₂]
  constructor
  · rintro (h | h)
    · have h00 := congrFun₂ h 0 0
      have h01 := congrFun₂ h 0 1
      simp [hL] at h00 h01
      rw [h01] at h00
      norm_num at h00
    · have h01 := congrFun₂ h 0 1
      have h11 := congrFun₂ h 1 0
      simp [hL] at h01 h11
      rw [h01] at h11
      refine ⟨?_, h01⟩
      linarith
  · rintro ⟨e1, e2⟩
    refine Or.inr ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2]

end PhysicsMath.Optics.Beams
