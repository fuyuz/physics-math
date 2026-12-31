module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Optics.NonlinearOptics.SecondHarmonic

/-!
# Three-wave mixing and parametric amplification

Three waves with `ω₃ = ω₁ + ω₂` in a medium with a polarization of second order. The numbers of
photons obey the relations of Manley and Rowe. With a strong pump of frequency `ω₃` the two other
waves are amplified, if the mismatch `Δ` of the wave numbers satisfies `Δ² < 4g²`.

## Physical assumptions
The **equations for slowly varying amplitudes** are an input, an approximation of Maxwell's
equations as in `SecondHarmonic.lean`. The amplitudes are normalized so that `|aᵢ|²` is
proportional to the number of photons per time and area: `a₁' = ig a₃ā₂ e^{-iΔz}`,
`a₂' = ig a₃ā₁ e^{-iΔz}`, `a₃' = ig a₁a₂ e^{iΔz}`. For the amplifier the depletion of the pump
is neglected: `a' = ig b̄ e^{iΔz}`, `b' = ig ā e^{iΔz}`, where `g` contains the pump.

Not covered: the derivation of the equations; solutions with pump depletion.

## Main results
- `IsThreeWave.manleyRowe`, `IsThreeWave.energy_eq`
- `IsParametric.gain`: `|a|² = |a₀|²(1 + (g/G)² sinh² Gz)`, `G² = g² - Δ²/4 > 0`
- `IsParametric.bounded`: no unlimited growth for `Δ² > 4g²`

## References
- J. M. Manley, H. E. Rowe, *Some General Properties of Nonlinear Elements—Part I. General Energy
  Relations*, Proc. IRE **44**, 904 (1956)
- J. A. Armstrong, N. Bloembergen, J. Ducuing, P. S. Pershan, *Interactions between Light Waves in
  a Nonlinear Dielectric*, Phys. Rev. **127**, 1918 (1962)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.Optics.NonlinearOptics

/-- The equations of three-wave mixing with `ω₃ = ω₁ + ω₂`, for amplitudes that count
photons. -/
structure IsThreeWave (g Δ : ℝ) (a₁ a₂ a₃ : ℝ → ℂ) : Prop where
  /-- The first wave. -/
  first : ∀ z, HasDerivAt a₁ (I * g * a₃ z * conj (a₂ z) * conj (mismatchPhase Δ z)) z
  /-- The second wave. -/
  second : ∀ z, HasDerivAt a₂ (I * g * a₃ z * conj (a₁ z) * conj (mismatchPhase Δ z)) z
  /-- The wave of the sum frequency. -/
  third : ∀ z, HasDerivAt a₃ (I * g * a₁ z * a₂ z * mismatchPhase Δ z) z

variable {g Δ : ℝ} {a₁ a₂ a₃ a b : ℝ → ℂ}

/-- **Manley–Rowe**: one photon of the sum frequency appears for one photon that disappears from
each of the other two waves. -/
theorem IsThreeWave.manleyRowe (h : IsThreeWave g Δ a₁ a₂ a₃) (z w : ℝ) :
    normSq (a₁ z) + normSq (a₃ z) = normSq (a₁ w) + normSq (a₃ w) ∧
      normSq (a₂ z) + normSq (a₃ z) = normSq (a₂ w) + normSq (a₃ w) := by
  have key : ∀ z, (conj (a₁ z) * (I * g * a₃ z * conj (a₂ z) * conj (mismatchPhase Δ z))).re
        + (conj (a₃ z) * (I * g * a₁ z * a₂ z * mismatchPhase Δ z)).re = 0 ∧
      (conj (a₂ z) * (I * g * a₃ z * conj (a₁ z) * conj (mismatchPhase Δ z))).re
        + (conj (a₃ z) * (I * g * a₁ z * a₂ z * mismatchPhase Δ z)).re = 0 := by
    intro z
    have e : conj (a₁ z) * (I * g * a₃ z * conj (a₂ z) * conj (mismatchPhase Δ z))
        = -conj (conj (a₃ z) * (I * g * a₁ z * a₂ z * mismatchPhase Δ z)) := by
      simp only [map_mul, conj_conj, conj_I, conj_ofReal]
      ring
    have e' : conj (a₂ z) * (I * g * a₃ z * conj (a₁ z) * conj (mismatchPhase Δ z))
        = conj (a₁ z) * (I * g * a₃ z * conj (a₂ z) * conj (mismatchPhase Δ z)) := by ring
    rw [e', e, neg_re, conj_re, neg_add_cancel]
    exact ⟨rfl, rfl⟩
  have d1 : ∀ z, HasDerivAt (fun z => normSq (a₁ z) + normSq (a₃ z)) 0 z := fun z =>
    ((hasDerivAt_normSq_comp (h.first z)).add
      (hasDerivAt_normSq_comp (h.third z))).congr_deriv (by rw [← mul_add, (key z).1, mul_zero])
  have d2 : ∀ z, HasDerivAt (fun z => normSq (a₂ z) + normSq (a₃ z)) 0 z := fun z =>
    ((hasDerivAt_normSq_comp (h.second z)).add
      (hasDerivAt_normSq_comp (h.third z))).congr_deriv (by rw [← mul_add, (key z).2, mul_zero])
  exact ⟨is_const_of_deriv_eq_zero (fun z => (d1 z).differentiableAt) (fun z => (d1 z).deriv) z w,
    is_const_of_deriv_eq_zero (fun z => (d2 z).differentiableAt) (fun z => (d2 z).deriv) z w⟩

/-- **Conservation of energy**: with `ω₃ = ω₁ + ω₂` the energy flux `Σ ωᵢ |aᵢ|²` is constant. -/
theorem IsThreeWave.energy_eq (h : IsThreeWave g Δ a₁ a₂ a₃) {ω₁ ω₂ ω₃ : ℝ} (hω : ω₃ = ω₁ + ω₂)
    (z w : ℝ) :
    ω₁ * normSq (a₁ z) + ω₂ * normSq (a₂ z) + ω₃ * normSq (a₃ z)
      = ω₁ * normSq (a₁ w) + ω₂ * normSq (a₂ w) + ω₃ * normSq (a₃ w) := by
  obtain ⟨m1, m2⟩ := h.manleyRowe z w
  rw [hω]
  linear_combination ω₁ * m1 + ω₂ * m2

/-! ### The parametric amplifier -/

/-- The equations of the parametric amplifier with a pump that is not depleted. -/
structure IsParametric (g Δ : ℝ) (a b : ℝ → ℂ) : Prop where
  /-- The signal wave. -/
  signal : ∀ z, HasDerivAt a (I * g * conj (b z) * mismatchPhase Δ z) z
  /-- The idler wave. -/
  idler : ∀ z, HasDerivAt b (I * g * conj (a z) * mismatchPhase Δ z) z

/-- In the variables `α = a e^{-iΔz/2}`, `γ = conj (b e^{-iΔz/2})` the equations have constant
coefficients. -/
private noncomputable def parametricField (g Δ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-(I * Δ / 2) * p.1 + I * g * p.2, -(I * g) * p.1 + I * Δ / 2 * p.2)

private theorem hasDerivAt_parametric (h : IsParametric g Δ a b) (z : ℝ) :
    HasDerivAt (fun z => (a z * mismatchPhase (-Δ / 2) z, conj (b z) * mismatchPhase (Δ / 2) z))
      (parametricField g Δ
        (a z * mismatchPhase (-Δ / 2) z, conj (b z) * mismatchPhase (Δ / 2) z)) z := by
  have split : mismatchPhase Δ z * mismatchPhase (-Δ / 2) z = mismatchPhase (Δ / 2) z := by
    rw [mismatchPhase, mismatchPhase, mismatchPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have split' : mismatchPhase (-Δ) z * mismatchPhase (Δ / 2) z = mismatchPhase (-Δ / 2) z := by
    rw [mismatchPhase, mismatchPhase, mismatchPhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h1 := (h.signal z).mul (hasDerivAt_mismatchPhase (-Δ / 2) z)
  have h2 := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (h.idler z)).mul
    (hasDerivAt_mismatchPhase (Δ / 2) z)
  refine (h1.prodMk h2).congr_deriv ?_
  rw [parametricField, Prod.mk.injEq]
  constructor
  · push_cast
    linear_combination (I * g * conj (b z)) * split
  · simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_mul,
      conj_conj, conj_I, conj_ofReal, conj_mismatchPhase]
    push_cast
    linear_combination (-(I * g * a z)) * split'

private theorem normSq_mul_mismatchPhase (x : ℂ) (Δ z : ℝ) :
    normSq (x * mismatchPhase Δ z) = normSq x := by
  have h : normSq (mismatchPhase Δ z) = 1 := by
    rw [normSq_eq_norm_sq, mismatchPhase, Complex.norm_exp]
    simp
  rw [map_mul, h, mul_one]

/-- **The gain of the parametric amplifier**: without idler at the start and for
`G² = g² - Δ²/4 > 0`, `|a|² = |a₀|²(1 + (g/G)² sinh² Gz)` and `|b|² = (g/G)²|a₀|² sinh² Gz`. -/
theorem IsParametric.gain (h : IsParametric g Δ a b) (hb : b 0 = 0) {G : ℝ} (hG : 0 < G)
    (hG2 : G ^ 2 = g ^ 2 - Δ ^ 2 / 4) (z : ℝ) :
    normSq (a z) = normSq (a 0) * (1 + (g / G) ^ 2 * Real.sinh (G * z) ^ 2) ∧
      normSq (b z) = (g / G) ^ 2 * normSq (a 0) * Real.sinh (G * z) ^ 2 := by
  set α : ℝ → ℂ := fun z =>
    a 0 * (Real.cosh (G * z) - I * (Δ / (2 * G) : ℝ) * Real.sinh (G * z)) with hα
  set γ : ℝ → ℂ := fun z => a 0 * (-(I * (g / G : ℝ)) * Real.sinh (G * z)) with hγ
  have hGc : (G : ℂ) ≠ 0 := ofReal_ne_zero.2 hG.ne'
  have hG2c : (G : ℂ) ^ 2 = g ^ 2 - Δ ^ 2 / 4 := by exact_mod_cast hG2
  have sol : ∀ z, HasDerivAt (fun z => (α z, γ z)) (parametricField g Δ (α z, γ z)) z := by
    intro z
    have u : HasDerivAt (fun z => G * z) G z := by
      simpa using (hasDerivAt_id z).const_mul G
    have c := u.cosh.ofReal_comp
    have s := u.sinh.ofReal_comp
    have d1 := (c.sub (s.const_mul (I * (Δ / (2 * G) : ℝ)))).const_mul (a 0)
    have d2 := (s.const_mul (-(I * (g / G : ℝ)))).const_mul (a 0)
    refine (d1.prodMk d2).congr_deriv ?_
    rw [parametricField, Prod.mk.injEq]
    simp only [hα, hγ]
    push_cast
    constructor
    · field_simp
      linear_combination (4 * a 0 * Complex.sinh (G * z)) * hG2c
        + (a 0 * Complex.sinh (G * z) * (4 * g ^ 2 - Δ ^ 2)) * I_sq
    · field_simp
      ring
  have hV : ContDiff ℝ 1 (parametricField g Δ) := by
    unfold parametricField
    exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).prodMk
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))
  have e := eq_of_hasDerivAt_contDiff hV (hasDerivAt_parametric h) sol (t₀ := 0) (by
    simp [hα, hγ, hb, mismatchPhase])
  have ea : a z * mismatchPhase (-Δ / 2) z = α z := congrArg Prod.fst (congrFun e z)
  have eb : conj (b z) * mismatchPhase (Δ / 2) z = γ z := congrArg Prod.snd (congrFun e z)
  have na : normSq (a z) = normSq (α z) := by rw [← ea, normSq_mul_mismatchPhase]
  have nb : normSq (b z) = normSq (γ z) := by
    rw [← eb, normSq_mul_mismatchPhase, normSq_conj]
  have nα : normSq (α z) = normSq (a 0)
      * (Real.cosh (G * z) ^ 2 + (Δ / (2 * G)) ^ 2 * Real.sinh (G * z) ^ 2) := by
    have e : (Real.cosh (G * z) : ℂ) - I * (Δ / (2 * G) : ℝ) * Real.sinh (G * z)
        = (Real.cosh (G * z) : ℂ) + (-(Δ / (2 * G) * Real.sinh (G * z)) : ℝ) * I := by
      push_cast
      ring
    simp only [hα]
    rw [map_mul, e, normSq_add_mul_I]
    ring
  have coef : (Δ / (2 * G)) ^ 2 = (g / G) ^ 2 - 1 := by
    have := hG.ne'
    field_simp
    linear_combination 4 * hG2
  constructor
  · rw [na, nα, coef, Real.cosh_sq]
    ring
  · rw [nb]
    simp only [hγ]
    rw [map_mul, map_mul, normSq_neg, map_mul, normSq_I, normSq_ofReal, normSq_ofReal]
    ring

/-- **No unlimited growth for a large mismatch**: for `Δ² > 4g²` every solution stays
bounded. -/
theorem IsParametric.bounded (h : IsParametric g Δ a b) (hΔ : 4 * g ^ 2 < Δ ^ 2) :
    ∃ C : ℝ, ∀ z, normSq (a z) + normSq (b z) ≤ C := by
  set α : ℝ → ℂ := fun z => a z * mismatchPhase (-Δ / 2) z with hα
  set γ : ℝ → ℂ := fun z => conj (b z) * mismatchPhase (Δ / 2) z with hγ
  set Q : ℝ → ℝ := fun z => normSq (α z) + normSq (γ z) with hQ
  set w : ℝ → ℂ := fun z => α z * conj (γ z) with hw
  have dα : ∀ z, HasDerivAt α (-(I * Δ / 2) * α z + I * g * γ z) z := fun z =>
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_parametric h z)
  have dγ : ∀ z, HasDerivAt γ (-(I * g) * α z + I * Δ / 2 * γ z) z := fun z =>
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_parametric h z)
  have invariant : ∀ z, Δ * Q z - 4 * g * (w z).re = Δ * Q 0 - 4 * g * (w 0).re := by
    have d : ∀ z, HasDerivAt (fun z => Δ * Q z - 4 * g * (w z).re) 0 z := by
      intro z
      have dQ := (hasDerivAt_normSq_comp (dα z)).add (hasDerivAt_normSq_comp (dγ z))
      have dw := reCLM.hasFDerivAt.comp_hasDerivAt z ((dα z).mul
        (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z (dγ z)))
      refine ((dQ.const_mul Δ).sub (dw.const_mul (4 * g))).congr_deriv ?_
      simp only [reCLM_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
        map_add, map_mul, map_neg, map_div₀, conj_I, conj_ofReal, map_ofNat, mul_re, mul_im,
        add_re, add_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, conj_re, conj_im,
        div_ofNat_re, div_ofNat_im]
      ring
    exact fun z => is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt)
      (fun z => (d z).deriv) z 0
  set C := Δ * Q 0 - 4 * g * (w 0).re with hC
  refine ⟨|C| / (|Δ| - 2 * |g|), fun z => ?_⟩
  have hgap : 0 < |Δ| - 2 * |g| := by
    have h2 : (2 * |g|) ^ 2 < |Δ| ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
      linarith
    have := (sq_lt_sq₀ (by positivity) (abs_nonneg _)).1 h2
    linarith
  have hQ0 : 0 ≤ Q z := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hwQ : |(w z).re| ≤ Q z / 2 := by
    refine (abs_re_le_norm _).trans ?_
    simp only [hw, hQ, norm_mul, RCLike.norm_conj, normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖α z‖ - ‖γ z‖)]
  have key : |Δ| * Q z ≤ |C| + 2 * |g| * Q z := by
    have e : Δ * Q z = C + 4 * g * (w z).re := by linarith [invariant z]
    have := congrArg abs e
    rw [abs_mul, abs_of_nonneg hQ0] at this
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := mul_le_mul_of_nonneg_left hwQ (abs_nonneg g)
    linarith
  have eQ : normSq (a z) + normSq (b z) = Q z := by
    simp only [hQ, hα, hγ, normSq_mul_mismatchPhase, normSq_conj]
  rw [eQ, le_div_iff₀ hgap]
  linarith

end PhysicsMath.Optics.NonlinearOptics
