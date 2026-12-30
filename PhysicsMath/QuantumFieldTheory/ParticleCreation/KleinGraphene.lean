module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.ExponentialHalfLine

/-!
# Klein tunnelling of massless electrons in the plane (graphene)

A massless electron in the plane, with the velocity `1`, in a potential `V(x)` and with the
momentum `k_y` along the wall obeys `σ_x (-i ∂ₓ) ψ + σ_y k_y ψ + V(x) ψ = E ψ`. At normal
incidence, `k_y = 0`, there is no reflection for **any** continuous potential: the two chiral
components `ψ₁ ± ψ₂` do not couple. For a step between the wave number `k` on the electron side and
`k'` on the hole side, with the angles `sin φ = k_y/k`, `sin θ = k_y/k'`, the transmission is
`cos φ cos θ / cos² ((φ - θ)/2)`, for equal wave numbers `cos² φ`.

## Physical assumptions
The massless Dirac equation as the description of the electrons near one of the two points of the
honeycomb lattice where the bands touch (`CondensedMatter/Electrons/Graphene.lean` derives this
limit of the lattice; here it is an input), in a given potential. Units `ħ = v = 1`.

## Main definitions
- `IsGrapheneEquation ky ε ψ₁ ψ₂ s`: the equation on a set `s` with the local energy `ε`
- `IsGrapheneStep ky k k' ψ₁ ψ₂`

## Main results
- `IsGrapheneEquation.chiral_components`, `norm_add_eq`, `norm_sub_eq`: **no backscattering** at
  normal incidence
- `IsGrapheneStep.scattering`, `exists_isGrapheneStep`: the transmission of a step
- `grapheneTransmission_self`: `cos² φ`

## Not covered
Disorder, the second point of the lattice and scattering between the two.

## References
- M. I. Katsnelson, K. S. Novoselov, A. K. Geim, *Chiral tunnelling and the Klein paradox in
  graphene*, Nat. Phys. 2, 620 (2006)
-/

@[expose] public section

open Complex Set PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- The equations `ψ₁' = k_y ψ₁ + i ε ψ₂`, `ψ₂' = i ε ψ₁ - k_y ψ₂` on the set `s`, where
`ε(x) = E - V(x)`. -/
structure IsGrapheneEquation (ky : ℝ) (ε : ℝ → ℝ) (ψ₁ ψ₂ : ℝ → ℂ) (s : Set ℝ) : Prop where
  /-- The first component of the equation. -/
  first : ∀ x ∈ s, HasDerivAt ψ₁ (ky * ψ₁ x + I * ε x * ψ₂ x) x
  /-- The second component of the equation. -/
  second : ∀ x ∈ s, HasDerivAt ψ₂ (I * ε x * ψ₁ x - ky * ψ₂ x) x

variable {ε : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}

/-! ### Normal incidence -/

/-- **The chiral components at normal incidence**: for every continuous potential
`ψ₁ ± ψ₂ = (ψ₁ ± ψ₂)(0) e^(±i ∫₀ˣ ε)`; a wave that runs to the right is not reflected. -/
theorem IsGrapheneEquation.chiral_components (h : IsGrapheneEquation 0 ε ψ₁ ψ₂ univ)
    (hε : Continuous ε) (x : ℝ) :
    ψ₁ x + ψ₂ x = (ψ₁ 0 + ψ₂ 0) * cexp (I * (∫ u in (0 : ℝ)..x, ε u : ℝ)) ∧
      ψ₁ x - ψ₂ x = (ψ₁ 0 - ψ₂ 0) * cexp (-(I * (∫ u in (0 : ℝ)..x, ε u : ℝ))) := by
  set S : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, ε u with hS
  have hSd : ∀ x, HasDerivAt S (ε x) x := fun x => (hε.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hS0 : S 0 = 0 := intervalIntegral.integral_same
  have key : ∀ (σ : ℂ) (f : ℝ → ℂ), (∀ x, HasDerivAt f (σ * I * ε x * f x) x) →
      f x = f 0 * cexp (σ * I * S x) := by
    intro σ f hf
    have hd : ∀ x, HasDerivAt (fun x => f x * cexp (-(σ * I * S x))) 0 x := fun x => by
      have h1 := (((hSd x).ofReal_comp.const_mul (σ * I)).fun_neg).cexp
      exact ((hf x).mul h1).congr_deriv (by ring)
    have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) x 0
    rw [hS0, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hc
    rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  constructor
  · have := key 1 (fun x => ψ₁ x + ψ₂ x) fun x => by
      refine ((h.first x trivial).add (h.second x trivial)).congr_deriv ?_
      rw [ofReal_zero]
      ring
    simpa only [one_mul] using this
  · have := key (-1) (fun x => ψ₁ x - ψ₂ x) fun x => by
      refine ((h.first x trivial).sub (h.second x trivial)).congr_deriv ?_
      rw [ofReal_zero]
      ring
    simpa only [neg_one_mul, neg_mul, one_mul] using this

/-- The intensity of the wave that runs to the right is the same everywhere. -/
theorem IsGrapheneEquation.norm_add_eq (h : IsGrapheneEquation 0 ε ψ₁ ψ₂ univ)
    (hε : Continuous ε) (x : ℝ) : ‖ψ₁ x + ψ₂ x‖ = ‖ψ₁ 0 + ψ₂ 0‖ := by
  rw [(h.chiral_components hε x).1, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, mul_one]

/-- The intensity of the wave that runs to the left is the same everywhere. -/
theorem IsGrapheneEquation.norm_sub_eq (h : IsGrapheneEquation 0 ε ψ₁ ψ₂ univ)
    (hε : Continuous ε) (x : ℝ) : ‖ψ₁ x - ψ₂ x‖ = ‖ψ₁ 0 - ψ₂ 0‖ := by
  rw [(h.chiral_components hε x).2, norm_mul, mul_comm I, ← neg_mul, ← ofReal_neg,
    norm_exp_ofReal_mul_I, mul_one]

/-! ### The step -/

/-- A continuous solution for a step: the local energy is `k > 0` (electrons) for `x < 0` and
`-k' < 0` (holes) for `x > 0`. -/
structure IsGrapheneStep (ky k k' : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) : Prop where
  continuous₁ : Continuous ψ₁
  continuous₂ : Continuous ψ₂
  left : IsGrapheneEquation ky (fun _ => k) ψ₁ ψ₂ (Iio 0)
  right : IsGrapheneEquation ky (fun _ => -k') ψ₁ ψ₂ (Ioi 0)

/-- The transmission coefficient `cos φ cos θ / cos² ((φ - θ)/2)`. -/
noncomputable def grapheneTransmission (φ θ : ℝ) : ℝ :=
  Real.cos φ * Real.cos θ / Real.cos ((φ - θ) / 2) ^ 2

/-- For equal wave numbers on both sides the transmission is `cos² φ`. -/
theorem grapheneTransmission_self (φ : ℝ) : grapheneTransmission φ φ = Real.cos φ ^ 2 := by
  rw [grapheneTransmission, sub_self, zero_div, Real.cos_zero, one_pow, div_one, sq]

private theorem normSq_exp_sub_exp (a b : ℝ) :
    ‖cexp (I * a) - cexp (-(I * b))‖ ^ 2 = 2 - 2 * Real.cos (a + b) := by
  rw [← normSq_eq_norm_sq, mul_comm I, mul_comm I, ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    normSq_apply, Real.cos_add]
  simp only [sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    ofReal_neg, neg_re, neg_im]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

private theorem normSq_exp_add_exp (a b : ℝ) :
    ‖cexp (-(I * a)) + cexp (-(I * b))‖ ^ 2 = 2 + 2 * Real.cos (a - b) := by
  rw [← normSq_eq_norm_sq, mul_comm I, mul_comm I, ← neg_mul, ← neg_mul, ← ofReal_neg,
    ← ofReal_neg, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, normSq_apply, Real.cos_sub]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, ofReal_neg, neg_re,
    neg_im]
  linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

/-- **The transmission of a step**: with `k_y = k sin φ = k' sin θ` and only the outgoing wave of
the hole side, `t (1, e^(-iθ)) e^(-ik' x cos θ)`, the left side carries an incoming wave
`a (1, e^(iφ))` and a reflected one `b (1, -e^(-iφ))`, and the current on the right is
`cos φ cos θ / cos² ((φ - θ)/2)` times the incoming one. -/
theorem IsGrapheneStep.scattering {ky k k' φ θ : ℝ} (h : IsGrapheneStep ky k k' ψ₁ ψ₂)
    (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hkφ : ky = k * Real.sin φ) {t : ℂ}
    (hout : ∀ x ≥ 0, ψ₁ x = t * cexp (-(I * (k' * Real.cos θ * x))) ∧
      ψ₂ x = t * cexp (-(I * θ)) * cexp (-(I * (k' * Real.cos θ * x)))) :
    ∃ a b : ℂ,
      (∀ x ≤ 0, ψ₁ x = a * cexp (I * (k * Real.cos φ * x))
          + b * cexp (-(I * (k * Real.cos φ * x))) ∧
        ψ₂ x = a * cexp (I * φ) * cexp (I * (k * Real.cos φ * x))
          - b * cexp (-(I * φ)) * cexp (-(I * (k * Real.cos φ * x)))) ∧
      b = (cexp (I * φ) - cexp (-(I * θ))) / (cexp (-(I * φ)) + cexp (-(I * θ))) * a ∧
      2 * (conj (ψ₁ 0) * ψ₂ 0).re
        = grapheneTransmission φ θ * (2 * (conj a * (a * cexp (I * φ))).re) ∧
      ‖b‖ ^ 2 = (1 - grapheneTransmission φ θ) * ‖a‖ ^ 2 := by
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hcθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hcd : 0 < Real.cos ((φ - θ) / 2) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;>
    linarith [hφ.1, hφ.2, hθ.1, hθ.2]
  have hcos2 : 2 + 2 * Real.cos (φ - θ) = 4 * Real.cos ((φ - θ) / 2) ^ 2 := by
    have := Real.cos_two_mul ((φ - θ) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [this]
    ring
  set u := cexp (I * φ) with hu
  set v := cexp (-(I * φ)) with hv
  set w := cexp (-(I * θ)) with hw
  have huv : u * v = 1 := by rw [hu, hv, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hden : v + w ≠ 0 := fun h0 => by
    have h1 := normSq_exp_add_exp φ θ
    rw [← hv, ← hw, h0, norm_zero, hcos2, zero_pow two_ne_zero] at h1
    exact (mul_pos four_pos (pow_pos hcd 2)).ne h1
  -- the two combinations that do not mix
  have hsin : (ky : ℂ) = k * (u - v) / (2 * I) := by
    have h1 : u - v = 2 * I * Real.sin φ := by
      rw [hu, hv, mul_comm I, ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I, ← ofReal_cos,
        ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]
      ring
    rw [h1, hkφ]
    push_cast
    field_simp
  have hcos : (Real.cos φ : ℂ) = (u + v) / 2 := by
    rw [hu, hv, mul_comm I, ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I, ← ofReal_cos,
      ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, ofReal_neg]
    ring
  have hky : (ky : ℂ) = -(I * k * (u - v) / 2) := by
    rw [hsin, eq_neg_iff_add_eq_zero]
    field_simp
    linear_combination (k : ℂ) * (u - v) * I_sq
  have key : ∀ (z c : ℂ), (ky : ℂ) + z * (I * k) = c → (I * k - z * ky) = c * z →
      ∀ x ≤ 0, ψ₁ x + z * ψ₂ x = (ψ₁ 0 + z * ψ₂ 0) * cexp (c * x) := by
    intro z c h1 h2
    refine eq_mul_exp_Iic (h.continuous₁.add (continuous_const.mul h.continuous₂)) fun x hx => ?_
    refine ((h.left.first x hx).add ((h.left.second x hx).const_mul z)).congr_deriv ?_
    linear_combination (ψ₁ x) * h1 + (ψ₂ x) * h2
  have hp := key u (I * k * Real.cos φ)
    (by rw [hky, hcos]; ring) (by rw [hky, hcos]; linear_combination (-(I * k)) * huv)
  have hm := key (-v) (-(I * k * Real.cos φ))
    (by rw [hky, hcos]; ring) (by rw [hky, hcos]; linear_combination (-(I * k)) * huv)
  have h1u : 1 + u * u ≠ 0 := by
    have e : 1 + u * u = u * (2 * Real.cos φ) := by
      rw [hcos]
      linear_combination -huv
    rw [e]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hcφ.ne'))
  have h1v : 1 + v * v ≠ 0 := by
    have e : 1 + v * v = v * (2 * Real.cos φ) := by
      rw [hcos]
      linear_combination -huv
    rw [e]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hcφ.ne'))
  set a := (ψ₁ 0 + u * ψ₂ 0) / (1 + u * u) with ha
  set b := (ψ₁ 0 + -v * ψ₂ 0) / (1 + v * v) with hb
  have hψ : ∀ x ≤ 0, ψ₁ x = a * cexp (I * (k * Real.cos φ * x))
      + b * cexp (-(I * (k * Real.cos φ * x))) ∧
      ψ₂ x = a * u * cexp (I * (k * Real.cos φ * x))
        - b * v * cexp (-(I * (k * Real.cos φ * x))) := by
    intro x hx
    have e1 : I * k * Real.cos φ * x = I * (k * Real.cos φ * x) := by ring
    have e2 : -(I * k * Real.cos φ) * x = -(I * (k * Real.cos φ * x)) := by ring
    have f1 : ψ₁ x + u * ψ₂ x = a * (1 + u * u) * cexp (I * (k * Real.cos φ * x)) := by
      rw [hp x hx, e1, ha, div_mul_cancel₀ _ h1u]
    have f2 : ψ₁ x + -v * ψ₂ x = b * (1 + v * v) * cexp (-(I * (k * Real.cos φ * x))) := by
      rw [hm x hx, e2, hb, div_mul_cancel₀ _ h1v]
    set e := cexp (I * (k * Real.cos φ * x))
    set e' := cexp (-(I * (k * Real.cos φ * x)))
    have huv' : u + v ≠ 0 := fun h0 => by
      have : (Real.cos φ : ℂ) = 0 := by rw [hcos, h0, zero_div]
      exact hcφ.ne' (ofReal_eq_zero.1 this)
    have g2 : ψ₂ x = a * u * e - b * v * e' := by
      refine mul_left_cancel₀ huv' ?_
      linear_combination f1 - f2 + (-(a * e) + b * e') * huv
    refine ⟨?_, g2⟩
    linear_combination f1 - u * g2 + (b * e') * huv
  have h0 := hψ 0 le_rfl
  have h0' := hout 0 le_rfl
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0 h0'
  have c1 : a + b = t := h0.1.symm.trans h0'.1
  have c2 : a * u - b * v = t * w := h0.2.symm.trans h0'.2
  have hbr : b = (u - w) / (v + w) * a := by
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination (-1 : ℂ) * c2 + w * c1
  have ht : t = 2 * Real.cos φ / (v + w) * a := by
    rw [← c1, hbr, hcos]
    field_simp
    ring
  have hnv : ‖v + w‖ ^ 2 = 4 * Real.cos ((φ - θ) / 2) ^ 2 := by
    rw [hv, hw, normSq_exp_add_exp, hcos2]
  have hcur : ∀ (z : ℂ) (α : ℝ), (conj z * (z * cexp (I * α))).re = ‖z‖ ^ 2 * Real.cos α := by
    intro z α
    rw [← mul_assoc, conj_mul', ← ofReal_pow, re_ofReal_mul, mul_comm I, exp_ofReal_mul_I_re]
  have htn : ‖t‖ ^ 2 = Real.cos φ ^ 2 / Real.cos ((φ - θ) / 2) ^ 2 * ‖a‖ ^ 2 := by
    rw [ht, norm_mul, norm_div, mul_pow, div_pow, hnv, norm_mul, norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, RCLike.norm_ofNat]
    field_simp
    ring
  refine ⟨a, b, hψ, hbr, ?_, ?_⟩
  · have hwθ : w = cexp (I * (-θ : ℝ)) := by
      rw [hw, ofReal_neg, mul_neg]
    rw [h0'.1, h0'.2, hwθ, hcur, Real.cos_neg, hu, hcur, htn, grapheneTransmission]
    field_simp
  · have hnu : ‖u - w‖ ^ 2 = 2 - 2 * Real.cos (φ + θ) := by
      rw [hu, hw, normSq_exp_sub_exp]
    rw [hbr, norm_mul, norm_div, mul_pow, div_pow, hnu, hnv, grapheneTransmission]
    have e : 2 - 2 * Real.cos (φ + θ)
        = 4 * Real.cos ((φ - θ) / 2) ^ 2 - 4 * (Real.cos φ * Real.cos θ) := by
      rw [← hcos2, Real.cos_add, Real.cos_sub]
      ring
    rw [e]
    field_simp

/-- **Such solutions exist** for every amplitude of the transmitted wave. -/
theorem exists_isGrapheneStep {ky k k' φ θ : ℝ} (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hkφ : ky = k * Real.sin φ) (hkθ : ky = k' * Real.sin θ) (t : ℂ) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ, IsGrapheneStep ky k k' ψ₁ ψ₂ ∧ ∀ x ≥ 0,
      ψ₁ x = t * cexp (-(I * (k' * Real.cos θ * x))) ∧
      ψ₂ x = t * cexp (-(I * θ)) * cexp (-(I * (k' * Real.cos θ * x))) := by
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
  have hexp : ∀ α : ℝ, cexp (I * α) = Real.cos α + Real.sin α * I ∧
      cexp (-(I * α)) = Real.cos α - Real.sin α * I := by
    intro α
    constructor
    · rw [mul_comm, exp_mul_I, ofReal_cos, ofReal_sin]
    · rw [mul_comm, ← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos,
        ofReal_sin, neg_mul, ← sub_eq_add_neg]
  have hpy : ∀ α : ℝ, (Real.sin α : ℂ) ^ 2 + (Real.cos α : ℂ) ^ 2 = 1 := fun α => by
    exact_mod_cast Real.sin_sq_add_cos_sq α
  set u := cexp (I * φ) with hu
  set v := cexp (-(I * φ)) with hv
  set w := cexp (-(I * θ)) with hw
  have huv : u + v ≠ 0 := by
    rw [hu, hv, (hexp φ).1, (hexp φ).2]
    have e : (Real.cos φ : ℂ) + Real.sin φ * I + (Real.cos φ - Real.sin φ * I)
        = (2 * Real.cos φ : ℝ) := by
      push_cast
      ring
    rw [e]
    exact ofReal_ne_zero.2 (mul_pos two_pos hcφ).ne'
  set a := t * (v + w) / (u + v) with ha
  set b := t * (u - w) / (u + v) with hb
  set p : ℝ := k * Real.cos φ with hp
  set q : ℝ := k' * Real.cos θ with hq
  have hwave : ∀ (c d : ℂ) (k x : ℝ), HasDerivAt (fun x : ℝ => c * cexp (I * k * x)
      + d * cexp (-(I * k * x))) (I * k * (c * cexp (I * k * x) - d * cexp (-(I * k * x)))) x := by
    intro c d k x
    have h0 : HasDerivAt (fun x : ℝ => I * k * x) (I * k) x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (I * k)
    refine ((h0.cexp.const_mul c).add (h0.fun_neg.cexp.const_mul d)).congr_deriv ?_
    ring
  set L₁ : ℝ → ℂ := fun x => a * cexp (I * p * x) + b * cexp (-(I * p * x)) with hL₁
  set L₂ : ℝ → ℂ := fun x => a * u * cexp (I * p * x) + -(b * v) * cexp (-(I * p * x)) with hL₂
  set R₁ : ℝ → ℂ := fun x => t * cexp (-(I * q * x)) with hR₁
  set R₂ : ℝ → ℂ := fun x => t * w * cexp (-(I * q * x)) with hR₂
  have h01 : L₁ 0 = R₁ 0 := by
    simp only [hL₁, hR₁, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    rw [← add_div, div_eq_iff huv]
    ring
  have huv1 : u * v = 1 := by rw [hu, hv, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h02 : L₂ 0 = R₂ 0 := by
    simp only [hL₂, hR₂, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_eq_add_neg, ← sub_div, div_eq_iff huv]
    linear_combination (0 : ℂ) * huv1
  have hky1 : (ky : ℂ) = k * Real.sin φ := by exact_mod_cast hkφ
  have hky2 : (ky : ℂ) = k' * Real.sin θ := by exact_mod_cast hkθ
  have hpC : (p : ℂ) = k * Real.cos φ := by exact_mod_cast hp
  have hqC : (q : ℂ) = k' * Real.cos θ := by exact_mod_cast hq
  have hdL₁ : ∀ x, HasDerivAt L₁ (ky * L₁ x + I * k * L₂ x) x := fun x => by
    refine (hwave a b p x).congr_deriv ?_
    simp only [hL₁, hL₂, hpC, hky1]
    rw [hu, hv, (hexp φ).1, (hexp φ).2]
    set e := cexp (I * (k * Real.cos φ) * x)
    set e' := cexp (-(I * (k * Real.cos φ) * x))
    linear_combination (-(k * Real.sin φ * (a * e + b * e'))) * I_sq
  have hdL₂ : ∀ x, HasDerivAt L₂ (I * k * L₁ x - ky * L₂ x) x := fun x => by
    refine (hwave (a * u) (-(b * v)) p x).congr_deriv ?_
    simp only [hL₁, hL₂, hpC, hky1]
    rw [hu, hv, (hexp φ).1, (hexp φ).2]
    set e := cexp (I * (k * Real.cos φ) * x)
    set e' := cexp (-(I * (k * Real.cos φ) * x))
    linear_combination (I * k * a * e + I * k * b * e') * hpy φ
      + (k * Real.sin φ * Real.cos φ * (a * e - b * e')) * I_sq
  have hR : ∀ (c : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => c * cexp (-(I * q * x)))
      (-(I * q) * (c * cexp (-(I * q * x)))) x := fun c x => by
    have := hwave 0 c q x
    simp only [zero_mul, zero_add, zero_sub] at this
    exact this.congr_deriv (by ring)
  have hdR₁ : ∀ x, HasDerivAt R₁ (ky * R₁ x + I * (-k' : ℝ) * R₂ x) x := fun x => by
    refine (hR t x).congr_deriv ?_
    simp only [hR₁, hR₂, hqC, hky2]
    rw [hw, (hexp θ).2]
    generalize Real.cos θ = c
    generalize Real.sin θ = s
    push_cast
    linear_combination (-(k' * s * t * cexp (-(I * (k' * c) * x)))) * I_sq
  have hdR₂ : ∀ x, HasDerivAt R₂ (I * (-k' : ℝ) * R₁ x - ky * R₂ x) x := fun x => by
    refine (hR (t * w) x).congr_deriv ?_
    simp only [hR₁, hR₂, hqC, hky2]
    rw [hw, (hexp θ).2]
    have h := hpy θ
    revert h
    generalize Real.cos θ = c
    generalize Real.sin θ = s
    intro h
    push_cast
    linear_combination (-(I * k' * t * cexp (-(I * (k' * c) * x)))) * h
      + (k' * t * cexp (-(I * (k' * c) * x)) * s * c) * I_sq
  have hcont : ∀ {f f' : ℝ → ℂ}, (∀ x, HasDerivAt f (f' x) x) → Continuous f := fun h =>
    continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have hglue : ∀ (f g : ℝ → ℂ), Continuous f → Continuous g → f 0 = g 0 →
      Continuous fun x => if x ≤ 0 then f x else g x := fun f g hf hg h0 =>
    hf.if_le hg continuous_id continuous_const fun x hx => by
      rw [show x = 0 from hx, h0]
  have hl : ∀ (f g : ℝ → ℂ) (d : ℂ) (x : ℝ), x < 0 → HasDerivAt f d x →
      HasDerivAt (fun x => if x ≤ 0 then f x else g x) d x := fun f g d x hx h => by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact ite_eq_left (le_of_lt hy)
  have hr : ∀ (f g : ℝ → ℂ) (d : ℂ) (x : ℝ), 0 < x → HasDerivAt g d x →
      HasDerivAt (fun x => if x ≤ 0 then f x else g x) d x := fun f g d x hx h => by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ite_eq_right (not_le.2 hy)
  refine ⟨fun x => if x ≤ 0 then L₁ x else R₁ x, fun x => if x ≤ 0 then L₂ x else R₂ x,
    ⟨hglue _ _ (hcont hdL₁) (hcont hdR₁) h01, hglue _ _ (hcont hdL₂) (hcont hdR₂) h02,
      ⟨fun x (hx : x < 0) => ?_, fun x (hx : x < 0) => ?_⟩,
      ⟨fun x (hx : 0 < x) => ?_, fun x (hx : 0 < x) => ?_⟩⟩, fun x hx => ?_⟩
  · simp only [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL₁ x)
  · simp only [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL₂ x)
  · simp only [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR₁ x)
  · simp only [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR₂ x)
  · have e : I * q * x = I * (k' * Real.cos θ * x) := by
      rw [hqC]
      ring
    rcases hx.eq_or_lt with h | h
    · subst h
      simp only [le_refl, ite_true, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
      rw [h01, h02]
      simp only [hR₁, hR₂, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, and_self]
    · simp only [ite_eq_right (not_le.2 h), hR₁, hR₂, e, and_self]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
