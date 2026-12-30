module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.ExponentialHalfLine

/-!
# Klein's paradox for a Dirac particle on a line

A particle with the energy `E > m` meets the step `V(x) = V` for `x > 0`. The stationary Dirac
equation `-i σ_x ψ' + m σ_z ψ + V(x) ψ = E ψ` has, on each side, the plane waves of the momenta
`±q` with `q² = (E - V)² - m²`. The outgoing wave is the one whose **current** points to the right:
`q` has the sign of `E - V + m`. For `V > E + m` that is a wave of negative energy whose momentum
is opposite to its velocity. With `κ = √((V - E + m)(E + m)/((V - E - m)(E - m)))`, the
reflection and transmission coefficients are `R = ((1 - κ)/(1 + κ))²`, `T = 4κ/(1 + κ)²`,
`R + T = 1`, both for `V < E - m` and for `V > E + m`; for `E - m < V < E + m` the reflection is
total. For `V → ∞`, `T → 2p/(E + p)`: no wall is high enough.

## Physical assumptions
The Dirac equation for one particle in a given potential (an input). That the wave on the right
carries current away from the step is the boundary condition of the scattering problem. In the
second quantized theory the transmitted current of Klein's zone is read as the creation of pairs;
that reading is not proved here. Units `ħ = c = 1`.

## Main definitions
- `IsDiracStep m E V ψ₁ ψ₂`: a continuous solution
- `outgoingMomentum m ε`, `diracCurrent`, `kleinKappa m E V`

## Main results
- `IsDiracStep.scattering`, `exists_isDiracStep_scattering`: the coefficients of reflection and
  transmission
- `IsDiracStep.total_reflection`
- `tendsto_kleinTransmission`: `T → 2p/(E + p)` for `V → ∞`

## Not covered
Wave packets and the second quantized field: the creation of pairs at the step.

## References
- O. Klein, *Die Reflexion von Elektronen an einem Potentialsprung nach der relativistischen
  Dynamik von Dirac*, Z. Phys. 53, 157 (1929)
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- A continuous solution `(ψ₁, ψ₂)` of the stationary Dirac equation with the energy `E` and the
step of height `V` at `x = 0`: `ψ₁' = i (E - V(x) + m) ψ₂`, `ψ₂' = i (E - V(x) - m) ψ₁`. -/
structure IsDiracStep (m E V : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) : Prop where
  continuous₁ : Continuous ψ₁
  continuous₂ : Continuous ψ₂
  /-- The first component of the equation on the left. -/
  left₁ : ∀ x < 0, HasDerivAt ψ₁ (I * (E + m) * ψ₂ x) x
  /-- The second component of the equation on the left. -/
  left₂ : ∀ x < 0, HasDerivAt ψ₂ (I * (E - m) * ψ₁ x) x
  /-- The first component of the equation on the right. -/
  right₁ : ∀ x > 0, HasDerivAt ψ₁ (I * (E - V + m) * ψ₂ x) x
  /-- The second component of the equation on the right. -/
  right₂ : ∀ x > 0, HasDerivAt ψ₂ (I * (E - V - m) * ψ₁ x) x

/-- The wave number of the wave with the local energy `ε` whose current points to the right:
`q² = ε² - m²`, positive for positive and negative for negative energies. -/
noncomputable def outgoingMomentum (m ε : ℝ) : ℝ :=
  if 0 < ε then √(ε ^ 2 - m ^ 2) else -√(ε ^ 2 - m ^ 2)

/-- The current `ψ† σ_x ψ`. -/
noncomputable def diracCurrent (z₁ z₂ : ℂ) : ℝ := 2 * (conj z₁ * z₂).re

/-- `κ = √((V - E + m)(E + m)/((V - E - m)(E - m)))`. -/
noncomputable def kleinKappa (m E V : ℝ) : ℝ :=
  √((V - E + m) * (E + m) / ((V - E - m) * (E - m)))

variable {m E V ε q : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}

theorem outgoingMomentum_sq (hm : 0 ≤ m) (h : m < |ε|) :
    outgoingMomentum m ε ^ 2 = ε ^ 2 - m ^ 2 := by
  have h2 : 0 ≤ ε ^ 2 - m ^ 2 := by
    rw [sub_nonneg, ← sq_abs ε]
    exact pow_le_pow_left₀ hm h.le 2
  unfold outgoingMomentum
  split_ifs
  · exact Real.sq_sqrt h2
  · rw [neg_sq, Real.sq_sqrt h2]

/-- The current of the outgoing wave points to the right. -/
theorem outgoingMomentum_mul_pos (hm : 0 ≤ m) (h : m < |ε|) :
    0 < outgoingMomentum m ε * (ε + m) := by
  have h2 : 0 < √(ε ^ 2 - m ^ 2) := by
    rw [Real.sqrt_pos, sub_pos, ← sq_abs ε]
    exact pow_lt_pow_left₀ h hm two_ne_zero
  unfold outgoingMomentum
  split_ifs with hε
  · exact mul_pos h2 (add_pos_of_pos_of_nonneg hε hm)
  · rw [abs_of_nonpos (not_lt.1 hε)] at h
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h2) (by linarith)

/-- The current of the plane wave `((ε + m) a, q a)` is `2 (ε + m) q |a|²`. -/
theorem diracCurrent_planeWave (ε m q : ℝ) (a : ℂ) :
    diracCurrent (((ε + m : ℝ) : ℂ) * a) (q * a) = 2 * (ε + m) * q * ‖a‖ ^ 2 := by
  have e : conj (((ε + m : ℝ) : ℂ) * a) * (q * a) = (((ε + m) * q * ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, conj_ofReal]
    push_cast
    rw [← conj_mul']
    ring
  rw [diracCurrent, e, ofReal_re]
  ring

/-- **The general solution on a half-line**: `f = q ψ₁ + (ε + m) ψ₂` and `g = q ψ₁ - (ε + m) ψ₂`
obey `f' = i q f` and `g' = -i q g`. -/
private theorem hasDerivAt_combination {q : ℂ} (hq : q ^ 2 = (ε : ℂ) ^ 2 - (m : ℂ) ^ 2)
    (σ : ℂ) (hσ : σ ^ 2 = 1) {x : ℝ} (h₁ : HasDerivAt ψ₁ (I * (ε + m) * ψ₂ x) x)
    (h₂ : HasDerivAt ψ₂ (I * (ε - m) * ψ₁ x) x) :
    HasDerivAt (fun x => q * ψ₁ x + σ * (ε + m) * ψ₂ x)
      (σ * I * q * (q * ψ₁ x + σ * (ε + m) * ψ₂ x)) x := by
  refine ((h₁.const_mul q).add (h₂.const_mul (σ * (ε + m)))).congr_deriv ?_
  linear_combination (-(I * (ε + m) * ψ₂ x * q)) * hσ - σ * I * ψ₁ x * hq

/-- The two plane waves on a closed half-line, from the solutions of `f' = ± i q f`. -/
private theorem planeWaves_of_combination {q : ℂ} (hq0 : q ≠ 0) (hε : (ε : ℂ) + m ≠ 0)
    {z₁ z₂ f g e e' : ℂ} (hf : q * z₁ + 1 * (ε + m) * z₂ = f * e)
    (hg : q * z₁ + -1 * (ε + m) * z₂ = g * e') :
    z₁ = (ε + m) * (f / (2 * q * (ε + m)) * e + g / (2 * q * (ε + m)) * e') ∧
      z₂ = q * (f / (2 * q * (ε + m)) * e - g / (2 * q * (ε + m)) * e') := by
  constructor
  · field_simp
    linear_combination hf + hg
  · field_simp
    linear_combination hf - hg

/-- A solution on the left is the sum of an incoming and a reflected wave. -/
theorem IsDiracStep.left_waves (h : IsDiracStep m E V ψ₁ ψ₂) {p : ℝ} (hp : p ≠ 0)
    (hp2 : p ^ 2 = E ^ 2 - m ^ 2) (hE : E + m ≠ 0) :
    ∃ a b : ℂ, ∀ x ≤ 0,
      ψ₁ x = (E + m) * (a * cexp (I * p * x) + b * cexp (-(I * p * x))) ∧
      ψ₂ x = p * (a * cexp (I * p * x) - b * cexp (-(I * p * x))) := by
  have hq : (p : ℂ) ^ 2 = (E : ℂ) ^ 2 - (m : ℂ) ^ 2 := by exact_mod_cast hp2
  have key : ∀ σ : ℂ, σ ^ 2 = 1 → ∀ x ≤ 0, p * ψ₁ x + σ * (E + m) * ψ₂ x
      = (p * ψ₁ 0 + σ * (E + m) * ψ₂ 0) * cexp (σ * I * p * x) := fun σ hσ =>
    eq_mul_exp_Iic ((continuous_const.mul h.continuous₁).add
      (continuous_const.mul h.continuous₂))
      (fun x hx => hasDerivAt_combination hq σ hσ (h.left₁ x hx) (h.left₂ x hx))
  refine ⟨(p * ψ₁ 0 + 1 * (E + m) * ψ₂ 0) / (2 * p * (E + m)),
    (p * ψ₁ 0 + -1 * (E + m) * ψ₂ 0) / (2 * p * (E + m)), fun x hx => ?_⟩
  refine planeWaves_of_combination (ofReal_ne_zero.2 hp) (by exact_mod_cast hE) ?_ ?_
  · rw [key 1 (one_pow 2) x hx, one_mul I]
  · have e : (-1 : ℂ) * I * p * x = -(I * p * x) := by ring
    rw [key (-1) (by ring) x hx, e]

/-- **Scattering by the step**: if `|E| > m`, `|E - V| > m` and only the outgoing wave is present
on the right, with `(ψ₁, ψ₂) = ((E - V + m) t, q t)` at the step, then on the left there is an
incoming wave with the amplitude `a` and a reflected one with `b = a (1 - κ)/(1 + κ)`. The
transmitted current is `T = 4κ/(1 + κ)²` times the incoming one, the reflected one
`R = ((1 - κ)/(1 + κ))²`, and `R + T = 1`. -/
theorem IsDiracStep.scattering (h : IsDiracStep m E V ψ₁ ψ₂) (hm : 0 ≤ m) (hE : m < E)
    (hV : m < |E - V|) {t : ℂ}
    (hout : ∀ x ≥ 0,
      ψ₁ x = (E - V + m : ℝ) * t * cexp (I * outgoingMomentum m (E - V) * x) ∧
      ψ₂ x = outgoingMomentum m (E - V) * t * cexp (I * outgoingMomentum m (E - V) * x)) :
    ∃ a b : ℂ,
      (∀ x ≤ 0, ψ₁ x = (E + m) * (a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          + b * cexp (-(I * √(E ^ 2 - m ^ 2) * x))) ∧
        ψ₂ x = √(E ^ 2 - m ^ 2) * (a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          - b * cexp (-(I * √(E ^ 2 - m ^ 2) * x)))) ∧
      b = (1 - kleinKappa m E V) / (1 + kleinKappa m E V) * a ∧
      diracCurrent (ψ₁ 0) (ψ₂ 0) = 4 * kleinKappa m E V / (1 + kleinKappa m E V) ^ 2
        * diracCurrent ((E + m) * a) (√(E ^ 2 - m ^ 2) * a) ∧
      ((1 - kleinKappa m E V) / (1 + kleinKappa m E V)) ^ 2
        + 4 * kleinKappa m E V / (1 + kleinKappa m E V) ^ 2 = 1 := by
  set p := √(E ^ 2 - m ^ 2) with hp
  set q := outgoingMomentum m (E - V) with hq
  set κ := kleinKappa m E V with hκ
  have hE0 : 0 < E := hm.trans_lt hE
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : 0 < p := Real.sqrt_pos.2 hp2
  have hpsq : p ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt hp2.le
  have hEm : 0 < E + m := add_pos_of_pos_of_nonneg hE0 hm
  have hqsq : q ^ 2 = (E - V) ^ 2 - m ^ 2 := outgoingMomentum_sq hm hV
  have hqpos : 0 < q * (E - V + m) := outgoingMomentum_mul_pos hm hV
  have hε : E - V + m ≠ 0 := right_ne_zero_of_mul hqpos.ne'
  have hε' : E - V - m ≠ 0 := fun h0 => by
    rw [sub_eq_zero] at h0
    rw [h0, abs_of_nonneg hm] at hV
    exact hV.false
  -- `κ` is the ratio of the currents per amplitude
  set κ' := q * (E + m) / ((E - V + m) * p) with hκ'
  have hκ'pos : 0 < κ' := by
    have e : κ' = q * (E - V + m) * ((E + m) / ((E - V + m) ^ 2 * p)) := by
      rw [hκ']
      field_simp
    rw [e]
    exact mul_pos hqpos (div_pos hEm (mul_pos (sq_pos_of_ne_zero hε) hp0))
  have hκκ : κ = κ' := by
    have h1 : E - m ≠ 0 := (sub_pos.2 hE).ne'
    have h2 : V - E - m ≠ 0 := fun h0 => hε (by linear_combination -h0)
    have e : (V - E + m) * (E + m) / ((V - E - m) * (E - m)) = κ' ^ 2 := by
      rw [hκ', div_pow, mul_pow, mul_pow, hqsq, hpsq,
        div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero (pow_ne_zero 2 hε) hp2.ne')]
      ring
    rw [hκ, kleinKappa, e, Real.sqrt_sq hκ'pos.le]
  obtain ⟨a, b, hab⟩ := h.left_waves hp0.ne' hpsq hEm.ne'
  have h0 := hab 0 le_rfl
  have h0' := hout 0 le_rfl
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0 h0'
  have c1 : ((E : ℂ) + m) * (a + b) = (E - V + m : ℝ) * t := h0.1.symm.trans h0'.1
  have c2 : (p : ℂ) * (a - b) = q * t := h0.2.symm.trans h0'.2
  have hεC : ((E - V + m : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hε
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  have hEC : (E : ℂ) + m ≠ 0 := by exact_mod_cast hEm.ne'
  have c3 : a - b = κ' * (a + b) := by
    have e : (κ' : ℂ) = q * (E + m) / ((E - V + m : ℝ) * p) := by
      rw [hκ']
      push_cast
      ring
    rw [e, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hεC hpC)]
    linear_combination ((E - V + m : ℝ) : ℂ) * c2 - (q : ℂ) * c1
  have h1κ : (1 : ℂ) + κ' ≠ 0 := by
    exact_mod_cast (add_pos one_pos hκ'pos).ne'
  have hb : b = (1 - κ) / (1 + κ) * a := by
    rw [hκκ, div_mul_eq_mul_div, eq_div_iff h1κ]
    linear_combination -c3
  have hsum : ((1 - κ) / (1 + κ)) ^ 2 + 4 * κ / (1 + κ) ^ 2 = 1 := by
    have : 1 + κ ≠ 0 := by
      rw [hκκ]
      exact (add_pos one_pos hκ'pos).ne'
    field_simp
    ring
  refine ⟨a, b, hab, hb, ?_, hsum⟩
  have ht : t = ((2 * (E + m) / ((E - V + m) * (1 + κ')) : ℝ) : ℂ) * a := by
    have h1 : a + b = 2 / (1 + κ') * a := by
      rw [hb, hκκ]
      field_simp
      ring
    rw [h1] at c1
    refine mul_left_cancel₀ hεC (c1.symm.trans ?_)
    have h1r : 1 + κ' ≠ 0 := (add_pos one_pos hκ'pos).ne'
    have hεc : (E : ℂ) - V + m ≠ 0 := by exact_mod_cast hε
    push_cast
    field_simp
  rw [h0'.1, h0'.2, diracCurrent_planeWave]
  have hi : diracCurrent ((E + m) * a) (p * a) = 2 * (E + m) * p * ‖a‖ ^ 2 := by
    have := diracCurrent_planeWave E m p a
    push_cast at this
    exact this
  rw [hi, hκκ, ht, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1r : 1 + κ' ≠ 0 := (add_pos one_pos hκ'pos).ne'
  have hqe : q = κ' * ((E - V + m) * p) / (E + m) := by
    rw [hκ']
    field_simp
  rw [hqe]
  field_simp
  ring

/-- **Such solutions exist**, for every amplitude of the transmitted wave. -/
theorem exists_isDiracStep_scattering (hm : 0 ≤ m) (hE : m < E) (hV : m < |E - V|) (t : ℂ) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ, IsDiracStep m E V ψ₁ ψ₂ ∧ ∀ x ≥ 0,
      ψ₁ x = (E - V + m : ℝ) * t * cexp (I * outgoingMomentum m (E - V) * x) ∧
      ψ₂ x = outgoingMomentum m (E - V) * t * cexp (I * outgoingMomentum m (E - V) * x) := by
  set p := √(E ^ 2 - m ^ 2) with hp
  set q := outgoingMomentum m (E - V) with hq
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hp2).ne'
  have hEm : (E : ℂ) + m ≠ 0 := by
    exact_mod_cast (add_pos_of_pos_of_nonneg (hm.trans_lt hE) hm).ne'
  have hpsq : (p : ℂ) ^ 2 = (E : ℂ) ^ 2 - (m : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hp2.le
  have hqsq : (q : ℂ) ^ 2 = ((E - V : ℝ) : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
    exact_mod_cast outgoingMomentum_sq hm hV
  set a : ℂ := ((E - V + m : ℝ) * t / (E + m) + q * t / p) / 2 with ha
  set b : ℂ := ((E - V + m : ℝ) * t / (E + m) - q * t / p) / 2 with hb
  have hwave : ∀ (c d k : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => c * cexp (I * k * x)
      + d * cexp (-(I * k * x))) (I * k * (c * cexp (I * k * x) - d * cexp (-(I * k * x)))) x := by
    intro c d k x
    have h0 : HasDerivAt (fun x : ℝ => I * k * x) (I * k) x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (I * k)
    refine ((h0.cexp.const_mul c).add (h0.fun_neg.cexp.const_mul d)).congr_deriv ?_
    ring
  set L₁ : ℝ → ℂ := fun x => (E + m) * (a * cexp (I * p * x) + b * cexp (-(I * p * x))) with hL₁
  set L₂ : ℝ → ℂ := fun x => p * (a * cexp (I * p * x) - b * cexp (-(I * p * x))) with hL₂
  set R₁ : ℝ → ℂ := fun x => (E - V + m : ℝ) * t * cexp (I * q * x) with hR₁
  set R₂ : ℝ → ℂ := fun x => q * t * cexp (I * q * x) with hR₂
  have h01 : L₁ 0 = R₁ 0 := by
    simp only [hL₁, hR₁, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    field_simp
    ring
  have h02 : L₂ 0 = R₂ 0 := by
    simp only [hL₂, hR₂, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    field_simp
    ring
  have hdL₁ : ∀ x, HasDerivAt L₁ (I * (E + m) * L₂ x) x := fun x => by
    refine ((hwave a b p x).const_mul _).congr_deriv ?_
    simp only [hL₂]
    ring
  have hdL₂ : ∀ x, HasDerivAt L₂ (I * (E - m) * L₁ x) x := fun x => by
    have h := (hwave a (-b) p x).const_mul (p : ℂ)
    simp only [neg_mul, ← sub_eq_add_neg, sub_neg_eq_add] at h
    refine h.congr_deriv ?_
    simp only [hL₁]
    linear_combination I * (a * cexp (I * p * x) + b * cexp (-(I * p * x))) * hpsq
  have hR : ∀ (c : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => c * cexp (I * q * x))
      (I * q * (c * cexp (I * q * x))) x := fun c x => by
    have := hwave c 0 q x
    simpa only [zero_mul, add_zero, sub_zero] using this
  have hdR₁ : ∀ x, HasDerivAt R₁ (I * (E - V + m) * R₂ x) x := fun x => by
    refine (hR _ x).congr_deriv ?_
    simp only [hR₂]
    push_cast
    ring
  have hdR₂ : ∀ x, HasDerivAt R₂ (I * (E - V - m) * R₁ x) x := fun x => by
    refine (hR _ x).congr_deriv ?_
    simp only [hR₁]
    push_cast at hqsq ⊢
    linear_combination I * t * cexp (I * q * x) * hqsq
  have hglue : ∀ (f g : ℝ → ℂ), Continuous f → Continuous g → f 0 = g 0 →
      Continuous fun x => if x ≤ 0 then f x else g x := fun f g hf hg h0 =>
    hf.if_le hg continuous_id continuous_const fun x hx => by
      rw [show x = 0 from hx, h0]
  have hcont : ∀ {f f' : ℝ → ℂ}, (∀ x, HasDerivAt f (f' x) x) → Continuous f := fun h =>
    continuous_iff_continuousAt.2 fun x => (h x).continuousAt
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
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL₁ x)
  · rw [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL₂ x)
  · rw [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR₁ x)
  · rw [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR₂ x)
  · rcases hx.eq_or_lt with h | h
    · subst h
      simp only [le_refl, ite_true]
      exact ⟨h01, h02⟩
    · simp only [ite_eq_right (not_le.2 h)]
      exact ⟨rfl, rfl⟩

/-- **Total reflection**: for `|E - V| < m < E` a solution that stays bounded has a reflected wave
of the same intensity as the incoming one. -/
theorem IsDiracStep.total_reflection (h : IsDiracStep m E V ψ₁ ψ₂) (hE : m < E)
    (hV : |E - V| < m) (hb₁ : ∃ M, ∀ x ≥ 0, ‖ψ₁ x‖ ≤ M) (hb₂ : ∃ M, ∀ x ≥ 0, ‖ψ₂ x‖ ≤ M) :
    ∃ a b : ℂ,
      (∀ x ≤ 0, ψ₁ x = (E + m) * (a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          + b * cexp (-(I * √(E ^ 2 - m ^ 2) * x))) ∧
        ψ₂ x = √(E ^ 2 - m ^ 2) * (a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          - b * cexp (-(I * √(E ^ 2 - m ^ 2) * x)))) ∧
      ‖b‖ = ‖a‖ := by
  have hm : 0 < m := (abs_nonneg _).trans_lt hV
  have hE0 : 0 < E := hm.trans hE
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm.le two_ne_zero)
  set p := √(E ^ 2 - m ^ 2) with hp
  have hp0 : 0 < p := Real.sqrt_pos.2 hp2
  set l := √(m ^ 2 - (E - V) ^ 2) with hl
  have hl2 : 0 < m ^ 2 - (E - V) ^ 2 := by
    rw [sub_pos, ← sq_abs (E - V)]
    exact pow_lt_pow_left₀ hV (abs_nonneg _) two_ne_zero
  have hl0 : 0 < l := Real.sqrt_pos.2 hl2
  have hlsq : (I * l) ^ 2 = ((E - V : ℝ) : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
    have : (l : ℂ) ^ 2 = (m : ℂ) ^ 2 - ((E - V : ℝ) : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hl2.le
    rw [mul_pow, I_sq, this]
    ring
  have hεm : E - V + m ≠ 0 := by
    have := (abs_lt.1 hV).1
    exact fun h0 => by linarith
  -- the growing solution is absent
  set g : ℝ → ℂ := fun x => I * l * ψ₁ x + -1 * ((E - V : ℝ) + m) * ψ₂ x with hg
  have hgc : Continuous g :=
    (continuous_const.mul h.continuous₁).add (continuous_const.mul h.continuous₂)
  have hgx : ∀ x ≥ 0, g x = g 0 * cexp (l * x) := by
    have e : -1 * I * (I * l) = (l : ℂ) := by
      linear_combination (-(l : ℂ)) * I_mul_I
    refine eq_mul_exp_Ici hgc fun x hx => ?_
    have h₁ := h.right₁ x hx
    have h₂ := h.right₂ x hx
    have := hasDerivAt_combination (ε := E - V) (m := m) (ψ₁ := ψ₁) (ψ₂ := ψ₂) hlsq (-1)
      (by ring) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    rwa [e] at this
  have hg0 : g 0 = 0 := by
    obtain ⟨M₁, hM₁⟩ := hb₁
    obtain ⟨M₂, hM₂⟩ := hb₂
    have hbound : ∀ x ≥ 0, ‖g 0‖ * Real.exp (l * x)
        ≤ ‖I * l‖ * M₁ + ‖-1 * (((E - V : ℝ) : ℂ) + m)‖ * M₂ := by
      intro x hx
      have e : ‖g x‖ = ‖g 0‖ * Real.exp (l * x) := by
        rw [hgx x hx, norm_mul, ← ofReal_mul, norm_exp_ofReal]
      rw [← e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      · exact mul_le_mul_of_nonneg_left (hM₁ x hx) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hM₂ x hx) (norm_nonneg _)
    by_contra hne
    have htop : Tendsto (fun x => ‖g 0‖ * Real.exp (l * x)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hl0)).const_mul_atTop
        (norm_pos_iff.2 hne)
    obtain ⟨x, hx1, hx2⟩ := ((htop.eventually_gt_atTop
      (‖I * l‖ * M₁ + ‖-1 * (((E - V : ℝ) : ℂ) + m)‖ * M₂)).and (eventually_ge_atTop 0)).exists
    exact (hbound x hx2).not_gt hx1
  have hpsq : p ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt hp2.le
  obtain ⟨a, b, hab⟩ := h.left_waves hp0.ne' hpsq (add_pos hE0 hm).ne'
  refine ⟨a, b, hab, ?_⟩
  have h0 := hab 0 le_rfl
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  set c : ℂ := I * l * (E + m) / ((E - V + m : ℝ) * p) with hc
  have hεC : ((E - V + m : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hεm
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  have hrel : a - b = c * (a + b) := by
    rw [hc, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hεC hpC)]
    have := hg0
    simp only [hg, h0.1, h0.2] at this
    push_cast at this ⊢
    linear_combination -this
  -- `c` is imaginary
  set s : ℝ := l * (E + m) / ((E - V + m) * p) with hs
  have hcs : c = s * I := by
    rw [hc, hs]
    push_cast
    ring
  rw [hcs] at hrel
  have h1 : b * (1 + s * I) = a * (1 - s * I) := by linear_combination -hrel
  have h2 : ‖(1 : ℂ) + s * I‖ = ‖(1 : ℂ) - s * I‖ := by
    rw [← norm_conj, map_add, map_mul, map_one, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
  have h3 : ‖(1 : ℂ) - s * I‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 => by
    have := congrArg re h0
    simp at this
  have := congrArg norm h1
  rw [norm_mul, norm_mul, h2] at this
  exact mul_right_cancel₀ h3 this

/-- **No wall is high enough**: for `V → ∞` the transmission tends to `2p/(E + p)`. -/
theorem tendsto_kleinTransmission (hm : 0 ≤ m) (hE : m < E) :
    Tendsto (fun V => 4 * kleinKappa m E V / (1 + kleinKappa m E V) ^ 2) atTop
      (𝓝 (2 * √(E ^ 2 - m ^ 2) / (E + √(E ^ 2 - m ^ 2)))) := by
  set p := √(E ^ 2 - m ^ 2) with hp
  have hE0 : 0 < E := hm.trans_lt hE
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : 0 < p := Real.sqrt_pos.2 hp2
  have hpsq : p ^ 2 = E ^ 2 - m ^ 2 := Real.sq_sqrt hp2.le
  have hEm : E - m ≠ 0 := (sub_pos.2 hE).ne'
  have hκ : Tendsto (kleinKappa m E) atTop (𝓝 ((E + m) / p)) := by
    have h1 : Tendsto (fun V => V - E - m) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-E - m) tendsto_id).congr fun V => by
        rw [id_eq]
        ring
    have h2 : Tendsto (fun V => (1 + 2 * m / (V - E - m)) * ((E + m) / (E - m))) atTop
        (𝓝 ((1 + 0) * ((E + m) / (E - m)))) :=
      ((tendsto_const_nhds.div_atTop h1).const_add 1).mul_const _
    rw [add_zero, one_mul] at h2
    have h3 := h2.sqrt
    have e : √((E + m) / (E - m)) = (E + m) / p := by
      have h4 : (E + m) / (E - m) = ((E + m) / p) ^ 2 := by
        rw [div_pow, hpsq, div_eq_div_iff hEm hp2.ne']
        ring
      rw [h4, Real.sqrt_sq (div_nonneg (by linarith) hp0.le)]
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 0] with V hV
    rw [kleinKappa]
    congr 1
    have := hV.ne'
    field_simp
    ring
  have hpos : 0 < 1 + (E + m) / p := add_pos one_pos (div_pos (by linarith) hp0)
  have h := (hκ.const_mul 4).div ((hκ.const_add 1).pow 2) (pow_ne_zero 2 hpos.ne')
  have e : 4 * ((E + m) / p) / (1 + (E + m) / p) ^ 2 = 2 * p / (E + p) := by
    have h1 : p + (E + m) ≠ 0 := (add_pos hp0 (by linarith)).ne'
    have h2 : E + p ≠ 0 := (add_pos hE0 hp0).ne'
    field_simp
    linear_combination (-2 : ℝ) * hpsq
  rw [e] at h
  exact h

end PhysicsMath.QuantumFieldTheory.ParticleCreation
