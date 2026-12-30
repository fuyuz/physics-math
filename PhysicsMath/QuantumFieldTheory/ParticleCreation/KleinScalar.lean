module

public import PhysicsMath.QuantumFieldTheory.ParticleCreation.KleinStep

/-!
# Klein's paradox for a scalar particle

A particle without spin with the energy `E > m` meets the step `V(x) = V` for `x > 0`. The
stationary Klein–Gordon equation is `(E - V(x))² φ = -φ'' + m² φ`. The outgoing wave on the right,
`t e^(iqx)`, has `q² = (E - V)² - m²` with the sign of `E - V`, which is that of its group velocity
`q/(E - V)`. For `V > E + m` then `q < 0`: the reflected current is **larger** than the incoming
one, `R = ((p + |q|)/(p - |q|))²`, the current `q |t|²` on the right is negative although the wave
runs to the right — the transmitted charge `(E - V) |φ|²` has the opposite sign — and
`R - |T| = 1`. Bosons stimulate the creation of pairs, where fermions block it (`KleinStep.lean`,
`R ≤ 1`). At `V = 2E` there is no solution with an incoming wave at all, while waves that only go
out exist.

## Physical assumptions
The Klein–Gordon equation for a charged field in a given potential (an input). The choice of the
outgoing wave by its group velocity is the boundary condition of the scattering problem. The
creation of pairs, which this current describes in the second quantized theory, is not proved
here. Units `ħ = c = 1`.

## Main definitions
- `IsKleinGordonStep m E V φ φ'`, `kleinGordonCurrent`

## Main results
- `IsKleinGordonStep.scattering`, `exists_isKleinGordonStep`
- `IsKleinGordonStep.klein_zone`: `R - |T| = 1` with `R > 1`
- `IsKleinGordonStep.incoming_eq_zero`: the resonance `V = 2E`

## Not covered
Wave packets, total reflection for `|E - V| < m`, and the second quantized field.

## References
- O. Klein, *Die Reflexion von Elektronen an einem Potentialsprung nach der relativistischen
  Dynamik von Dirac*, Z. Phys. 53, 157 (1929)
-/

@[expose] public section

open Complex Set PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

/-- A solution of `(E - V(x))² φ = -φ'' + m² φ` with the step of height `V` at `x = 0`, with a
continuous value and derivative. -/
structure IsKleinGordonStep (m E V : ℝ) (φ φ' : ℝ → ℂ) : Prop where
  continuous : Continuous φ
  continuous_deriv : Continuous φ'
  /-- `φ'` is the derivative of `φ` on the left. -/
  left : ∀ x < 0, HasDerivAt φ (φ' x) x
  /-- The equation on the left. -/
  left_deriv : ∀ x < 0, HasDerivAt φ' (((m : ℂ) ^ 2 - (E : ℂ) ^ 2) * φ x) x
  /-- `φ'` is the derivative of `φ` on the right. -/
  right : ∀ x > 0, HasDerivAt φ (φ' x) x
  /-- The equation on the right. -/
  right_deriv : ∀ x > 0, HasDerivAt φ' (((m : ℂ) ^ 2 - ((E : ℂ) - V) ^ 2) * φ x) x

/-- The conserved current `Im (φ̄ φ')` of the Klein–Gordon equation. -/
noncomputable def kleinGordonCurrent (z z' : ℂ) : ℝ := (conj z * z').im

theorem kleinGordonCurrent_planeWave (k : ℝ) (a : ℂ) :
    kleinGordonCurrent a (I * k * a) = k * ‖a‖ ^ 2 := by
  have e : conj a * (I * k * a) = ((k * ‖a‖ ^ 2 : ℝ) : ℂ) * I := by
    push_cast
    rw [← conj_mul']
    ring
  rw [kleinGordonCurrent, e, Complex.mul_I_im, ofReal_re]

variable {m E V : ℝ} {φ φ' : ℝ → ℂ}

/-- A solution on the left is the sum of an incoming and a reflected wave. -/
theorem IsKleinGordonStep.left_waves (h : IsKleinGordonStep m E V φ φ') {p : ℝ} (hp : p ≠ 0)
    (hp2 : p ^ 2 = E ^ 2 - m ^ 2) :
    ∃ a b : ℂ, ∀ x ≤ 0, φ x = a * cexp (I * p * x) + b * cexp (-(I * p * x)) ∧
      φ' x = I * p * (a * cexp (I * p * x) - b * cexp (-(I * p * x))) := by
  have hq : (p : ℂ) ^ 2 = (E : ℂ) ^ 2 - (m : ℂ) ^ 2 := by exact_mod_cast hp2
  have key : ∀ σ : ℂ, σ ^ 2 = 1 → ∀ x ≤ 0, p * φ x + σ * I * φ' x
      = (p * φ 0 + σ * I * φ' 0) * cexp (-σ * I * p * x) := fun σ hσ =>
    eq_mul_exp_Iic ((continuous_const.mul h.continuous).add
      (continuous_const.mul h.continuous_deriv)) fun x hx => by
      refine (((h.left x hx).const_mul (p : ℂ)).add
        ((h.left_deriv x hx).const_mul (σ * I))).congr_deriv ?_
      linear_combination (σ * I * φ x) * hq + (p * φ' x * σ ^ 2) * I_mul_I - (p * φ' x) * hσ
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  refine ⟨(p * φ 0 + -1 * I * φ' 0) / (2 * p), (p * φ 0 + 1 * I * φ' 0) / (2 * p),
    fun x hx => ?_⟩
  have h1 := key (-1) (by ring) x hx
  have h2 := key 1 (one_pow 2) x hx
  have e1 : -(-1 : ℂ) * I * p * x = I * p * x := by ring
  have e2 : -(1 : ℂ) * I * p * x = -(I * p * x) := by ring
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← h1, ← h2, eq_div_iff
      (mul_ne_zero two_ne_zero hpC)]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, ← h1, ← h2, mul_div_assoc',
      eq_div_iff (mul_ne_zero two_ne_zero hpC)]
    linear_combination (2 * (p : ℂ) * φ' x) * I_mul_I

/-- **Scattering by the step**: if only the outgoing wave `t e^(iqx)` is present on the right,
then the amplitudes of the incoming and the reflected wave on the left obey `2 p a = (p + q) t`
and `2 p b = (p - q) t`, and the current `q |t|²` on the right is that on the left. -/
theorem IsKleinGordonStep.scattering (h : IsKleinGordonStep m E V φ φ') (hm : 0 ≤ m) (hE : m < E)
    {q : ℝ} {t : ℂ} (hout : ∀ x ≥ 0, φ x = t * cexp (I * q * x) ∧
      φ' x = I * q * (t * cexp (I * q * x))) :
    ∃ a b : ℂ,
      (∀ x ≤ 0, φ x = a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          + b * cexp (-(I * √(E ^ 2 - m ^ 2) * x)) ∧
        φ' x = I * √(E ^ 2 - m ^ 2) * (a * cexp (I * √(E ^ 2 - m ^ 2) * x)
          - b * cexp (-(I * √(E ^ 2 - m ^ 2) * x)))) ∧
      (2 * √(E ^ 2 - m ^ 2) : ℝ) * a = (√(E ^ 2 - m ^ 2) + q : ℝ) * t ∧
      (2 * √(E ^ 2 - m ^ 2) : ℝ) * b = (√(E ^ 2 - m ^ 2) - q : ℝ) * t ∧
      kleinGordonCurrent (φ 0) (φ' 0) = q * ‖t‖ ^ 2 ∧
      √(E ^ 2 - m ^ 2) * (‖a‖ ^ 2 - ‖b‖ ^ 2) = q * ‖t‖ ^ 2 := by
  set p := √(E ^ 2 - m ^ 2) with hp
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : 0 < p := Real.sqrt_pos.2 hp2
  obtain ⟨a, b, hab⟩ := h.left_waves hp0.ne' (Real.sq_sqrt hp2.le)
  have h0 := hab 0 le_rfl
  have h0' := hout 0 le_rfl
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0 h0'
  have c1 : a + b = t := h0.1.symm.trans h0'.1
  have c2 : (p : ℂ) * (a - b) = q * t := by
    have := h0.2.symm.trans h0'.2
    exact mul_left_cancel₀ I_ne_zero (by rw [← mul_assoc, this, mul_assoc])
  have ha : (2 * p : ℝ) * a = (p + q : ℝ) * t := by
    push_cast
    linear_combination (p : ℂ) * c1 + c2
  have hb : (2 * p : ℝ) * b = (p - q : ℝ) * t := by
    push_cast
    linear_combination (p : ℂ) * c1 - c2
  refine ⟨a, b, hab, ha, hb, ?_, ?_⟩
  · rw [h0'.1, h0'.2, kleinGordonCurrent_planeWave]
  · have h1 := congrArg (fun z : ℂ => ‖z‖ ^ 2) ha
    have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) hb
    simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1 h2
    refine mul_left_cancel₀ (mul_ne_zero four_ne_zero hp0.ne') ?_
    linear_combination h1 - h2

/-- **Such solutions exist** for every amplitude of the outgoing wave, if `q² = (E - V)² - m²`. -/
theorem exists_isKleinGordonStep (hm : 0 ≤ m) (hE : m < E) {q : ℝ}
    (hq : q ^ 2 = (E - V) ^ 2 - m ^ 2) (t : ℂ) :
    ∃ φ φ' : ℝ → ℂ, IsKleinGordonStep m E V φ φ' ∧ ∀ x ≥ 0,
      φ x = t * cexp (I * q * x) ∧ φ' x = I * q * (t * cexp (I * q * x)) := by
  set p := √(E ^ 2 - m ^ 2) with hp
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hp2).ne'
  have hpsq : (p : ℂ) ^ 2 = (E : ℂ) ^ 2 - (m : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hp2.le
  have hqsq : (q : ℂ) ^ 2 = ((E : ℂ) - V) ^ 2 - (m : ℂ) ^ 2 := by exact_mod_cast hq
  set a : ℂ := (t + q * t / p) / 2 with ha
  set b : ℂ := (t - q * t / p) / 2 with hb
  have hwave : ∀ (c d k : ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => c * cexp (I * k * x)
      + d * cexp (-(I * k * x))) (I * k * (c * cexp (I * k * x) - d * cexp (-(I * k * x)))) x := by
    intro c d k x
    have h0 : HasDerivAt (fun x : ℝ => I * k * x) (I * k) x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (I * k)
    refine ((h0.cexp.const_mul c).add (h0.fun_neg.cexp.const_mul d)).congr_deriv ?_
    ring
  set L : ℝ → ℂ := fun x => a * cexp (I * p * x) + b * cexp (-(I * p * x)) with hL
  set L' : ℝ → ℂ := fun x => I * p * (a * cexp (I * p * x) - b * cexp (-(I * p * x))) with hL'
  set R : ℝ → ℂ := fun x => t * cexp (I * q * x) with hR
  set R' : ℝ → ℂ := fun x => I * q * (t * cexp (I * q * x)) with hR'
  have h01 : L 0 = R 0 := by
    simp only [hL, hR, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    ring
  have h02 : L' 0 = R' 0 := by
    simp only [hL', hR', ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one, ha, hb]
    field_simp
    ring
  have hdL : ∀ x, HasDerivAt L (L' x) x := hwave a b p
  have hdL' : ∀ x, HasDerivAt L' (((m : ℂ) ^ 2 - (E : ℂ) ^ 2) * L x) x := fun x => by
    have h := (hwave a (-b) p x).const_mul (I * p)
    simp only [neg_mul, ← sub_eq_add_neg, sub_neg_eq_add] at h
    refine h.congr_deriv ?_
    simp only [hL]
    linear_combination (a * cexp (I * p * x) + b * cexp (-(I * p * x)))
      * ((p : ℂ) ^ 2 * I_mul_I - hpsq)
  have hdR : ∀ x, HasDerivAt R (R' x) x := fun x => by
    have := hwave t 0 q x
    simp only [zero_mul, add_zero, sub_zero] at this
    exact this
  have hdR' : ∀ x, HasDerivAt R' (((m : ℂ) ^ 2 - ((E : ℂ) - V) ^ 2) * R x) x := fun x => by
    refine ((hdR x).const_mul (I * q)).congr_deriv ?_
    simp only [hR, hR']
    linear_combination (t * cexp (I * q * x)) * ((q : ℂ) ^ 2 * I_mul_I - hqsq)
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
  refine ⟨fun x => if x ≤ 0 then L x else R x, fun x => if x ≤ 0 then L' x else R' x,
    ⟨hglue _ _ (hcont hdL) (hcont hdR) h01, hglue _ _ (hcont hdL') (hcont hdR') h02,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL x)
  · rw [ite_eq_left hx.le]
    exact hl _ _ _ _ hx (hdL' x)
  · rw [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR x)
  · rw [ite_eq_right (not_le.2 hx)]
    exact hr _ _ _ _ hx (hdR' x)
  · rcases hx.eq_or_lt with h | h
    · subst h
      simp only [le_refl, ite_true]
      exact ⟨h01, h02⟩
    · simp only [ite_eq_right (not_le.2 h)]
      exact ⟨rfl, rfl⟩

/-- **Klein's zone** `V > E + m`: with `k = √((V - E)² - m²)` the outgoing wave is `t e^(-ikx)`.
If `V ≠ 2E`, the reflected wave has `R = ((p + k)/(p - k))² > 1` times the incoming intensity, the
current on the right is `T = -4pk/(p - k)²` times the incoming one, and `R + T = 1`, that is
`R - |T| = 1`. -/
theorem IsKleinGordonStep.klein_zone (h : IsKleinGordonStep m E V φ φ') (hm : 0 ≤ m)
    (hE : m < E) (hV : E + m < V) (hres : V ≠ 2 * E) {t : ℂ}
    (hout : ∀ x ≥ 0, φ x = t * cexp (I * outgoingMomentum m (E - V) * x) ∧
      φ' x = I * outgoingMomentum m (E - V) * (t * cexp (I * outgoingMomentum m (E - V) * x))) :
    let p := √(E ^ 2 - m ^ 2)
    let k := √((V - E) ^ 2 - m ^ 2)
    outgoingMomentum m (E - V) = -k ∧ ∃ a b : ℂ,
      (∀ x ≤ 0, φ x = a * cexp (I * p * x) + b * cexp (-(I * p * x))) ∧
      ‖b‖ ^ 2 = ((p + k) / (p - k)) ^ 2 * ‖a‖ ^ 2 ∧
      kleinGordonCurrent (φ 0) (φ' 0)
        = -(4 * p * k / (p - k) ^ 2) * kleinGordonCurrent a (I * p * a) ∧
      ((p + k) / (p - k)) ^ 2 - 4 * p * k / (p - k) ^ 2 = 1 ∧ 1 < ((p + k) / (p - k)) ^ 2 := by
  intro p k
  have hE0 : 0 < E := hm.trans_lt hE
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hk2 : 0 < (V - E) ^ 2 - m ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) hm two_ne_zero)
  have hp0 : 0 < p := Real.sqrt_pos.2 hp2
  have hk0 : 0 < k := Real.sqrt_pos.2 hk2
  have hpk : p - k ≠ 0 := fun h0 => by
    have h1 := congrArg (· ^ 2) (sub_eq_zero.1 h0)
    simp only [p, k, Real.sq_sqrt hp2.le, Real.sq_sqrt hk2.le] at h1
    have h2 : V * (V - 2 * E) = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hres (by linarith)
  have hq : outgoingMomentum m (E - V) = -k := by
    rw [outgoingMomentum, ite_eq_right (by linarith : ¬0 < E - V), ← neg_sub V E, neg_sq]
  obtain ⟨a, b, hab, ha, hb, hj, -⟩ := h.scattering hm hE hout
  rw [hq] at ha hb hj
  refine ⟨hq, a, b, fun x hx => (hab x hx).1, ?_⟩
  have hpkC : (p : ℂ) - k ≠ 0 := by exact_mod_cast hpk
  have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  have ht : t = (2 * p / (p - k) : ℝ) * a := by
    have e : (2 * p : ℝ) * a = ((p - k : ℝ) : ℂ) * t := by
      rw [ha, ← sub_eq_add_neg]
    push_cast at e ⊢
    field_simp
    linear_combination -e
  have hb' : b = ((p + k) / (p - k) : ℝ) * a := by
    have e : (2 * p : ℝ) * b = ((p + k : ℝ) : ℂ) * t := by
      rw [hb, sub_neg_eq_add]
    rw [ht] at e
    refine mul_left_cancel₀ (ofReal_ne_zero.2 (mul_ne_zero two_ne_zero hp0.ne')) (e.trans ?_)
    push_cast
    field_simp
  have hsum : ((p + k) / (p - k)) ^ 2 - 4 * p * k / (p - k) ^ 2 = 1 := by
    field_simp
    ring
  refine ⟨?_, ?_, hsum, ?_⟩
  · rw [hb', norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · rw [hj, kleinGordonCurrent_planeWave, ht, norm_mul, norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs]
    field_simp
    ring
  · have : 0 < 4 * p * k / (p - k) ^ 2 :=
      div_pos (by positivity) (sq_pos_of_ne_zero hpk)
    linarith

/-- **The resonance `V = 2E`**: there the outgoing wave on the right is matched by a wave on the
left that only goes out; no solution has an incoming wave. -/
theorem IsKleinGordonStep.incoming_eq_zero (h : IsKleinGordonStep m E V φ φ') (hm : 0 ≤ m)
    (hE : m < E) {t : ℂ}
    (hout : ∀ x ≥ 0, φ x = t * cexp (-(I * √(E ^ 2 - m ^ 2) * x)) ∧
      φ' x = -(I * √(E ^ 2 - m ^ 2)) * (t * cexp (-(I * √(E ^ 2 - m ^ 2) * x)))) :
    ∀ x ≤ 0, φ x = t * cexp (-(I * √(E ^ 2 - m ^ 2) * x)) := by
  set p := √(E ^ 2 - m ^ 2) with hp
  have hp2 : 0 < E ^ 2 - m ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hE hm two_ne_zero)
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hp2).ne'
  have e : ∀ x : ℝ, I * ((-p : ℝ) : ℂ) * x = -(I * p * x) := fun x => by
    push_cast
    ring
  have e' : I * ((-p : ℝ) : ℂ) = -(I * p) := by
    push_cast
    ring
  obtain ⟨a, b, hab, ha, hb, -⟩ := h.scattering hm hE (q := -p) (t := t) fun x hx => by
    rw [e, e']
    exact hout x hx
  rw [← hp] at ha hb hab
  have ha0 : a = 0 := by
    rw [add_neg_cancel, ofReal_zero, zero_mul] at ha
    exact (mul_eq_zero.1 ha).resolve_left
      (ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (ofReal_ne_zero.1 hp0)))
  have hbt : b = t := by
    have h2 : ((2 * p : ℝ) : ℂ) * b = ((2 * p : ℝ) : ℂ) * t := by
      rw [hb, sub_neg_eq_add, two_mul]
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (ofReal_ne_zero.1 hp0))) h2
  intro x hx
  rw [(hab x hx).1, ha0, hbt, zero_mul, zero_add]

end PhysicsMath.QuantumFieldTheory.ParticleCreation
