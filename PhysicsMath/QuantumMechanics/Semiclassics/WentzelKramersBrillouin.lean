module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.LiouvilleGreen
public import PhysicsMath.QuantumMechanics.OneDimension.Stationary

/-!
# The approximation of Wentzel, Kramers and Brillouin with a bound of its error

A particle of energy `E` on a line in a potential `V`. Where `E > V` it has the classical momentum
`p = √(2m(E - V))`, and the solutions of the Schrödinger equation are close to
`p^{-1/2} e^{±iS/ħ}`, `S = ∫ p`. Where `E < V`, with `κ = √(2m(V - E))`, they are close to
`κ^{-1/2} e^{±S/ħ}`. Both statements hold for **every** `ħ`, with an explicit bound of the error
of the order `ħ`, controlled by `∫ p^{-1/2} |(p^{-1/2})''|` (Olver).

So the probability to find a particle with a travelling wave is inversely proportional to its
classical velocity.

## Physical assumptions
- The time-independent Schrödinger equation with a real potential. The potential is an input that
  describes the system. No approximation is made: the functions `p^{-1/2} e^{±iS/ħ}` are compared
  with exact solutions.

## Main definitions
- `momentumOf`, `decayMomentumOf`: the momentum profiles `√(2m(E - V))` and `√(2m(V - E))` of a
  potential with two derivatives, as examples of `SmoothPositive`

## Main results
- `IsStationaryState.norm_sub_waves_le`: **every** solution in the allowed region is close to a
  combination of the two waves
- `IsStationaryState.norm_sub_wave_le`: the solution that starts like `p^{-1/2} e^{±iS/ħ}`
- `tendstoUniformlyOn_momentum_mul_norm_sq`: `p |ψ|² → 1` uniformly for `ħ → 0`
- `IsStationaryState.norm_sub_growing_le`, `IsStationaryState.norm_sub_decaying_le`: the
  forbidden region

## Not covered
Turning points, where `E = V` (see `Bouncer.lean` for a linear potential); potentials without a
second derivative.

## References
- G. Wentzel, *Eine Verallgemeinerung der Quantenbedingungen für die Zwecke der Wellenmechanik*,
  Z. Phys. **38**, 518 (1926)
- H. A. Kramers, *Wellenmechanik und halbzahlige Quantisierung*, Z. Phys. **39**, 828 (1926)
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Set Real Filter Topology
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Semiclassics

open Mathematics OneDimension Complex

/-- The classical momentum `√(2m(E - V))` in the allowed region `V < E` of a potential with two
derivatives. -/
noncomputable def momentumOf {a b m E : ℝ} (hm : 0 < m) (V dV ddV : ℝ → ℝ) (hV : Continuous V)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt V (dV x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt dV (ddV x) x)
    (h3 : ContinuousOn ddV (Icc a b)) (hE : ∀ x ∈ Icc a b, V x < E) : SmoothPositive a b :=
  .sqrt (fun x => 2 * m * (E - V x)) (fun x => 2 * m * -dV x) (fun x => 2 * m * -ddV x)
    (continuous_const.mul (continuous_const.sub hV))
    (fun x hx => ((h1 x hx).const_sub E).const_mul (2 * m))
    (fun x hx => ((h2 x hx).fun_neg).const_mul (2 * m)) (continuousOn_const.mul h3.fun_neg)
    fun x hx => mul_pos (mul_pos two_pos hm) (sub_pos.2 (hE x hx))

/-- The momentum `√(2m(V - E))` in the forbidden region `E < V`. -/
noncomputable def decayMomentumOf {a b m E : ℝ} (hm : 0 < m) (V dV ddV : ℝ → ℝ)
    (hV : Continuous V) (h1 : ∀ x ∈ Icc a b, HasDerivAt V (dV x) x)
    (h2 : ∀ x ∈ Icc a b, HasDerivAt dV (ddV x) x) (h3 : ContinuousOn ddV (Icc a b))
    (hE : ∀ x ∈ Icc a b, E < V x) : SmoothPositive a b :=
  .sqrt (fun x => 2 * m * (V x - E)) (fun x => 2 * m * dV x) (fun x => 2 * m * ddV x)
    (continuous_const.mul (hV.sub continuous_const))
    (fun x hx => ((h1 x hx).sub_const E).const_mul (2 * m))
    (fun x hx => (h2 x hx).const_mul (2 * m)) (continuousOn_const.mul h3)
    fun x hx => mul_pos (mul_pos two_pos hm) (sub_pos.2 (hE x hx))

variable {a b m ħ E : ℝ} {V : ℝ → ℝ} {ψ φ : ℝ → ℂ} (P : SmoothPositive a b)

/-- In the allowed region a stationary state solves `ψ'' = -(p/ħ)² ψ`. -/
theorem hasDerivAt_deriv_of_allowed (h : IsStationaryState m ħ V E ψ φ) (hV : Continuous V)
    (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (E - V x)) :
    ∀ x ∈ Icc a b, HasDerivAt φ (-(P.p x / ħ) ^ 2 • ψ x) x := fun x hx => by
  have e : waveCoefficient m ħ V E x = -(P.p x / ħ) ^ 2 := by
    rw [waveCoefficient, div_pow, hP x hx]
    ring
  rw [← e]
  exact IsSecondOrderSolution.hasDerivAt_deriv h (continuous_waveCoefficient hV m ħ E) x

/-- In the forbidden region a stationary state solves `ψ'' = (κ/ħ)² ψ`. -/
theorem hasDerivAt_deriv_of_forbidden (h : IsStationaryState m ħ V E ψ φ) (hV : Continuous V)
    (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (V x - E)) :
    ∀ x ∈ Icc a b, HasDerivAt φ ((P.p x / ħ) ^ 2 • ψ x) x := fun x hx => by
  have e : waveCoefficient m ħ V E x = (P.p x / ħ) ^ 2 := by
    rw [waveCoefficient, div_pow, hP x hx]
    ring
  rw [← e]
  exact IsSecondOrderSolution.hasDerivAt_deriv h (continuous_waveCoefficient hV m ħ E) x

private theorem waves_eq (α β : ℂ) (θ : ℝ) :
    Real.cos θ • (α + β) + Real.sin θ • (I * (α - β))
      = α * exp (θ * I) + β * exp (-(θ * I)) := by
  rw [← neg_mul, exp_mul_I, exp_mul_I, Complex.cos_neg, Complex.sin_neg, real_smul, real_smul,
    ofReal_cos, ofReal_sin]
  ring

private theorem waves_deriv_eq (α β : ℂ) (θ : ℝ) :
    -Real.sin θ • (α + β) + Real.cos θ • (I * (α - β))
      = I * (α * exp (θ * I) - β * exp (-(θ * I))) := by
  rw [← neg_mul, exp_mul_I, exp_mul_I, Complex.cos_neg, Complex.sin_neg, real_smul, real_smul,
    ofReal_neg, ofReal_cos, ofReal_sin]
  linear_combination (-(α + β) * Complex.sin θ) * I_sq

/-- **Every solution in the allowed region is close to two waves**: with `u = √p ψ` and
`α`, `β` read off from the values at `a`, `|u - (α e^{iS/ħ} + β e^{-iS/ħ})|` and the difference
of the derivatives with respect to `S` are at most `(|α| + |β|)(exp (ħ F) - 1)`. -/
theorem _root_.PhysicsMath.QuantumMechanics.OneDimension.IsStationaryState.norm_sub_waves_le
    (h : IsStationaryState m ħ V E ψ φ)
    (hV : Continuous V) (hħ : 0 < ħ) (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (E - V x))
    {α β : ℂ} (h0 : P.scaled ψ a = α + β) (h1 : ħ • P.scaledDeriv ψ φ a = I * (α - β)) :
    ∀ x ∈ Icc a b,
      ‖P.scaled ψ x
          - (α * exp ((P.action x / ħ : ℝ) * I) + β * exp (-((P.action x / ħ : ℝ) * I)))‖
          ≤ (‖α‖ + ‖β‖) * (Real.exp (ħ * P.control x) - 1) ∧
        ‖ħ • P.scaledDeriv ψ φ x
            - I * (α * exp ((P.action x / ħ : ℝ) * I) - β * exp (-((P.action x / ħ : ℝ) * I)))‖
          ≤ (‖α‖ + ‖β‖) * (Real.exp (ħ * P.control x) - 1) := by
  intro x hx
  have main := P.norm_sub_wave_le (K := ‖α‖ + ‖β‖) hħ (fun x _ => h.hasDerivAt x)
    (hasDerivAt_deriv_of_allowed P h hV hP) (α + β) (I * (α - β)) (fun θ => by
      rw [waves_eq]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I,
        norm_exp_ofReal_mul_I, mul_one, mul_one]) x hx
  rw [h0, h1, sub_self, sub_self, norm_zero, add_zero, add_zero] at main
  rw [mul_sub, mul_one, ← waves_eq, ← waves_deriv_eq]
  exact main

/-- The initial values `ψ(a) = p^{-1/2}`, `ψ'(a) = (p^{-1/2})' + σ i p^{1/2}/ħ` of the wave
`p^{-1/2} e^{σ i S/ħ}`, in the variables `u` and `du/dS`. -/
theorem scaled_of_wkb_data (hħ : ħ ≠ 0) (hab : a ≤ b) {σ : ℂ} (h0 : ψ a = P.amp a)
    (h1 : φ a = P.damp a + σ * I * (P.p a / ħ * P.amp a : ℝ)) :
    P.scaled ψ a = 1 ∧ ħ • P.scaledDeriv ψ φ a = σ * I := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have h2 : (P.amp a : ℂ) ^ 2 * P.p a = 1 := by exact_mod_cast P.amp_sq_mul ha
  have h3 := (P.amp_pos ha).ne'
  constructor
  · rw [P.scaled_eq_inv_amp, h0, real_smul, ← ofReal_mul, inv_mul_cancel₀ h3, ofReal_one]
  · have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
    rw [SmoothPositive.scaledDeriv, h0, h1, real_smul, real_smul, real_smul]
    push_cast
    field_simp
    linear_combination σ * I * h2

/-- **The wave of Wentzel, Kramers and Brillouin with a bound of its error** (Olver): the
solution with the initial values of `p^{-1/2} e^{±iS/ħ}` satisfies
`|√p ψ - e^{±iS/ħ}| ≤ exp (ħ F) - 1`, `F = ∫ p^{-1/2} |(p^{-1/2})''|`, and the same holds for the
derivative with respect to `S`. -/
theorem _root_.PhysicsMath.QuantumMechanics.OneDimension.IsStationaryState.norm_sub_wave_le
    (h : IsStationaryState m ħ V E ψ φ)
    (hV : Continuous V) (hħ : 0 < ħ) (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (E - V x))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : ψ a = P.amp a)
    (h1 : φ a = P.damp a + σ * I * (P.p a / ħ * P.amp a : ℝ)) :
    ∀ x ∈ Icc a b,
      ‖P.scaled ψ x - exp (σ * ((P.action x / ħ : ℝ) * I))‖
          ≤ Real.exp (ħ * P.control x) - 1 ∧
        ‖ħ • P.scaledDeriv ψ φ x - σ * I * exp (σ * ((P.action x / ħ : ℝ) * I))‖
          ≤ Real.exp (ħ * P.control x) - 1 := by
  intro x hx
  obtain ⟨d0, d1⟩ := scaled_of_wkb_data P hħ.ne' (hx.1.trans hx.2) h0 h1
  rcases hσ with rfl | rfl
  · have := h.norm_sub_waves_le P hV hħ hP (α := 1) (β := 0) (by rw [d0, add_zero])
      (by rw [d1, sub_zero, ofReal_one, one_mul, mul_one]) x hx
    simpa using this
  · have := h.norm_sub_waves_le P hV hħ hP (α := 0) (β := 1) (by rw [d0, zero_add])
      (by rw [d1, zero_sub, ofReal_neg, ofReal_one, neg_one_mul, mul_neg_one]) x hx
    simpa using this

/-- **The probability is inversely proportional to the classical velocity**: for the solutions
with the initial values of the wave `p^{-1/2} e^{±iS/ħ}`, `p |ψ|²` tends to `1` uniformly on
`[a, b]` for `ħ → 0`. -/
theorem tendstoUniformlyOn_momentum_mul_norm_sq {ψ φ : ℝ → ℝ → ℂ} (hV : Continuous V)
    (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (E - V x)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ ħ, 0 < ħ → IsStationaryState m ħ V E (ψ ħ) (φ ħ))
    (h0 : ∀ ħ, 0 < ħ → ψ ħ a = P.amp a)
    (h1 : ∀ ħ, 0 < ħ → φ ħ a = P.damp a + σ * I * (P.p a / ħ * P.amp a : ℝ)) :
    TendstoUniformlyOn (fun ħ x => P.p x * ‖ψ ħ x‖ ^ 2) 1 (𝓝[>] 0) (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have lim : Tendsto (fun ħ => (Real.exp (ħ * P.control b) - 1)
      * (Real.exp (ħ * P.control b) - 1 + 2)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun ħ => (Real.exp (ħ * P.control b) - 1)
        * (Real.exp (ħ * P.control b) - 1 + 2) := by fun_prop
    exact (c.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [lim.eventually_lt_const hε, self_mem_nhdsWithin] with ħ hsmall hħ x hx
  rw [mem_Ioi] at hħ
  have main := ((h ħ hħ).norm_sub_wave_le P hV hħ hP hσ (h0 ħ hħ) (h1 ħ hħ) x hx).1
  set w := exp (σ * ((P.action x / ħ : ℝ) * I))
  have hw : ‖w‖ = 1 := by
    simp only [w]
    rw [← mul_assoc, ← ofReal_mul, norm_exp_ofReal_mul_I]
  have hsq : P.p x * ‖ψ ħ x‖ ^ 2 = ‖P.scaled (ψ ħ) x‖ ^ 2 := by
    rw [SmoothPositive.scaled, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      sq_sqrt (P.pos x hx).le]
  have d : |‖P.scaled (ψ ħ) x‖ - 1| ≤ Real.exp (ħ * P.control x) - 1 := by
    have := (abs_norm_sub_norm_le (P.scaled (ψ ħ) x) w).trans main
    rwa [hw] at this
  have mono : P.control x ≤ P.control b := by
    refine intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    exact (P.continuousOn_amp_mul_ddamp.abs).intervalIntegrable_of_Icc (hx.1.trans hx.2)
  have d' : |‖P.scaled (ψ ħ) x‖ - 1| ≤ Real.exp (ħ * P.control b) - 1 :=
    d.trans (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left mono hħ.le)) 1)
  rw [Pi.one_apply, Real.dist_eq, abs_sub_comm, hsq]
  refine lt_of_le_of_lt ?_ hsmall
  have e : ‖P.scaled (ψ ħ) x‖ ^ 2 - 1
      = (‖P.scaled (ψ ħ) x‖ - 1) * (‖P.scaled (ψ ħ) x‖ - 1 + 2) := by ring
  rw [e, abs_mul]
  refine mul_le_mul d' ((abs_add_le _ _).trans (add_le_add d' (by norm_num))) (abs_nonneg _)
    ((abs_nonneg _).trans d')

/-- **The growing solution in the forbidden region**: the solution with the initial values of
`κ^{-1/2} e^{S/ħ}` satisfies `|√κ e^{-S/ħ} ψ - 1| ≤ exp ((ħ/2) F) - 1`. -/
theorem _root_.PhysicsMath.QuantumMechanics.OneDimension.IsStationaryState.norm_sub_growing_le
    (h : IsStationaryState m ħ V E ψ φ)
    (hV : Continuous V) (hħ : 0 < ħ) (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (V x - E))
    (h0 : ψ a = P.amp a) (h1 : φ a = P.damp a + (P.p a / ħ * P.amp a : ℝ)) :
    ∀ x ∈ Icc a b, ‖Real.exp (-(P.action x / ħ)) • P.scaled ψ x - 1‖
      ≤ Real.exp (ħ / 2 * P.control x) - 1 := by
  intro x hx
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have h2 : (P.amp a : ℂ) ^ 2 * P.p a = 1 := by exact_mod_cast P.amp_sq_mul ha
  have h3 := (P.amp_pos ha).ne'
  have d0 : P.scaled ψ a = 1 + 0 := by
    rw [add_zero, P.scaled_eq_inv_amp, h0, real_smul, ← ofReal_mul, inv_mul_cancel₀ h3,
      ofReal_one]
  have d1 : ħ • P.scaledDeriv ψ φ a = 1 - 0 := by
    have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
    rw [SmoothPositive.scaledDeriv, h0, h1, real_smul, real_smul, real_smul, sub_zero]
    push_cast
    field_simp
    linear_combination h2
  have := (P.norm_sub_exponential_le hħ (fun x _ => h.hasDerivAt x)
    (hasDerivAt_deriv_of_forbidden P h hV hP) d0 d1 x hx).1
  simpa using this

/-- **The solution that decays towards the right**, seen from the right end: with the values of
`κ^{-1/2} e^{∫_x^b κ/ħ}` at `b`, `|√κ e^{-∫_x^b κ/ħ} ψ - 1| ≤ exp ((ħ/2) ∫_x^b …) - 1`. -/
theorem _root_.PhysicsMath.QuantumMechanics.OneDimension.IsStationaryState.norm_sub_decaying_le
    (h : IsStationaryState m ħ V E ψ φ)
    (hV : Continuous V) (hħ : 0 < ħ) (hP : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * m * (V x - E))
    (h0 : ψ b = P.amp b) (h1 : φ b = P.damp b - (P.p b / ħ * P.amp b : ℝ)) :
    ∀ x ∈ Icc a b, ‖Real.exp (-((P.action b - P.action x) / ħ)) • P.scaled ψ x - 1‖
      ≤ Real.exp (ħ / 2 * (P.control b - P.control x)) - 1 := by
  intro x hx
  have hb : -b ∈ Icc (-b) (-a) := ⟨le_rfl, neg_le_neg (hx.1.trans hx.2)⟩
  have hx' : -x ∈ Icc (-b) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  set Q := P.reflect
  have h2 : (Q.amp (-b) : ℂ) ^ 2 * Q.p (-b) = 1 := by exact_mod_cast Q.amp_sq_mul hb
  have h3 := (Q.amp_pos hb).ne'
  have qa : Q.amp (-b) = P.amp b := by rw [P.reflect_amp, neg_neg]
  have qd : Q.damp (-b) = -P.damp b := by rw [P.reflect_damp, neg_neg]
  have qp : Q.p (-b) = P.p b := by simp [Q, SmoothPositive.reflect]
  set χ : ℝ → ℂ := fun t => ψ (-t) with hχ
  set ξ : ℝ → ℂ := fun t => -φ (-t) with hξ
  have dχ : ∀ t ∈ Icc (-b) (-a), HasDerivAt χ (ξ t) t := fun t _ => by
    simpa [Function.comp_def, χ, ξ] using (h.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)
  have dξ : ∀ t ∈ Icc (-b) (-a), HasDerivAt ξ ((Q.p t / ħ) ^ 2 • χ t) t := fun t ht => by
    have := (hasDerivAt_deriv_of_forbidden P h hV hP (-t)
      ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def, χ, ξ, Q, SmoothPositive.reflect] using this.fun_neg
  have d0 : Q.scaled χ (-b) = 1 + 0 := by
    rw [add_zero, Q.scaled_eq_inv_amp]
    simp only [hχ, neg_neg]
    rw [h0, ← qa, real_smul, ← ofReal_mul, inv_mul_cancel₀ h3, ofReal_one]
  have d1 : ħ • Q.scaledDeriv χ ξ (-b) = 1 - 0 := by
    have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ.ne'
    rw [SmoothPositive.scaledDeriv]
    simp only [hχ, hξ, neg_neg, sub_zero]
    rw [h0, h1, qd, ← qa, ← qp, real_smul, real_smul, real_smul]
    push_cast
    field_simp
    linear_combination h2
  have := (Q.norm_sub_exponential_le hħ dχ dξ d0 d1 (-x) hx').1
  rw [P.reflect_action, P.reflect_control hx] at this
  have e : Q.scaled χ (-x) = P.scaled ψ x := by
    simp [SmoothPositive.scaled, Q, SmoothPositive.reflect, χ]
  rw [e] at this
  simpa using this

end PhysicsMath.QuantumMechanics.Semiclassics
