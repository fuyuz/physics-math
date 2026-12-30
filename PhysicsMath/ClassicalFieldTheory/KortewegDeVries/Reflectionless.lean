module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.Collision

/-!
# Potentials without reflection

The Schrödinger operator `-ψ'' - ℓ(ℓ+1) ψ / cosh² x = E ψ` (Pöschl and Teller), whose potential
for `ℓ = 1, 2` is that of one solitary wave and of the hump that breaks up into two. All
statements are exact statements about this equation; `x` is scaled and units are `ħ² / 2m = 1`.

## Main definitions
- `IsPoschlTellerBoundState ℓ E ψ`: a solution, not zero, that vanishes far away with `ψ'`
- `reflectionlessWave k`

## Main results
- `reflectionlessWave_eq`, `tendsto_reflectionlessWave_atTop/atBot`: for `ℓ = 1` every wave
  `e^{ikx}` is transmitted completely
- `norm_reflectionlessTransmission`, `reflectionlessTransmission_eq_exp`: the phase shift
- `isPoschlTellerBoundState_one_iff`: for `ℓ = 1` there is exactly one bound state, `1 / cosh x`,
  with `E = -1`
- `isPoschlTellerBoundState_two_sech_sq`, `..._two_tanh_sech`,
  `energy_of_isPoschlTellerBoundState_two`: for `ℓ = 2` the energies are `-4` and `-1`
- `kdv_hump_splits`: the hump `6 / cosh² x` breaks up into two solitary waves

## Not covered
The general `ℓ`, the reflection coefficient of general potentials and the construction of
potentials from scattering data.

## References
- C. S. Gardner, J. M. Greene, M. D. Kruskal, R. M. Miura, *Method for Solving the Korteweg-deVries
  Equation*, Phys. Rev. Lett. **19**, 1095 (1967)
-/

@[expose] public section

open Real Filter Complex
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- `ψ` is a **bound state** of `-ψ'' - ℓ(ℓ+1) ψ / cosh² x = E ψ`: a twice differentiable
solution, not zero, that vanishes far away together with its derivative. -/
structure IsPoschlTellerBoundState (ℓ : ℕ) (E : ℝ) (ψ : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ ψ
  diff_deriv : Differentiable ℝ (deriv ψ)
  eq : ∀ x, -deriv (deriv ψ) x - ℓ * (ℓ + 1) / Real.cosh x ^ 2 * ψ x = E * ψ x
  decay : Tendsto ψ (cocompact ℝ) (𝓝 0)
  decay_deriv : Tendsto (deriv ψ) (cocompact ℝ) (𝓝 0)
  ne_zero : ψ ≠ 0

/-! ### Derivatives of the hyperbolic functions -/

private theorem hasDerivAt_inv_cosh (x : ℝ) :
    HasDerivAt (fun x => (Real.cosh x)⁻¹) (-Real.tanh x * (Real.cosh x)⁻¹) x := by
  have c := (Real.cosh_pos x).ne'
  refine ((Real.hasDerivAt_cosh x).inv c).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private theorem inv_cosh_sq_eq (x : ℝ) : (Real.cosh x)⁻¹ ^ 2 = 1 - Real.tanh x ^ 2 := by
  have h := PhysicsMath.Mathematics.one_sub_tanh_sq x
  rw [one_div] at h
  rw [inv_pow, ← h]

private theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have h := PhysicsMath.Mathematics.hasDerivAt_tanh x
  rwa [one_div, ← inv_pow] at h

private theorem tendsto_inv_cosh :
    Tendsto (fun x => (Real.cosh x)⁻¹) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun y => ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-y)]
  have t : Tendsto (fun x => (Real.cosh x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, t⟩
  have := t.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, Real.cosh_neg] using this

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  abs_le.2 ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩

/-- A bounded function times a function that vanishes far away vanishes far away. -/
private theorem tendsto_bounded_mul {a f : ℝ → ℝ} {M : ℝ} (ha : ∀ x, |a x| ≤ M)
    (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun x => a x * f x) (cocompact ℝ) (𝓝 0) :=
  isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of ⟨M, fun x => (Real.norm_eq_abs _).trans_le (ha x)⟩) hf

/-! ### `ℓ = 1`: the waves -/

/-- The wave `e^{ikx} (tanh x - ik)`. -/
noncomputable def reflectionlessWave (k x : ℝ) : ℂ :=
  Complex.exp (k * x * I) * (Real.tanh x - k * I)

/-- **The waves of energy `k²` in the potential `-2 / cosh² x`**:
`-ψ'' - 2 ψ / cosh² x = k² ψ`. -/
theorem reflectionlessWave_eq (k x : ℝ) :
    DifferentiableAt ℝ (reflectionlessWave k) x ∧
      DifferentiableAt ℝ (deriv (reflectionlessWave k)) x ∧
      -deriv (deriv (reflectionlessWave k)) x - 2 / Real.cosh x ^ 2 * reflectionlessWave k x
        = k ^ 2 * reflectionlessWave k x := by
  have de : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (k * x * I))
      (Complex.exp (k * x * I) * (k * I)) x := fun x => by
    have h : HasDerivAt (fun x : ℝ => (k : ℂ) * x * I) (k * I) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (k : ℂ)).mul_const I
    exact h.cexp
  have dt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (Real.tanh x : ℂ))
      (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) x := fun x => (hasDerivAt_tanh' x).ofReal_comp
  have ds : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ))
      ((-2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) x := fun x =>
    (((hasDerivAt_inv_cosh x).pow 2).congr_deriv (by push_cast; ring)).ofReal_comp
  have d1 : ∀ x : ℝ, HasDerivAt (reflectionlessWave k)
      (Complex.exp (k * x * I) * (k * I * (Real.tanh x - k * I)
        + (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ))) x := fun x =>
    ((de x).mul ((dt x).sub_const (k * I))).congr_deriv (by ring)
  have e1 : deriv (reflectionlessWave k) = fun x : ℝ => Complex.exp (k * x * I)
      * (k * I * (Real.tanh x - k * I) + (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ)) :=
    funext fun x => (d1 x).deriv
  have d2 := (de x).mul ((((dt x).sub_const (k * I)).const_mul (k * I)).add (ds x))
  refine ⟨(d1 x).differentiableAt, e1 ▸ d2.differentiableAt, ?_⟩
  have two : (2 : ℂ) / (Real.cosh x : ℂ) ^ 2 = 2 * (((Real.cosh x)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [inv_pow, div_eq_mul_inv]
  rw [e1]
  refine (congrArg (fun z => -z - 2 / (Real.cosh x : ℂ) ^ 2 * reflectionlessWave k x)
    d2.deriv).trans ?_
  rw [two, reflectionlessWave]
  simp only [Pi.add_apply]
  push_cast [-Complex.ofReal_tanh, -Complex.ofReal_cosh]
  linear_combination (Complex.exp (k * x * I) * (k ^ 3 * I - k ^ 2 * (Real.tanh x : ℂ))) * I_sq

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 - 2 * (Real.exp (2 * x) + 1)⁻¹) atTop (𝓝 (1 - 2 * 0)) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)))).const_mul
        2).const_sub 1
  rw [mul_zero, sub_zero] at h
  refine h.congr fun x => ?_
  have e : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have p := Real.exp_pos x
  rw [Real.tanh_eq, e, Real.exp_neg]
  field_simp
  ring

/-- Far to the right the wave is `(1 - ik) e^{ikx}`. -/
theorem tendsto_reflectionlessWave_atTop (k : ℝ) :
    Tendsto (fun x => reflectionlessWave k x * Complex.exp (-(k * x * I))) atTop
      (𝓝 (1 - k * I)) := by
  have h := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_tanh_atTop).sub_const
    ((k : ℂ) * I)
  rw [Complex.ofReal_one] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, reflectionlessWave, mul_right_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul]

/-- Far to the left it is `(-1 - ik) e^{ikx}`: the same single wave, so **nothing is reflected**. -/
theorem tendsto_reflectionlessWave_atBot (k : ℝ) :
    Tendsto (fun x => reflectionlessWave k x * Complex.exp (-(k * x * I))) atBot
      (𝓝 (-1 - k * I)) := by
  have t : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
    simpa [Function.comp_def, Real.tanh_neg] using this
  have h := ((Complex.continuous_ofReal.tendsto (-1)).comp t).sub_const ((k : ℂ) * I)
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, reflectionlessWave, mul_right_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul]

/-- The **transmission coefficient** `(1 - ik)/(-1 - ik)`: the amplitude on the right for unit
amplitude on the left. -/
noncomputable def reflectionlessTransmission (k : ℝ) : ℂ := (1 - k * I) / (-1 - k * I)

/-- The wave is transmitted completely. -/
theorem norm_reflectionlessTransmission (k : ℝ) : ‖reflectionlessTransmission k‖ = 1 := by
  have h : ‖(1 : ℂ) - k * I‖ = ‖(-1 : ℂ) - k * I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply]
  have h0 : (-1 : ℂ) - k * I ≠ 0 := fun e => by
    simpa using congrArg Complex.re e
  rw [reflectionlessTransmission, norm_div, h, div_self (norm_ne_zero_iff.2 h0)]

/-- **The phase shift**: the transmitted wave is shifted by `2 arctan (1/k)`. -/
theorem reflectionlessTransmission_eq_exp {k : ℝ} (hk : 0 < k) :
    reflectionlessTransmission k = Complex.exp (2 * Real.arctan k⁻¹ * I) := by
  have polar : (k : ℂ) + I = √(k ^ 2 + 1) * Complex.exp (Real.arctan k⁻¹ * I) := by
    have r : √(1 + k⁻¹ ^ 2) = √(k ^ 2 + 1) / k := by
      rw [show 1 + k⁻¹ ^ 2 = (k ^ 2 + 1) / k ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
    have s : √(k ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan, r]
    have k0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
    have s0 : (√(k ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 s
    push_cast
    field_simp
  have conj : (k : ℂ) - I = √(k ^ 2 + 1) * Complex.exp (-(Real.arctan k⁻¹ * I)) := by
    have := congrArg (starRingEnd ℂ) polar
    simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
      mul_neg, ← sub_eq_add_neg] using this
  have s0 : (√(k ^ 2 + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have e : reflectionlessTransmission k = ((k : ℂ) + I) / (k - I) := by
    have a : (1 : ℂ) - k * I = -I * (k + I) := by linear_combination I_sq
    have b : (-1 : ℂ) - k * I = -I * (k - I) := by linear_combination -I_sq
    rw [reflectionlessTransmission, a, b, mul_div_mul_left _ _ (neg_ne_zero.2 I_ne_zero)]
  rw [e, polar, conj, mul_div_mul_left _ _ s0, ← Complex.exp_sub]
  congr 1
  ring

/-! ### Bound states -/

/-- The step down in `ℓ`: if `-ψ'' - ℓ(ℓ+1) ψ/cosh² = E ψ`, then `φ = ψ' + ℓ tanh ψ` solves the
equation with `ℓ - 1` and the same energy. -/
private theorem lower {ℓ E : ℝ} {ψ : ℝ → ℝ} (h1 : Differentiable ℝ ψ)
    (h2 : Differentiable ℝ (deriv ψ))
    (eq : ∀ x, deriv (deriv ψ) x = -(E + ℓ * (ℓ + 1) * (Real.cosh x)⁻¹ ^ 2) * ψ x) :
    let φ := fun x => deriv ψ x + ℓ * Real.tanh x * ψ x
    let φ' := fun x => -(E + ℓ ^ 2 * (Real.cosh x)⁻¹ ^ 2) * ψ x + ℓ * Real.tanh x * deriv ψ x
    (∀ x, HasDerivAt φ (φ' x) x) ∧
      ∀ x, HasDerivAt φ' (-(E + (ℓ - 1) * ℓ * (Real.cosh x)⁻¹ ^ 2) * φ x) x := by
  intro φ φ'
  have d1 : ∀ x, HasDerivAt ψ (deriv ψ x) x := fun x => (h1 x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv ψ)
      (-(E + ℓ * (ℓ + 1) * (Real.cosh x)⁻¹ ^ 2) * ψ x) x := fun x => eq x ▸ (h2 x).hasDerivAt
  constructor
  · intro x
    refine ((d2 x).add (((hasDerivAt_tanh' x).const_mul ℓ).mul (d1 x))).congr_deriv ?_
    simp only [φ']
    ring
  · intro x
    have dS := (hasDerivAt_inv_cosh x).pow 2
    refine ((((dS.const_mul (ℓ ^ 2)).const_add E).neg.mul (d1 x)).add
      (((hasDerivAt_tanh' x).const_mul ℓ).mul (d2 x))).congr_deriv ?_
    simp only [φ, Pi.neg_apply, Pi.pow_apply]
    push_cast
    ring

/-- A solution of `-φ'' = E φ` that vanishes far away with its derivative is zero. -/
private theorem eq_zero_of_free {E : ℝ} {φ φ' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt φ (φ' x) x)
    (h2 : ∀ x, HasDerivAt φ' (-E * φ x) x) (l1 : Tendsto φ (cocompact ℝ) (𝓝 0))
    (l2 : Tendsto φ' (cocompact ℝ) (𝓝 0)) : φ = 0 := by
  have const : ∀ {G : ℝ → ℝ} {l : Filter ℝ} [l.NeBot], (∀ x, HasDerivAt G 0 x) →
      Tendsto G l (𝓝 0) → ∀ x, G x = 0 := by
    intro G l _ hG h x
    have c : ∀ y, G y = G x := fun y =>
      is_const_of_deriv_eq_zero (fun z => (hG z).differentiableAt) (fun z => (hG z).deriv) y x
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (c y).symm) h
  have bot1 := l1.mono_left (atBot_le_cocompact (α := ℝ))
  have bot2 := l2.mono_left (atBot_le_cocompact (α := ℝ))
  have top1 := l1.mono_left (atTop_le_cocompact (α := ℝ))
  rcases le_or_gt 0 E with hE | hE
  · have energy : ∀ x, φ' x ^ 2 + E * φ x ^ 2 = 0 := by
      refine const (l := atTop) (fun x => ?_) ?_
      · refine (((h2 x).pow 2).add (((h1 x).pow 2).const_mul E)).congr_deriv ?_
        push_cast
        ring
      · have := ((l2.mono_left (atTop_le_cocompact (α := ℝ))).pow 2).add ((top1.pow 2).const_mul E)
        simpa using this
    have d0 : ∀ x, φ' x = 0 := fun x => by
      have := energy x
      have a := sq_nonneg (φ' x)
      have b := mul_nonneg hE (sq_nonneg (φ x))
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    exact funext fun x => const (l := atTop) (fun x => d0 x ▸ h1 x) top1 x
  · set a := √(-E) with ha
    have a0 : 0 < a := Real.sqrt_pos.2 (neg_pos.2 hE)
    have a2 : a ^ 2 = -E := Real.sq_sqrt (neg_nonneg.2 hE.le)
    have g0 : ∀ x, (φ' x - a * φ x) * Real.exp (a * x) = 0 := by
      refine const (l := atBot) (fun x => ?_) ?_
      · have de : HasDerivAt (fun x => Real.exp (a * x)) (Real.exp (a * x) * a) x := by
          simpa using ((hasDerivAt_id x).const_mul a).exp
        refine (((h2 x).sub ((h1 x).const_mul a)).mul de).congr_deriv ?_
        simp only [Pi.sub_apply]
        linear_combination (-(φ x * Real.exp (a * x))) * a2
      · have e : Tendsto (fun x => Real.exp (a * x)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot a0)
        simpa using (bot2.sub (bot1.const_mul a)).mul e
    have d : ∀ x, HasDerivAt φ (a * φ x) x := fun x => by
      have := (mul_eq_zero.1 (g0 x)).resolve_right (Real.exp_pos _).ne'
      exact (h1 x).congr_deriv (by linarith)
    have c : ∀ x, φ x * Real.exp (-(a * x)) = φ 0 := by
      have hc : ∀ x, HasDerivAt (fun x => φ x * Real.exp (-(a * x))) 0 x := fun x => by
        have de : HasDerivAt (fun x => Real.exp (-(a * x))) (Real.exp (-(a * x)) * -a) x := by
          simpa using ((hasDerivAt_id x).const_mul a).neg.exp
        exact ((d x).mul de).congr_deriv (by ring)
      intro x
      have := is_const_of_deriv_eq_zero (fun z => (hc z).differentiableAt)
        (fun z => (hc z).deriv) x 0
      simpa using this
    have phi0 : φ 0 = 0 := by
      have e : Tendsto (fun x => Real.exp (-(a * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop a0)
      have h := top1.mul e
      rw [mul_zero] at h
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (c x).symm) h
    funext x
    have := c x
    rw [phi0] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos _).ne'

/-- A solution of `ψ' + ℓ tanh ψ = 0` is a multiple of `cosh^{-ℓ}`. -/
private theorem eq_const_mul_inv_cosh_pow {ℓ : ℕ} {ψ : ℝ → ℝ} (h : Differentiable ℝ ψ)
    (eq : ∀ x, deriv ψ x + ℓ * Real.tanh x * ψ x = 0) (x : ℝ) :
    ψ x = ψ 0 * (Real.cosh x)⁻¹ ^ ℓ := by
  have d : ∀ x, HasDerivAt (fun x => ψ x * Real.cosh x ^ ℓ) 0 x := fun x => by
    refine ((h x).hasDerivAt.mul ((Real.hasDerivAt_cosh x).pow ℓ)).congr_deriv ?_
    have c := (Real.cosh_pos x).ne'
    rw [show deriv ψ x = -(ℓ * Real.tanh x * ψ x) by linarith [eq x], Real.tanh_eq_sinh_div_cosh]
    rcases ℓ with _ | n
    · simp
    · simp only [Pi.pow_apply, add_tsub_cancel_right, pow_succ]
      field_simp
      ring
  have := is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) x 0
  rw [Real.cosh_zero, one_pow, mul_one] at this
  rw [← this, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Real.cosh_pos x).ne'), mul_one]

/-- The lowest state `cosh^{-ℓ} x` of the potential, with the energy `-ℓ²`. -/
private theorem isBoundState_inv_cosh_pow {ℓ : ℕ} (hℓ : ℓ = 1 ∨ ℓ = 2) {c : ℝ} (hc : c ≠ 0) :
    IsPoschlTellerBoundState ℓ (-(ℓ : ℝ) ^ 2) fun x => c * (Real.cosh x)⁻¹ ^ ℓ := by
  have l0 : ℓ ≠ 0 := by omega
  have d1 : ∀ x, HasDerivAt (fun x => c * (Real.cosh x)⁻¹ ^ ℓ)
      (-ℓ * c * (Real.tanh x * (Real.cosh x)⁻¹ ^ ℓ)) x := fun x => by
    refine (((hasDerivAt_inv_cosh x).pow ℓ).const_mul c).congr_deriv ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l0
    simp only [Nat.succ_eq_add_one, add_tsub_cancel_right, pow_succ]
    ring
  have e1 : deriv (fun x => c * (Real.cosh x)⁻¹ ^ ℓ)
      = fun x => -ℓ * c * (Real.tanh x * (Real.cosh x)⁻¹ ^ ℓ) := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => -ℓ * c * (Real.tanh x * (Real.cosh x)⁻¹ ^ ℓ))
      (-ℓ * c * ((Real.cosh x)⁻¹ ^ 2 * (Real.cosh x)⁻¹ ^ ℓ
        - ℓ * Real.tanh x ^ 2 * (Real.cosh x)⁻¹ ^ ℓ)) x := fun x => by
    refine (((hasDerivAt_tanh' x).mul ((hasDerivAt_inv_cosh x).pow ℓ)).const_mul
      (-ℓ * c)).congr_deriv ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l0
    simp only [Nat.succ_eq_add_one, add_tsub_cancel_right, pow_succ, Pi.pow_apply]
    ring
  have decay : Tendsto (fun x => (Real.cosh x)⁻¹ ^ ℓ) (cocompact ℝ) (𝓝 0) := by
    have := tendsto_inv_cosh.pow ℓ
    rwa [zero_pow l0] at this
  refine ⟨fun x => (d1 x).differentiableAt, ?_, fun x => ?_, ?_, ?_, fun h => ?_⟩
  · rw [e1]
    exact fun x => (d2 x).differentiableAt
  · rw [e1, (d2 x).deriv, show Real.tanh x ^ 2 = 1 - (Real.cosh x)⁻¹ ^ 2 by
      rw [inv_cosh_sq_eq]; ring, div_eq_mul_inv, ← inv_pow]
    ring
  · simpa using decay.const_mul c
  · rw [e1]
    have := (tendsto_bounded_mul (M := 1) abs_tanh_le_one decay).const_mul (-(ℓ : ℝ) * c)
    simpa using this
  · have := congrFun h 0
    simp [hc] at this

/-- What the step down says about a bound state: `φ = ψ' + ℓ tanh ψ` vanishes far away with its
derivative. -/
private theorem lower_decay {ℓ E : ℝ} {ψ : ℝ → ℝ} (l1 : Tendsto ψ (cocompact ℝ) (𝓝 0))
    (l2 : Tendsto (deriv ψ) (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun x => deriv ψ x + ℓ * Real.tanh x * ψ x) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun x => -(E + ℓ ^ 2 * (Real.cosh x)⁻¹ ^ 2) * ψ x
        + ℓ * Real.tanh x * deriv ψ x) (cocompact ℝ) (𝓝 0) := by
  have t : ∀ x, |ℓ * Real.tanh x| ≤ |ℓ| := fun x => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one x)
  have S : Tendsto (fun x => (Real.cosh x)⁻¹ ^ 2) (cocompact ℝ) (𝓝 0) := by
    simpa using tendsto_inv_cosh.pow 2
  constructor
  · simpa using l2.add (tendsto_bounded_mul t l1)
  · have a := (((S.const_mul (ℓ ^ 2)).const_add E).neg.mul l1)
    simpa using a.add (tendsto_bounded_mul t l2)

private theorem bound_eq {ℓ : ℕ} {E : ℝ} {ψ : ℝ → ℝ} (h : IsPoschlTellerBoundState ℓ E ψ)
    (x : ℝ) : deriv (deriv ψ) x = -(E + ℓ * (ℓ + 1) * (Real.cosh x)⁻¹ ^ 2) * ψ x := by
  have := h.eq x
  rw [div_eq_mul_inv, ← inv_pow] at this
  linear_combination -this

/-- **For `ℓ = 1` there is exactly one bound state**, `1 / cosh x` up to a factor, with the energy
`-1`: the potential of the solitary wave with `κ = 1`. -/
theorem isPoschlTellerBoundState_one_iff (E : ℝ) (ψ : ℝ → ℝ) :
    IsPoschlTellerBoundState 1 E ψ ↔ E = -1 ∧ ∃ c ≠ 0, ψ = fun x => c / Real.cosh x := by
  have form : ∀ c : ℝ, (fun x => c / Real.cosh x) = fun x => c * (Real.cosh x)⁻¹ ^ 1 :=
    fun c => funext fun x => by rw [pow_one, div_eq_mul_inv]
  have val : (-((1 : ℕ) : ℝ) ^ 2) = -1 := by norm_num
  constructor
  · intro h
    obtain ⟨d1, d2⟩ := lower h.diff h.diff_deriv (bound_eq h)
    obtain ⟨l1, l2⟩ := lower_decay (ℓ := (1 : ℕ)) (E := E) h.decay h.decay_deriv
    have zero := eq_zero_of_free (E := E) d1 (fun x => (d2 x).congr_deriv (by
      rw [Nat.cast_one, sub_self, zero_mul, zero_mul, add_zero])) l1 l2
    have e := eq_const_mul_inv_cosh_pow h.diff (fun x => congrFun zero x)
    have e' : ψ = fun x => ψ 0 * (Real.cosh x)⁻¹ ^ 1 := funext e
    have c0 : ψ 0 ≠ 0 := fun c => h.ne_zero (funext fun x => by
      rw [e x, c, zero_mul, Pi.zero_apply])
    refine ⟨?_, ψ 0, c0, by rw [form]; exact e'⟩
    have H := isBoundState_inv_cosh_pow (Or.inl rfl) c0
    rw [← e', val] at H
    have a := h.eq 0
    have b := H.eq 0
    exact mul_right_cancel₀ c0 (a.symm.trans b)
  · rintro ⟨rfl, c, hc, rfl⟩
    rw [form, ← val]
    exact isBoundState_inv_cosh_pow (Or.inl rfl) hc

/-- For `ℓ = 2`, `1 / cosh² x` is a bound state with the energy `-4`. -/
theorem isPoschlTellerBoundState_two_sech_sq :
    IsPoschlTellerBoundState 2 (-4) fun x => (Real.cosh x ^ 2)⁻¹ := by
  have H := isBoundState_inv_cosh_pow (Or.inr rfl) (one_ne_zero (α := ℝ))
  rw [show (-((2 : ℕ) : ℝ) ^ 2) = -4 by norm_num] at H
  simpa only [one_mul, inv_pow] using H

/-- For `ℓ = 2`, `sinh x / cosh² x` is a bound state with the energy `-1`. -/
theorem isPoschlTellerBoundState_two_tanh_sech :
    IsPoschlTellerBoundState 2 (-1) fun x => Real.tanh x * (Real.cosh x)⁻¹ := by
  have d1 : ∀ x, HasDerivAt (fun x => Real.tanh x * (Real.cosh x)⁻¹)
      (2 * (Real.cosh x)⁻¹ ^ 3 - (Real.cosh x)⁻¹) x := fun x => by
    refine ((hasDerivAt_tanh' x).mul (hasDerivAt_inv_cosh x)).congr_deriv ?_
    linear_combination -(Real.cosh x)⁻¹ * inv_cosh_sq_eq x
  have e1 : deriv (fun x => Real.tanh x * (Real.cosh x)⁻¹)
      = fun x => 2 * (Real.cosh x)⁻¹ ^ 3 - (Real.cosh x)⁻¹ := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => 2 * (Real.cosh x)⁻¹ ^ 3 - (Real.cosh x)⁻¹)
      (Real.tanh x * (Real.cosh x)⁻¹ * (1 - 6 * (Real.cosh x)⁻¹ ^ 2)) x := fun x => by
    refine ((((hasDerivAt_inv_cosh x).pow 3).const_mul 2).sub
      (hasDerivAt_inv_cosh x)).congr_deriv ?_
    push_cast
    ring
  have S := tendsto_inv_cosh
  refine ⟨fun x => (d1 x).differentiableAt, ?_, fun x => ?_,
    tendsto_bounded_mul abs_tanh_le_one S, ?_, fun h => ?_⟩
  · rw [e1]
    exact fun x => (d2 x).differentiableAt
  · rw [e1, (d2 x).deriv, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring
  · rw [e1]
    have := ((S.pow 3).const_mul 2).sub S
    simpa using this
  · have h1 := congrArg (fun f => deriv f 0) h
    simp only [e1, Real.cosh_zero, inv_one, one_pow] at h1
    rw [show (0 : ℝ → ℝ) = fun _ => 0 from rfl, deriv_const] at h1
    norm_num at h1

/-- **The energies of the bound states for `ℓ = 2`** are `-4` and `-1`, those of the two solitons
`κ = 2` and `κ = 1` into which the potential breaks up. -/
theorem energy_of_isPoschlTellerBoundState_two {E : ℝ} {ψ : ℝ → ℝ}
    (h : IsPoschlTellerBoundState 2 E ψ) : E = -4 ∨ E = -1 := by
  obtain ⟨d1, d2⟩ := lower h.diff h.diff_deriv (bound_eq h)
  obtain ⟨l1, l2⟩ := lower_decay (ℓ := (2 : ℕ)) (E := E) h.decay h.decay_deriv
  by_cases zero : (fun x => deriv ψ x + ((2 : ℕ) : ℝ) * Real.tanh x * ψ x) = 0
  · left
    have e := eq_const_mul_inv_cosh_pow h.diff (fun x => congrFun zero x)
    have e' : ψ = fun x => ψ 0 * (Real.cosh x)⁻¹ ^ 2 := funext e
    have c0 : ψ 0 ≠ 0 := fun c => h.ne_zero (funext fun x => by
      rw [e x, c, zero_mul, Pi.zero_apply])
    have H := isBoundState_inv_cosh_pow (Or.inr rfl) c0
    rw [← e', show (-((2 : ℕ) : ℝ) ^ 2) = -4 by norm_num] at H
    have a := h.eq 0
    have b := H.eq 0
    exact mul_right_cancel₀ c0 (a.symm.trans b)
  · right
    set φ := fun x => deriv ψ x + ((2 : ℕ) : ℝ) * Real.tanh x * ψ x with hφ
    have e1 : deriv φ = _ := funext fun x => (d1 x).deriv
    refine ((isPoschlTellerBoundState_one_iff E φ).1
      ⟨fun x => (d1 x).differentiableAt, ?_, fun x => ?_, l1, e1 ▸ l2, zero⟩).1
    · rw [e1]
      exact fun x => (d2 x).differentiableAt
    · rw [e1, (d2 x).deriv, div_eq_mul_inv, ← inv_pow]
      push_cast
      ring

/-! ### The hump that breaks up -/

/-- **The hump `6 / cosh² x`** is the initial value of a solution that tends to one solitary wave
with `κ = 1` in the frame of speed `4` and to one with `κ = 2` in the frame of speed `16`. -/
theorem kdv_hump_splits :
    let u := twoSoliton 1 2 (Real.log 3) (Real.log 3)
    IsKdVSolution u ∧ (∀ x, u (x, 0) = 6 / Real.cosh x ^ 2) ∧
      (∀ ξ, Tendsto (fun t => u (4 * t + ξ, t)) atTop
        (𝓝 (kdvSoliton 4 (-(Real.log 3) / 2) (ξ, 0)))) ∧
      ∀ ξ, Tendsto (fun t => u (16 * t + ξ, t)) atTop
        (𝓝 (kdvSoliton 16 (Real.log 3 / 4) (ξ, 0))) := by
  intro u
  refine ⟨isKdVSolution_twoSoliton (by norm_num) _ _, twoSoliton_hump, fun ξ => ?_, fun ξ => ?_⟩
  · have h := tendsto_twoSoliton_slow_atTop (κ₁ := 1) (κ₂ := 2) one_pos one_lt_two
      (Real.log 3) (Real.log 3) ξ
    norm_num only at h
    exact h
  · have h := tendsto_twoSoliton_fast_atTop (κ₁ := 1) (κ₂ := 2) one_pos one_lt_two
      (Real.log 3) (Real.log 3) ξ
    have e : -(Real.log 3 + Real.log (((1 - 2) / (1 + 2)) ^ 2)) / (2 * 2) = Real.log 3 / 4 := by
      rw [show ((1 - 2) / (1 + 2) : ℝ) ^ 2 = (3 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast
      ring
    rw [e, show (4 : ℝ) * 2 ^ 2 = 16 by norm_num] at h
    exact h

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
