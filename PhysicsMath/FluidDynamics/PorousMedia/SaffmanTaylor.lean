module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# The fingering instability of Saffman and Taylor

In a porous medium or a cell of Hele-Shaw a fluid of viscosity `η₁` behind the plane `x₁ = Vt`
pushes a fluid of viscosity `η₂` ahead of it with the speed `V`. A disturbance
`e^{iky + st}` of the interface, linearized, grows at the rate
`s = |k| ((η₂ - η₁) V - γ k² b²/12)/(η₁ + η₂)` with the surface tension `γ`. So the plane front
is unstable exactly if the less viscous fluid pushes, for the wave numbers
`k² < 12 (η₂ - η₁) V/(γ b²)`, and the fastest wave has a third of this square.

Complex solutions stand for their real and imaginary parts.

## Physical assumptions
The linearized free boundary problem (`IsFingerDisturbance`) is the input; it is not derived from
the nonlinear one. In the frame that moves with the front (`x₁ = 0`, `x₂ = y`), in each fluid the
velocity obeys the law of Darcy with the mobility `Mⱼ = b²/12ηⱼ` and is incompressible, so the
disturbance `φⱼ` of the pressure is harmonic. The front at `x₁ = h` moves with both fluids,
`∂_t h = -Mⱼ ∂₁φⱼ`, and the pressures, of which the undisturbed parts are `-V x₁/Mⱼ`, differ by
the surface tension times the curvature: `p₁ - p₂ = -γ ∂₂²h`.

## Main definitions
- `IsFingerDisturbance`, `fingerMode`, `fingerRate`

## Main results
- `isFingerDisturbance_mode_iff`
- `fingerRate_pos_iff`, `exists_fingerRate_pos_iff`
- `fingerRate_le_fastest`

## References
- P. G. Saffman, G. I. Taylor, *The penetration of a fluid into a porous medium or Hele-Shaw cell
  containing a more viscous liquid*, Proc. R. Soc. A **245**, 312 (1958)
-/

@[expose] public section

open Complex Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.PorousMedia

/-- Linear disturbances of the front `x₁ = 0` (in the moving frame) between two fluids with the
mobilities `M₁` behind and `M₂` ahead: the disturbances `φ₁`, `φ₂` of the pressure and the
displacement `h` of the front. -/
structure IsFingerDisturbance (M₁ M₂ V γ : ℝ) (φ₁ φ₂ h : Event → ℂ) : Prop where
  contDiff_behind : ContDiff ℝ 2 φ₁
  contDiff_ahead : ContDiff ℝ 2 φ₂
  contDiff_front : ContDiff ℝ 2 h
  laplace_behind : ∀ x : Event, x 1 ≤ 0 → spatialLaplacian φ₁ x = 0
  laplace_ahead : ∀ x : Event, 0 ≤ x 1 → spatialLaplacian φ₂ x = 0
  /-- The front moves with the fluid behind it. -/
  kinematic_behind : ∀ x : Event, x 1 = 0 → partialDeriv 0 h x = -M₁ * partialDeriv 1 φ₁ x
  /-- The front moves with the fluid ahead of it. -/
  kinematic_ahead : ∀ x : Event, x 1 = 0 → partialDeriv 0 h x = -M₂ * partialDeriv 1 φ₂ x
  /-- The difference of the pressures at the displaced front is the surface tension times the
  curvature. -/
  dynamic : ∀ x : Event, x 1 = 0 →
    (-(V / M₁ : ℝ) * h x + φ₁ x) - (-(V / M₂ : ℝ) * h x + φ₂ x)
      = -γ * partialDeriv 2 (partialDeriv 2 h) x

/-- The wave `A e^{a x₁} e^{i k x₂ + s t}`. -/
noncomputable def fingerMode (k : ℝ) (s : ℂ) (a : ℝ) (A : ℂ) : Event → ℂ := fun x =>
  A * Complex.exp (a * x 1 + I * k * x 2 + s * x 0)

variable {k a : ℝ} {s A : ℂ}

private theorem contDiff_fingerMode (k : ℝ) (s : ℂ) (a : ℝ) (A : ℂ) :
    ContDiff ℝ 2 (fingerMode k s a A) := by
  have xc : ∀ i : Fin 4, ContDiff ℝ 2 fun x : Event => ((x i : ℝ) : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
  exact contDiff_const.mul (((contDiff_const.mul (xc 1)).add (contDiff_const.mul (xc 2))).add
    (contDiff_const.mul (xc 0))).cexp

private theorem partialDeriv_fingerMode (κ : Fin 4) :
    partialDeriv κ (fingerMode k s a A)
      = fingerMode k s a (![s, a, I * k, 0] κ * A) := by
  funext x
  have h : ∀ i : Fin 4, HasFDerivAt (fun y : Event => ((y i : ℝ) : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)) x :=
    fun i => ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have hd := ((((h 1).const_mul (a : ℂ)).fun_add ((h 2).const_mul (I * k))).fun_add
    ((h 0).const_mul s)).cexp.const_mul A
  rw [partialDeriv, show fingerMode k s a A = fun y : Event =>
    A * Complex.exp (a * y 1 + I * k * y 2 + s * y 0) from rfl, hd.fderiv]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ofRealCLM_apply, smul_eq_mul, fingerMode]
  fin_cases κ <;> simp <;> ring

private theorem laplacian_fingerMode (ha : a ^ 2 = k ^ 2) (x : Event) :
    spatialLaplacian (fingerMode k s a A) x = 0 := by
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  have e3 : (2 : Fin 3).succ = 3 := rfl
  have ha' : (a : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast ha
  simp only [spatialLaplacian, Fin.sum_univ_three, e1, e2, e3, partialDeriv_fingerMode]
  simp only [fingerMode, cons_val_one, cons_val_zero, Matrix.cons_val, zero_mul, add_zero]
  linear_combination (A * Complex.exp (a * x 1 + I * k * x 2 + s * x 0)) * ha'
    + (k ^ 2 * A * Complex.exp (a * x 1 + I * k * x 2 + s * x 0)) * I_sq

/-- **The modes of the front**: with the pressures decaying away from the front, the mode is a
disturbance iff the amplitudes of the pressure are fixed by that of the front, `h₀`, and either
`h₀ = 0` or `s (1/M₁ + 1/M₂) = |k| (V/M₂ - V/M₁ - γ k²)`. -/
theorem isFingerDisturbance_mode_iff {M₁ M₂ V γ : ℝ} (h1 : M₁ ≠ 0) (h2 : M₂ ≠ 0) (hk : k ≠ 0)
    (s A₁ A₂ h₀ : ℂ) :
    IsFingerDisturbance M₁ M₂ V γ (fingerMode k s |k| A₁) (fingerMode k s (-|k|) A₂)
        (fingerMode k s 0 h₀)
      ↔ A₁ = -(s * h₀) / (M₁ * |k|) ∧ A₂ = s * h₀ / (M₂ * |k|)
        ∧ (h₀ = 0 ∨ s * (1 / M₁ + 1 / M₂) = |k| * (V / M₂ - V / M₁ - γ * k ^ 2)) := by
  have h1' : (M₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h1
  have h2' : (M₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h2
  have hk' : ((|k| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (abs_ne_zero.2 hk)
  set W : Event → ℂ := fun x => Complex.exp (I * k * x 2 + s * x 0) with hW
  have W0 : ∀ x, W x ≠ 0 := fun x => Complex.exp_ne_zero _
  have val : ∀ (a : ℝ) (A : ℂ) (x : Event), x 1 = 0 → fingerMode k s a A x = A * W x := by
    intro a A x hx
    simp only [fingerMode, hx, ofReal_zero, mul_zero, zero_add, hW]
  -- the three conditions on the front
  have front : ∀ x : Event, x 1 = 0 →
      (partialDeriv 0 (fingerMode k s 0 h₀) x
          = -M₁ * partialDeriv 1 (fingerMode k s |k| A₁) x ↔ s * h₀ = -M₁ * (|k| * A₁)) ∧
      (partialDeriv 0 (fingerMode k s 0 h₀) x
          = -M₂ * partialDeriv 1 (fingerMode k s (-|k|) A₂) x ↔ s * h₀ = M₂ * (|k| * A₂)) ∧
      ((-(V / M₁ : ℝ) * fingerMode k s 0 h₀ x + fingerMode k s |k| A₁ x)
            - (-(V / M₂ : ℝ) * fingerMode k s 0 h₀ x + fingerMode k s (-|k|) A₂ x)
          = -γ * partialDeriv 2 (partialDeriv 2 (fingerMode k s 0 h₀)) x
        ↔ -(V / M₁ : ℝ) * h₀ + A₁ - (-(V / M₂ : ℝ) * h₀ + A₂) = γ * k ^ 2 * h₀) := by
    intro x hx
    simp only [partialDeriv_fingerMode, val _ _ x hx, cons_val_one, cons_val_zero,
      Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_left_inj' (W0 x) (a := s * h₀), mul_assoc (-(M₁ : ℂ))]
    · rw [ofReal_neg, ← mul_left_inj' (W0 x) (a := s * h₀),
        show -(M₂ : ℂ) * (-((|k| : ℝ) : ℂ) * A₂ * W x) = M₂ * (|k| * A₂) * W x by ring]
    · rw [← mul_left_inj' (W0 x) (b := γ * k ^ 2 * h₀)]
      refine Eq.congr (by ring) ?_
      linear_combination (-(γ * k ^ 2 * h₀ * W x) : ℂ) * I_sq
  have alg : s * h₀ = -M₁ * (|k| * A₁) → s * h₀ = M₂ * (|k| * A₂) →
      (-(V / M₁ : ℝ) * h₀ + A₁ - (-(V / M₂ : ℝ) * h₀ + A₂) = γ * k ^ 2 * h₀
        ↔ h₀ = 0 ∨ s * (1 / M₁ + 1 / M₂) = |k| * (V / M₂ - V / M₁ - γ * k ^ 2)) := by
    intro e1 e2
    have a1 : A₁ = -(s * h₀) / (M₁ * |k|) := by
      rw [eq_div_iff (mul_ne_zero h1' hk')]
      linear_combination e1
    have a2 : A₂ = s * h₀ / (M₂ * |k|) := by
      rw [eq_div_iff (mul_ne_zero h2' hk')]
      linear_combination -e2
    have key : -(V / M₁ : ℝ) * h₀ + A₁ - (-(V / M₂ : ℝ) * h₀ + A₂) - γ * k ^ 2 * h₀
        = h₀ * (|k| * (V / M₂ - V / M₁ - γ * k ^ 2) - s * (1 / M₁ + 1 / M₂)) / |k| := by
      rw [a1, a2]
      push_cast
      field_simp
      ring
    rw [← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hk', mul_eq_zero, sub_eq_zero]
    exact or_congr_right eq_comm
  have origin : (![0, 0, 0, 0] : Event) 1 = 0 := rfl
  constructor
  · intro H
    set x₀ : Event := ![0, 0, 0, 0]
    have e1 := (front x₀ origin).1.1 (H.kinematic_behind x₀ origin)
    have e2 := (front x₀ origin).2.1.1 (H.kinematic_ahead x₀ origin)
    have e3 := (front x₀ origin).2.2.1 (H.dynamic x₀ origin)
    refine ⟨?_, ?_, (alg e1 e2).1 e3⟩
    · rw [eq_div_iff (mul_ne_zero h1' hk')]
      linear_combination e1
    · rw [eq_div_iff (mul_ne_zero h2' hk')]
      linear_combination -e2
  · rintro ⟨a1, a2, hd⟩
    have e1 : s * h₀ = -M₁ * (|k| * A₁) := by
      rw [a1]
      field_simp
    have e2 : s * h₀ = M₂ * (|k| * A₂) := by
      rw [a2]
      field_simp
    refine ⟨contDiff_fingerMode _ _ _ _, contDiff_fingerMode _ _ _ _, contDiff_fingerMode _ _ _ _,
      fun x _ => laplacian_fingerMode (sq_abs k) x,
      fun x _ => laplacian_fingerMode (by rw [neg_sq, sq_abs]) x,
      fun x hx => (front x hx).1.2 e1, fun x hx => (front x hx).2.1.2 e2,
      fun x hx => (front x hx).2.2.2 ((alg e1 e2).2 hd)⟩

/-- The rate of growth `|k| ((η₂ - η₁) V - γ k² b²/12)/(η₁ + η₂)` of the wave number `k`. -/
noncomputable def fingerRate (b η₁ η₂ V γ k : ℝ) : ℝ :=
  |k| * ((η₂ - η₁) * V - γ * k ^ 2 * b ^ 2 / 12) / (η₁ + η₂)

variable {b η₁ η₂ V γ : ℝ}

/-- **The dispersion relation of Saffman and Taylor**: with the mobilities `b²/12ηⱼ` of the two
fluids, a disturbance with a nonzero height `h₀` has the rate `s = fingerRate`. -/
theorem eq_fingerRate_iff (hb : b ≠ 0) (h1 : 0 < η₁) (h2 : 0 < η₂) (s : ℂ) :
    s * (1 / (b ^ 2 / (12 * η₁) : ℝ) + 1 / (b ^ 2 / (12 * η₂) : ℝ))
        = |k| * (V / (b ^ 2 / (12 * η₂) : ℝ) - V / (b ^ 2 / (12 * η₁) : ℝ) - γ * k ^ 2)
      ↔ s = fingerRate b η₁ η₂ V γ k := by
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb
  have h1' : (η₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have h2' : (η₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have hs : (η₁ : ℂ) + η₂ ≠ 0 := by exact_mod_cast (add_pos h1 h2).ne'
  have c : (12 : ℂ) * (η₁ + η₂) / b ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero 2 hb')
  have e1 : s * (1 / (b ^ 2 / (12 * η₁) : ℝ) + 1 / (b ^ 2 / (12 * η₂) : ℝ))
      = s * (12 * (η₁ + η₂) / b ^ 2) := by
    push_cast
    field_simp
  have e2 : (|k| : ℝ) * (V / (b ^ 2 / (12 * η₂) : ℝ) - V / (b ^ 2 / (12 * η₁) : ℝ) - γ * k ^ 2)
      = (fingerRate b η₁ η₂ V γ k : ℂ) * (12 * (η₁ + η₂) / b ^ 2) := by
    simp only [fingerRate]
    push_cast
    field_simp
  rw [e1, e2, mul_left_inj' c]

/-- A wave grows iff `γ k² b²/12 < (η₂ - η₁) V`. -/
theorem fingerRate_pos_iff (h1 : 0 < η₁) (h2 : 0 < η₂) {k : ℝ} (hk : k ≠ 0) :
    0 < fingerRate b η₁ η₂ V γ k ↔ γ * k ^ 2 * b ^ 2 / 12 < (η₂ - η₁) * V := by
  rw [fingerRate, div_pos_iff_of_pos_right (add_pos h1 h2),
    mul_pos_iff_of_pos_left (abs_pos.2 hk), sub_pos]

/-- **The front is unstable exactly if the less viscous fluid pushes** (`η₁ < η₂` for `V > 0`):
some wave grows iff `(η₂ - η₁) V > 0`. -/
theorem exists_fingerRate_pos_iff (h1 : 0 < η₁) (h2 : 0 < η₂) (hγ : 0 ≤ γ) :
    (∃ k ≠ 0, 0 < fingerRate b η₁ η₂ V γ k) ↔ 0 < (η₂ - η₁) * V := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact lt_of_le_of_lt (by positivity) ((fingerRate_pos_iff h1 h2 hk).1 h)
  · intro h
    set c := γ * b ^ 2 / 12 with hc
    have c0 : 0 ≤ c := by positivity
    set k := min 1 ((η₂ - η₁) * V / (c + 1)) with hk
    have k0 : 0 < k := lt_min one_pos (div_pos h (by linarith))
    refine ⟨k, k0.ne', (fingerRate_pos_iff h1 h2 k0.ne').2 ?_⟩
    have hk2 : k ^ 2 ≤ k := pow_le_of_le_one k0.le (min_le_left _ _) two_ne_zero
    have hk3 : k * (c + 1) ≤ (η₂ - η₁) * V :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have e : γ * k ^ 2 * b ^ 2 / 12 = c * k ^ 2 := by
      rw [hc]
      ring
    rw [e]
    linear_combination mul_le_mul_of_nonneg_left hk2 c0 + hk3 + k0

/-- **The fastest wave** has `k² = 4 (η₂ - η₁) V/(γ b²)`, a third of the square of the largest
unstable wave number. -/
theorem fingerRate_le_fastest (h1 : 0 < η₁) (h2 : 0 < η₂) (hγ : 0 < γ) (hb : b ≠ 0)
    (hV : 0 ≤ (η₂ - η₁) * V) (k : ℝ) :
    fingerRate b η₁ η₂ V γ k
      ≤ fingerRate b η₁ η₂ V γ (√(4 * ((η₂ - η₁) * V) / (γ * b ^ 2))) := by
  set m := √(4 * ((η₂ - η₁) * V) / (γ * b ^ 2)) with hm
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = 4 * ((η₂ - η₁) * V) / (γ * b ^ 2) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hA : (η₂ - η₁) * V = γ * m ^ 2 * b ^ 2 / 4 := by
    rw [hm2]
    field_simp
  have hk : γ * k ^ 2 * b ^ 2 / 12 = γ * |k| ^ 2 * b ^ 2 / 12 := by rw [sq_abs]
  unfold fingerRate
  rw [hk, abs_of_nonneg m0, hA]
  gcongr ?_ / (η₁ + η₂)
  have key : 0 ≤ γ * b ^ 2 / 12 * ((|k| - m) ^ 2 * (|k| + 2 * m)) :=
    mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg k) (by positivity)))
  linear_combination key

end PhysicsMath.FluidDynamics.PorousMedia
