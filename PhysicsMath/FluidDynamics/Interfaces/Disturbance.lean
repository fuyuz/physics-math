module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Waves on the interface of two fluids

Two inviscid incompressible fluids fill the half spaces `x₃ < 0` (density `ρ₁`, velocity `V₁ e₁`)
and `x₃ > 0` (density `ρ₂`, velocity `V₂ e₁`), under gravity `g` in the direction `−e₃`, with the
surface tension `γ`. Small irrotational disturbances with the potentials `φ₁`, `φ₂` move the
interface to `x₃ = η`. A mode `∝ e^{i(kx₁ − ωt)}` with `k > 0` that dies out away from the
interface exists iff
`ρ₁ (ω − kV₁)² + ρ₂ (ω − kV₂)² = g k (ρ₁ − ρ₂) + γ k³`.

Complex solutions stand for their real and imaginary parts.

## Physical assumptions
The linearized description is the input here; it is not derived from the nonlinear free boundary
problem. In each fluid `Δφⱼ = 0`. At `x₃ = 0` the interface moves with both fluids,
`(∂ₜ + Vⱼ∂₁) η = ∂₃φⱼ`, and the pressures `pⱼ = −ρⱼ ((∂ₜ + Vⱼ∂₁) φⱼ + g η)` of Bernoulli's
equation differ by the surface tension times the curvature, `p₁ − p₂ = −γ ∂₁²η`.

## Main definitions
- `IsInterfaceDisturbance`, `interfaceWave`, `InterfaceDispersion`

## Main results
- `isInterfaceDisturbance_mode_iff`

## References
- W. Thomson (Lord Kelvin), *Hydrokinetic solutions and observations*, Philos. Mag. **42**, 362
  (1871)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.FluidDynamics.Interfaces

/-- Linear disturbances of the interface `x₃ = 0` between two streaming inviscid fluids: the
potentials `φ₁` below and `φ₂` above and the height `η` of the interface. -/
structure IsInterfaceDisturbance (ρ₁ ρ₂ V₁ V₂ g γ : ℝ) (φ₁ φ₂ η : Event → ℂ) : Prop where
  contDiff_lower : ContDiff ℝ 2 φ₁
  contDiff_upper : ContDiff ℝ 2 φ₂
  contDiff_height : ContDiff ℝ 2 η
  laplace_lower : ∀ x : Event, x 3 ≤ 0 → spatialLaplacian φ₁ x = 0
  laplace_upper : ∀ x : Event, 0 ≤ x 3 → spatialLaplacian φ₂ x = 0
  /-- The interface moves with the lower fluid. -/
  kinematic_lower : ∀ x : Event, x 3 = 0 →
    partialDeriv 0 η x + V₁ * partialDeriv 1 η x = partialDeriv 3 φ₁ x
  /-- The interface moves with the upper fluid. -/
  kinematic_upper : ∀ x : Event, x 3 = 0 →
    partialDeriv 0 η x + V₂ * partialDeriv 1 η x = partialDeriv 3 φ₂ x
  /-- The difference of the pressures is the surface tension times the curvature. -/
  dynamic : ∀ x : Event, x 3 = 0 →
    -ρ₁ * (partialDeriv 0 φ₁ x + V₁ * partialDeriv 1 φ₁ x + g * η x)
        - -ρ₂ * (partialDeriv 0 φ₂ x + V₂ * partialDeriv 1 φ₂ x + g * η x)
      = -γ * partialDeriv 1 (partialDeriv 1 η) x

/-- The wave `A Z(x₃) e^{i(kx₁ − ωt)}`. -/
noncomputable def interfaceWave (k : ℝ) (ω A : ℂ) (Z : ℝ → ℂ) : Event → ℂ := fun x =>
  A * Z (x 3) * Complex.exp (I * (k * x 1 - ω * x 0))

/-- The relation between the frequency `ω` and the wave number `k` of waves on the interface. -/
def InterfaceDispersion (ρ₁ ρ₂ V₁ V₂ g γ k : ℝ) (ω : ℂ) : Prop :=
  ρ₁ * (ω - k * V₁) ^ 2 + ρ₂ * (ω - k * V₂) ^ 2 = g * k * (ρ₁ - ρ₂) + γ * k ^ 3

/-- The derivatives of a wave. -/
theorem partialDeriv_interfaceWave (k : ℝ) (ω A : ℂ) {Z Z' : ℝ → ℂ}
    (hZ : ∀ z, HasDerivAt Z (Z' z) z) (κ : Fin 4) :
    partialDeriv κ (interfaceWave k ω A Z)
      = fun x => (if κ = 3 then interfaceWave k ω A Z' x else 0)
        + (if κ = 1 then I * k else if κ = 0 then -(I * ω) else 0) * interfaceWave k ω A Z x := by
  funext x
  have h0 := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x)
  have hw := (((h1.const_mul (k : ℂ)).sub (h0.const_mul ω)).const_mul I).cexp
  have hp := ((hZ (x 3)).hasFDerivAt.comp x
    (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x)).const_mul A
  have h : HasFDerivAt (interfaceWave k ω A Z) _ x := hp.mul hw
  unfold partialDeriv
  rw [h.fderiv]
  simp only [interfaceWave, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    ofRealCLM_apply, smul_eq_mul, Complex.real_smul, ContinuousLinearMap.toSpanSingleton_apply]
  fin_cases κ <;> simp <;> ring

theorem contDiff_interfaceWave (k : ℝ) (ω A : ℂ) {Z : ℝ → ℂ} (hZ : ContDiff ℝ 2 Z) :
    ContDiff ℝ 2 (interfaceWave k ω A Z) := by
  have xc : ∀ i : Fin 4, ContDiff ℝ 2 fun x : Event => ((x i : ℝ) : ℂ) := fun i =>
    ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id i)
  exact (contDiff_const.mul (hZ.comp (contDiff_pi.1 contDiff_id 3))).mul
    (contDiff_const.mul ((contDiff_const.mul (xc 1)).sub (contDiff_const.mul (xc 0)))).cexp

/-- The derivatives of the exponential profile. -/
private theorem hasDerivAt_exponential (a : ℝ) (z : ℝ) :
    HasDerivAt (fun z : ℝ => Complex.exp (a * z)) (a * Complex.exp (a * z)) z := by
  have h := ((hasDerivAt_id' z).ofReal_comp.const_mul (a : ℂ)).cexp
  simpa [mul_comm] using h

/-- `Δ` of a wave with the profile `e^{±kx₃}` vanishes. -/
private theorem laplacian_exponential (k a : ℝ) (ha : a ^ 2 = k ^ 2) (ω A : ℂ) (x : Event) :
    spatialLaplacian (interfaceWave k ω A fun z => Complex.exp (a * z)) x = 0 := by
  have e0 : (0 : Fin 3).succ = 1 := rfl
  have e1 : (1 : Fin 3).succ = 2 := rfl
  have e2 : (2 : Fin 3).succ = 3 := rfl
  have d : ∀ z : ℝ, HasDerivAt (fun z : ℝ => Complex.exp (a * z)) (a * Complex.exp (a * z)) z :=
    hasDerivAt_exponential a
  have scale : ∀ (B : ℂ), (interfaceWave k ω A fun z => B * Complex.exp (a * z))
      = interfaceWave k ω (A * B) fun z => Complex.exp (a * z) := fun B => by
    funext y
    simp only [interfaceWave]
    ring
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have d1 : partialDeriv 1 (interfaceWave k ω A fun z => Complex.exp (a * z))
      = interfaceWave k ω (A * (I * k)) fun z => Complex.exp (a * z) := by
    rw [partialDeriv_interfaceWave k ω A d]
    funext y
    simp only [n13, ite_true, ite_false, zero_add, interfaceWave]
    ring
  have d2 : partialDeriv 2 (interfaceWave k ω A fun z => Complex.exp (a * z)) = fun _ => 0 := by
    rw [partialDeriv_interfaceWave k ω A d]
    funext y
    simp only [n23, n21, n20, ite_false, zero_mul, add_zero]
  have d3 : partialDeriv 3 (interfaceWave k ω A fun z => Complex.exp (a * z))
      = interfaceWave k ω (A * a) fun z => Complex.exp (a * z) := by
    rw [partialDeriv_interfaceWave k ω A d, ← scale]
    funext y
    simp only [n31, n30, ite_true, ite_false, zero_mul, add_zero]
  have d11 := congrFun (partialDeriv_interfaceWave k ω (A * (I * k)) d 1) x
  have d33 := congrFun (partialDeriv_interfaceWave k ω (A * a) d 3) x
  simp only [n13, ite_true, ite_false, zero_add] at d11
  simp only [n31, n30, ite_true, ite_false, zero_mul, add_zero] at d33
  rw [spatialLaplacian, Fin.sum_univ_three, e0, e1, e2, d1, d2, d3, d11, d33, partialDeriv_const,
    add_zero]
  have ha' : (a : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast ha
  simp only [interfaceWave]
  linear_combination (A * Complex.exp (a * x 3) * Complex.exp (I * (k * x 1 - ω * x 0))) * ha'
    + ((k : ℂ) ^ 2 * A * Complex.exp (a * x 3) * Complex.exp (I * (k * x 1 - ω * x 0))) * I_sq

/-- **The waves on the interface**: the mode with `φ₁ = A₁ e^{kx₃}`, `φ₂ = A₂ e^{−kx₃}`,
`η = η₀`, each times `e^{i(kx₁ − ωt)}`, with `k > 0`, is a disturbance iff the amplitudes of the
potentials are fixed by `η₀` and either `η₀ = 0` or the dispersion relation holds. So for
`η₀ = 0` the mode vanishes. -/
theorem isInterfaceDisturbance_mode_iff {ρ₁ ρ₂ V₁ V₂ g γ k : ℝ} (hk : 0 < k) (ω A₁ A₂ η₀ : ℂ) :
    IsInterfaceDisturbance ρ₁ ρ₂ V₁ V₂ g γ
        (interfaceWave k ω A₁ fun z => Complex.exp (k * z))
        (interfaceWave k ω A₂ fun z => Complex.exp ((-k : ℝ) * z))
        (interfaceWave k ω η₀ fun _ => 1)
      ↔ A₁ = -I * (ω - k * V₁) * η₀ / k ∧ A₂ = I * (ω - k * V₂) * η₀ / k
        ∧ (η₀ = 0 ∨ InterfaceDispersion ρ₁ ρ₂ V₁ V₂ g γ k ω) := by
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have d1 := hasDerivAt_exponential k
  have d2 := hasDerivAt_exponential (-k)
  have d0 : ∀ z : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 z := fun z => hasDerivAt_const z 1
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  -- derivatives at the interface
  set W : Event → ℂ := fun x => Complex.exp (I * (k * x 1 - ω * x 0)) with hW
  have W0 : ∀ x, W x ≠ 0 := fun x => Complex.exp_ne_zero _
  have η0 : ∀ x, partialDeriv 0 (interfaceWave k ω η₀ fun _ => 1) x = -(I * ω) * (η₀ * W x) := by
    intro x
    rw [partialDeriv_interfaceWave k ω η₀ d0]
    simp only [n03, n01, ite_true, ite_false, zero_add, interfaceWave, mul_one, hW]
  have η1f : partialDeriv 1 (interfaceWave k ω η₀ fun _ => 1)
      = interfaceWave k ω (I * k * η₀) fun _ => 1 := by
    rw [partialDeriv_interfaceWave k ω η₀ d0]
    funext x
    simp only [n13, ite_true, ite_false, zero_add, interfaceWave]
    ring
  have η1 : ∀ x, partialDeriv 1 (interfaceWave k ω η₀ fun _ => 1) x = I * k * (η₀ * W x) := by
    intro x
    rw [η1f]
    simp only [interfaceWave, mul_one, hW]
    ring
  have η11 : ∀ x, partialDeriv 1 (partialDeriv 1 (interfaceWave k ω η₀ fun _ => 1)) x
      = -k ^ 2 * (η₀ * W x) := by
    intro x
    rw [η1f, partialDeriv_interfaceWave k ω _ d0]
    simp only [n13, ite_true, ite_false, zero_add, interfaceWave, mul_one, hW]
    linear_combination ((k : ℂ) ^ 2 * η₀ * Complex.exp (I * (k * x 1 - ω * x 0))) * I_sq
  have pot : ∀ (a : ℝ) (A : ℂ) (x : Event), x 3 = 0 →
      partialDeriv 0 (interfaceWave k ω A fun z => Complex.exp (a * z)) x = -(I * ω) * (A * W x)
      ∧ partialDeriv 1 (interfaceWave k ω A fun z => Complex.exp (a * z)) x = I * k * (A * W x)
      ∧ partialDeriv 3 (interfaceWave k ω A fun z => Complex.exp (a * z)) x = a * (A * W x) := by
    intro a A x hx
    have d := hasDerivAt_exponential a
    refine ⟨?_, ?_, ?_⟩ <;> rw [partialDeriv_interfaceWave k ω A d] <;>
      simp only [n03, n13, n01, n31, n30, ite_true, ite_false, zero_add, zero_mul, add_zero,
        interfaceWave, hx, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hW]
    ring
  have val : ∀ (a : ℝ) (A : ℂ) (x : Event), x 3 = 0 →
      (interfaceWave k ω A fun z => Complex.exp (a * z)) x = A * W x := fun a A x hx => by
    simp only [interfaceWave, hx, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hW]
  have vη : ∀ x, (interfaceWave k ω η₀ fun _ => 1) x = η₀ * W x := fun x => by
    simp only [interfaceWave, mul_one, hW]
  -- the three conditions at the interface as equations for the amplitudes
  have K1 : -(I * ω) * η₀ + V₁ * (I * k * η₀) = k * A₁ ↔ A₁ = -I * (ω - k * V₁) * η₀ / k := by
    rw [eq_div_iff hk']
    constructor <;> intro h <;> linear_combination -h
  have K2 : -(I * ω) * η₀ + V₂ * (I * k * η₀) = (-k : ℝ) * A₂
      ↔ A₂ = I * (ω - k * V₂) * η₀ / k := by
    rw [eq_div_iff hk', ofReal_neg]
    constructor <;> intro h <;> linear_combination h
  have Dy : A₁ = -I * (ω - k * V₁) * η₀ / k → A₂ = I * (ω - k * V₂) * η₀ / k →
      ((-ρ₁ * (-(I * ω) * A₁ + V₁ * (I * k * A₁) + g * η₀)
          - -ρ₂ * (-(I * ω) * A₂ + V₂ * (I * k * A₂) + g * η₀) = -γ * (-k ^ 2 * η₀))
        ↔ (η₀ = 0 ∨ InterfaceDispersion ρ₁ ρ₂ V₁ V₂ g γ k ω)) := by
    intro h1 h2
    have key : (-ρ₁ * (-(I * ω) * A₁ + V₁ * (I * k * A₁) + g * η₀)
          - -ρ₂ * (-(I * ω) * A₂ + V₂ * (I * k * A₂) + g * η₀)) - -γ * (-k ^ 2 * η₀)
        = η₀ / k * ((ρ₁ * (ω - k * V₁) ^ 2 + ρ₂ * (ω - k * V₂) ^ 2)
          - (g * k * (ρ₁ - ρ₂) + γ * k ^ 3)) := by
      rw [h1, h2]
      field_simp
      linear_combination (-(ρ₁ : ℂ) * (ω - k * V₁) ^ 2 * η₀ - ρ₂ * (ω - k * V₂) ^ 2 * η₀) * I_sq
    rw [← sub_eq_zero, key, mul_eq_zero, div_eq_zero_iff, or_iff_left hk', sub_eq_zero,
      InterfaceDispersion]
  constructor
  · intro H
    set o : Event := 0 with ho
    have o3 : o 3 = 0 := rfl
    have k1 := H.kinematic_lower o o3
    have k2 := H.kinematic_upper o o3
    have dy := H.dynamic o o3
    rw [η0, η1, (pot _ _ o o3).2.2] at k1 k2
    rw [(pot _ _ o o3).1, (pot _ _ o o3).1, (pot _ _ o o3).2.1, (pot _ _ o o3).2.1, vη, η11] at dy
    have a1 := K1.1 (mul_right_cancel₀ (W0 o) (by linear_combination k1))
    have a2 := K2.1 (mul_right_cancel₀ (W0 o) (by linear_combination k2))
    exact ⟨a1, a2, (Dy a1 a2).1 (mul_right_cancel₀ (W0 o) (by linear_combination dy))⟩
  · rintro ⟨a1, a2, disp⟩
    have k1 := K1.2 a1
    have k2 := K2.2 a2
    have dy := (Dy a1 a2).2 disp
    refine
      { contDiff_lower := contDiff_interfaceWave _ _ _ ?_
        contDiff_upper := contDiff_interfaceWave _ _ _ ?_
        contDiff_height := contDiff_interfaceWave _ _ _ contDiff_const
        laplace_lower := fun x _ => laplacian_exponential k k rfl ω A₁ x
        laplace_upper := fun x _ => laplacian_exponential k (-k) (neg_sq k) ω A₂ x
        kinematic_lower := fun x hx => ?_
        kinematic_upper := fun x hx => ?_
        dynamic := fun x hx => ?_ }
    · exact (contDiff_const.mul ofRealCLM.contDiff).cexp
    · exact (contDiff_const.mul ofRealCLM.contDiff).cexp
    · rw [η0, η1, (pot _ _ x hx).2.2]
      linear_combination W x * k1
    · rw [η0, η1, (pot _ _ x hx).2.2]
      linear_combination W x * k2
    · rw [(pot _ _ x hx).1, (pot _ _ x hx).1, (pot _ _ x hx).2.1, (pot _ _ x hx).2.1, vη, η11]
      linear_combination W x * dy

end PhysicsMath.FluidDynamics.Interfaces
