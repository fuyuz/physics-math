module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.CondensedMatter.BoseCondensate.GrossPitaevskii.Basic
public import PhysicsMath.Mathematics.PhaseLift

/-!
# Quantization of the circulation

The velocity of the particles of a condensate is `v = j/|ψ|²`. Around a closed loop on which `ψ ≠ 0`
the circulation `∮ v·dl` is `2πħ k/m` with an integer `k` (Onsager, Feynman): the phase of the
single valued function `ψ` changes by a multiple of `2π`.

## Physical assumptions
- None beyond the definition of the current: the equation of Gross and Pitaevskii is not used, only
  that `ψ` is a single valued function.

## Main definitions
- `velocity ħ m ψ`, `velocityCirculation ħ m ψ t γ`

## Main results
- `exists_int_velocityCirculation`
- `velocityCirculation_vortex`, `solvesGrossPitaevskii_vortex`: a solution with `k = 1`

## Not covered
The stability of vortices, the profile of the density in the core of a vortex, and the dynamics of
vortex lines. `ψ = x + i y` solves the equation only in a potential that compensates the
interaction.

## References
- L. Onsager, *Statistical hydrodynamics*, Nuovo Cimento **6** (Suppl. 2), 279 (1949)
- E. P. Gross, *Structure of a quantized vortex in boson systems*, Nuovo Cimento **20**, 454 (1961)
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open scoped ComplexConjugate ContDiff Real

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {d : ℕ} {ħ m g : ℝ} {ψ : (Fin (d + 1) → ℝ) → ℂ} {γ : ℝ → Fin d → ℝ}

/-- The **velocity** `v = j/|ψ|²` of the particles of a condensate. It is meaningful where
`ψ ≠ 0`. -/
noncomputable def velocity (ħ m : ℝ) (ψ : (Fin (d + 1) → ℝ) → ℂ) (x : Fin (d + 1) → ℝ) :
    Fin d → ℝ :=
  fun i => current ħ m ψ x i / ‖ψ x‖ ^ 2

/-- The **circulation** `∮ v·dl` at the time `t` along the curve `γ`, parametrized by `[0, 1]`. -/
noncomputable def velocityCirculation (ħ m : ℝ) (ψ : (Fin (d + 1) → ℝ) → ℂ) (t : ℝ)
    (γ : ℝ → Fin d → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∑ i, velocity ħ m ψ (Fin.cons t (γ s)) i * deriv γ s i

/-- The derivative of `ψ` along a curve in space at a fixed time. -/
theorem hasDerivAt_comp_cons (hψ : Differentiable ℝ ψ) (hγ : Differentiable ℝ γ) (t s : ℝ) :
    HasDerivAt (fun r => ψ (Fin.cons t (γ r)))
      (∑ i, (deriv γ s i : ℂ) * partialDeriv i.succ ψ (Fin.cons t (γ s))) s := by
  have hc : HasDerivAt (fun r => (Fin.cons t (γ r) : Fin (d + 1) → ℝ))
      (Fin.cons 0 (deriv γ s)) s := by
    refine hasDerivAt_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simpa using hasDerivAt_const s t
    · simpa using hasDerivAt_pi.1 (hγ s).hasDerivAt i
  refine ((hψ _).hasFDerivAt.comp_hasDerivAt s hc).congr_deriv ?_
  rw [fderiv_apply_eq_sum, Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
  simp only [Fin.cons_succ, Complex.real_smul]

/-- `v·γ' = (ħ/m) Im (dψ/ds / ψ)`: the velocity is `ħ/m` times the gradient of the phase. -/
theorem sum_velocity_mul_deriv (hψ : Differentiable ℝ ψ) (hγ : Differentiable ℝ γ) (t s : ℝ) :
    ∑ i, velocity ħ m ψ (Fin.cons t (γ s)) i * deriv γ s i
      = ħ / m * (deriv (fun r => ψ (Fin.cons t (γ r))) s / ψ (Fin.cons t (γ s))).im := by
  rw [(hasDerivAt_comp_cons hψ hγ t s).deriv, Finset.sum_div, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set x : Fin (d + 1) → ℝ := Fin.cons t (γ s)
  have h : (partialDeriv i.succ ψ x / ψ x).im
      = (conj (ψ x) * partialDeriv i.succ ψ x).im / ‖ψ x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.div_im]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [mul_div_assoc, Complex.im_ofReal_mul, h, velocity, current]
  ring

/-- **The circulation of a condensate is quantized** (Onsager, Feynman): along a closed loop on
which `ψ ≠ 0`, `∮ v·dl = 2πħ k/m` with an integer `k`. -/
theorem exists_int_velocityCirculation (hψ : ContDiff ℝ 1 ψ) (hγ : ContDiff ℝ 1 γ)
    (hloop : γ 0 = γ 1) {t : ℝ} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ψ (Fin.cons t (γ s)) ≠ 0) :
    ∃ k : ℤ, velocityCirculation ħ m ψ t γ = 2 * π * ħ * k / m := by
  have dψ : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have dγ : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  set F : ℝ → ℂ := fun s => ψ (Fin.cons t (γ s)) with hF
  have hcons : ContDiff ℝ 1 fun s => (Fin.cons t (γ s) : Fin (d + 1) → ℝ) := by
    refine contDiff_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simpa using contDiff_const
    · simpa using contDiff_pi.1 hγ i
  have hFc : ContDiff ℝ 1 F := hψ.comp hcons
  have hd : ∀ s, HasDerivAt F (deriv F s) s := fun s =>
    (hFc.differentiable one_ne_zero s).hasDerivAt
  have hc : Continuous (deriv F) := hFc.continuous_deriv le_rfl
  obtain ⟨k, hk⟩ := exists_int_integral_logDeriv zero_le_one (fun s _ => hd s) hc.continuousOn h0
    (by simp only [hF, hloop])
  refine ⟨k, ?_⟩
  have hi : IntervalIntegrable (fun s => deriv F s / F s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.continuousOn.div hFc.continuous.continuousOn h0
  have h := Complex.imCLM.intervalIntegral_comp_comm (μ := volume) hi
  simp only [Complex.imCLM_apply] at h
  rw [velocityCirculation]
  simp only [sum_velocity_mul_deriv dψ dγ]
  rw [intervalIntegral.integral_const_mul, h, hk]
  simp [Complex.mul_im]
  ring

/-! ### A vortex -/

/-- The wave function `x + i y` of a vortex on the axis `x = y = 0` of the plane. -/
def vortexWave (p : Fin 3 → ℝ) : ℂ := p 1 + p 2 * Complex.I

/-- The unit circle around the vortex. -/
noncomputable def vortexLoop (s : ℝ) : Fin 2 → ℝ := ![Real.cos (2 * π * s), Real.sin (2 * π * s)]

theorem contDiff_vortexWave {n : ℕ∞ω} : ContDiff ℝ n vortexWave := by
  have h : ∀ i : Fin 3, ContDiff ℝ n fun p : Fin 3 → ℝ => (p i : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  exact (h 1).add ((h 2).mul contDiff_const)

theorem contDiff_vortexLoop {n : ℕ∞ω} : ContDiff ℝ n vortexLoop := by
  have h : ContDiff ℝ n fun s : ℝ => 2 * π * s := contDiff_const.mul contDiff_id
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact h.cos
  · exact h.sin

/-- **A vortex with one quantum of circulation**: `∮ v·dl = 2πħ/m` for `ψ = x + i y` on the unit
circle. -/
theorem velocityCirculation_vortex (ħ m t : ℝ) :
    velocityCirculation ħ m vortexWave t vortexLoop = 2 * π * ħ / m := by
  have dψ : Differentiable ℝ vortexWave :=
    contDiff_vortexWave.differentiable (n := 1) one_ne_zero
  have dγ : Differentiable ℝ vortexLoop :=
    contDiff_vortexLoop.differentiable (n := 1) one_ne_zero
  have he : (fun r => vortexWave (Fin.cons t (vortexLoop r)))
      = fun r => Complex.exp ((2 * π * r : ℝ) * Complex.I) := by
    funext r
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1 : (Fin.cons t (vortexLoop r) : Fin 3 → ℝ) 1 = Real.cos (2 * π * r) :=
      Fin.cons_succ (α := fun _ => ℝ) t (vortexLoop r) 0
    have h2 : (Fin.cons t (vortexLoop r) : Fin 3 → ℝ) 2 = Real.sin (2 * π * r) :=
      Fin.cons_succ (α := fun _ => ℝ) t (vortexLoop r) 1
    rw [vortexWave, h1, h2]
  have h : ∀ s, ∑ i, velocity ħ m vortexWave (Fin.cons t (vortexLoop s)) i * deriv vortexLoop s i
      = ħ / m * (2 * π) := by
    intro s
    have hd : HasDerivAt (fun r => Complex.exp ((2 * π * r : ℝ) * Complex.I))
        (Complex.exp ((2 * π * s : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I)) s := by
      have h := ((hasDerivAt_id s).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
      rw [mul_one] at h
      exact h.cexp
    rw [sum_velocity_mul_deriv dψ dγ, he, hd.deriv, congrFun he s,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), Complex.im_ofReal_mul, Complex.I_im,
      mul_one]
  rw [velocityCirculation]
  simp only [h, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

/-- The vortex `x + i y` is a stationary solution of the equation of Gross and Pitaevskii in the
potential `V = -g (x² + y²)`, which compensates the interaction. -/
theorem solvesGrossPitaevskii_vortex (hħ : 0 < ħ) (hm : 0 < m) :
    SolvesGrossPitaevskii ħ m g (fun p => -(g * ‖vortexWave p‖ ^ 2)) vortexWave := by
  have hd : ∀ μ : Fin 3, partialDeriv μ vortexWave
      = fun _ => ((Pi.single μ 1 : Fin 3 → ℝ) 1 : ℂ)
        + ((Pi.single μ 1 : Fin 3 → ℝ) 2 : ℂ) * Complex.I := by
    intro μ
    funext p
    have h : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => (q i : ℂ))
        (Complex.ofRealCLM ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) p :=
      fun i => (Complex.ofRealCLM ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt
    have hw : HasFDerivAt vortexWave _ p := (h 1).add ((h 2).mul_const Complex.I)
    rw [partialDeriv, hw.fderiv]
    simp [mul_comm]
  refine ⟨hħ, hm, contDiff_vortexWave, fun p => ?_⟩
  have h0 : partialDeriv 0 vortexWave p = 0 := by
    rw [hd]
    simp
  have hlap : spatialLaplacian vortexWave p = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hd, partialDeriv_const]
  rw [h0, hlap]
  simp

end PhysicsMath.CondensedMatter.BoseCondensate
