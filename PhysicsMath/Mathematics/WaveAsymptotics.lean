module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.SecondOrderLinear

/-!
# Conservation of flux for `ψ'' = q ψ` with plane waves at both ends

For a real coefficient `q` and a solution with `ψ → e^{-iωx} + R e^{iωx}` for `x → ∞` and
`ψ → T e^{-ikx}` for `x → -∞` (with the derivatives), the Wronskian of `ψ` and `ψ̄` gives
`ω (1 - |R|²) = k |T|²`. The two wave numbers may differ, also in sign.

## Main results
- `isSecondOrderSolution_planeWaves`: `α e^{ikx} + β e^{-ikx}` solves `ψ'' = -k² ψ`
- `IsSecondOrderSolution.flux_eq`
- `exists_step_solution`: the solution for a step of the coefficient, as an example
-/

@[expose] public section

open Filter Complex
open scoped ComplexConjugate Topology

namespace PhysicsMath.Mathematics

/-- **The flux is conserved**: `ω (1 - |R|²) = k |T|²`. -/
theorem IsSecondOrderSolution.flux_eq {q : ℝ → ℝ} {ψ φ : ℝ → ℂ}
    (h : IsSecondOrderSolution q ψ φ) {ω k : ℝ} {R T : ℂ}
    (hψr : Tendsto (fun x : ℝ => ψ x - (exp (-(I * ω * x)) + R * exp (I * ω * x))) atTop (𝓝 0))
    (hφr : Tendsto (fun x : ℝ => φ x - I * ω * (R * exp (I * ω * x) - exp (-(I * ω * x))))
      atTop (𝓝 0))
    (hψl : Tendsto (fun x : ℝ => ψ x - T * exp (-(I * k * x))) atBot (𝓝 0))
    (hφl : Tendsto (fun x : ℝ => φ x + I * k * (T * exp (-(I * k * x)))) atBot (𝓝 0)) :
    ω * (1 - ‖R‖ ^ 2) = k * ‖T‖ ^ 2 := by
  -- the Wronskian of `ψ` and `ψ̄`
  have hc := h.map conjCLE.toContinuousLinearMap
  set W : ℝ → ℂ := fun x => ψ x * conj (φ x) - φ x * conj (ψ x) with hW
  have hconst : ∀ x, W x = W 0 := fun x => h.wronskian_eq hc x 0
  -- its value, computed from the asymptotic forms
  have lim : ∀ (l : Filter ℝ) [l.NeBot] (A B : ℝ → ℂ) (w : ℂ) (C : ℝ),
      (∀ x, ‖A x‖ ≤ C) → (∀ x, ‖B x‖ ≤ C) → (∀ x, A x * conj (B x) - B x * conj (A x) = w)
      → Tendsto (fun x => ψ x - A x) l (𝓝 0) → Tendsto (fun x => φ x - B x) l (𝓝 0)
      → W 0 = w := by
    intro l _ A B w C hA hB hw hψ hφ
    have hcj : ∀ f : ℝ → ℂ, Tendsto f l (𝓝 0) → Tendsto (fun x => conj (f x)) l (𝓝 0) :=
      fun f hf => by simpa [Function.comp_def] using (continuous_conj.tendsto 0).comp hf
    have hbdd : ∀ f g : ℝ → ℂ, Tendsto f l (𝓝 0) → (∀ x, ‖g x‖ ≤ C)
        → Tendsto (fun x => f x * g x) l (𝓝 0) := fun f g hf hg =>
      hf.zero_mul_isBoundedUnder_le
        (isBoundedUnder_of ⟨C, fun x => hg x⟩)
    have h1 : Tendsto (fun x => W x - w) l (𝓝 0) := by
      have e : (fun x => W x - w) = fun x =>
          (ψ x - A x) * conj (φ x - B x) + (ψ x - A x) * conj (B x)
          + conj (φ x - B x) * A x - (φ x - B x) * conj (ψ x - A x)
          - (φ x - B x) * conj (A x) - conj (ψ x - A x) * B x := by
        funext x
        rw [← hw x, hW]
        simp only [map_sub]
        ring
      rw [e]
      have z1 := hψ.mul (hcj _ hφ)
      have z2 := hbdd _ (fun x => conj (B x)) hψ fun x => by rw [RCLike.norm_conj]; exact hB x
      have z3 := hbdd _ A (hcj _ hφ) hA
      have z4 := hφ.mul (hcj _ hψ)
      have z5 := hbdd _ (fun x => conj (A x)) hφ fun x => by rw [RCLike.norm_conj]; exact hA x
      have z6 := hbdd _ B (hcj _ hψ) hB
      simpa using ((((z1.add z2).add z3).sub z4).sub z5).sub z6
    have h2 : Tendsto (fun x => W x - w) l (𝓝 (W 0 - w)) := by
      simp only [hconst]
      exact tendsto_const_nhds
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have he : ∀ (c x : ℝ), ‖exp (I * c * x)‖ = 1 ∧ ‖exp (-(I * c * x))‖ = 1 := fun c x => by
    constructor <;> simp [norm_exp]
  have hconj : ∀ (c x : ℝ), conj (exp (I * c * x)) = exp (-(I * c * x))
      ∧ conj (exp (-(I * c * x))) = exp (I * c * x) := fun c x => by
    constructor <;> rw [← exp_conj] <;> simp
  have hone : ∀ (c x : ℝ), exp (I * c * x) * exp (-(I * c * x)) = 1 := fun c x => by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have right : W 0 = 2 * I * ω * (1 - R * conj R) := by
    refine lim atTop (fun x => exp (-(I * ω * x)) + R * exp (I * ω * x))
      (fun x => I * ω * (R * exp (I * ω * x) - exp (-(I * ω * x)))) _
      ((1 + ‖R‖) * (1 + |ω|)) (fun x => ?_) (fun x => ?_) (fun x => ?_) hψr hφr
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, (he ω x).1, (he ω x).2, mul_one]
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg ω))
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) (le_add_of_nonneg_left zero_le_one)
        (abs_nonneg ω) (by positivity)
      rw [norm_mul, (he ω x).1, (he ω x).2, mul_one, add_comm]
    · simp only [map_add, map_mul, map_sub, conj_I, conj_ofReal, (hconj ω x).1, (hconj ω x).2]
      linear_combination (2 * I * ω * (1 - R * conj R)) * hone ω x
  have left : W 0 = 2 * I * k * (T * conj T) := by
    refine lim atBot (fun x => T * exp (-(I * k * x)))
      (fun x => -(I * k * (T * exp (-(I * k * x))))) _ (‖T‖ * (1 + |k|))
      (fun x => ?_) (fun x => ?_) (fun x => ?_) hψl (by simpa only [sub_neg_eq_add] using hφl)
    · rw [norm_mul, (he k x).2, mul_one]
      exact le_mul_of_one_le_right (norm_nonneg T) (le_add_of_nonneg_right (abs_nonneg k))
    · rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
        (he k x).2, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg T)
    · simp only [map_neg, map_mul, conj_I, conj_ofReal, (hconj k x).2]
      linear_combination (2 * I * k * (T * conj T)) * hone k x
  have key := right.symm.trans left
  rw [mul_conj', mul_conj'] at key
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have : ((ω * (1 - ‖R‖ ^ 2) : ℝ) : ℂ) = ((k * ‖T‖ ^ 2 : ℝ) : ℂ) := by
    refine mul_left_cancel₀ h2I ?_
    push_cast
    linear_combination key
  exact_mod_cast this

/-- The plane waves `α e^{ikx} + β e^{-ikx}` solve `ψ'' = -k² ψ`. -/
theorem isSecondOrderSolution_planeWaves (k : ℝ) (α β : ℂ) :
    IsSecondOrderSolution (fun _ => -k ^ 2)
      (fun x : ℝ => α * exp (I * k * x) + β * exp (-(I * k * x)))
      fun x : ℝ => I * k * (α * exp (I * k * x) - β * exp (-(I * k * x))) := by
  have e : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (I * k * x)) (exp (I * k * x) * (I * k)) x := by
    intro x
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (I * k)).cexp
  have e' : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (-(I * k * x)))
      (exp (-(I * k * x)) * -(I * k)) x := by
    intro x
    simpa using (((hasDerivAt_id x).ofReal_comp.const_mul (I * k)).fun_neg).cexp
  have first : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => α * exp (I * k * x) + β * exp (-(I * k * x)))
      (I * k * (α * exp (I * k * x) - β * exp (-(I * k * x)))) x := fun x =>
    (((e x).const_mul α).add ((e' x).const_mul β)).congr_deriv (by ring)
  have second : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => I * k * (α * exp (I * k * x) - β * exp (-(I * k * x))))
      ((-k ^ 2 : ℝ) • (α * exp (I * k * x) + β * exp (-(I * k * x)))) x := fun x => by
    refine ((((e x).const_mul α).sub ((e' x).const_mul β)).const_mul (I * k)).congr_deriv ?_
    rw [real_smul]
    push_cast
    linear_combination (k : ℂ) ^ 2 * (α * exp (I * k * x) + β * exp (-(I * k * x))) * I_sq
  exact ⟨first, continuous_iff_continuousAt.2 fun x => (second x).continuousAt, ∅,
    Set.countable_empty, fun x _ => second x⟩

/-- **A step**: for `q = -k²` left of `0` and `-ω²` right of it, the wave
`e^{-iωx} + R e^{iωx}` continues as `T e^{-ikx}` with `R = (ω - k)/(ω + k)`,
`T = 2ω/(ω + k)`. For `k < 0 < ω + k` the reflected wave is stronger than the incoming one. -/
theorem exists_step_solution {ω k : ℝ} (h : ω + k ≠ 0) :
    ∃ ψ φ : ℝ → ℂ,
      IsSecondOrderSolution ((Set.Iic 0).piecewise (fun _ => -k ^ 2) fun _ => -ω ^ 2) ψ φ
      ∧ (∀ x : ℝ, 0 < x → ψ x = exp (-(I * ω * x))
            + ((ω - k) / (ω + k) : ℝ) * exp (I * ω * x)
          ∧ φ x = I * ω * (((ω - k) / (ω + k) : ℝ) * exp (I * ω * x) - exp (-(I * ω * x))))
      ∧ (∀ x : ℝ, x ≤ 0 → ψ x = (2 * ω / (ω + k) : ℝ) * exp (-(I * k * x))
          ∧ φ x = -(I * k * ((2 * ω / (ω + k) : ℝ) * exp (-(I * k * x))))) := by
  have h' : (ω : ℂ) + k ≠ 0 := by exact_mod_cast h
  have hl := isSecondOrderSolution_planeWaves k 0 ((2 * ω / (ω + k) : ℝ) : ℂ)
  have hr := isSecondOrderSolution_planeWaves ω (((ω - k) / (ω + k) : ℝ) : ℂ) 1
  refine ⟨_, _, hl.glue hr (c := 0) ?_ ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    push_cast
    field_simp
    ring
  · simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
    push_cast
    field_simp
    ring
  · simp only [ite_eq_right (not_le.2 hx), one_mul]
    exact ⟨add_comm _ _, trivial⟩
  · simp only [ite_eq_left hx, zero_mul, zero_add, zero_sub, mul_neg, and_self]

end PhysicsMath.Mathematics
