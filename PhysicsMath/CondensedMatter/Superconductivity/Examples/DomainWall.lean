module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.CondensedMatter.Superconductivity.CriticalField

/-!
# Example: the order parameter recovers over the coherence length

`ψ(x) = √(-α/β) tanh(x₀/(√2 ξ))`, with `ξ² = ħ²/(2m|α|)` and no vector potential, satisfies the
postulate: it is a wall between two regions of opposite phase, or, on the half-space `x₀ ≥ 0`, the
order parameter next to a surface where it is forced to vanish.

## Physical assumptions
- Stationarity of the free energy (`Postulates.lean`); this state is shown to satisfy it.
  Boundary conditions at a surface are not part of the theory here.

## Main results
- `isStationary_domainWall`

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable (M : Material)

/-- The order parameter `√(-α/β) tanh(x₀/(√2 ξ))`. -/
noncomputable def domainWall (x : Space) : ℂ :=
  (√(-M.α / M.β) * Real.tanh (x 0 / (√2 * coherenceLength M)) : ℝ)

theorem hasDerivAt_tanh_mul (a k t : ℝ) :
    HasDerivAt (fun s => a * Real.tanh (s * k))
      (a * k * (1 - Real.tanh (t * k) ^ 2)) t := by
  have hc : Real.cosh (t * k) ≠ 0 := (Real.cosh_pos _).ne'
  have hu : HasDerivAt (fun s : ℝ => s * k) k t := by
    simpa using (hasDerivAt_id t).mul_const k
  have h := (hu.sinh.div hu.cosh hc).const_mul a
  have he : (fun s => a * Real.tanh (s * k))
      = fun s => a * ((fun s => Real.sinh (s * k)) / fun s => Real.cosh (s * k)) s := by
    funext s
    rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  rw [he]
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The derivative of a function of the first coordinate only. -/
theorem partialDeriv_comp_first {f : ℝ → ℂ} {x : Space} {f' : ℂ} (hf : HasDerivAt f f' (x 0))
    (i : Fin 3) : partialDeriv i (fun y : Space => f (y 0)) x = if i = 0 then f' else 0 := by
  have h := hf.hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
  have he : (fun y : Space => f (y 0))
      = f ∘ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 := by
    funext y
    rw [Function.comp_apply, ContinuousLinearMap.proj_apply]
  rw [partialDeriv, he, h.fderiv]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · simp [hi, hi.symm]

/-- **The domain wall is a stationary state.** -/
theorem isStationary_domainWall (hα : M.α < 0) : IsStationary M (domainWall M) 0 := by
  set a : ℝ := √(-M.α / M.β) with ha
  set k : ℝ := (√2 * coherenceLength M)⁻¹ with hk
  set f : ℝ → ℝ := fun t => a * Real.tanh (t * k) with hf
  set f' : ℝ → ℝ := fun t => a * k * (1 - Real.tanh (t * k) ^ 2) with hf'
  set f'' : ℝ → ℝ := fun t => -(2 * k ^ 2) * (a * Real.tanh (t * k))
    * (1 - Real.tanh (t * k) ^ 2) with hf''
  have h1 : ∀ t, HasDerivAt f (f' t) t := fun t => hasDerivAt_tanh_mul a k t
  have h2 : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have h := (((hasDerivAt_tanh_mul 1 k t).pow 2).const_sub 1).const_mul (a * k)
    simp only [one_mul] at h
    refine h.congr_deriv ?_
    simp only [hf'', Nat.cast_ofNat]
    ring
  have hψ : domainWall M = fun x => (f (x 0) : ℂ) := by
    funext x
    simp only [domainWall, hf, hk, ← ha, ← div_eq_mul_inv]
  have hsmooth : ContDiff ℝ 2 (domainWall M) := by
    have htanh : ContDiff ℝ 2 Real.tanh := by
      have he : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
        funext Real.tanh_eq_sinh_div_cosh
      rw [he]
      exact Real.contDiff_sinh.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne'
    have h : ContDiff ℝ 2 fun x : Space => f (x 0) :=
      contDiff_const.mul (htanh.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.mul
          contDiff_const))
    rw [hψ]
    exact Complex.ofRealCLM.contDiff.comp h
  have hA : ContDiff ℝ 2 (0 : Space → Space) := contDiff_const (c := (0 : Space))
  have hP : ∀ i, kineticMomentum M 0 (domainWall M) i
      = fun x => if i = 0 then -(Complex.I * M.ħ) * (f' (x 0) : ℂ) else 0 := by
    intro i
    funext x
    have hd := partialDeriv_comp_first (f := fun t => (f t : ℂ)) (x := x) (h1 (x 0)).ofReal_comp i
    rw [kineticMomentum, hψ, hd]
    split <;> simp
  have hPP : ∀ x, ∑ i, kineticMomentum M 0 (kineticMomentum M 0 (domainWall M) i) i x
      = -(M.ħ : ℂ) ^ 2 * (f'' (x 0) : ℂ) := by
    intro x
    have h : ∀ i, kineticMomentum M 0 (kineticMomentum M 0 (domainWall M) i) i x
        = if i = 0 then -(M.ħ : ℂ) ^ 2 * (f'' (x 0) : ℂ) else 0 := by
      intro i
      rw [kineticMomentum, hP]
      rcases eq_or_ne i 0 with rfl | hi
      · have hd := partialDeriv_comp_first (f := fun t => -(Complex.I * M.ħ) * (f' t : ℂ))
          (x := x) ((h2 (x 0)).ofReal_comp.const_mul _) 0
        simp only [↓reduceIte, hd, Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul,
          sub_zero]
        linear_combination ((M.ħ : ℂ) ^ 2 * (f'' (x 0) : ℂ)) * Complex.I_sq
      · simp [hi]
    simp [h]
  refine (isStationary_iff hsmooth hA).2 ⟨fun x => ?_, fun x => ?_⟩
  · have hm := M.m_pos.ne'
    have hħ := M.ħ_pos.ne'
    have hk2 : k ^ 2 * M.ħ ^ 2 = -(M.α * M.m) := by
      have hξ : coherenceLength M ^ 2 = M.ħ ^ 2 / (2 * M.m * |M.α|) :=
        Real.sq_sqrt (div_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_two M.m_pos.le) (abs_nonneg _)))
      rw [hk, inv_pow, mul_pow, Real.sq_sqrt zero_le_two, hξ, abs_of_neg hα]
      have hα' := hα.ne
      field_simp
    have ha2 : M.β * a ^ 2 = -M.α := by
      rw [ha, Real.sq_sqrt (div_nonneg (neg_nonneg.2 hα.le) M.β_pos.le),
        mul_div_cancel₀ _ M.β_pos.ne']
    have hreal : M.α * f (x 0) + M.β * f (x 0) ^ 2 * f (x 0)
        + -M.ħ ^ 2 * f'' (x 0) / (2 * M.m) = 0 := by
      simp only [hf, hf'']
      clear_value a k
      set u := Real.tanh (x 0 * k)
      have hgrad : -M.ħ ^ 2 * (-(2 * k ^ 2) * (a * u) * (1 - u ^ 2)) / (2 * M.m)
          = -(M.α * (a * u) * (1 - u ^ 2)) := by
        have h : -M.ħ ^ 2 * (-(2 * k ^ 2) * (a * u) * (1 - u ^ 2))
            = 2 * (a * u) * (1 - u ^ 2) * (k ^ 2 * M.ħ ^ 2) := by ring
        rw [h, hk2]
        field_simp
      rw [hgrad]
      linear_combination (a * u ^ 3) * ha2
    have hn : ‖domainWall M x‖ ^ 2 = f (x 0) ^ 2 := by
      rw [hψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [glOperator, hPP, hn, hψ]
    have h := congrArg Complex.ofReal hreal
    push_cast at h ⊢
    exact h
  · have hj : supercurrent M (domainWall M) 0 x = 0 := by
      funext i
      rw [supercurrent, hP, hψ]
      split <;> simp
    have hc : curl (0 : Space → Space) = 0 := by
      funext y i
      fin_cases i <;> simp [curl]
    rw [hj, hc]
    funext i
    fin_cases i <;> simp [curl]

end PhysicsMath.CondensedMatter.Superconductivity
