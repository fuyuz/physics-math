module

public import PhysicsMath.CondensedMatter.Superconductivity.CriticalField
public import PhysicsMath.CondensedMatter.Superconductivity.OneDimensional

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
    have hn : ‖(f (x 0) : ℂ)‖ ^ 2 = f (x 0) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hψ, glOperator_oneDim (ψ := fun t => (f t : ℂ)) (ψ' := fun t => (f' t : ℂ))
      (ψ'' := fun t => (f'' t : ℂ)) (fun t => (h1 t).ofReal_comp) (h2 (x 0)).ofReal_comp, hn]
    have h := congrArg Complex.ofReal hreal
    push_cast at h ⊢
    linear_combination h
  · have hj : supercurrent M (domainWall M) 0 x = 0 := by
      have hz : (conj (domainWall M x) * kineticMomentum M 0 (domainWall M) 0 x).re = 0
          ∧ kineticMomentum M 0 (domainWall M) 1 x = 0
          ∧ kineticMomentum M 0 (domainWall M) 2 x = 0 := by
        have hd := partialDeriv_comp_first (f := fun t => (f t : ℂ)) (x := x)
          (h1 (x 0)).ofReal_comp
        simp [kineticMomentum, hψ, hd]
      funext i
      fin_cases i <;> simp [supercurrent, hz]
    have hc : curl (0 : Space → Space) = 0 := by
      funext y i
      fin_cases i <;> simp [curl]
    rw [hj, hc]
    funext i
    fin_cases i <;> simp [curl]

end PhysicsMath.CondensedMatter.Superconductivity
