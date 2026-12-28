module

public import PhysicsMath.Mathematics.DysonSeries

/-!
# Solutions of inhomogeneous linear differential equations

`y' = A(t) y + g(t)` with continuous `A` and `g` in a Banach space has a solution for every initial
value. It follows from the Dyson series on the space extended by one dimension. Pure analysis; no
physical assumption is used.

## Main results
- `exists_hasDerivAt_linear`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Existence of a solution of `y' = A y + g`, `y 0 = y₀`**, for all times. -/
theorem exists_hasDerivAt_linear {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {g : ℝ → E}
    (hg : Continuous g) (y₀ : E) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ ∀ t, HasDerivAt y (A t (y t) + g t) t := by
  set B : ℝ → (E × ℝ) →L[ℝ] (E × ℝ) := fun t =>
    (ContinuousLinearMap.inl ℝ E ℝ).comp ((A t).comp (ContinuousLinearMap.fst ℝ E ℝ)
      + (ContinuousLinearMap.snd ℝ E ℝ).smulRight (g t)) with hB
  have hBc : Continuous B := by
    refine continuous_const.clm_comp ((hA.clm_comp continuous_const).add ?_)
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E × ℝ) E)
      (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp hg
  set z : ℝ → E × ℝ := fun t => dysonSeries B t (y₀, 1) with hz
  have hz' : ∀ t, HasDerivAt z (B t (z t)) t := fun t => by
    have h := (hasDerivAt_dysonSeries hBc t).clm_apply (hasDerivAt_const t ((y₀, 1) : E × ℝ))
    simpa [hz] using h
  have h0 : z 0 = (y₀, 1) := by simp [hz, dysonSeries_zero hBc]
  have h2 : ∀ t, (z t).2 = 1 := fun t => by
    have hd : ∀ s, HasDerivAt (fun s => (z s).2) 0 s := fun s => by
      have h := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s (hz' s)
      simpa [hB, Function.comp_def] using h
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [h, h0]
  refine ⟨fun t => (z t).1, by simp [h0], fun t => ?_⟩
  have h := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t (hz' t)
  simpa [hB, Function.comp_def, h2] using h

end PhysicsMath.Mathematics
