module

public import PhysicsMath.Mathematics.SpacetimeOperators

/-!
# Partial derivatives under a change of units

`∂ᵢ (f(a₁x₁, …, aₙxₙ)) = aᵢ (∂ᵢf)(a₁x₁, …, aₙxₙ)`. Pure analysis; no physical assumption is used.

## Main results
- `scaleCoordinates a`, `partialDeriv_comp_scaleCoordinates`, `scaleCoordinates_add_single`
- `partialDeriv_const_mul_comp_scaleCoordinates`,
  `partialDeriv_partialDeriv_const_mul_comp_scaleCoordinates`
- `spatialLaplacian_const_mul_comp_scaleCoordinates`,
  `spatialDiv_const_mul_comp_scaleCoordinates`: all lengths in the same unit
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map that multiplies the `i`th coordinate by `a i`. -/
def scaleCoordinates (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i => a i • ContinuousLinearMap.proj i

@[simp] theorem scaleCoordinates_apply (a x : Fin d → ℝ) (i : Fin d) :
    scaleCoordinates a x i = a i * x i := rfl

theorem partialDeriv_comp_scaleCoordinates {f : (Fin d → ℝ) → E} (a : Fin d → ℝ) (i : Fin d)
    {x : Fin d → ℝ} (hf : DifferentiableAt ℝ f (scaleCoordinates a x)) :
    partialDeriv i (fun y => f (scaleCoordinates a y)) x
      = a i • partialDeriv i f (scaleCoordinates a x) := by
  have h : scaleCoordinates a (Pi.single i 1) = a i • Pi.single i 1 := by
    funext j
    rw [scaleCoordinates_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i
    · rw [hj]
    · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
  unfold partialDeriv
  have d : HasFDerivAt (fun y => f (scaleCoordinates a y))
      ((fderiv ℝ f (scaleCoordinates a x)).comp (scaleCoordinates a)) x :=
    hf.hasFDerivAt.comp x (scaleCoordinates a).hasFDerivAt
  rw [d.fderiv, ContinuousLinearMap.comp_apply, h, map_smul]

/-- A shift of one coordinate before the change of units is a shift after it. -/
theorem scaleCoordinates_add_single (a x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    scaleCoordinates a (x + Pi.single i t) = scaleCoordinates a x + Pi.single i (a i * t) := by
  funext j
  rw [Pi.add_apply, scaleCoordinates_apply, scaleCoordinates_apply, Pi.add_apply, mul_add]
  by_cases hj : j = i
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]

theorem partialDeriv_const_mul_comp_scaleCoordinates {f : (Fin d → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (a : Fin d → ℝ) (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (fun y => c * f (scaleCoordinates a y)) x
      = c * a i * partialDeriv i f (scaleCoordinates a x) := by
  have hfa : DifferentiableAt ℝ (fun y => f (scaleCoordinates a y)) x :=
    (hf _).comp x (scaleCoordinates a).differentiableAt
  rw [partialDeriv_const_mul c hfa, partialDeriv_comp_scaleCoordinates a i (hf _), smul_eq_mul,
    mul_assoc]

theorem partialDeriv_partialDeriv_const_mul_comp_scaleCoordinates {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (a : Fin d → ℝ) (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (partialDeriv i fun y => c * f (scaleCoordinates a y)) x
      = c * a i * a i * partialDeriv i (partialDeriv i f) (scaleCoordinates a x) := by
  have e : (partialDeriv i fun y => c * f (scaleCoordinates a y))
      = fun y => c * a i * partialDeriv i f (scaleCoordinates a y) :=
    funext (partialDeriv_const_mul_comp_scaleCoordinates (hf.differentiable two_ne_zero) a c i)
  rw [e]
  exact partialDeriv_const_mul_comp_scaleCoordinates
    ((contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero) a _ i x

/-- The spatial Laplacian if all lengths are measured in units of `h`. -/
theorem spatialLaplacian_const_mul_comp_scaleCoordinates {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {a : Fin (n + 1) → ℝ} {h : ℝ} (ha : ∀ i : Fin n, a i.succ = h) (c : ℝ)
    (x : Fin (n + 1) → ℝ) :
    spatialLaplacian (fun y => c * f (scaleCoordinates a y)) x
      = c * h * h * spatialLaplacian f (scaleCoordinates a x) := by
  simp only [spatialLaplacian, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [partialDeriv_partialDeriv_const_mul_comp_scaleCoordinates hf, ha]

/-- The spatial divergence if all lengths are measured in units of `h`. -/
theorem spatialDiv_const_mul_comp_scaleCoordinates {n : ℕ}
    {F : (Fin (n + 1) → ℝ) → Fin n → ℝ} (hF : Differentiable ℝ F) {a : Fin (n + 1) → ℝ} {h : ℝ}
    (ha : ∀ i : Fin n, a i.succ = h) (c : ℝ) (x : Fin (n + 1) → ℝ) :
    spatialDiv (fun y i => c * F (scaleCoordinates a y) i) x
      = c * h * spatialDiv F (scaleCoordinates a x) := by
  simp only [spatialDiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [partialDeriv_const_mul_comp_scaleCoordinates (differentiable_pi.1 hF i), ha]

end PhysicsMath.Mathematics
