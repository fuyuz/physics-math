module

public import PhysicsMath.StatisticalMechanics.KineticTheory.Postulates

/-!
# The equations of the moments

For a solution of `∂_t f + v·∇_x f + g·∇_v f = C` with Gaussian decay and a test function `φ(v)`:

`∂_t ∫ f φ + ∂_j ∫ v_j f φ = g_i ∫ f ∂φ/∂v_i + ∫ C φ`.

This is calculus only; it holds for any right side `C`.

## Physical assumptions
`SatisfiesTransport` (`Postulates.lean`).

## Main definitions
- `moment f φ`: `∫ f φ dv` as a field

## Main results
- `contDiff_moment`
- `moment_equation`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
-/

@[expose] public section

open MeasureTheory Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {g : VectorField} {f C : PhaseDensity} {φ : Velocity → ℝ}

/-- The moment `∫ f φ dv`: the density of the quantity `φ` per volume of space. -/
noncomputable def moment (f : PhaseDensity) (φ : Velocity → ℝ) : ScalarField :=
  fun y => ∫ v, f y v * φ v

theorem contDiff_moment (hf : HasGaussianDecay f) (hφ : IsPolyTest φ) :
    ContDiff ℝ 1 (moment f φ) :=
  hf.contDiff_moment hφ.bounded hφ.continuous

theorem integrable_moment (hf : HasGaussianDecay f) (hφ : IsPolyTest φ) (y : Event) :
    Integrable fun v => f y v * φ v :=
  (hf.isGaussianBounded y).integrable_mul (hf.continuous_right y) hφ.bounded hφ.continuous

/-- **The equation of a moment.** The right side `C` times the test function is then
integrable. -/
theorem moment_equation (hf : HasGaussianDecay f) (hT : SatisfiesTransport g f C)
    (hφ : IsPolyTest φ) (y : Event) :
    Integrable (fun v => C y v * φ v) ∧
      partialDeriv 0 (moment f φ) y
        + ∑ j : Fin 3, partialDeriv j.succ (moment f fun v => v j * φ v) y
      = (∑ i, g y i * moment f (partialDeriv i φ) y) + ∫ v, C y v * φ v := by
  have hvφ : ∀ j : Fin 3, IsPolyTest fun v : Velocity => v j * φ v := fun j =>
    (isPolyTest_apply j).mul hφ
  have ht : Integrable fun v => partialDeriv 0 (fun z => f z v) y * φ v :=
    (hf.isGaussianBounded_partialDeriv_param 0 y).integrable_mul
      (hf.continuous_partialDeriv_param 0 y) hφ.bounded hφ.continuous
  have hx : ∀ j : Fin 3,
      Integrable fun v => partialDeriv j.succ (fun z => f z v) y * (v j * φ v) := fun j =>
    (hf.isGaussianBounded_partialDeriv_param j.succ y).integrable_mul
      (hf.continuous_partialDeriv_param j.succ y) (hvφ j).bounded (hvφ j).continuous
  have hv : ∀ i : Fin 3, Integrable fun v => g y i * (partialDeriv i (f y) v * φ v) := fun i =>
    ((hf.isGaussianBounded_partialDeriv_right y i).integrable_mul
      (hf.continuous_partialDeriv_right y i) hφ.bounded hφ.continuous).const_mul _
  have hsum : (fun v => C y v * φ v) = fun v =>
      partialDeriv 0 (fun z => f z v) y * φ v
        + (∑ j : Fin 3, partialDeriv j.succ (fun z => f z v) y * (v j * φ v))
        + ∑ i, g y i * (partialDeriv i (f y) v * φ v) := by
    funext v
    rw [← hT y v, transportTerm, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hxs : Integrable fun v =>
      ∑ j : Fin 3, partialDeriv j.succ (fun z => f z v) y * (v j * φ v) :=
    integrable_finsetSum _ fun j _ => hx j
  have hvs : Integrable fun v => ∑ i, g y i * (partialDeriv i (f y) v * φ v) :=
    integrable_finsetSum _ fun i _ => hv i
  have htx : Integrable fun v => partialDeriv 0 (fun z => f z v) y * φ v
      + ∑ j : Fin 3, partialDeriv j.succ (fun z => f z v) y * (v j * φ v) := ht.add hxs
  refine ⟨hsum ▸ htx.add hvs, ?_⟩
  have e0 : partialDeriv 0 (moment f φ) y
      = ∫ v, partialDeriv 0 (fun z => f z v) y * φ v :=
    hf.partialDeriv_moment hφ.bounded hφ.continuous 0 y
  have e1 : ∀ j : Fin 3, partialDeriv j.succ (moment f fun v => v j * φ v) y
      = ∫ v, partialDeriv j.succ (fun z => f z v) y * (v j * φ v) := fun j =>
    hf.partialDeriv_moment (hvφ j).bounded (hvφ j).continuous j.succ y
  have e2 : ∀ i : Fin 3, g y i * moment f (partialDeriv i φ) y
      = -∫ v, g y i * (partialDeriv i (f y) v * φ v) := by
    intro i
    rw [integral_const_mul, hf.integral_partialDeriv_right_mul hφ y i, mul_neg, neg_neg]
    rfl
  rw [hsum, integral_add htx hvs, integral_add ht hxs, integral_finsetSum _ fun j _ => hx j,
    integral_finsetSum _ fun i _ => hv i, e0]
  simp only [e1, e2, Finset.sum_neg_distrib]
  ring

end PhysicsMath.StatisticalMechanics.KineticTheory
