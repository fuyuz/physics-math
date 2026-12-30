module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.Floor
public import PhysicsMath.StatisticalMechanics.LorentzGas.RandomFlight


/-!
# The gain term of the random flight

The gain term `λ ∫ (w·m)₋ g(w - 2 (w·m) m) dm` of the linear Boltzmann equation: integrability,
continuity and bounds.

## Physical assumptions
None. This is analysis on the unit sphere.

## Main definitions
- `gain lam g w`

## References
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology Nat ContDiff

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t M : ℝ} {y w : Space3} {n : ℕ} {f : Space3 × Space3 → ℝ}

/-! ## The gain term -/

/-- The gain term `λ ∫ (w·m)₋ g(w - 2 (w·m) m) dm` of the collisions. -/
noncomputable def gain (lam : ℝ) (g : Space3 → ℝ) (w : Space3) : ℝ :=
  ∫ m, lam * max (-(w ⬝ᵥ m)) 0 * g (reflect m w) ∂sphereMeasure 3

/-- The unit sphere. -/
def unitSphere : Set Space3 := {m | m ⬝ᵥ m = 1}

theorem isCompact_unitSphere : IsCompact unitSphere := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Space3) 1)
    (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun m hm => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : m i * m i ≤ m ⬝ᵥ m :=
    Finset.single_le_sum (f := fun j => m j * m j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [hm] at h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_self_nonneg (m i - 1), mul_self_nonneg (m i + 1)]

theorem restrict_unitSphere : (sphereMeasure 3).restrict unitSphere = sphereMeasure 3 :=
  Measure.restrict_eq_self_of_ae_mem ae_dotProduct_self_eq_one

theorem integrable_sphereMeasure {g : Space3 → ℝ} (hg : Continuous g) :
    Integrable g (sphereMeasure 3) := by
  have h := hg.continuousOn.integrableOn_compact (μ := sphereMeasure 3) isCompact_unitSphere
  rwa [IntegrableOn, restrict_unitSphere] at h

theorem continuous_reflect_comp {α : Type*} [TopologicalSpace α] {g h : α → Space3}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun a => reflect (g a) (h a) :=
  continuous_reflect.comp (hg.prodMk hh)

theorem continuous_gain_weight (lam : ℝ) {α : Type*} [TopologicalSpace α] {g h : α → Space3}
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun a => lam * max (-(g a ⬝ᵥ h a)) 0 :=
  continuous_const.mul ((hg.dotProduct hh).neg.max continuous_const)

theorem integrable_gain (lam : ℝ) {g : Space3 → ℝ} (hg : Continuous g) (w : Space3) :
    Integrable (fun m => lam * max (-(w ⬝ᵥ m)) 0 * g (reflect m w)) (sphereMeasure 3) :=
  integrable_sphereMeasure ((continuous_gain_weight lam continuous_const continuous_id).mul
    (hg.comp (continuous_reflect_comp continuous_id continuous_const)))

theorem continuous_gain (lam : ℝ) {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    [LocallyCompactSpace α]
    {g : α → Space3 → ℝ} {w : α → Space3} (hg : Continuous (Function.uncurry g))
    (hw : Continuous w) : Continuous fun a => gain lam (g a) (w a) := by
  have h : Continuous (Function.uncurry fun (a : α) (m : Space3) =>
      lam * max (-(w a ⬝ᵥ m)) 0 * g a (reflect m (w a))) :=
    (continuous_gain_weight lam (hw.comp continuous_fst) continuous_snd).mul
      (hg.comp (continuous_fst.prodMk
        (continuous_reflect_comp continuous_snd (hw.comp continuous_fst))))
  have := continuous_parametric_integral_of_continuous (μ := sphereMeasure 3) h
    isCompact_unitSphere
  simpa only [restrict_unitSphere, gain] using this

theorem integral_gain_weight (hlam : 0 ≤ lam) (w : Space3) :
    ∫ m, lam * max (-(w ⬝ᵥ m)) 0 ∂sphereMeasure 3 = collisionRate lam w := by
  have h0 : ∀ m : Space3, 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := fun m =>
    mul_nonneg hlam (le_max_right _ _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0)
    (continuous_gain_weight lam continuous_const continuous_id).aestronglyMeasurable]
  have : ∀ m : Space3, ENNReal.ofReal (lam * max (-(w ⬝ᵥ m)) 0)
      = ENNReal.ofReal (lam * -(w ⬝ᵥ m)) := by
    intro m
    rw [ENNReal.ofReal_mul hlam, ENNReal.ofReal_mul hlam, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [lintegral_congr this, lintegral_collisionNormals hlam,
    ENNReal.toReal_ofReal (collisionRate_nonneg hlam w)]

theorem abs_gain_le (hlam : 0 ≤ lam) {g : Space3 → ℝ} {w : Space3} {B : ℝ}
    (hB : ∀ m : Space3, m ⬝ᵥ m = 1 → |g (reflect m w)| ≤ B) :
    |gain lam g w| ≤ collisionRate lam w * B := by
  rw [← integral_gain_weight hlam, ← integral_mul_const, ← Real.norm_eq_abs, gain]
  refine norm_integral_le_of_norm_le ((integrable_sphereMeasure
    (continuous_gain_weight lam continuous_const continuous_id)).mul_const B) ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
  have h0 : 0 ≤ lam * max (-(w ⬝ᵥ m)) 0 := mul_nonneg hlam (le_max_right _ _)
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB m hm) h0

theorem gain_nonneg (hlam : 0 ≤ lam) {g : Space3 → ℝ} (hg : ∀ v, 0 ≤ g v) (w : Space3) :
    0 ≤ gain lam g w :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg hlam (le_max_right _ _)) (hg _)

end PhysicsMath.StatisticalMechanics.LorentzGas
