module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.MomentEquations

/-!
# Fragmentation in two parts

Finitely many species `σ`, each with a fraction `y ∈ [0, 1]`. In a branching `j` a member of
species `parent j` with fraction `y` splits, at the rate `rate j z dz`, into members of the
species `first j` and `second j` with the fractions `z y` and `(1 - z) y`. The measures `q a` are
weighted with the fraction, so that for `C¹` test functions `F_a`

`d/dτ ∑_a ∫ F_a dq_a`
`  = ∑_j ∫ dq_{parent j}(y) ∫₀¹ rate_j(z) (z F_{first j}(zy) + (1-z) F_{second j}((1-z)y)`
`      - F_{parent j}(y)) dz`.

The rates may diverge at `z → 0, 1`, as long as `rate j · weight j` is integrable, where `weight j`
bounds the change of a Lipschitz test function in the branching. Every branching conserves the sum
of the fractions, so the total mass of the `q a` is conserved. Pure analysis; nothing is assumed
about nature.

The solutions are treated in `FragmentationSolutions.lean` and `FragmentationExistence.lean`.

## Main definitions
- `Fragmentation`: the branchings, `Fragmentation.op`: the operator of the equation

## Main results
- `Fragmentation.integrableOn_split`, `Fragmentation.continuousOn_op`
- `Fragmentation.abs_op_sub_le`: the operator depends continuously on the test functions
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial NormedSpace
open scoped Topology NNReal ENNReal

/-- The branchings `j : J` of the species `σ` into two parts. -/
structure Fragmentation (σ J : Type*) where
  /-- The species that splits. -/
  parent : J → σ
  /-- The species of the part with the fraction `z`. -/
  first : J → σ
  /-- The species of the part with the fraction `1 - z`. -/
  second : J → σ
  /-- The rate per `dz`. -/
  rate : J → ℝ → ℝ
  /-- A bound on the change of a Lipschitz test function. -/
  weight : J → ℝ → ℝ
  measurable_rate : ∀ j, Measurable (rate j)
  continuousOn_rate : ∀ j, ContinuousOn (rate j) (Ioo 0 1)
  rate_nonneg : ∀ j, ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ rate j z
  abs_le : ∀ (F : σ → ℝ → ℝ) (M : ℝ),
    (∀ a, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F a x - F a y| ≤ M * |x - y|) →
    (∀ a, |F a 0| ≤ M) → ∀ j, ∀ z ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    |z * F (first j) (z * y) + (1 - z) * F (second j) ((1 - z) * y) - F (parent j) y|
      ≤ M * weight j z
  integrable : ∀ j, IntegrableOn (fun z => rate j z * weight j z) (Ioo 0 1)

namespace Fragmentation

variable {σ J : Type*} (S : Fragmentation σ J) {F G : σ → ℝ → ℝ}

/-- The change of the test functions in the branching `j` of a member with fraction `y`. -/
def split (F : σ → ℝ → ℝ) (j : J) (y z : ℝ) : ℝ :=
  z * F (S.first j) (z * y) + (1 - z) * F (S.second j) ((1 - z) * y) - F (S.parent j) y

private theorem mem_unit {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    z * y ∈ Icc (0 : ℝ) 1 ∧ (1 - z) * y ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - z := sub_nonneg.2 hz.2.le
  have h2 : 1 - z ≤ 1 := sub_le_self _ hz.1.le
  exact ⟨⟨mul_nonneg hz.1.le hy.1, (mul_le_mul hz.2.le hy.2 hy.1 zero_le_one).trans_eq
    (one_mul 1)⟩, mul_nonneg h1 hy.1, (mul_le_mul h2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem split_congr (h : ∀ a, EqOn (F a) (G a) (Icc 0 1)) (j : J) {y z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : S.split F j y z = S.split G j y z := by
  simp only [split, h _ (mem_unit hz hy).1, h _ (mem_unit hz hy).2, h _ hy]

theorem weight_nonneg (j : J) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : 0 ≤ S.weight j z := by
  have h := S.abs_le (fun _ _ => 0) 1 (fun _ _ _ _ _ => by simp) (fun _ => by simp) j z hz 0
    (left_mem_Icc.2 zero_le_one)
  simpa using h

/-- The integrand of a branching is bounded by `M · rate · weight`. -/
private theorem abs_rate_mul_split_le {M : ℝ}
    (hL : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F a x - F a y| ≤ M * |x - y|)
    (h0 : ∀ a, |F a 0| ≤ M) (j : J) {y z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |S.rate j z * S.split F j y z| ≤ M * (S.rate j z * S.weight j z) := by
  rw [abs_mul, abs_of_nonneg (S.rate_nonneg j z hz), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (S.abs_le F M hL h0 j z hz y hy) (S.rate_nonneg j z hz)

private theorem aestronglyMeasurable_rate_mul_split (hF : ∀ a, Continuous (F a)) (j : J) (y : ℝ) :
    AEStronglyMeasurable (fun z => S.rate j z * S.split F j y z)
      (volume.restrict (Ioo 0 1)) := by
  have h1 := S.measurable_rate j
  have h2 := fun a => (hF a).measurable
  have h3 : Measurable fun z => S.split F j y z := by
    have := h2 (S.first j)
    have := h2 (S.second j)
    unfold split
    fun_prop
  exact (h1.mul h3).aestronglyMeasurable

/-- The integral of a branching converges for test functions that are Lipschitz on `[0, 1]`. -/
theorem integrableOn_split (hF : ∀ a, Continuous (F a)) {M : ℝ}
    (hL : ∀ a, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F a x - F a y| ≤ M * |x - y|)
    (h0 : ∀ a, |F a 0| ≤ M) (j : J) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun z => S.rate j z * S.split F j y z) (Ioo 0 1) := by
  refine ((S.integrable j).const_mul M).mono' (S.aestronglyMeasurable_rate_mul_split hF j y) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact S.abs_rate_mul_split_le hL h0 j hz hy

/-! ### The operator -/

variable [Fintype J] [DecidableEq σ]

/-- The operator of the equation: the branchings of species `b`. -/
noncomputable def op (F : σ → ℝ → ℝ) (b : σ) (y : ℝ) : ℝ :=
  ∑ j, if S.parent j = b then ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.split F j y z else 0

theorem op_congr (h : ∀ a, EqOn (F a) (G a) (Icc 0 1)) (b : σ) :
    EqOn (S.op F b) (S.op G b) (Icc 0 1) := by
  intro y hy
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact setIntegral_congr_fun measurableSet_Ioo fun z hz => by
      simp only [S.split_congr h j hz hy]
  · rfl

omit [DecidableEq σ] in
/-- `C¹` test functions have Lipschitz extensions with a common constant. -/
private theorem exists_extension [Fintype σ] (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) :
    ∃ (G : σ → ℝ → ℝ) (M : ℝ), (∀ a, Continuous (G a)) ∧ (∀ a, EqOn (G a) (F a) (Icc 0 1)) ∧
      (∀ a, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |G a x - G a y| ≤ M * |x - y|) ∧
      ∀ a, |G a 0| ≤ M := by
  choose G K hG eG using fun a => exists_lipschitzWith_eqOn (hF a)
  have h1 : 0 ≤ ∑ a, (K a : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have h2 : 0 ≤ ∑ a, |G a 0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨G, ∑ a, (K a : ℝ) + ∑ a, |G a 0|, fun a => (hG a).continuous, eG,
    fun a x _ y _ => ?_, fun a => ?_⟩
  · have h := (hG a).dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact (Finset.single_le_sum (f := fun a => (K a : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_right h2)
  · exact (Finset.single_le_sum (f := fun a => |G a 0|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left h1)

/-- The operator of `C¹` test functions is continuous on `[0, 1]`. -/
theorem continuousOn_op [Fintype σ] (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) (b : σ) :
    ContinuousOn (S.op F b) (Icc 0 1) := by
  obtain ⟨G, M, hGc, eG, hL, h0⟩ := exists_extension hF
  refine ContinuousOn.congr ?_ (S.op_congr eG b).symm
  unfold op
  refine continuousOn_finsetSum _ fun j _ => ?_
  split_ifs
  swap
  · exact continuousOn_const
  refine continuousOn_of_dominated (bound := fun z => M * (S.rate j z * S.weight j z))
    (fun y _ => S.aestronglyMeasurable_rate_mul_split hGc j y) (fun y hy => ?_)
    ((S.integrable j).const_mul M) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact S.abs_rate_mul_split_le hL h0 j hz hy
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _
    have h1 := hGc (S.first j)
    have h2 := hGc (S.second j)
    have h3 := hGc (S.parent j)
    unfold split
    exact (by fun_prop : Continuous fun y => S.rate j z
      * (z * G (S.first j) (z * y) + (1 - z) * G (S.second j) ((1 - z) * y)
        - G (S.parent j) y)).continuousOn

/-- The operator changes little if the test functions change little together with their
derivatives. -/
theorem abs_op_sub_le [Fintype σ] (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1))
    (hG : ∀ a, ContDiffOn ℝ 1 (G a) (Icc 0 1)) (δ : ℝ≥0)
    (hL : ∀ a, LipschitzOnWith δ (fun x => F a x - G a x) (Icc 0 1)) (h0 : ∀ a, F a 0 = G a 0)
    (b : σ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |S.op F b y - S.op G b y|
      ≤ (∑ j, ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.weight j z) * δ := by
  obtain ⟨F', M, hF'c, eF, hF'L, hF'0⟩ := exists_extension hF
  obtain ⟨G', M', hG'c, eG, hG'L, hG'0⟩ := exists_extension hG
  rw [← S.op_congr eF b hy, ← S.op_congr eG b hy, op, op, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hpos : 0 ≤ (∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.weight j z) * δ := by
    refine mul_nonneg (setIntegral_nonneg measurableSet_Ioo fun z hz => ?_) δ.2
    exact mul_nonneg (S.rate_nonneg j z hz) (S.weight_nonneg j hz)
  split_ifs
  swap
  · rwa [sub_self, abs_zero]
  rw [← integral_sub (S.integrableOn_split hF'c hF'L hF'0 j hy)
    (S.integrableOn_split hG'c hG'L hG'0 j hy), mul_comm, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((S.integrable j).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have e : S.rate j z * S.split F' j y z - S.rate j z * S.split G' j y z
      = S.rate j z * S.split (fun a x => F' a x - G' a x) j y z := by
    unfold split
    ring
  rw [e, Real.norm_eq_abs]
  refine S.abs_rate_mul_split_le (fun a x hx w hw => ?_) (fun a => ?_) j hz hy
  · have h := (hL a).dist_le_mul x hx w hw
    rw [Real.dist_eq, Real.dist_eq] at h
    rwa [eF a hx, eF a hw, eG a hx, eG a hw]
  · have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [eF a h00, eG a h00, h0, sub_self, abs_zero]
    exact δ.2

end Fragmentation

end PhysicsMath.Mathematics
