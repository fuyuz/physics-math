module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.MomentCascade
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

## Main results
- `Fragmentation.exists_solution`: **a solution for all initial measures**
- `Fragmentation.IsSolution.moments_eq`: the moments are `e^{τ A_m}` applied to the initial ones
- `Fragmentation.IsSolution.unique`: **uniqueness**
- `Fragmentation.IsSolution.mass_eq`: conservation of the total mass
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

/-! ### The moments -/

/-- The change of the number of members of species `a` with weight `x ^ m` in the branching `j`. -/
def coefficient (m : ℕ) (j : J) (a : σ) (z : ℝ) : ℝ :=
  (if S.first j = a then z ^ (m + 1) else 0) + (if S.second j = a then (1 - z) ^ (m + 1) else 0)
    - if S.parent j = a then 1 else 0

/-- The matrix `A_m` of the moments `∫ y^m dq`. -/
noncomputable def matrix (m : ℕ) (a b : σ) : ℝ :=
  ∑ j, if S.parent j = b then ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z else 0

omit [Fintype J] in
/-- For monomials the change in a branching is a multiple of `y ^ m`. -/
private theorem split_monomial (m : ℕ) (a : σ) (j : J) (y z : ℝ) :
    S.split (fun c x => if c = a then x ^ m else 0) j y z = y ^ m * S.coefficient m j a z := by
  simp only [split, coefficient, mul_pow]
  split_ifs <;> ring

omit [Fintype J] in
private theorem integrableOn_coefficient (m : ℕ) (j : J) (a : σ) :
    IntegrableOn (fun z => S.rate j z * S.coefficient m j a z) (Ioo 0 1) := by
  have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine (S.integrableOn_split (F := fun c x => if c = a then x ^ m else 0) (M := m + 1)
    (fun c => ?_) (fun c x hx y hy => ?_) (fun c => ?_) j (y := 1)
    (right_mem_Icc.2 zero_le_one)).congr_fun (fun z _ => ?_) measurableSet_Ioo
  · split_ifs <;> fun_prop
  · split_ifs
    · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := m)
        (f := fun x : ℝ => x ^ m) (fun x _ => (hasDerivAt_pow m x).hasDerivWithinAt)
        (fun x hx => by
          rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hx.1]
          exact mul_le_of_le_one_right h1 (pow_le_one₀ hx.1 hx.2)) hy hx
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _))
    · rw [sub_self, abs_zero]
      positivity
  · split_ifs
    · rw [abs_pow, abs_zero]
      exact (pow_le_one₀ le_rfl zero_le_one).trans (le_add_of_nonneg_left h1)
    · rw [abs_zero]
      positivity
  · simp only [S.split_monomial, one_pow, one_mul]

/-- The operator of polynomials in terms of the matrices of the moments. -/
private theorem op_polynomial [Fintype σ] (c : σ → ℕ → ℝ) (N : ℕ) (b : σ) {y : ℝ} :
    S.op (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) b y
      = ∑ a, ∑ m ∈ Finset.range N, c a m * S.matrix m a b * y ^ m := by
  have e : ∀ (j : J) (z : ℝ),
      S.rate j z * S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z
        = ∑ a, ∑ m ∈ Finset.range N, c a m * y ^ m * (S.rate j z * S.coefficient m j a z) := by
    intro j z
    have h : S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z
        = ∑ a, ∑ m ∈ Finset.range N,
          c a m * S.split (fun d x => if d = a then x ^ m else 0) j y z := by
      have h1 : ∀ (d : σ) (w : ℝ), ∑ a, ∑ m ∈ Finset.range N,
          c a m * (if d = a then w ^ m else 0) = ∑ m ∈ Finset.range N, c d m * w ^ m := by
        intro d w
        rw [Finset.sum_eq_single d (fun a _ h => by simp [Ne.symm h]) (by simp)]
        simp
      simp only [split, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (c _ _) z, mul_left_comm (c _ _) (1 - z), ← Finset.mul_sum, h1]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [S.split_monomial]
    ring
  have hi : ∀ (j : J) (a : σ) (m : ℕ), Integrable
      (fun z => c a m * y ^ m * (S.rate j z * S.coefficient m j a z))
      (volume.restrict (Ioo 0 1)) :=
    fun j a m => (S.integrableOn_coefficient m j a).const_mul _
  have h : ∀ j : J, (∫ z in Ioo (0 : ℝ) 1,
        S.rate j z * S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z)
      = ∑ a, ∑ m ∈ Finset.range N,
        c a m * y ^ m * ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z := by
    intro j
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ => hi j a m]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun m _ => hi j a m]
    exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  have h2 : ∀ (a : σ) (m : ℕ), c a m * S.matrix m a b * y ^ m
      = ∑ j, if S.parent j = b then
        c a m * y ^ m * ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z else 0 := by
    intro a m
    rw [matrix, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [op, h, h2]
  symm
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ### Solutions -/

variable [Fintype σ]

/-- **A solution**: finite measures on `[0, 1]`, weighted with the fraction, that obey the balance
of gain and loss for all `C¹` test functions at the times `τ ≥ 0`. -/
structure IsSolution (q : ℝ → σ → Measure ℝ) : Prop where
  /-- The measures are finite. -/
  finite : ∀ τ a, IsFiniteMeasure (q τ a)
  /-- The fractions lie in `[0, 1]`. -/
  supported : ∀ τ a, ∀ᵐ x ∂q τ a, x ∈ Icc (0 : ℝ) 1
  /-- The balance of gain and loss. -/
  evolves : ∀ F : σ → ℝ → ℝ, (∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) → ∀ τ ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun τ => ∑ a, ∫ x, F a x ∂q τ a) (∑ a, ∫ x, S.op F a x ∂q τ a)
      (Ici 0) τ

variable {S} {q q' : ℝ → σ → Measure ℝ} {τ : ℝ}

/-- The moments of a solution obey `M' = A_m M`. -/
theorem IsSolution.hasDerivWithinAt_moments (h : S.IsSolution q) (m : ℕ) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun τ => fun a => ∫ x, x ^ m ∂q τ a)
      (matrixOp (S.matrix m) fun a => ∫ x, x ^ m ∂q τ a) (Ici 0) τ := by
  refine hasDerivWithinAt_pi.2 fun a => ?_
  have h1 := h.evolves (fun c x => if c = a then x ^ m else 0)
    (fun c => by
      split_ifs
      exacts [(contDiff_id.pow m).contDiffOn, contDiffOn_const]) τ hτ
  have e1 : ∀ t, ∑ c, ∫ x, (if c = a then x ^ m else 0) ∂q t c = ∫ x, x ^ m ∂q t a := by
    intro t
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : ∀ (b : σ) (y : ℝ), S.op (fun c x => if c = a then x ^ m else 0) b y
      = S.matrix m a b * y ^ m := by
    intro b y
    rw [op, matrix, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [S.split_monomial, mul_left_comm (S.rate j _), integral_const_mul]
      ring
    · rw [zero_mul]
  simp only [e1, e2, integral_const_mul] at h1
  rwa [matrixOp_apply]

/-- **The moments of a solution** are `e^{τ A_m}` applied to those at the start. -/
theorem IsSolution.moments_eq (h : S.IsSolution q) (m : ℕ) (hτ : 0 ≤ τ) :
    (fun a => ∫ x, x ^ m ∂q τ a)
      = exp (τ • matrixOp (S.matrix m)) fun a => ∫ x, x ^ m ∂q 0 a :=
  eq_exp_smul_of_hasDerivWithinAt _ (f := fun τ => fun a => ∫ x, x ^ m ∂q τ a)
    (fun _ ht => h.hasDerivWithinAt_moments m ht) hτ

/-- **Uniqueness**: solutions with the same initial measures agree for all `τ ≥ 0`. -/
theorem IsSolution.unique (h : S.IsSolution q) (h' : S.IsSolution q') (h0 : q 0 = q' 0)
    (hτ : 0 ≤ τ) : q τ = q' τ := by
  funext a
  have := h.finite τ a
  have := h'.finite τ a
  refine measure_eq_of_moments_eq (h.supported τ a) (h'.supported τ a) fun m => ?_
  have e := (h.moments_eq m hτ).trans (h0 ▸ (h'.moments_eq m hτ).symm)
  exact congrFun e a

/-- **The total mass is conserved**: every branching conserves the sum of the fractions. -/
theorem IsSolution.mass_eq (h : S.IsSolution q) (hτ : 0 ≤ τ) :
    ∑ a, (q τ a).real univ = ∑ a, (q 0 a).real univ := by
  have e : ∀ (b : σ) (y : ℝ), S.op (fun _ _ => 1) b y = 0 := by
    intro b y
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∀ z : ℝ, S.split (fun _ _ => 1) j y z = 0 := fun z => by
      unfold split
      ring
    simp [this]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t => ∑ a, (q t a).real univ) 0 (Ici 0) t := by
    intro t ht
    have h1 := h.evolves (fun _ _ => 1) (fun _ => contDiffOn_const) t ht
    simpa [e] using h1
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by rw [norm_zero]) self_mem_Ici hτ
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this

/-! ### Existence -/

/-- The fractions `z` cut off near `0` and `1`. -/
private noncomputable def cut (k : ℕ) : Set ℝ := Ioo (1 / ((k : ℝ) + 2)) (1 - 1 / ((k : ℝ) + 2))

private theorem cut_subset (k : ℕ) :
    Icc (1 / ((k : ℝ) + 2)) (1 - 1 / ((k : ℝ) + 2)) ⊆ Ioo 0 1 := by
  have h : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  exact fun z hz => ⟨h.trans_le hz.1, hz.2.trans_lt (sub_lt_self _ h)⟩

/-- A cut off integral of the rates tends to the full one. -/
private theorem tendsto_cut {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun k => ∫ z in cut k, f z) atTop (𝓝 (∫ z in Ioo (0 : ℝ) 1, f z)) := by
  have hU : ⋃ k, cut k = Ioo (0 : ℝ) 1 := by
    refine Subset.antisymm (iUnion_subset fun k =>
      Ioo_subset_Icc_self.trans (cut_subset k)) fun z hz => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hz.1 (sub_pos.2 hz.2))
    have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h1 := min_le_left z (1 - z)
    have h2 := min_le_right z (1 - z)
    exact mem_iUnion.2 ⟨k, by linarith, by linarith⟩
  have hmono : Monotone cut := by
    intro a b hab
    have : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    exact Ioo_subset_Ioo this (sub_le_sub_left this 1)
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f) (s := cut)
    (fun _ => measurableSet_Ioo) hmono (hU.symm ▸ hf)
  rwa [hU] at h

variable (S)

/-- The cut off branchings `j` with the weight `g(z)`. -/
private noncomputable def cutMeasure (k : ℕ) (j : J) (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (cut k)).withDensity fun z => ENNReal.ofReal (S.rate j z * g z)

omit [Fintype J] [DecidableEq σ] [Fintype σ] in
private theorem isFiniteMeasure_cutMeasure (k : ℕ) (j : J) {g : ℝ → ℝ} (hg : Continuous g) :
    IsFiniteMeasure (S.cutMeasure k j g) := by
  refine isFiniteMeasure_withDensity_ofReal (Integrable.hasFiniteIntegral ?_)
  exact ((((S.continuousOn_rate j).mono (cut_subset k)).mul
    hg.continuousOn).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
    Ioo_subset_Icc_self

omit [Fintype J] [DecidableEq σ] [Fintype σ] in
private theorem integral_cutMeasure (k : ℕ) (j : J) {g : ℝ → ℝ} (hg : Measurable g)
    (hg0 : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ g z) (f : ℝ → ℝ) :
    ∫ z, f z ∂S.cutMeasure k j g = ∫ z in cut k, S.rate j z * g z * f z := by
  have hm : Measurable fun z => S.rate j z * g z := by
    have := S.measurable_rate j
    fun_prop
  rw [cutMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h := cut_subset k (Ioo_subset_Icc_self hz)
  simp only [ENNReal.toReal_ofReal (mul_nonneg (S.rate_nonneg j z h) (hg0 z h)), smul_eq_mul]

omit [Fintype J] [DecidableEq σ] [Fintype σ] in
private theorem ae_cutMeasure (k : ℕ) (j : J) (g : ℝ → ℝ) :
    ∀ᵐ z ∂S.cutMeasure k j g, z ∈ Ioo (0 : ℝ) 1 := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact cut_subset k (Ioo_subset_Icc_self hz)

/-- The cut off branching measures `K a b`: the factor of the fraction from `b` to `a`. -/
private noncomputable def cutKernel (k : ℕ) (a b : σ) : Measure ℝ :=
  ∑ j, ((if S.parent j = b ∧ S.first j = a then S.cutMeasure k j (fun z => z) else 0)
    + if S.parent j = b ∧ S.second j = a then
      (S.cutMeasure k j (fun z => 1 - z)).map (fun z => 1 - z) else 0)

/-- The cut off loss rates. -/
private noncomputable def cutLoss (k : ℕ) (b : σ) : ℝ :=
  ∑ j, if S.parent j = b then ∫ z in cut k, S.rate j z else 0

omit [Fintype σ] in
/-- The cut off kernel: finite, on `[0, 1]`, with the moments of the cut off branchings. -/
private theorem cutKernel_spec (k : ℕ) (a b : σ) :
    IsFiniteMeasure (S.cutKernel k a b) ∧ (∀ᵐ z ∂S.cutKernel k a b, z ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, (∫ z, z ^ m ∂S.cutKernel k a b) - (if a = b then S.cutLoss k b else 0)
        = ∑ j, if S.parent j = b then
          ∫ z in cut k, S.rate j z * S.coefficient m j a z else 0 := by
  set s : J → Measure ℝ := fun j =>
    (if S.parent j = b ∧ S.first j = a then S.cutMeasure k j (fun z => z) else 0)
      + if S.parent j = b ∧ S.second j = a then
        (S.cutMeasure k j (fun z => 1 - z)).map (fun z => 1 - z) else 0 with hs
  have e : S.cutKernel k a b = ∑ j, s j := rfl
  have h1 := fun j => S.isFiniteMeasure_cutMeasure k j (g := fun z => z) continuous_id
  have h2 := fun j => S.isFiniteMeasure_cutMeasure k j (g := fun z => 1 - z) (by fun_prop)
  have hfin : ∀ j, IsFiniteMeasure (s j) := fun j => by
    simp only [hs]
    split_ifs <;> infer_instance
  have hae : ∀ j, ∀ᵐ z ∂s j, z ∈ Icc (0 : ℝ) 1 := by
    intro j
    simp only [hs]
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · split_ifs
      · filter_upwards [S.ae_cutMeasure k j fun z => z] with z hz
        exact Ioo_subset_Icc_self hz
      · simp
    · split_ifs
      · rw [ae_map_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) (by fun_prop) measurableSet_Icc]
        filter_upwards [S.ae_cutMeasure k j fun z => 1 - z] with z hz
        exact ⟨sub_nonneg.2 hz.2.le, sub_le_self _ hz.1.le⟩
      · simp
  have hsupp : ∀ᵐ z ∂S.cutKernel k a b, z ∈ Icc (0 : ℝ) 1 := by
    rw [e]
    refine mem_ae_iff.2 ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => mem_ae_iff.1 (hae j)
  refine ⟨by rw [e]; infer_instance, hsupp, fun m => ?_⟩
  have hi : ∀ j, Integrable (fun z : ℝ => z ^ m) (s j) := fun j =>
    integrable_of_continuousOn_unit (hae j) (by fun_prop)
  have hr : ∀ j, IntegrableOn (S.rate j) (cut k) := fun j =>
    (((S.continuousOn_rate j).mono (cut_subset k)).integrableOn_compact (μ := volume)
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc : ∀ g : ℝ → ℝ, Continuous g → ∀ j,
      IntegrableOn (fun z => S.rate j z * g z) (cut k) := fun g hg j =>
    ((((S.continuousOn_rate j).mono (cut_subset k)).mul
      hg.continuousOn).integrableOn_compact (μ := volume) isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hterm : ∀ j, (∫ z, z ^ m ∂s j)
        - (if a = b then (if S.parent j = b then ∫ z in cut k, S.rate j z else 0) else 0)
      = if S.parent j = b then ∫ z in cut k, S.rate j z * S.coefficient m j a z else 0 := by
    intro j
    by_cases hp : S.parent j = b
    swap
    · simp [hs, hp]
    have hA : ∫ z, z ^ m ∂(if S.parent j = b ∧ S.first j = a
          then S.cutMeasure k j (fun z => z) else 0)
        = ∫ z in cut k, S.rate j z * (if S.first j = a then z ^ (m + 1) else 0) := by
      by_cases hf : S.first j = a
      · simp only [hp, hf, and_self, ite_true]
        rw [S.integral_cutMeasure k j (g := fun z => z) measurable_id fun z hz => hz.1.le]
        exact setIntegral_congr_fun measurableSet_Ioo fun z _ => by ring
      · simp [hf]
    have hB : ∫ z, z ^ m ∂(if S.parent j = b ∧ S.second j = a
          then (S.cutMeasure k j (fun z => 1 - z)).map (fun z => 1 - z) else 0)
        = ∫ z in cut k, S.rate j z * (if S.second j = a then (1 - z) ^ (m + 1) else 0) := by
      by_cases hf : S.second j = a
      · simp only [hp, hf, and_self, ite_true]
        rw [integral_map (by fun_prop) (by fun_prop),
          S.integral_cutMeasure k j (g := fun z => 1 - z) (by fun_prop) fun z hz =>
            sub_nonneg.2 hz.2.le]
        exact setIntegral_congr_fun measurableSet_Ioo fun z _ => by ring
      · simp [hf]
    have hC : (if a = b then ∫ z in cut k, S.rate j z else 0)
        = ∫ z in cut k, S.rate j z * (if S.parent j = a then 1 else 0) := by
      rw [hp]
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Ne.symm hab]
    have i1 : IntegrableOn (fun z => S.rate j z * (if S.first j = a then z ^ (m + 1) else 0))
        (cut k) := hc _ (by split_ifs <;> fun_prop) j
    have i2 : IntegrableOn (fun z => S.rate j z
        * (if S.second j = a then (1 - z) ^ (m + 1) else 0)) (cut k) :=
      hc _ (by split_ifs <;> fun_prop) j
    have i3 : IntegrableOn (fun z => S.rate j z * (if S.parent j = a then 1 else 0)) (cut k) :=
      hc _ continuous_const j
    have hadd := integral_add_measure (f := fun z : ℝ => z ^ m)
      (μ := if S.parent j = b ∧ S.first j = a then S.cutMeasure k j (fun z => z) else 0)
      (ν := if S.parent j = b ∧ S.second j = a then
        (S.cutMeasure k j (fun z => 1 - z)).map (fun z => 1 - z) else 0)
      ((hi j).mono_measure (Measure.le_add_right le_rfl))
      ((hi j).mono_measure (Measure.le_add_left le_rfl))
    simp only [coefficient, mul_sub, mul_add]
    rw [integral_sub ?_ i3, integral_add i1 i2]
    · simp only [hs]
      rw [hadd, hA, hB, ite_eq_left hp]
      simp only [hp, ite_true] at hC ⊢
      rw [hC]
    exact i1.add i2
  rw [e, integral_finsetSum_measure fun j _ => hi j, cutLoss]
  have h3 : (if a = b then ∑ j, (if S.parent j = b then ∫ z in cut k, S.rate j z else 0) else 0)
      = ∑ j, if a = b then (if S.parent j = b then ∫ z in cut k, S.rate j z else 0) else 0 := by
    split_ifs <;> simp
  rw [h3, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => hterm j

/-- The columns of `A_0` add up to zero. -/
private theorem sum_matrix_zero (b : σ) : ∑ a, S.matrix 0 a b = 0 := by
  unfold matrix
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  swap
  · simp
  rw [← integral_finsetSum _ fun a _ => S.integrableOn_coefficient 0 j a]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
  have h : ∑ a, S.coefficient 0 j a z = 0 := by
    simp [coefficient, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, h, mul_zero, Pi.zero_apply]

/-- Hence `e^{t A_0}` conserves the sum of the components. -/
private theorem sum_exp_matrix_zero (v : σ → ℝ) (t : ℝ) :
    ∑ a, exp (t • matrixOp (S.matrix 0)) v a = ∑ a, v a := by
  set A := matrixOp (S.matrix 0) with hA
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ∑ a, exp (s • A) v a) 0 s := by
    intro s
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      hasDerivAt_pi.1 (hasDerivAt_exp_smul_apply A v s) a
    refine h.congr_deriv ?_
    simp only [hA, matrixOp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_mul, S.sum_matrix_zero, zero_mul]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0
  have h0 : exp ((0 : ℝ) • A) v = v := by
    let : NormedAlgebra ℚ ((σ → ℝ) →L[ℝ] (σ → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [zero_smul, exp_zero, one_apply_eq_self]
  rwa [h0] at h

/-- **A solution exists** for all finite initial measures on `[0, 1]`. -/
theorem exists_solution (q₀ : σ → Measure ℝ) [∀ a, IsFiniteMeasure (q₀ a)]
    (h₀ : ∀ a, ∀ᵐ x ∂q₀ a, x ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℝ → σ → Measure ℝ, S.IsSolution q ∧ q 0 = q₀ := by
  set v : ℕ → σ → ℝ := fun m a => ∫ x, x ^ m ∂q₀ a with hv
  have hex : ∀ t : ℝ, ∃ q : σ → Measure ℝ, (∀ a, IsFiniteMeasure (q a)) ∧
      (∀ a, ∀ᵐ x ∂q a, x ∈ Icc (0 : ℝ) 1) ∧ ∀ m : ℕ, (fun a => ∫ x, x ^ m ∂q a)
        = exp (max t 0 • matrixOp (S.matrix m)) (v m) := by
    intro t
    have := fun k a b => (S.cutKernel_spec k a b).1
    refine exists_cascade_limit S.cutKernel (fun k a b => (S.cutKernel_spec k a b).2.1)
      S.cutLoss S.matrix (fun m a b => ?_) q₀ h₀ (le_max_right t 0)
    simp only [fun k => (S.cutKernel_spec k a b).2.2 m, matrix]
    refine tendsto_finsetSum _ fun j _ => ?_
    split_ifs
    exacts [tendsto_cut (S.integrableOn_coefficient m j a), tendsto_const_nhds]
  choose q hfin hsupp hmom using hex
  have hq0 : q 0 = q₀ := by
    funext a
    have := hfin 0 a
    refine measure_eq_of_moments_eq (hsupp 0 a) (h₀ a) fun m => ?_
    have h0 : exp ((0 : ℝ) • matrixOp (S.matrix m)) (v m) = v m := by
      let : NormedAlgebra ℚ ((σ → ℝ) →L[ℝ] (σ → ℝ)) := NormedAlgebra.restrictScalars ℚ ℝ _
      rw [zero_smul, exp_zero, one_apply_eq_self]
    have h := congrFun (hmom 0 m) a
    rwa [max_self, h0] at h
  have hmass : ∀ t a, (q t a).real univ ≤ ∑ a, v 0 a := by
    intro t a
    have h1 : ∑ a, (q t a).real univ = ∑ a, v 0 a := by
      rw [← S.sum_exp_matrix_zero (v 0) (max t 0), ← hmom t 0]
      simp
    exact h1 ▸ Finset.single_le_sum (f := fun a => (q t a).real univ)
      (fun _ _ => measureReal_nonneg) (Finset.mem_univ a)
  have hcont : ∀ (a : σ) (m : ℕ), Continuous fun t => ∫ x, x ^ m ∂q t a := by
    intro a m
    have e : (fun t => ∫ x, x ^ m ∂q t a)
        = fun t => exp (max t 0 • matrixOp (S.matrix m)) (v m) a :=
      funext fun t => congrFun (hmom t m) a
    have hc : Continuous fun s : ℝ => exp (s • matrixOp (S.matrix m)) (v m) :=
      continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_apply _ _ s).continuousAt
    rw [e]
    exact (continuous_apply a).comp (hc.comp (continuous_id.max continuous_const))
  refine ⟨q, ⟨hfin, hsupp, fun F hF τ hτ => ?_⟩, hq0⟩
  have := hfin
  refine hasDerivWithinAt_sum_integral_of_polynomial (L := S.op) hsupp hmass hcont
    (fun F hF a => S.continuousOn_op hF a)
    (fun F G hF hG δ hL h0 a x hx => S.abs_op_sub_le hF hG δ hL h0 a hx) (fun P t ht => ?_)
    hF hτ
  -- the equation for polynomials is that of the moments
  set N := ∑ a, ((P a).natDegree + 1) with hN
  have hP : (fun a x => (P a).eval x)
      = fun a x => ∑ m ∈ Finset.range N, (P a).coeff m * x ^ m := by
    funext a x
    refine eval_eq_sum_range' ?_ x
    exact Nat.lt_of_succ_le (Finset.single_le_sum (f := fun a => (P a).natDegree + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  have hi : ∀ (s : ℝ) (a : σ) (c : ℕ → ℝ),
      ∫ x, ∑ m ∈ Finset.range N, c m * x ^ m ∂q s a
        = ∑ m ∈ Finset.range N, c m * ∫ x, x ^ m ∂q s a := by
    intro s a c
    have h : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) (q s a) := fun m =>
      integrable_of_continuousOn_unit (hsupp s a) (by fun_prop)
    rw [integral_finsetSum _ fun m _ => (h m).const_mul _]
    exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  have hd : ∀ (a : σ) (m : ℕ), HasDerivWithinAt (fun t => ∫ x, x ^ m ∂q t a)
      (∑ b, S.matrix m a b * ∫ x, x ^ m ∂q t b) (Ici 0) t := by
    intro a m
    have e : ∀ s ∈ Ici (0 : ℝ), ∀ a, ∫ x, x ^ m ∂q s a
        = exp (s • matrixOp (S.matrix m)) (v m) a := fun s hs a => by
      have h := congrFun (hmom s m) a
      rwa [max_eq_left (show (0 : ℝ) ≤ s from hs)] at h
    have h := (hasDerivAt_pi.1
      (hasDerivAt_exp_smul_apply (matrixOp (S.matrix m)) (v m) t) a).hasDerivWithinAt (s := Ici 0)
    refine (h.congr_of_mem (fun s hs => e s hs a) ht).congr_deriv ?_
    rw [matrixOp_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [e t ht b]
  have hL : (∑ a, ∫ x, (P a).eval x ∂q t a)
      = ∑ a, ∫ x, ∑ m ∈ Finset.range N, (P a).coeff m * x ^ m ∂q t a :=
    Finset.sum_congr rfl fun a _ => by
      rw [show (fun x => (P a).eval x) = _ from congrFun hP a]
  have hfun : (fun s => ∑ a, ∫ x, (P a).eval x ∂q s a)
      = fun s => ∑ a, ∑ m ∈ Finset.range N, (P a).coeff m * ∫ x, x ^ m ∂q s a := by
    funext s
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (fun x => (P a).eval x) = _ from congrFun hP a, hi]
  have hR : (∑ b, ∫ x, S.op (fun a x => (P a).eval x) b x ∂q t b)
      = ∑ a, ∑ m ∈ Finset.range N,
        (P a).coeff m * ∑ b, S.matrix m a b * ∫ x, x ^ m ∂q t b := by
    have h : ∀ b, ∫ x, S.op (fun a x => (P a).eval x) b x ∂q t b
        = ∑ a, ∑ m ∈ Finset.range N,
          (P a).coeff m * S.matrix m a b * ∫ x, x ^ m ∂q t b := by
      intro b
      have h1 : ∀ m : ℕ, Integrable (fun x : ℝ => x ^ m) (q t b) := fun m =>
        integrable_of_continuousOn_unit (hsupp t b) (by fun_prop)
      simp only [hP, S.op_polynomial]
      rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ => (h1 m).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun m _ => (h1 m).const_mul _]
      exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    simp only [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  rw [hfun, hR]
  exact HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun m _ =>
    (hd a m).const_mul _

end Fragmentation

end PhysicsMath.Mathematics
