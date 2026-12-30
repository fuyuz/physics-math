module

public import PhysicsMath.Mathematics.FragmentationSolutions

/-!
# A fragmentation has a solution

For all initial measures on `[0, 1]` there is a solution of the equation of `Fragmentation.lean`.
With the rates cut off near `z = 0, 1` the matrices of the moments converge to `A_m`, and
`MomentCascade.lean` gives measures with the moments `e^{τ A_m} M(0)`. The equation for all `C¹`
test functions follows by `MomentEquations.lean`. Pure analysis; nothing is assumed about nature.

## Main results
- `Fragmentation.exists_solution`: **a solution for all initial measures**
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial NormedSpace
open scoped Topology NNReal ENNReal

namespace Fragmentation

variable {σ J : Type*} (S : Fragmentation σ J) [Fintype J] [DecidableEq σ] [Fintype σ]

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
    integrable_of_continuousOn_of_ae_mem_Icc (hae j) (by fun_prop)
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
      integrable_of_continuousOn_of_ae_mem_Icc (hsupp s a) (by fun_prop)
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
        integrable_of_continuousOn_of_ae_mem_Icc (hsupp t b) (by fun_prop)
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
