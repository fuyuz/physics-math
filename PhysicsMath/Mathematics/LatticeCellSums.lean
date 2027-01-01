module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.GaussianLatticeSum
public import PhysicsMath.Mathematics.QuadraticGrowth

/-!
# Sums over a fine lattice of a function with a Gaussian bound

For a continuous function `f` on `ℝ^d`, `d ≥ 1`, with `|f x| ≤ M e^{-a |x|²}`, the sum of
`h^d f(h n)` over the points `n ≠ 0` of `ℤ^d` tends to `∫ f` as `h → 0`: Riemann sums over all of
space. Pure analysis; no physical assumption is used.

## Main results
- `summable_lattice_of_gaussian_bound`: the sum converges for every `h > 0`
- `tendsto_lattice_sum_integral`: the limit
-/

@[expose] public section

open Real MeasureTheory Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {a M h : ℝ} {f : (Fin d → ℝ) → ℝ}

/-- The cell of side `h` with the corner `h n`. -/
private def cell (h : ℝ) (n : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | (fun i => ⌊x i / h⌋) = n}

private theorem cell_eq (hh : 0 < h) (n : Fin d → ℤ) :
    cell h n = univ.pi fun i => Ico (h * n i) (h * n i + h) := by
  ext x
  simp only [cell, mem_ofPred_eq, funext_iff, Int.floor_eq_iff, mem_univ_pi, mem_Ico]
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [le_div_iff₀ hh, mul_comm]
  · rw [div_lt_iff₀ hh, add_mul, one_mul, mul_comm]

private theorem measurableSet_cell (hh : 0 < h) (n : Fin d → ℤ) : MeasurableSet (cell h n) := by
  rw [cell_eq hh]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem volume_real_cell (hh : 0 < h) (n : Fin d → ℤ) : volume.real (cell h n) = h ^ d := by
  rw [measureReal_def, cell_eq hh, volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh.le]

/-- The integral of a function that is constant on the cells is the sum over the cells. -/
private theorem hasSum_integral_cells (hh : 0 < h) (g : (Fin d → ℤ) → ℝ)
    (hg : Integrable fun x : Fin d → ℝ => g fun i => ⌊x i / h⌋) :
    HasSum (fun n => h ^ d * g n) (∫ x : Fin d → ℝ, g fun i => ⌊x i / h⌋) := by
  have hunion : ⋃ n : Fin d → ℤ, cell h n = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩
  have hdisj : Pairwise fun m n : Fin d → ℤ => Disjoint (cell h m) (cell h n) := fun m n hmn =>
    disjoint_left.2 fun x (hm : _ = m) (hn : _ = n) => hmn (hm.symm.trans hn)
  have hs := hasSum_integral_iUnion (μ := volume) (fun n => measurableSet_cell hh n) hdisj
    (f := fun x : Fin d → ℝ => g fun i => ⌊x i / h⌋) (by rw [hunion]; exact hg.integrableOn)
  rw [hunion, setIntegral_univ] at hs
  refine hs.congr_fun fun n => ?_
  have hcongr : EqOn (fun x : Fin d → ℝ => g fun i => ⌊x i / h⌋) (fun _ => g n) (cell h n) :=
    fun x (hx : _ = n) => congrArg g hx
  rw [setIntegral_congr_fun (measurableSet_cell hh n) hcongr, setIntegral_const,
    volume_real_cell hh, smul_eq_mul]

/-- The value of `f` at the corner of the cell, with the cell at the origin left out. -/
private noncomputable def corner (f : (Fin d → ℝ) → ℝ) (h : ℝ) (n : Fin d → ℤ) : ℝ :=
  if n = 0 then 0 else f fun i => h * n i

/-- The point `x` and the corner of its cell differ by at most `h` in every coordinate. -/
private theorem abs_corner_sub_le (hh : 0 < h) (y : ℝ) : |h * ⌊y / h⌋ - y| ≤ h := by
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / h)) hh.le
  have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / h)) hh
  rw [mul_div_cancel₀ y hh.ne'] at h1 h2
  rw [mul_add, mul_one] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem norm_corner_le (ha : 0 < a) (hM : ∀ x, |f x| ≤ M * exp (-a * ∑ i, x i ^ 2))
    (hh : 0 < h) (hh1 : h ≤ 1) (x : Fin d → ℝ) :
    ‖corner f h fun i => ⌊x i / h⌋‖ ≤ M * exp (a * d) * exp (-(a / 2) * ∑ i, x i ^ 2) := by
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM x)) (exp_pos _)
  unfold corner
  split_ifs
  · rw [norm_zero]
    positivity
  rw [norm_eq_abs, mul_assoc, ← exp_add]
  refine (hM _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hM0)
  have hsum : ∑ i, x i ^ 2 ≤ ∑ i, (2 * (h * ⌊x i / h⌋) ^ 2 + 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := abs_le.1 ((abs_corner_sub_le hh (x i)).trans hh1)
    have h2 : (h * ⌊x i / h⌋ - x i) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x i - 2 * (h * ⌊x i / h⌋ - x i) - 2 * x i
      + 2 * (h * ⌊x i / h⌋ - x i)), sq_nonneg (2 * (h * ⌊x i / h⌋) - x i)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsum ha.le]

private theorem integrable_corner (ha : 0 < a) (hM : ∀ x, |f x| ≤ M * exp (-a * ∑ i, x i ^ 2))
    (hh : 0 < h) (hh1 : h ≤ 1) :
    Integrable fun x : Fin d → ℝ => corner f h fun i => ⌊x i / h⌋ := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sum_sq (half_pos ha)).const_mul
    (M * exp (a * d))) ?_ (ae_of_all _ fun x => norm_corner_le ha hM hh hh1 x)
  exact ((measurable_of_countable (corner f h)).comp
    (Measurable.of_eval fun i => Measurable.floor
      ((measurable_pi_apply i).div_const h))).aestronglyMeasurable

/-- The sum of a function with a Gaussian bound over the lattice `h ℤ^d` converges. -/
theorem summable_lattice_of_gaussian_bound (ha : 0 < a)
    (hM : ∀ x, |f x| ≤ M * exp (-a * ∑ i, x i ^ 2)) (hh : 0 < h) :
    Summable fun n : Fin d → ℤ => if n = 0 then 0 else f fun i => h * n i := by
  have h1 : ∀ i : Fin d → ℤ, |corner f h i|
      ≤ M * exp (-(a * h ^ 2) * ∑ j, (i j : ℝ) ^ 2) := by
    intro n
    have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM 0)) (exp_pos _)
    unfold corner
    split_ifs
    · rw [abs_zero]
      positivity
    refine (hM _).trans_eq ?_
    simp only [mul_pow, ← Finset.mul_sum, neg_mul, mul_assoc]
  have h2 := (hasSum_latticeGaussian d (show 0 < a * h ^ 2 by positivity)).summable
  exact Summable.of_norm_bounded (h2.mul_left M) h1

/-- **Riemann sums over all of space**: `h^d ∑_{n ≠ 0} f(h n) → ∫ f` as `h → 0`, for a continuous
`f` with a Gaussian bound, in dimension `d ≥ 1`. -/
theorem tendsto_lattice_sum_integral (hd : d ≠ 0) (ha : 0 < a) (hf : Continuous f)
    (hM : ∀ x, |f x| ≤ M * exp (-a * ∑ i, x i ^ 2)) :
    Tendsto (fun h => h ^ d * ∑' n : Fin d → ℤ, if n = 0 then 0 else f fun i => h * n i)
      (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hd)
  have hlim : Tendsto (fun h => ∫ x : Fin d → ℝ, corner f h fun i => ⌊x i / h⌋)
      (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => M * exp (a * d) * exp (-(a / 2) * ∑ i, x i ^ 2)) ?_ ?_
      ((integrable_exp_neg_mul_sum_sq (half_pos ha)).const_mul _) ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      exact (integrable_corner ha hM hh.1 hh.2.le).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
      exact ae_of_all _ fun x => norm_corner_le ha hM hh.1 hh.2.le x
    · filter_upwards [Measure.ae_ne volume (0 : Fin d → ℝ)] with x hx
      have hpt : Tendsto (fun h : ℝ => fun i => h * ⌊x i / h⌋) (𝓝[>] 0) (𝓝 x) := by
        refine tendsto_pi_nhds.2 fun i => tendsto_iff_norm_sub_tendsto_zero.2 ?_
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact abs_corner_sub_le hh (x i)
      refine ((hf.tendsto x).comp hpt).congr' ?_
      filter_upwards [hpt.eventually_ne hx] with h hh
      have hn : (fun i => ⌊x i / h⌋) ≠ 0 := fun h0 => by
        refine hh (funext fun i => ?_)
        rw [show ⌊x i / h⌋ = 0 from congrFun h0 i, Int.cast_zero, mul_zero, Pi.zero_apply]
      rw [corner, ite_eq_right hn, Function.comp_apply]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
  have hs := hasSum_integral_cells hh.1 (corner f h) (integrable_corner ha hM hh.1 hh.2.le)
  rw [← hs.tsum_eq, tsum_mul_left]
  simp only [corner]

end PhysicsMath.Mathematics
