module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Interval.Finset.Fin
public import PhysicsMath.Mathematics.FinConsIntegral

/-!
# A sum over pairs that is constant comes from a constant

If a bounded function `k` of two variables satisfies `∑_{i<j} k(x i, x j) = c` for almost
every `(x 1, …, x N)`, `N ≥ 2`, then `k` is constant almost everywhere. In the proof the sum is
written recursively: the first variable is split off. All variables but one, and all but two, are
integrated out.

## Main results
- `ae_eq_const_of_sum_pairs`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

variable {X : Type*}

/-- `∑_{i<j} k(x i, x j)`, defined by splitting off the first variable. -/
private noncomputable def recursivePairSum (k : X → X → ℝ) : (n : ℕ) → (Fin n → X) → ℝ
  | 0, _ => 0
  | n + 1, x => (∑ i, k (x 0) (Fin.tail x i)) + recursivePairSum k n (Fin.tail x)

private theorem recursivePairSum_cons (k : X → X → ℝ) {n : ℕ} (y : X) (x : Fin n → X) :
    recursivePairSum k (n + 1) (Fin.cons y x : Fin (n + 1) → X)
      = (∑ i, k y (x i)) + recursivePairSum k n x := by
  rw [recursivePairSum, Fin.cons_zero, Fin.tail_cons]

private theorem recursivePairSum_eq_sum (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) :
    recursivePairSum k n x = ∑ i, ∑ j ∈ Finset.Ioi i, k (x i) (x j) := by
  induction n with
  | zero => simp [recursivePairSum]
  | succ n ih =>
    rw [recursivePairSum, ih]
    simp [Fin.sum_univ_succ (n := n), Fin.sum_Ioi_succ, Fin.tail]

variable [MeasurableSpace X] {ν : Measure X} {k : X → X → ℝ} {M c : ℝ}

private theorem measurable_recursivePairSum (hk : Measurable fun p : X × X => k p.1 p.2) (n : ℕ) :
    Measurable (recursivePairSum k n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht : Measurable fun x : Fin (n + 1) → X => Fin.tail x :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    refine Measurable.add (Finset.measurable_sum _ fun i _ => ?_) (ih.comp ht)
    exact hk.comp (f := fun x : Fin (n + 1) → X => (x 0, Fin.tail x i))
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply i.succ))

omit [MeasurableSpace X] in
private theorem abs_recursivePairSum_le (hM : ∀ x y, |k x y| ≤ M) (n : ℕ) :
    ∃ C, ∀ x : Fin n → X, |recursivePairSum k n x| ≤ C := by
  induction n with
  | zero => exact ⟨0, fun _ => by simp [recursivePairSum]⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(∑ _i : Fin n, M) + C, fun x => ?_⟩
    rw [recursivePairSum]
    exact (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hM _ _)) (hC _))

variable [IsProbabilityMeasure ν]

private theorem integrable_recursivePairSum (hk : Measurable fun p : X × X => k p.1 p.2)
    (hM : ∀ x y, |k x y| ≤ M) (n : ℕ) :
    Integrable (recursivePairSum k n) (Measure.pi fun _ => ν) := by
  obtain ⟨C, hC⟩ := abs_recursivePairSum_le hM n
  exact .of_bound (measurable_recursivePairSum hk n).aestronglyMeasurable C (ae_of_all _ hC)

private theorem integrable_row (hk : Measurable fun p : X × X => k p.1 p.2)
    (hM : ∀ x y, |k x y| ≤ M) (y : X) : Integrable (k y) ν :=
  .of_bound (hk.comp measurable_prodMk_left).aestronglyMeasurable M (ae_of_all _ (hM y))

/-- The integral of `∑ i, k(y, x i)` over all `x i`. -/
private theorem integral_row_sum (hk : Measurable fun p : X × X => k p.1 p.2)
    (hM : ∀ x y, |k x y| ≤ M) (y : X) (n : ℕ) :
    Integrable (fun x : Fin n → X => ∑ i, k y (x i)) (Measure.pi fun _ => ν) ∧
      ∫ x, ∑ i, k y (x i) ∂(Measure.pi fun _ : Fin n => ν) = n * ∫ z, k y z ∂ν := by
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → X => k y (x i)) (Measure.pi fun _ => ν) :=
    fun i => integrable_comp_eval (μ := fun _ : Fin n => ν) (i := i) (integrable_row hk hM y)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  have he : ∀ i : Fin n, ∫ x, k y (x i) ∂(Measure.pi fun _ : Fin n => ν) = ∫ z, k y z ∂ν :=
    fun i => integral_comp_eval (μ := fun _ : Fin n => ν)
      (integrable_row hk hM y).aestronglyMeasurable
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- If `F` is almost everywhere `c`, then so it is after the first variable is fixed. -/
private theorem ae_ae_cons {n : ℕ} {F : (Fin (n + 1) → X) → ℝ}
    (h : ∀ᵐ x ∂(Measure.pi fun _ => ν), F x = c) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂(Measure.pi fun _ : Fin n => ν), F (Fin.cons y x) = c := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  refine Measure.ae_ae_of_ae_prod (p := fun p : X × (Fin n → X) => F (Fin.cons p.1 p.2) = c)
    ((hm.quasiMeasurePreserving.ae h).mono fun p hp => ?_)
  have h' : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p
      = Fin.cons p.1 p.2 := by
    change Fin.insertNth (α := fun _ => X) 0 p.1 p.2 = _
    rw [Fin.insertNth_zero]
    rfl
  rwa [h'] at hp

private theorem ae_eq_const_of_probability (hk : Measurable fun p : X × X => k p.1 p.2)
    (hM : ∀ x y, |k x y| ≤ M) (n : ℕ)
    (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 2) => ν), recursivePairSum k (n + 2) x = c) :
    ∃ d, ∀ᵐ p ∂(ν.prod ν), k p.1 p.2 = d := by
  set r : X → ℝ := fun y => ∫ z, k y z ∂ν with hr
  have key : ∀ m : ℕ, ∃ S : ℝ, ∫ x, recursivePairSum k m x ∂(Measure.pi fun _ => ν) = S :=
    fun m => ⟨_, rfl⟩
  choose S hS using key
  -- one variable fixed: the mean row `r` is constant
  have h1 : ∀ᵐ y ∂ν, ((n + 1 : ℕ) : ℝ) * r y + S (n + 1) = c := by
    filter_upwards [ae_ae_cons h] with y hy
    obtain ⟨hi, hv⟩ := integral_row_sum (ν := ν) hk hM y (n + 1)
    have := integral_congr_ae hy
    simp only [recursivePairSum_cons, integral_const, probReal_univ, one_smul] at this
    rwa [integral_add hi (integrable_recursivePairSum hk hM _), hv, hS] at this
  -- two variables fixed
  have h2 : ∀ᵐ y ∂ν, ∀ᵐ z ∂ν, k y z + (n : ℝ) * (r y + r z) + S n = c := by
    filter_upwards [ae_ae_cons h] with y hy
    filter_upwards [ae_ae_cons hy] with z hz
    obtain ⟨hi, hv⟩ := integral_row_sum (ν := ν) hk hM y n
    obtain ⟨hi', hv'⟩ := integral_row_sum (ν := ν) hk hM z n
    have heq : ∀ x : Fin n → X,
        recursivePairSum k (n + 2) (Fin.cons y (Fin.cons z x : Fin (n + 1) → X))
        = k y z + ((∑ i, k y (x i)) + (∑ i, k z (x i)) + recursivePairSum k n x) := fun x => by
      rw [recursivePairSum_cons, recursivePairSum_cons, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    have := integral_congr_ae hz
    have hisum := hi.add hi'
    have hitot := hisum.add (integrable_recursivePairSum (ν := ν) hk hM n)
    have e1 := integral_add (integrable_const (μ := Measure.pi fun _ : Fin n => ν) (k y z)) hitot
    have e2 := integral_add hisum (integrable_recursivePairSum (ν := ν) hk hM n)
    have e3 := integral_add hi hi'
    simp only [Pi.add_apply] at e1 e2 e3
    simp only [heq, integral_const, probReal_univ, one_smul] at this e1
    rw [e1, e2, e3, hv, hv', hS] at this
    rw [hr]
    linear_combination this
  set ρ0 : ℝ := (c - S (n + 1)) / (n + 1 : ℕ) with hρ0
  have h3 : ∀ᵐ y ∂ν, r y = ρ0 := by
    filter_upwards [h1] with y hy
    rw [hρ0, eq_div_iff (by positivity)]
    linear_combination hy
  refine ⟨c - S n - n * (2 * ρ0), ?_⟩
  have hm : MeasurableSet {p : X × X | k p.1 p.2 = c - S n - n * (2 * ρ0)} :=
    hk (measurableSet_singleton _)
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [h2, h3] with y hy hy3
  filter_upwards [hy, h3] with z hz hz3
  rw [hy3, hz3] at hz
  linear_combination hz

omit [IsProbabilityMeasure ν] in
/-- **A constant sum over pairs comes from a constant**: if `∑_{i<j} k(x i, x j) = c` for almost
every configuration of at least two points of a finite measure, then `k` is constant almost
everywhere. -/
theorem ae_eq_const_of_sum_pairs [IsFiniteMeasure ν]
    (hk : Measurable fun p : X × X => k p.1 p.2) (hM : ∀ x y, |k x y| ≤ M) (n : ℕ)
    (h : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 2) => ν),
      ∑ i, ∑ j ∈ Finset.Ioi i, k (x i) (x j) = c) :
    ∃ d, ∀ᵐ p ∂(ν.prod ν), k p.1 p.2 = d := by
  simp only [← recursivePairSum_eq_sum] at h
  rcases eq_or_ne ν 0 with rfl | hν
  · exact ⟨0, by simp⟩
  set t : ENNReal := (ν Set.univ)⁻¹ with ht
  have ht0 : t ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have htt : t ≠ ⊤ := ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 hν)
  have : IsProbabilityMeasure (t • ν) := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, ht,
      ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 hν) (measure_ne_top _ _)]⟩
  have : IsFiniteMeasure (t • ν) := inferInstance
  have hpi : (Measure.pi fun _ : Fin (n + 2) => t • ν)
      = t ^ (n + 2) • Measure.pi fun _ : Fin (n + 2) => ν := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [_root_.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨d, hd⟩ := ae_eq_const_of_probability (ν := t • ν) (c := c) hk hM n (by
    rw [hpi, Measure.ae_ennreal_smul_measure_eq ((ENNReal.pow_pos (pos_iff_ne_zero.2 ht0) _).ne')]
    exact h)
  refine ⟨d, ?_⟩
  rwa [Measure.prod_smul_left, Measure.prod_smul_right, Measure.ae_ennreal_smul_measure_eq ht0,
    Measure.ae_ennreal_smul_measure_eq ht0] at hd

end PhysicsMath.Mathematics
