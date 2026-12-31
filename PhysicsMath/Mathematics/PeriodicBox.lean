module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Periodic functions on a box

A function on `ℝᵈ` with the period `Gᵢ` in the `i`-th coordinate has the same integral over every
translate of the box `∏ [0, Gᵢ)`, so the integral of a directional derivative of it over the box
vanishes. Pure analysis; no physical assumption is used.

## Main definitions
- `periodBox G`, `IsBoxPeriodic G g`

## Main results
- `setIntegral_periodBox_pos`: positivity of integrals over the box
- `setIntegral_periodBox_add`: **the integral does not change under translations**
- `setIntegral_periodBox_fderiv`: `∫ ∂ᵥg = 0`
- `setIntegral_periodBox_mul_fderiv`: integration by parts without boundary terms
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {G : Fin d → ℝ}

/-- The box `∏ [0, Gᵢ)`. -/
def periodBox (G : Fin d → ℝ) : Set (Fin d → ℝ) := univ.pi fun i => Ico 0 (G i)

/-- `g` has the period `Gᵢ` in the `i`-th coordinate, for every `i`. -/
def IsBoxPeriodic {E : Type*} (G : Fin d → ℝ) (g : (Fin d → ℝ) → E) : Prop :=
  ∀ i, Function.Periodic g (Pi.single i (G i))

theorem measurableSet_periodBox (G : Fin d → ℝ) : MeasurableSet (periodBox G) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem isBounded_periodBox (G : Fin d → ℝ) : Bornology.IsBounded (periodBox G) :=
  Bornology.IsBounded.pi fun i => isBounded_Ico 0 (G i)

theorem volume_periodBox_lt_top (G : Fin d → ℝ) : volume (periodBox G) < ⊤ :=
  (isBounded_periodBox G).measure_lt_top

/-- A continuous function is integrable over the box. -/
theorem integrableOn_periodBox {E : Type*} [NormedAddCommGroup E] {g : (Fin d → ℝ) → E}
    (hg : Continuous g) : IntegrableOn g (periodBox G) :=
  (hg.continuousOn.integrableOn_compact
    (isBounded_periodBox G).isCompact_closure).mono_set subset_closure

/-- The integral over the box of a continuous function that is nonnegative and does not vanish
at the origin is positive. -/
theorem setIntegral_periodBox_pos (hG : ∀ i, 0 < G i) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h : f 0 ≠ 0) :
    0 < ∫ x in periodBox G, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0) (integrableOn_periodBox hf)]
  set U : Set (Fin d → ℝ) := Function.support f ∩ univ.pi fun i => Ioo 0 (G i) with hU
  have hUo : IsOpen U :=
    hf.isOpen_support.inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hUne : U.Nonempty := by
    have hcl : (0 : (Fin d → ℝ)) ∈ closure (univ.pi fun i => Ioo 0 (G i)) := by
      rw [closure_pi_set]
      intro i _
      simp only [closure_Ioo (hG i).ne, Pi.zero_apply]
      exact ⟨le_rfl, (hG i).le⟩
    exact mem_closure_iff.1 hcl _ hf.isOpen_support h
  refine lt_of_lt_of_le (hUo.measure_pos volume hUne) (measure_mono ?_)
  exact inter_subset_inter_right _ (pi_mono fun _ _ => Ioo_subset_Ico_self)

/-- **Translations**: the integral of a periodic function over the box does not change. -/
theorem setIntegral_periodBox_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hG : ∀ i, 0 < G i) {g : (Fin d → ℝ) → E} (hg : IsBoxPeriodic G g) (c : Fin d → ℝ) :
    ∫ k in periodBox G, g (k + c) = ∫ k in periodBox G, g k := by
  set b : Module.Basis (Fin d) ℝ (Fin d → ℝ) :=
    (Pi.basisFun ℝ (Fin d)).isUnitSMul fun i => (hG i).ne'.isUnit with hb
  have hbi : ∀ i, b i = Pi.single i (G i) := by
    intro i
    rw [hb, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  have box : ZSpan.fundamentalDomain b = periodBox G := by
    ext x
    have repr : ∀ i, b.repr x i = x i / G i := by
      intro i
      rw [hb, Module.Basis.repr_isUnitSMul, Pi.basisFun_repr, Units.smul_def,
        Units.val_inv_eq_inv_val, IsUnit.unit_spec, smul_eq_mul, inv_mul_eq_div]
    simp only [ZSpan.mem_fundamentalDomain, repr, periodBox, mem_univ_pi, mem_Ico]
    refine forall_congr' fun i => ?_
    rw [le_div_iff₀ (hG i), div_lt_iff₀ (hG i), zero_mul, one_mul]
  have dom : IsAddFundamentalDomain (Submodule.span ℤ (range b)).toAddSubgroup (periodBox G) :=
    box ▸ ZSpan.isAddFundamentalDomain' b volume
  have inv : ∀ (v : (Submodule.span ℤ (range b)).toAddSubgroup) (x : Fin d → ℝ),
      g (v +ᵥ x) = g x := by
    rintro ⟨v, hv⟩ x
    have per : Function.Periodic g v := by
      refine Submodule.span_induction (p := fun v _ => Function.Periodic g v) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩
        rw [hbi]
        exact hg i
      · exact fun x => by rw [add_zero]
      · exact fun _ _ _ _ h h' => h.add_period h'
      · exact fun n _ _ h => h.zsmul n
    rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
    exact per x
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  have moved := dom.setIntegral_eq (dom.vadd_of_comm c) inv
  rw [moved]
  have h := (measurePreserving_add_left volume c).setIntegral_image_emb
    (measurableEmbedding_addLeft c) g (periodBox G)
  simp only [add_comm _ c]
  exact h.symm

/-- **The integral of a derivative of a periodic function over the box vanishes.** -/
theorem setIntegral_periodBox_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hG : ∀ i, 0 < G i) {g : (Fin d → ℝ) → E} (hg : ContDiff ℝ 1 g)
    (hp : IsBoxPeriodic G g) (v : Fin d → ℝ) : ∫ k in periodBox G, fderiv ℝ g k v = 0 := by
  have : IsFiniteMeasure (volume.restrict (periodBox G)) :=
    isFiniteMeasure_restrict.2 (volume_periodBox_lt_top G).ne
  have cont : Continuous fun p : ℝ × (Fin d → ℝ) => fderiv ℝ g (p.2 + p.1 • v) v :=
    ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have compact : IsCompact (Icc (-1 : ℝ) 1 ×ˢ closure (periodBox G)) :=
    isCompact_Icc.prod (isBounded_periodBox G).isCompact_closure
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  have d0 : ∀ (k : Fin d → ℝ) (t : ℝ),
      HasDerivAt (fun t => g (k + t • v)) (fderiv ℝ g (k + t • v) v) t := by
    intro k t
    have inner : HasDerivAt (fun t : ℝ => k + t • v) v t :=
      (((hasDerivAt_id t).smul_const v).const_add k).congr_deriv (one_smul _ _)
    exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t inner
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (periodBox G)) (x₀ := (0 : ℝ)) (bound := fun _ => C)
    (F := fun t k => g (k + t • v)) (F' := fun t k => fderiv ℝ g (k + t • v) v)
    (ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t =>
      (hg.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrableOn_periodBox (hg.continuous.comp (by fun_prop)))
    (cont.comp (Continuous.prodMk_right (0 : ℝ))).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_periodBox G)).2 (ae_of_all _ fun k hk t ht => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      exact hC (t, k) ⟨abs_le.1 ht.le, subset_closure hk⟩))
    (integrable_const C)
    (ae_of_all _ fun k t _ => d0 k t)).2
  have const : (fun t : ℝ => ∫ k in periodBox G, g (k + t • v))
      = fun _ => ∫ k in periodBox G, g k :=
    funext fun t => setIntegral_periodBox_add hG hp _
  rw [const] at key
  have h := key.unique (hasDerivAt_const _ _)
  simpa only [zero_smul, add_zero] using h

/-- **Integration by parts** for periodic functions: no boundary terms. -/
theorem setIntegral_periodBox_mul_fderiv (hG : ∀ i, 0 < G i) {g h : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) (pg : IsBoxPeriodic G g)
    (ph : IsBoxPeriodic G h) (v : Fin d → ℝ) :
    ∫ k in periodBox G, g k * fderiv ℝ h k v = -∫ k in periodBox G, h k * fderiv ℝ g k v := by
  have zero := setIntegral_periodBox_fderiv hG (g := fun k => g k * h k) (hg.mul hh)
    (fun i => (pg i).mul (ph i)) v
  have prod : ∀ k, fderiv ℝ (fun k => g k * h k) k v
      = g k * fderiv ℝ h k v + h k * fderiv ℝ g k v := by
    intro k
    rw [fderiv_fun_mul (hg.differentiable one_ne_zero k) (hh.differentiable one_ne_zero k)]
    simp
  simp only [prod] at zero
  rw [integral_add] at zero
  · exact eq_neg_of_add_eq_zero_left zero
  · exact integrableOn_periodBox
      (hg.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  · exact integrableOn_periodBox
      (hh.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))

end PhysicsMath.Mathematics
