module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import PhysicsMath.Mathematics.LayerInequalities
public import PhysicsMath.Mathematics.PeriodBoxDeriv
public import PhysicsMath.Mathematics.PeriodicZeroSigns

/-!
# Inequalities for periodic functions on a box

Poincaré's inequality for periodic functions with mean zero, with an explicit (not the best)
constant, and the vanishing of a periodic continuous function of one sign whose integral over the
box is zero. Pure analysis; no physical assumption is used.

## Main results
- `two_mul_setIntegral_periodBox_sq_le`: `2 ∫ f² ≤ (∑ Gᵢ²) ∫ |∇f|²` if `∫ f = 0`
- `eq_zero_of_setIntegral_periodBox_eq_zero`
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {G : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}

/-- A nonnegative periodic continuous function with a vanishing integral over the box vanishes
everywhere. -/
theorem eq_zero_of_setIntegral_periodBox_eq_zero (hG : ∀ i, 0 < G i) (hf : Continuous f)
    (hp : IsBoxPeriodic G f) (h0 : ∀ x, 0 ≤ f x) (h : ∫ x in periodBox G, f x = 0) (x) :
    f x = 0 := by
  set U : Set (Fin d → ℝ) := univ.pi fun i => Ioo 0 (G i) with hU
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hsub : U ⊆ periodBox G := pi_mono fun _ _ => Ioo_subset_Ico_self
  have hae : f =ᵐ[volume.restrict (periodBox G)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ h0) (integrableOn_periodBox hf)).1 h
  have hUz : EqOn f 0 U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae) hUo
      hf.continuousOn continuousOn_const
  have hcl : EqOn f 0 (closure U) := hUz.closure hf continuous_const
  rw [← hp.apply_boxReduce hG x]
  refine hcl ?_
  rw [hU, closure_pi_set]
  intro i _
  dsimp only
  rw [closure_Ioo (hG i).ne]
  exact Ico_subset_Icc_self (boxReduce_mem hG x i (mem_univ i))

private theorem integrable_prod_periodBox {F : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (periodBox G)).prod (volume.restrict (periodBox G))) := by
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact ((isBounded_periodBox G).isCompact_closure.prod
    (isBounded_periodBox G).isCompact_closure)).mono_set
      (prod_mono subset_closure subset_closure)

/-- One translate: `∫ (f(x + z) - f(x))² dx ≤ (∑ zᵢ²) ∫ |∇f|²`. -/
private theorem setIntegral_sq_translate_le (hG : ∀ i, 0 < G i) (hf : ContDiff ℝ 1 f)
    (hp : IsBoxPeriodic G f) (z : Fin d → ℝ) :
    ∫ x in periodBox G, (f (x + z) - f x) ^ 2
      ≤ (∑ i, z i ^ 2) * ∫ x in periodBox G, ∑ i, partialDeriv i f x ^ 2 := by
  set g : (Fin d → ℝ) → ℝ := fun x => ∑ i, partialDeriv i f x ^ 2 with hg
  have gc : Continuous g :=
    continuous_finsetSum _ fun i _ => (continuous_partialDeriv hf).pow 2
  have gp : IsBoxPeriodic G g := fun j x => by
    simp only [hg, fun i => periodic_partialDeriv (hp j) i x]
  have joint : Continuous fun q : (Fin d → ℝ) × ℝ => g (q.1 + q.2 • z) :=
    gc.comp (by fun_prop)
  have point : ∀ x, (f (x + z) - f x) ^ 2
      ≤ (∑ i, z i ^ 2) * ∫ s in (0 : ℝ)..1, g (x + s • z) := by
    intro x
    have cont : Continuous fun s : ℝ => fderiv ℝ f (x + s • z) z :=
      ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    have ftc : ∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • z) z = f (x + z) - f x := by
      have d0 : ∀ s : ℝ, HasDerivAt (fun s => f (x + s • z)) (fderiv ℝ f (x + s • z) z) s := by
        intro s
        have inner : HasDerivAt (fun s : ℝ => x + s • z) z s :=
          (((hasDerivAt_id s).smul_const z).const_add x).congr_deriv (one_smul _ _)
        exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s inner
      rw [integral_eq_sub_of_hasDerivAt (fun s _ => d0 s) (cont.intervalIntegrable _ _)]
      simp
    have cs := sq_intervalIntegral_le cont zero_le_one
    rw [ftc, sub_zero, one_mul] at cs
    refine cs.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one ((cont.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (joint.comp (Continuous.prodMk_right x))).intervalIntegrable _ _)
      fun s _ => ?_
    rw [fderiv_apply_eq_sum]
    simp only [smul_eq_mul, hg]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have shift : ∀ s : ℝ, ∫ x in periodBox G, g (x + s • z) = ∫ x in periodBox G, g x :=
    fun s => setIntegral_periodBox_add hG gp _
  have swapint : Integrable (Function.uncurry fun (x : Fin d → ℝ) (s : ℝ) => g (x + s • z))
      ((volume.restrict (periodBox G)).prod (volume.restrict (uIoc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, uIoc_of_le zero_le_one]
    exact (joint.continuousOn.integrableOn_compact
      ((isBounded_periodBox G).isCompact_closure.prod isCompact_Icc)).mono_set
        (prod_mono subset_closure Ioc_subset_Icc_self)
  have inner : Continuous fun x => ∫ s in (0 : ℝ)..1, g (x + s • z) :=
    continuous_parametric_intervalIntegral_of_continuous' joint _ _
  have diff : Continuous fun x => (f (x + z) - f x) ^ 2 :=
    ((hf.continuous.comp (continuous_add_const z)).sub hf.continuous).pow 2
  calc ∫ x in periodBox G, (f (x + z) - f x) ^ 2
      ≤ ∫ x in periodBox G, (∑ i, z i ^ 2) * ∫ s in (0 : ℝ)..1, g (x + s • z) :=
        integral_mono (integrableOn_periodBox diff)
          (integrableOn_periodBox (continuous_const.mul inner)) point
    _ = (∑ i, z i ^ 2) * ∫ x in periodBox G, g x := by
        rw [MeasureTheory.integral_const_mul, ← intervalIntegral_integral_swap (by
          exact swapint.swap)]
        simp only [shift, intervalIntegral.integral_const, sub_zero, one_smul]

/-- **Poincaré's inequality** on a periodic box: for a periodic function with mean zero,
`2 ∫ f² ≤ (∑ Gᵢ²) ∫ |∇f|²`. -/
theorem two_mul_setIntegral_periodBox_sq_le (hG : ∀ i, 0 < G i) (hf : ContDiff ℝ 1 f)
    (hp : IsBoxPeriodic G f) (hmean : ∫ x in periodBox G, f x = 0) :
    2 * ∫ x in periodBox G, f x ^ 2
      ≤ (∑ i, G i ^ 2) * ∫ x in periodBox G, ∑ i, partialDeriv i f x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (periodBox G)) :=
    isFiniteMeasure_restrict.2 (volume_periodBox_lt_top G).ne
  set V := (volume : Measure (Fin d → ℝ)).real (periodBox G) with hV
  have Vpos : 0 < V := by
    have e : periodBox G = univ.pi fun i => Ico 0 (G i) := rfl
    rw [hV, measureReal_def, e, Real.volume_pi_Ico_toReal (fun i => (hG i).le)]
    exact Finset.prod_pos fun i _ => by simpa using hG i
  set N := ∫ x in periodBox G, f x ^ 2 with hN
  set D := ∫ x in periodBox G, ∑ i, partialDeriv i f x ^ 2 with hD
  have D0 : 0 ≤ D := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fc := hf.continuous
  have cross : Continuous (Function.uncurry fun z x : Fin d → ℝ => (f (x + z) - f x) ^ 2) :=
    ((fc.comp (continuous_snd.add continuous_fst)).sub (fc.comp continuous_snd)).pow 2
  have double : ∫ z in periodBox G, ∫ x in periodBox G, (f (x + z) - f x) ^ 2 = 2 * V * N := by
    rw [integral_integral_swap (integrable_prod_periodBox cross)]
    have inner : ∀ x, ∫ z in periodBox G, (f (x + z) - f x) ^ 2 = N + V * f x ^ 2 := by
      intro x
      have t1 : Continuous fun z => f (x + z) ^ 2 := (fc.comp (continuous_const_add x)).pow 2
      have t2 : Continuous fun z => 2 * f x * f (x + z) :=
        continuous_const.mul (fc.comp (continuous_const_add x))
      have e : (fun z => (f (x + z) - f x) ^ 2)
          = fun z => (f (x + z) ^ 2 - 2 * f x * f (x + z)) + f x ^ 2 := by
        funext z
        ring
      have s1 : ∫ z in periodBox G, f (x + z) ^ 2 = N := by
        simp only [add_comm x]
        exact setIntegral_periodBox_add hG (g := fun y => f y ^ 2)
          (fun i y => by simp only [hp i y]) x
      have s2 : ∫ z in periodBox G, f (x + z) = 0 := by
        simp only [add_comm x]
        rw [setIntegral_periodBox_add hG hp x, hmean]
      have i12 : Integrable (fun z => f (x + z) ^ 2 - 2 * f x * f (x + z))
          (volume.restrict (periodBox G)) := integrableOn_periodBox (t1.sub t2)
      rw [e, integral_add i12 (integrable_const _), integral_sub (integrableOn_periodBox t1)
        (integrableOn_periodBox t2), MeasureTheory.integral_const_mul, s1, s2, setIntegral_const,
        ← hV,
        smul_eq_mul]
      ring
    simp only [inner]
    have c2 : Continuous fun x => V * f x ^ 2 := continuous_const.mul (fc.pow 2)
    rw [integral_add (integrable_const _) (integrableOn_periodBox c2), setIntegral_const,
      MeasureTheory.integral_const_mul, ← hV, ← hN, smul_eq_mul]
    ring
  have bound : ∫ z in periodBox G, ∫ x in periodBox G, (f (x + z) - f x) ^ 2
      ≤ V * ((∑ i, G i ^ 2) * D) := by
    have le : ∀ z ∈ periodBox G, ∫ x in periodBox G, (f (x + z) - f x) ^ 2
        ≤ (∑ i, G i ^ 2) * D := by
      intro z hz
      refine (setIntegral_sq_translate_le hG hf hp z).trans
        (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) D0)
      have h := hz i (mem_univ i)
      exact pow_le_pow_left₀ h.1 h.2.le 2
    have hi : Integrable (fun z => ∫ x in periodBox G, (f (x + z) - f x) ^ 2)
        (volume.restrict (periodBox G)) :=
      (integrable_prod_periodBox cross).integral_prod_left
    have := setIntegral_mono_on hi (integrable_const ((∑ i, G i ^ 2) * D))
      (measurableSet_periodBox G) le
    rwa [setIntegral_const, ← hV, smul_eq_mul] at this
  rw [double] at bound
  exact le_of_mul_le_mul_left (by linear_combination bound) Vpos

end PhysicsMath.Mathematics
