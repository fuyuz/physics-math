module

public import PhysicsMath.Elasticity.Statics.Basic
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# Uniqueness in elastostatics (Kirchhoff)

Two equilibria of a body under the same body force that agree outside a bounded region are equal:
their difference would be an equilibrium without force, whose elastic energy
`∫ ((lam + mu)(div w)² + mu |∇w|²)` vanishes.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`) with `0 < mu` and `0 ≤ lam + mu`.

## Main results
- `eq_of_solvesNavierCauchy_of_hasCompactSupport`

## Not covered
Bodies with a boundary on which loads are given, and uniqueness up to a rigid motion there.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §7
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear

namespace PhysicsMath.Elasticity.Statics

variable {ρ lam mu : ℝ} {U V : (Fin 3 → ℝ) → Fin 3 → ℝ} {b : VectorField}

private theorem contDiff_of_static (hU : ContDiff ℝ 2 (static U)) : ContDiff ℝ 2 U := by
  have h : ContDiff ℝ 2 fun p : Fin 3 → ℝ => (Fin.cons 0 p : Fin 4 → ℝ) := by
    refine contDiff_pi.2 fun k => ?_
    cases k using Fin.cases with
    | zero => simpa using contDiff_const
    | succ i => simpa using contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  have h2 := hU.comp h
  simpa [static, Function.comp_def, Fin.tail_cons] using h2

/-- The force of the stresses per volume of a displacement at rest. -/
private noncomputable def navier (lam mu : ℝ) (U : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  (lam + mu) * partialDeriv i (fun q => ∑ j, partialDeriv j (fun r => U r j) q) p
    + mu * ∑ j, partialDeriv j (partialDeriv j fun r => U r i) p

private theorem contDiff_div (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 fun q => ∑ j, partialDeriv j (fun r => U r j) q :=
  ContDiff.sum fun j _ => contDiff_partialDeriv (contDiff_pi.1 hU j)

private theorem navier_static (hU : ContDiff ℝ 2 U) (x : Event) (i : Fin 3) :
    (lam + mu) * partialDeriv i.succ (spatialDiv (static U)) x
        + mu * spatialLaplacian (fun y => static U y i) x
      = navier lam mu U (Fin.tail x) i := by
  have hd : ∀ j, Differentiable ℝ fun r => U r j := fun j =>
    (contDiff_pi.1 hU j).differentiable two_ne_zero
  have hdiv : spatialDiv (static U)
      = fun y => (fun q => ∑ j, partialDeriv j (fun r => U r j) q) (Fin.tail y) := by
    funext y
    exact Finset.sum_congr rfl fun j _ => partialDeriv_static_succ (hd j _) j
  have hlap : ∀ j : Fin 3, (partialDeriv j.succ fun y => static U y i)
      = fun y => partialDeriv j (fun r => U r i) (Fin.tail y) := fun j =>
    funext fun y => partialDeriv_static_succ (hd i _) j
  unfold navier spatialLaplacian
  rw [hdiv, partialDeriv_static_succ ((contDiff_div hU).differentiable one_ne_zero _)]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hlap, partialDeriv_static_succ]
  exact (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hU i)).differentiable one_ne_zero _

/-- Multiplying the equation of equilibrium by the displacement and integrating by parts: the
elastic energy of a compactly supported solution vanishes. -/
private theorem energy_eq_zero_of_navier {W : (Fin 3 → ℝ) → Fin 3 → ℝ} (hW : ContDiff ℝ 2 W)
    (hc : HasCompactSupport W) (heq : ∀ p i, navier lam mu W p i = 0) :
    (lam + mu) * (∫ p, (∑ j, partialDeriv j (fun r => W r j) p)
          * ∑ j, partialDeriv j (fun r => W r j) p)
      + mu * ∑ i, ∑ j, ∫ p, partialDeriv j (fun r => W r i) p
          * partialDeriv j (fun r => W r i) p = 0 := by
  set w : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i r => W r i with hw
  set D : (Fin 3 → ℝ) → ℝ := fun q => ∑ j, partialDeriv j (w j) q with hD
  have hw2 : ∀ i, ContDiff ℝ 2 (w i) := fun i => contDiff_pi.1 hW i
  have hw1 : ∀ i, ContDiff ℝ 1 (w i) := fun i => (hw2 i).of_le one_le_two
  have hwc : ∀ i, HasCompactSupport (w i) := fun i =>
    hc.comp_left (g := fun v : Fin 3 → ℝ => v i) rfl
  have hd1 : ∀ i j, ContDiff ℝ 1 (partialDeriv j (w i)) := fun i j =>
    contDiff_partialDeriv (hw2 i)
  have hD1 : ContDiff ℝ 1 D := contDiff_div hW
  have hDc : HasCompactSupport D := by
    have : D = fun q => partialDeriv 0 (w 0) q + partialDeriv 1 (w 1) q
        + partialDeriv 2 (w 2) q := funext fun q => Fin.sum_univ_three _
    rw [this]
    exact ((hasCompactSupport_partialDeriv (hwc 0)).add
      (hasCompactSupport_partialDeriv (hwc 1))).add (hasCompactSupport_partialDeriv (hwc 2))
  have hint : ∀ f g : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous g → HasCompactSupport g →
      Integrable fun p => f p * g p := fun _ _ hf hg hgs =>
    integrable_mul_of_hasCompactSupport hf hg hgs
  have hint1 : ∀ i, Integrable fun p => partialDeriv i D p * w i p := fun i =>
    hint _ _ (continuous_partialDeriv hD1) (hw1 i).continuous (hwc i)
  have hint2 : ∀ i j, Integrable fun p => partialDeriv j (partialDeriv j (w i)) p * w i p :=
    fun i j => hint _ _ (continuous_partialDeriv (hd1 i j)) (hw1 i).continuous (hwc i)
  have hintDi : ∀ i, Integrable fun p => partialDeriv i (w i) p * D p := fun i =>
    hint _ _ (continuous_partialDeriv (hw1 i)) hD1.continuous hDc
  have hintS : ∀ i j, Integrable fun p => partialDeriv j (w i) p * partialDeriv j (w i) p :=
    fun i j => hint _ _ (continuous_partialDeriv (hw1 i)) (continuous_partialDeriv (hw1 i))
      (hasCompactSupport_partialDeriv (hwc i))
  -- integration by parts in the two terms of the equation
  have h1 : ∀ i, ∫ p, partialDeriv i D p * w i p = -∫ p, partialDeriv i (w i) p * D p := by
    intro i
    have := integral_mul_partialDeriv (hw1 i) hD1 hDc i
    simp only [mul_comm (partialDeriv i D _)]
    linarith
  have h2 : ∀ i j, ∫ p, partialDeriv j (partialDeriv j (w i)) p * w i p
      = -∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p := by
    intro i j
    have := integral_mul_partialDeriv (hd1 i j) (hw1 i) (hwc i) j
    linarith
  have h0 : ∀ i, (lam + mu) * (∫ p, partialDeriv i (w i) p * D p)
      + mu * ∑ j, ∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p = 0 := by
    intro i
    have h3 : ∫ p, ((lam + mu) * (partialDeriv i D p * w i p)
        + mu * ∑ j, partialDeriv j (partialDeriv j (w i)) p * w i p) = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
      have h4 : (lam + mu) * partialDeriv i D p
          + mu * ∑ j, partialDeriv j (partialDeriv j (w i)) p = 0 := heq p i
      simp only [Pi.zero_apply, ← Finset.sum_mul]
      linear_combination (w i p) * h4
    rw [integral_add ((hint1 i).const_mul _)
        ((integrable_finsetSum _ fun j _ => hint2 i j).const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ => hint2 i j, h1] at h3
    simp only [h2, Finset.sum_neg_distrib] at h3
    linear_combination -h3
  have hDD : ∫ p, D p * D p = ∑ i, ∫ p, partialDeriv i (w i) p * D p := by
    rw [← integral_finsetSum _ fun i _ => hintDi i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [← Finset.sum_mul, hD]
  have h4 := Finset.sum_eq_zero (s := Finset.univ) fun i _ => h0 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hDD] at h4
  exact h4

private theorem eq_zero_of_navier (hmu : 0 < mu) (h : 0 ≤ lam + mu)
    {W : (Fin 3 → ℝ) → Fin 3 → ℝ} (hW : ContDiff ℝ 2 W) (hc : HasCompactSupport W)
    (heq : ∀ p i, navier lam mu W p i = 0) : W = 0 := by
  set w : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i r => W r i with hw
  set D : (Fin 3 → ℝ) → ℝ := fun q => ∑ j, partialDeriv j (w j) q with hD
  have hw2 : ∀ i, ContDiff ℝ 2 (w i) := fun i => contDiff_pi.1 hW i
  have hw1 : ∀ i, ContDiff ℝ 1 (w i) := fun i => (hw2 i).of_le one_le_two
  have hwc : ∀ i, HasCompactSupport (w i) := fun i =>
    hc.comp_left (g := fun v : Fin 3 → ℝ => v i) rfl
  have hint : ∀ f g : (Fin 3 → ℝ) → ℝ, Continuous f → Continuous g → HasCompactSupport g →
      Integrable fun p => f p * g p := fun _ _ hf hg hgs =>
    integrable_mul_of_hasCompactSupport hf hg hgs
  have hintS : ∀ i j, Integrable fun p => partialDeriv j (w i) p * partialDeriv j (w i) p :=
    fun i j => hint _ _ (continuous_partialDeriv (hw1 i)) (continuous_partialDeriv (hw1 i))
      (hasCompactSupport_partialDeriv (hwc i))
  -- the elastic energy vanishes
  have henergy : (lam + mu) * (∫ p, D p * D p)
      + mu * ∑ i, ∑ j, ∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p = 0 :=
    energy_eq_zero_of_navier hW hc heq
  have hnn : ∀ i j, 0 ≤ ∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p := fun i j =>
    integral_nonneg fun p => mul_self_nonneg _
  have hsum : ∑ i, ∑ j, ∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p = 0 := by
    have h5 : 0 ≤ (lam + mu) * (∫ p, D p * D p) :=
      mul_nonneg h (integral_nonneg fun p => mul_self_nonneg _)
    have h6 : 0 ≤ ∑ i, ∑ j, ∫ p, partialDeriv j (w i) p * partialDeriv j (w i) p :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
    refine le_antisymm (le_of_not_gt fun h7 => ?_) h6
    linarith [mul_pos hmu h7]
  have hzero : ∀ i j p, partialDeriv j (w i) p = 0 := by
    intro i j
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => hnn i j).1 hsum i (Finset.mem_univ _)
    have h8 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 h7 j (Finset.mem_univ _)
    have hcont : Continuous fun p => partialDeriv j (w i) p * partialDeriv j (w i) p :=
      (continuous_partialDeriv (hw1 i)).mul (continuous_partialDeriv (hw1 i))
    have h9 := (hcont.ae_eq_iff_eq volume continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun p => mul_self_nonneg _) (hintS i j)).1 h8)
    exact fun p => mul_self_eq_zero.1 (congrFun h9 p)
  funext p i
  -- a compactly supported function with vanishing derivative is zero
  have hconst : ∀ q r, w i q = w i r := by
    refine is_const_of_fderiv_eq_zero ((hw1 i).differentiable one_ne_zero) fun q => ?_
    refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    exact hzero i j q
  obtain ⟨q, hq⟩ : ∃ q, q ∉ tsupport (w i) := by
    by_contra hall
    push Not at hall
    have : IsCompact (Set.univ : Set (Fin 3 → ℝ)) := by
      have h10 : tsupport (w i) = Set.univ := Set.eq_univ_of_forall hall
      exact h10 ▸ hwc i
    exact noncompact_univ (Fin 3 → ℝ) this
  exact (hconst p q).trans (image_eq_zero_of_notMem_tsupport hq)

/-- **Uniqueness**: two static solutions of the equations of elasticity with the same body force
that agree outside a bounded region are equal. -/
theorem eq_of_solvesNavierCauchy_of_hasCompactSupport (hmu : 0 < mu) (h : 0 ≤ lam + mu)
    (hU : SolvesNavierCauchy ρ lam mu b (static U))
    (hV : SolvesNavierCauchy ρ lam mu b (static V)) (hc : HasCompactSupport (U - V)) :
    U = V := by
  have hU2 := contDiff_of_static hU.contDiff
  have hV2 := contDiff_of_static hV.contDiff
  refine sub_eq_zero.1 (eq_zero_of_navier hmu h (hU2.sub hV2) hc fun p i => ?_)
  set x : Event := Fin.cons 0 p with hx
  have hp : Fin.tail x = p := by simp [hx]
  have hlin : navier lam mu (U - V) p i = navier lam mu U p i - navier lam mu V p i := by
    have hd : ∀ (F : (Fin 3 → ℝ) → Fin 3 → ℝ), ContDiff ℝ 2 F → ∀ j,
        Differentiable ℝ (fun r => F r j) ∧
          ∀ k, Differentiable ℝ (partialDeriv k fun r => F r j) := fun F hF j =>
      ⟨(contDiff_pi.1 hF j).differentiable two_ne_zero,
        fun k => (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hF j)).differentiable one_ne_zero⟩
    have h1 : ∀ j k, partialDeriv k (fun r => (U - V) r j)
        = fun q => partialDeriv k (fun r => U r j) q - partialDeriv k (fun r => V r j) q := by
      intro j k
      funext q
      exact partialDeriv_sub ((hd U hU2 j).1 q) ((hd V hV2 j).1 q)
    have h2 : (fun q => ∑ j, partialDeriv j (fun r => (U - V) r j) q)
        = fun q => (∑ j, partialDeriv j (fun r => U r j) q)
          - ∑ j, partialDeriv j (fun r => V r j) q := by
      funext q
      simp only [h1, Finset.sum_sub_distrib]
    unfold navier
    rw [h2, partialDeriv_sub ((contDiff_div hU2).differentiable one_ne_zero p)
      ((contDiff_div hV2).differentiable one_ne_zero p)]
    have h3 : ∀ j, partialDeriv j (partialDeriv j fun r => (U - V) r i) p
        = partialDeriv j (partialDeriv j fun r => U r i) p
          - partialDeriv j (partialDeriv j fun r => V r i) p := by
      intro j
      rw [h1]
      exact partialDeriv_sub ((hd U hU2 i).2 j p) ((hd V hV2 i).2 j p)
    simp only [h3, Finset.sum_sub_distrib]
    ring
  have eU := hU.eq x i
  have eV := hV.eq x i
  rw [partialDeriv_zero_static, mul_zero, navier_static hU2, hp] at eU
  rw [partialDeriv_zero_static, mul_zero, navier_static hV2, hp] at eV
  rw [hlin]
  linear_combination eV - eU

end PhysicsMath.Elasticity.Statics
