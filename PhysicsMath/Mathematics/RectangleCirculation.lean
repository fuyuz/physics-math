module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The circulation around a rectangle

For two functions `g₁`, `g₂` in the plane, the line integral of `g₁ dx + g₂ dy` around the boundary
of a rectangle is the integral of the curl `∂ₓg₂ - ∂ᵧg₁` over it (Green), and it vanishes for all
small rectangles exactly if the curl vanishes. Pure analysis; no physical assumption is used.

## Main results
- `rectangleCirculation_eq_integral`
- `rectangleCirculation_pos`, `rectangleCirculation_eq_zero`
- `exists_rectangleCirculation_ne_zero_iff`
-/

@[expose] public section

open Set MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g₁ g₂ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {a₁ b₁ a₂ b₂ : ℝ}

/-- The line integral of `g₁ dx + g₂ dy` around the rectangle `[a₁, b₁] × [a₂, b₂]`, in the
positive sense. -/
noncomputable def rectangleCirculation (g₁ g₂ : ℝ × ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  (∫ x in a₁..b₁, g₁ (x, a₂)) + (∫ y in a₂..b₂, g₂ (b₁, y))
    - (∫ x in a₁..b₁, g₁ (x, b₂)) - ∫ y in a₂..b₂, g₂ (a₁, y)

/-- The curl `∂ₓg₂ - ∂ᵧg₁`. -/
noncomputable def planeCurl (g₁ g₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ g₂ q (1, 0) - fderiv ℝ g₁ q (0, 1)

theorem continuousOn_planeCurl (hU : IsOpen U) (h₁ : ContDiffOn ℝ 1 g₁ U)
    (h₂ : ContDiffOn ℝ 1 g₂ U) : ContinuousOn (planeCurl g₁ g₂) U :=
  ((h₂.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).sub
    ((h₁.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)

/-- **Green's theorem on a rectangle**: the circulation is the integral of the curl. -/
theorem rectangleCirculation_eq_integral (hU : IsOpen U) (h₁ : ContDiffOn ℝ 1 g₁ U)
    (h₂ : ContDiffOn ℝ 1 g₂ U) (h : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, planeCurl g₁ g₂ (x, y) := by
  have hd : ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 g U → ∀ q ∈ U, HasFDerivAt g (fderiv ℝ g q) q :=
    fun g hg q hq =>
      ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  have hsub : Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) \ ∅ ⊆ U :=
    sdiff_subset.trans ((prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans h)
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    g₂ (fun q => -g₁ q) (fderiv ℝ g₂) (fun q => -fderiv ℝ g₁ q)
    a₁ a₂ b₁ b₂ ∅ countable_empty (h₂.continuousOn.mono h) (h₁.continuousOn.mono h).neg
    (fun q hq => hd g₂ h₂ q (hsub hq)) (fun q hq => (hd g₁ h₁ q (hsub hq)).neg)
    (((continuousOn_planeCurl hU h₁ h₂).congr fun q _ => by
      rw [planeCurl, _root_.neg_apply, ← sub_eq_add_neg]).mono h
        |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have e : (∫ x in a₁..b₁, ∫ y in a₂..b₂, planeCurl g₁ g₂ (x, y))
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂,
        fderiv ℝ g₂ (x, y) (1, 0) + (-fderiv ℝ g₁ (x, y)) (0, 1) := by
    simp only [planeCurl, _root_.neg_apply, ← sub_eq_add_neg]
  rw [e, key, rectangleCirculation]
  simp only [intervalIntegral.integral_neg]
  ring

/-- If the curl vanishes on a rectangle, so does the circulation around it. -/
theorem rectangleCirculation_eq_zero (hU : IsOpen U) (h₁ : ContDiffOn ℝ 1 g₁ U)
    (h₂ : ContDiffOn ℝ 1 g₂ U) (h : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U)
    (h0 : ∀ q ∈ uIcc a₁ b₁ ×ˢ uIcc a₂ b₂, planeCurl g₁ g₂ q = 0) :
    rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ = 0 := by
  rw [rectangleCirculation_eq_integral hU h₁ h₂ h]
  refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
  exact (intervalIntegral.integral_congr fun y hy => h0 (x, y) ⟨hx, hy⟩).trans
    intervalIntegral.integral_zero

/-- A positive curl on a rectangle gives a positive circulation around it. -/
theorem rectangleCirculation_pos (hU : IsOpen U) (h₁ : ContDiffOn ℝ 1 g₁ U)
    (h₂ : ContDiffOn ℝ 1 g₂ U) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (h : Icc a₁ b₁ ×ˢ Icc a₂ b₂ ⊆ U)
    (hpos : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 < planeCurl g₁ g₂ q) :
    0 < rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ := by
  have h' : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U := by rwa [uIcc_of_le hab₁.le, uIcc_of_le hab₂.le]
  have hc : ContinuousOn (planeCurl g₁ g₂) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    (continuousOn_planeCurl hU h₁ h₂).mono h
  -- continue the curl to a continuous function on the whole plane
  set c : ℝ × ℝ → ℝ × ℝ := fun p => (max a₁ (min p.1 b₁), max a₂ (min p.2 b₂)) with hcdef
  have hcmem : ∀ p, c p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ := fun p =>
    ⟨⟨le_max_left _ _, max_le hab₁.le (min_le_right _ _)⟩,
      ⟨le_max_left _ _, max_le hab₂.le (min_le_right _ _)⟩⟩
  set G : ℝ → ℝ → ℝ := fun x y => planeCurl g₁ g₂ (c (x, y)) with hG
  have hGc : Continuous (Function.uncurry G) :=
    hc.comp_continuous (by fun_prop) hcmem
  have e : (∫ x in a₁..b₁, ∫ y in a₂..b₂, planeCurl g₁ g₂ (x, y))
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, G x y := by
    refine intervalIntegral.integral_congr fun x hx => intervalIntegral.integral_congr
      fun y hy => ?_
    rw [uIcc_of_le hab₁.le] at hx
    rw [uIcc_of_le hab₂.le] at hy
    simp only [hG, hcdef, min_eq_left hx.2, max_eq_right hx.1, min_eq_left hy.2,
      max_eq_right hy.1]
  rw [rectangleCirculation_eq_integral hU h₁ h₂ h', e]
  have hin : ∀ x, 0 < ∫ y in a₂..b₂, G x y := fun x =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hGc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _)
      (fun y _ => hpos _ (hcmem _)) hab₂
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc a₂
      b₂).intervalIntegrable _ _) (fun x _ => hin x) hab₁

/-- The circulation is odd in `(g₁, g₂)`. -/
theorem rectangleCirculation_neg (g₁ g₂ : ℝ × ℝ → ℝ) (a₁ b₁ a₂ b₂ : ℝ) :
    rectangleCirculation (fun q => -g₁ q) (fun q => -g₂ q) a₁ b₁ a₂ b₂
      = -rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ := by
  simp only [rectangleCirculation, intervalIntegral.integral_neg]
  ring

/-- **The curl does not vanish everywhere exactly if there is a rectangle with a nonzero
circulation** around it. -/
theorem exists_rectangleCirculation_ne_zero_iff (hU : IsOpen U) (h₁ : ContDiffOn ℝ 1 g₁ U)
    (h₂ : ContDiffOn ℝ 1 g₂ U) :
    (∃ a₁ b₁ a₂ b₂, uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U
        ∧ rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ ≠ 0)
      ↔ ∃ q ∈ U, planeCurl g₁ g₂ q ≠ 0 := by
  constructor
  · rintro ⟨a₁, b₁, a₂, b₂, hsub, hne⟩
    by_contra h0
    push Not at h0
    exact hne (rectangleCirculation_eq_zero hU h₁ h₂ hsub fun q hq => h0 q (hsub hq))
  · rintro ⟨q, hq, hne⟩
    have key : ∀ g₁ g₂ : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 g₁ U → ContDiffOn ℝ 1 g₂ U →
        0 < planeCurl g₁ g₂ q → ∃ a₁ b₁ a₂ b₂, uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U
          ∧ 0 < rectangleCirculation g₁ g₂ a₁ b₁ a₂ b₂ := by
      intro g₁ g₂ h₁ h₂ h0
      have hev : ∀ᶠ p in 𝓝 q, p ∈ U ∧ 0 < planeCurl g₁ g₂ p :=
        (hU.eventually_mem hq).and
          (((continuousOn_planeCurl hU h₁ h₂).continuousAt
            (hU.mem_nhds hq)).eventually_const_lt h0)
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
      have hmem : ∀ p ∈ Icc (q.1 - ε) (q.1 + ε) ×ˢ Icc (q.2 - ε) (q.2 + ε),
          p ∈ U ∧ 0 < planeCurl g₁ g₂ p := fun p hp => by
        refine hball ?_
        rw [← closedBall_prod_same, mem_prod, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
        exact hp
      have l₁ : q.1 - ε < q.1 + ε := by linarith
      have l₂ : q.2 - ε < q.2 + ε := by linarith
      refine ⟨q.1 - ε, q.1 + ε, q.2 - ε, q.2 + ε, ?_,
        rectangleCirculation_pos hU h₁ h₂ l₁ l₂ (fun p hp => (hmem p hp).1)
          fun p hp => (hmem p hp).2⟩
      rw [uIcc_of_le l₁.le, uIcc_of_le l₂.le]
      exact fun p hp => (hmem p hp).1
    rcases hne.lt_or_gt with hlt | hgt
    · have hn : planeCurl (fun q => -g₁ q) (fun q => -g₂ q) q = -planeCurl g₁ g₂ q := by
        simp only [planeCurl, fderiv_fun_neg, _root_.neg_apply]
        ring
      obtain ⟨a₁, b₁, a₂, b₂, hsub, hpos⟩ := key _ _ h₁.neg h₂.neg (hn ▸ neg_pos.2 hlt)
      rw [rectangleCirculation_neg, neg_pos] at hpos
      exact ⟨a₁, b₁, a₂, b₂, hsub, hpos.ne⟩
    · obtain ⟨a₁, b₁, a₂, b₂, hsub, hpos⟩ := key _ _ h₁ h₂ hgt
      exact ⟨a₁, b₁, a₂, b₂, hsub, hpos.ne'⟩

end PhysicsMath.Mathematics
