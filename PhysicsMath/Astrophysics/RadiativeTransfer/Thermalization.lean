module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import PhysicsMath.Astrophysics.RadiativeTransfer.Smoothing

/-!
# The `√ε` law

A half space of constant temperature whose matter scatters and absorbs: of the light that
interacts, the fraction `1 - ε` is scattered, equally in all directions, and the fraction `ε` is
absorbed and replaced by the thermal radiation `B` of the matter. So the source function is
`S = (1 - ε) ΛS + ε B`, with `0 < ε ≤ 1` and a constant `B ≥ 0`.

There is exactly one bounded continuous solution. It lies between `ε B` and `B`, tends to `B` in
the depth, and at the surface it is exactly **`S(0) = √ε B`**: a scattering atmosphere is darker
than a black body, although its temperature is the same everywhere. The proof uses Rybicki's
quadratic integral: `S² - (1 - ε) G` does not depend on the depth.

## Physical assumptions
- The equation of transfer in a plane atmosphere, isotropic coherent scattering and a constant
  temperature are inputs that describe the system.

## Main definitions
- `IsScatteringSource ε B S`

## Main results
- `exists_isScatteringSource`, `IsScatteringSource.eqOn`
- `IsScatteringSource.le_apply`, `IsScatteringSource.apply_le`, `IsScatteringSource.tendsto`
- `IsScatteringSource.apply_zero`: `S(0) = √ε B`
- `IsScatteringSource.outward_lt`: the atmosphere is darker than a black body
- `tendsto_lambdaOp`

## References
- G. B. Rybicki, *Integrals of the transfer equation. I. Quadratic integrals for monochromatic,
  isotropic scattering*, Astrophys. J. 213, 165 (1977)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology Interval BoundedContinuousFunction NNReal

namespace PhysicsMath.Astrophysics.RadiativeTransfer

variable {S : ℝ → ℝ} {M ℓ μ ε B τ : ℝ}

/-! ### The limit in the depth -/

theorem tendsto_outward (h : SourceGrowth S M 0) (hl : Tendsto S atTop (𝓝 ℓ))
    (hμ : μ ∈ Ioc (0 : ℝ) 1) : Tendsto (fun τ => outward S τ μ) atTop (𝓝 ℓ) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := atTop) (F := fun τ s => S (τ + μ * s) * exp (-s)) (f := fun s => ℓ * exp (-s))
    (fun s => M * exp (-s))
    (Eventually.of_forall fun τ => ((h.continuous.comp (by fun_prop)).mul
      (by fun_prop : Continuous fun s : ℝ => exp (-s))).aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun τ hτ => (ae_restrict_mem measurableSet_Ioi).mono
      fun s (hs : 0 < s) => by
        rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        simpa using h.bound _ (add_nonneg hτ (mul_nonneg hμ.1.le hs.le)))
    (integrableOn_exp_neg'.const_mul M)
    (ae_of_all _ fun s => (hl.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).mul_const _)
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at key
  exact key

theorem tendsto_inward (h : SourceGrowth S M 0) (hl : Tendsto S atTop (𝓝 ℓ)) (hμ : 0 < μ) :
    Tendsto (fun τ => inward S τ μ) atTop (𝓝 ℓ) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
    (l := atTop) (F := fun τ => (Iic (τ / μ)).indicator fun s => S (τ - μ * s) * exp (-s))
    (f := fun s => ℓ * exp (-s)) (fun s => M * exp (-s))
    (Eventually.of_forall fun τ => (((h.continuous.comp (by fun_prop)).mul
      (by fun_prop : Continuous fun s : ℝ => exp (-s))).aestronglyMeasurable).indicator
        measurableSet_Iic)
    (Eventually.of_forall fun τ => (ae_restrict_mem measurableSet_Ioi).mono
      fun s (_ : 0 < s) => by
        refine (norm_indicator_eq_indicator_norm _ _).trans_le (indicator_le' (fun t ht => ?_)
          (fun _ _ => mul_nonneg h.a_nonneg (exp_pos _).le) s)
        have : 0 ≤ τ - μ * t := by
          have := (le_div_iff₀ hμ).1 ht
          linarith
        rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        simpa using h.bound _ this)
    (integrableOn_exp_neg'.const_mul M)
    (ae_of_all _ fun s => by
      have h1 : Tendsto (fun τ : ℝ => S (τ - μ * s) * exp (-s)) atTop (𝓝 (ℓ * exp (-s))) :=
        (hl.comp (tendsto_atTop_add_const_right _ _ tendsto_id)).mul_const _
      refine h1.congr' ((eventually_ge_atTop (μ * s)).mono fun τ hτ => ?_)
      dsimp only
      rw [indicator_of_mem]
      exact (le_div_iff₀' hμ).2 hτ)
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at key
  refine key.congr' ((eventually_ge_atTop 0).mono fun τ hτ => ?_)
  dsimp only
  rw [inward, intervalIntegral.integral_of_le (div_nonneg hτ hμ.le),
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]

/-- If `S → ℓ` in the depth, then `ΛS → ℓ`. -/
theorem tendsto_lambdaOp (h : SourceGrowth S M 0) (hl : Tendsto S atTop (𝓝 ℓ)) :
    Tendsto (lambdaOp S) atTop (𝓝 ℓ) := by
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (l := atTop) (f := fun _ => ℓ + ℓ)
    (F := fun τ μ => outward S τ μ + inward S τ μ) (fun _ => M + M)
    ((eventually_ge_atTop 0).mono fun τ hτ => ((intervalIntegrable_outward h hτ).add
      (intervalIntegrable_inward h hτ)).aestronglyMeasurable_restrict_uIoc)
    ((eventually_ge_atTop 0).mono fun τ hτ => ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact (norm_add_le _ _).trans (add_le_add (abs_outward_le_of_bounded h hτ hμ)
        (abs_inward_le_of_bounded h hτ hμ.1)))
    intervalIntegrable_const
    (ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact (tendsto_outward h hl hμ).add (tendsto_inward h hl hμ.1))
  have h2 := key.div_const 2
  rw [intervalIntegral.integral_const, sub_zero, one_smul, add_self_div_two] at h2
  exact h2

theorem tendsto_rybicki (h : SourceGrowth S M 0) (hl : Tendsto S atTop (𝓝 ℓ)) :
    Tendsto (rybicki S) atTop (𝓝 (ℓ * ℓ)) := by
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1) (l := atTop) (f := fun _ => ℓ * ℓ)
    (F := fun τ μ => outward S τ μ * inward S τ μ) (fun _ => M * M)
    ((eventually_ge_atTop 0).mono fun τ hτ => by
      rw [uIoc_of_le zero_le_one]
      exact (((continuousOn_outward h hτ).mono Ioc_subset_Icc_self).mul
        (continuousOn_inward h.continuous τ)).aestronglyMeasurable measurableSet_Ioc)
    ((eventually_ge_atTop 0).mono fun τ hτ => ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      rw [norm_mul]
      exact mul_le_mul (abs_outward_le_of_bounded h hτ hμ)
        (abs_inward_le_of_bounded h hτ hμ.1) (norm_nonneg _) h.a_nonneg)
    intervalIntegrable_const
    (ae_of_all _ fun μ hμ => by
      rw [uIoc_of_le zero_le_one] at hμ
      exact (tendsto_outward h hl hμ).mul (tendsto_inward h hl hμ.1))
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at key
  exact key

/-! ### The source function of a scattering atmosphere -/

/-- A bounded continuous source function of a half space that scatters the fraction `1 - ε` of the
light and emits the thermal radiation `B` in proportion `ε`: `S = (1 - ε) ΛS + ε B`. -/
structure IsScatteringSource (ε B : ℝ) (S : ℝ → ℝ) : Prop where
  continuous : Continuous S
  bounded : ∃ M : ℝ, ∀ τ, 0 ≤ τ → |S τ| ≤ M
  eq : ∀ τ, 0 ≤ τ → S τ = (1 - ε) * lambdaOp S τ + ε * B

theorem sourceGrowth_bcf (f : ℝ →ᵇ ℝ) : SourceGrowth f ‖f‖ 0 :=
  ⟨f.continuous, fun t _ => by
    rw [zero_mul, add_zero, ← Real.norm_eq_abs]
    exact f.norm_coe_le_norm t⟩

/-- The map `S ↦ (1 - ε) ΛS + ε B` on the bounded continuous functions. -/
private noncomputable def scatteringMap (ε B : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun τ => (1 - ε) * lambdaOp f (max τ 0) + ε * B)
    ((continuous_const.mul ((isHolderHalf_lambdaOp (sourceGrowth_bcf f)).continuousOn.comp_continuous
      (by fun_prop) fun _ => le_max_right _ _)).add continuous_const)
    (|1 - ε| * ‖f‖ + |ε * B|) fun τ => by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_lambdaOp_le (sourceGrowth_bcf f) (le_max_right _ _)) (abs_nonneg _)

private theorem contracting_scatteringMap (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContractingWith (1 - ε).toNNReal (scatteringMap ε B) := by
  have h1 : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  refine ⟨Real.toNNReal_lt_one.2 (by linarith), LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [Real.coe_toNNReal _ h1]
  refine (BoundedContinuousFunction.dist_le (mul_nonneg h1 dist_nonneg)).2 fun τ => ?_
  have hsub : SourceGrowth (fun t => f t - g t) (dist f g) 0 :=
    ⟨f.continuous.sub g.continuous, fun t _ => by
      rw [zero_mul, add_zero, ← Real.dist_eq]
      exact f.dist_coe_le_dist t⟩
  have h2 := abs_lambdaOp_le hsub (le_max_right τ 0)
  rw [lambdaOp_sub (sourceGrowth_bcf f) (sourceGrowth_bcf g) (le_max_right τ 0)] at h2
  change dist ((1 - ε) * lambdaOp f (max τ 0) + ε * B)
    ((1 - ε) * lambdaOp g (max τ 0) + ε * B) ≤ _
  rw [dist_add_right, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left h2 h1

/-- **Existence** of the source function, by contraction. -/
theorem exists_isScatteringSource (hε : 0 < ε) (hε1 : ε ≤ 1) (B : ℝ) :
    ∃ S, IsScatteringSource ε B S := by
  have hc := contracting_scatteringMap (B := B) hε hε1
  set f := ContractingWith.fixedPoint _ hc with hf
  refine ⟨f, f.continuous, ⟨‖f‖, fun τ _ => f.norm_coe_le_norm τ⟩, fun τ hτ => ?_⟩
  have h := DFunLike.congr_fun hc.fixedPoint_isFixedPt τ
  rw [← hf] at h
  change (1 - ε) * lambdaOp f (max τ 0) + ε * B = f τ at h
  rw [max_eq_left hτ] at h
  exact h.symm

namespace IsScatteringSource

theorem sourceGrowth (h : IsScatteringSource ε B S) : ∃ M, SourceGrowth S M 0 := by
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨M, h.continuous, fun t ht => by simpa using hM t ht⟩

/-- **Uniqueness**: two bounded continuous solutions agree. -/
theorem eqOn {T : ℝ → ℝ} (hS : IsScatteringSource ε B S) (hT : IsScatteringSource ε B T)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : EqOn S T (Ici 0) := by
  have key : ∀ U : ℝ → ℝ, IsScatteringSource ε B U →
      ∃ f : ℝ →ᵇ ℝ, scatteringMap ε B f = f ∧ EqOn f U (Ici 0) := by
    intro U hU
    obtain ⟨M, hM⟩ := hU.sourceGrowth
    let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun τ => U (max τ 0))
      (hU.continuous.comp (by fun_prop)) M fun τ => by
        simpa using hM.bound _ (le_max_right τ 0)
    have hf : EqOn f U (Ici 0) := fun τ (hτ : 0 ≤ τ) => by
      change U (max τ 0) = U τ
      rw [max_eq_left hτ]
    refine ⟨f, DFunLike.ext _ _ fun τ => ?_, hf⟩
    have h0 := le_max_right τ 0
    have hΛ : lambdaOp f (max τ 0) = lambdaOp U (max τ 0) := by
      have h1 := lambdaOp_mono (sourceGrowth_bcf f) hM h0 fun t ht => (hf ht).le
      have h2 := lambdaOp_mono hM (sourceGrowth_bcf f) h0 fun t ht => (hf ht).ge
      exact le_antisymm h1 h2
    change (1 - ε) * lambdaOp f (max τ 0) + ε * B = U (max τ 0)
    rw [hΛ, ← hU.eq _ h0]
  obtain ⟨f, hf, hfS⟩ := key S hS
  obtain ⟨g, hg, hgT⟩ := key T hT
  have e := (contracting_scatteringMap (B := B) hε hε1).fixedPoint_unique' hf hg
  exact fun τ hτ => by rw [← hfS hτ, ← hgT hτ, e]

/-- The equation for the deficit `u = B - S`: `u = (1 - ε)(B E₂/2 + Λu)`. -/
private theorem deficit (h : IsScatteringSource ε B S) (hM : SourceGrowth S M 0) (hτ : 0 ≤ τ) :
    B - S τ = (1 - ε) * (B * integralExpE 2 τ / 2 + lambdaOp (fun t => B - S t) τ) := by
  rw [lambdaOp_sub (sourceGrowth_const B) hM hτ, lambdaOp_const B hτ, h.eq τ hτ]
  ring

private theorem deficit_bounds (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : 0 ≤ B) : ∀ τ, 0 ≤ τ → 0 ≤ B - S τ ∧ B - S τ ≤ (1 - ε) * B := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have hu : SourceGrowth (fun t => B - S t) (|B| + M) (0 + 0) := (sourceGrowth_const B).sub hM
  have h1 : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  have hne : ((fun t => B - S t) '' Ici 0).Nonempty := ⟨_, 0, self_mem_Ici, rfl⟩
  have habs : ∀ t, 0 ≤ t → |B - S t| ≤ |B| + M := fun t ht => by simpa using hu.bound t ht
  have hbb : BddBelow ((fun t => B - S t) '' Ici 0) :=
    ⟨-(|B| + M), forall_mem_image.2 fun t ht => neg_le_of_abs_le (habs t ht)⟩
  have hba : BddAbove ((fun t => B - S t) '' Ici 0) :=
    ⟨|B| + M, forall_mem_image.2 fun t ht => le_of_abs_le (habs t ht)⟩
  set m := sInf ((fun t => B - S t) '' Ici 0) with hm
  set K := sSup ((fun t => B - S t) '' Ici 0) with hK
  have hE : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ integralExpE 2 τ ∧ integralExpE 2 τ ≤ 1 := fun τ hτ =>
    ⟨integralExpE_nonneg _ _, integralExpE_two_le_one hτ⟩
  have hlow : ∀ τ, 0 ≤ τ → (1 - ε) * min m 0 ≤ B - S τ := by
    intro τ hτ
    have hmono := lambdaOp_mono (sourceGrowth_const m) hu hτ fun t ht =>
      csInf_le hbb (mem_image_of_mem _ (mem_Ici.2 ht))
    rw [lambdaOp_const m hτ] at hmono
    rw [h.deficit hM hτ]
    refine mul_le_mul_of_nonneg_left ?_ h1
    obtain ⟨e0, e1⟩ := hE τ hτ
    have := min_le_left m 0
    have := min_le_right m 0
    nlinarith [mul_nonneg hB e0]
  have hm0 : 0 ≤ m := by
    have h2 : (1 - ε) * min m 0 ≤ m := le_csInf hne (forall_mem_image.2 fun t ht => hlow t ht)
    by_contra hm0
    rw [not_le] at hm0
    rw [min_eq_left hm0.le] at h2
    nlinarith [mul_neg_of_pos_of_neg hε hm0]
  have hupp : ∀ τ, 0 ≤ τ → B - S τ ≤ (1 - ε) * max K B := by
    intro τ hτ
    have hmono := lambdaOp_mono hu (sourceGrowth_const K) hτ fun t ht =>
      le_csSup hba (mem_image_of_mem _ (mem_Ici.2 ht))
    rw [lambdaOp_const K hτ] at hmono
    rw [h.deficit hM hτ]
    refine mul_le_mul_of_nonneg_left ?_ h1
    obtain ⟨e0, e1⟩ := hE τ hτ
    have := le_max_left K B
    have := le_max_right K B
    nlinarith
  have hKB : K ≤ B := by
    have h2 : K ≤ (1 - ε) * max K B := csSup_le hne (forall_mem_image.2 fun t ht => hupp t ht)
    by_contra hKB
    rw [not_le] at hKB
    rw [max_eq_left hKB.le] at h2
    nlinarith [mul_pos hε (hB.trans_lt hKB)]
  intro τ hτ
  refine ⟨hm0.trans (csInf_le hbb (mem_image_of_mem _ (mem_Ici.2 hτ))), ?_⟩
  have := hupp τ hτ
  rwa [max_eq_right hKB] at this

theorem apply_le (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) : S τ ≤ B := by
  linarith [(h.deficit_bounds hε hε1 hB τ hτ).1]

theorem le_apply (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    (hτ : 0 ≤ τ) : ε * B ≤ S τ := by
  linarith [(h.deficit_bounds hε hε1 hB τ hτ).2]

/-- **In the depth the radiation is that of a black body**: `S → B`. -/
theorem tendsto (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B) :
    Tendsto S atTop (𝓝 B) := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have h1 : 0 ≤ 1 - ε := sub_nonneg.2 hε1
  have hb := h.deficit_bounds hε hε1 hB
  have hu : SourceGrowth (fun t => B - S t) (|B| + M) (0 + 0) := (sourceGrowth_const B).sub hM
  have key : ∀ n : ℕ, ∀ η > 0, ∀ᶠ τ in atTop, B - S τ ≤ (1 - ε) ^ n * B + η := by
    intro n
    induction n with
    | zero =>
      intro η hη
      refine (eventually_ge_atTop 0).mono fun τ hτ => ?_
      rw [pow_zero, one_mul]
      have := (hb τ hτ).2
      nlinarith [mul_nonneg hε.le hB]
    | succ n ih =>
      intro η hη
      set K := (1 - ε) ^ n * B + η / 2 with hKdef
      have hK0 : 0 ≤ K := add_nonneg (mul_nonneg (pow_nonneg h1 n) hB) (half_pos hη).le
      set v : ℝ → ℝ := fun t => max (B - S t - K) 0 with hv
      have hvg : SourceGrowth v (|B| + M) 0 := by
        refine ⟨((continuous_const.sub h.continuous).sub continuous_const).max continuous_const,
          fun t ht => ?_⟩
        rw [zero_mul, add_zero, hv]
        dsimp only
        rw [abs_of_nonneg (le_max_right _ _)]
        have h2 : B - S t ≤ |B| + M := le_of_abs_le (by simpa using hu.bound t ht)
        exact max_le (by linarith) (add_nonneg (abs_nonneg _) hM.a_nonneg)
      have hv0 : Tendsto v atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ((ih _ (half_pos hη)).mono fun τ hτ => ?_)
        exact (max_eq_right (by linarith)).symm
      have h3 : Tendsto (fun τ => B * integralExpE 2 τ / 2 + lambdaOp v τ) atTop (𝓝 0) := by
        simpa using (((tendsto_integralExpE_atTop 2).const_mul B).div_const 2).add
          (tendsto_lambdaOp hvg hv0)
      filter_upwards [h3.eventually_le_const (half_pos hη), eventually_ge_atTop 0] with τ h4 hτ
      have hmono := lambdaOp_mono hu ((sourceGrowth_const K).add hvg) hτ fun t _ => by
        have := le_max_left (B - S t - K) 0
        simp only [hv]
        linarith
      rw [lambdaOp_add (sourceGrowth_const K) hvg hτ, lambdaOp_const K hτ] at hmono
      rw [h.deficit hM hτ]
      have h5 : K * (1 - integralExpE 2 τ / 2) ≤ K :=
        mul_le_of_le_one_right hK0 (by linarith [integralExpE_nonneg 2 τ])
      refine (mul_le_mul_of_nonneg_left (show _ ≤ K + η / 2 by linarith) h1).trans ?_
      rw [pow_succ, hKdef]
      nlinarith [mul_nonneg hε.le hη.le]
  have hpow : Filter.Tendsto (fun n : ℕ => (1 - ε) ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1 (by linarith)).mul_const B
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hd : 0 < B - a := sub_pos.2 ha
    obtain ⟨n, hn⟩ := (hpow.eventually_lt_const (half_pos hd)).exists
    exact (key n _ (half_pos hd)).mono fun τ hτ => by linarith
  · exact (eventually_ge_atTop 0).mono fun τ hτ => (h.apply_le hε hε1 hB hτ).trans_lt ha

/-- **The `√ε` law**: at the surface the source function is `√ε B`. -/
theorem apply_zero (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B) :
    S 0 = √ε * B := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have hC : IsHolderHalf S ((1 - ε) * (4 * M)) := fun x y hx hy => by
    rw [h.eq x hx, h.eq y hy, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hε1), mul_assoc (1 - ε)]
    exact mul_le_mul_of_nonneg_left (abs_lambdaOp_sub_le hM hx hy) (sub_nonneg.2 hε1)
  set Q : ℝ → ℝ := fun τ => S τ ^ 2 - (1 - ε) * rybicki S τ with hQ
  have hd : ∀ τ, 0 < τ → HasDerivAt Q 0 τ := by
    intro τ hτ
    have hS : HasDerivAt S ((1 - ε) * lambdaDeriv S τ) τ :=
      (((hasDerivAt_lambdaOp hM hC hτ).const_mul (1 - ε)).add_const (ε * B)).congr_of_eventuallyEq
        ((eventually_gt_nhds hτ).mono fun t ht => h.eq t ht.le)
    refine ((hS.pow 2).sub ((hasDerivAt_rybicki hM hC hτ).const_mul (1 - ε))).congr_deriv ?_
    push_cast
    ring
  have hc : ContinuousOn Q (Ici 0) :=
    (h.continuous.continuousOn.pow 2).sub (continuousOn_const.mul (continuousOn_rybicki hM))
  have hconst : ∀ τ, 0 < τ → Q τ = Q 0 := by
    intro τ hτ
    have h1 : ∀ x ∈ Ioo 0 τ, Q τ = Q x := fun x hx => by
      exact constant_of_has_deriv_right_zero (a := x) (b := τ)
        (hc.mono fun t ht => hx.1.le.trans ht.1)
        (fun t ht => (hd t (hx.1.trans_le ht.1)).hasDerivWithinAt) τ ⟨hx.2.le, le_rfl⟩
    have h2 : Tendsto Q (𝓝[Ioo 0 τ] 0) (𝓝 (Q 0)) :=
      (hc 0 self_mem_Ici).mono_left (nhdsWithin_mono _ fun t ht => ht.1.le)
    have : (𝓝[Ioo 0 τ] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot hτ
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono h1)) h2
  have hlim : Tendsto Q atTop (𝓝 (B ^ 2 - (1 - ε) * (B * B))) :=
    ((h.tendsto hε hε1 hB).pow 2).sub
      ((tendsto_rybicki hM (h.tendsto hε hε1 hB)).const_mul (1 - ε))
  have h0 : Q 0 = B ^ 2 - (1 - ε) * (B * B) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun τ hτ => (hconst τ hτ).symm)) hlim
  have h1 : S 0 ^ 2 = (√ε * B) ^ 2 := by
    simp only [hQ, rybicki_zero, mul_zero, sub_zero] at h0
    rw [h0, mul_pow, sq_sqrt hε.le]
    ring
  have h2 : 0 ≤ S 0 := (mul_nonneg hε.le hB).trans (h.le_apply hε hε1 hB le_rfl)
  exact (sq_eq_sq₀ h2 (mul_nonneg (sqrt_nonneg _) hB)).1 h1

/-- **A scattering atmosphere is darker than a black body** of the same temperature: for `ε < 1`
and `B > 0` less than `B` leaves the surface, in every direction. -/
theorem outward_lt (h : IsScatteringSource ε B S) (hε : 0 < ε) (hε1 : ε < 1) (hB : 0 < B)
    (hμ : μ ∈ Ioc (0 : ℝ) 1) : outward S 0 μ < B := by
  obtain ⟨M, hM⟩ := h.sourceGrowth
  have hi := integrableOn_outward hM le_rfl (Ioc_subset_Icc_self hμ)
  have hib : IntegrableOn (fun s : ℝ => B * exp (-s)) (Ioi 0) := integrableOn_exp_neg'.const_mul B
  have hS0 : S 0 < B := by
    rw [h.apply_zero hε hε1.le hB.le]
    refine mul_lt_of_lt_one_left hB ?_
    rw [sqrt_lt' one_pos, one_pow]
    exact hε1
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ B * exp (-s) - S (0 + μ * s) * exp (-s) := fun s hs => by
    rw [← sub_mul]
    exact mul_nonneg (sub_nonneg.2 (h.apply_le hε hε1.le hB.le
      (by rw [zero_add]; exact mul_nonneg hμ.1.le (le_of_lt hs)))) (exp_pos _).le
  have hpos : 0 < ∫ s in Ioi (0 : ℝ), (B * exp (-s) - S (0 + μ * s) * exp (-s)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono hnn) (hib.sub hi)]
    have hc : Continuous fun s => S (0 + μ * s) := h.continuous.comp (by fun_prop)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), S (0 + μ * s) < B :=
      (hc.tendsto 0).eventually_lt_const (by simpa using hS0)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hsub : Ioo 0 δ ⊆ Function.support (fun s => B * exp (-s) - S (0 + μ * s) * exp (-s))
        ∩ Ioi 0 := fun s hs => by
      refine ⟨?_, hs.1⟩
      rw [Function.mem_support, ← sub_mul]
      refine (mul_pos (sub_pos.2 (hball ?_)) (exp_pos _)).ne'
      rw [Real.dist_0_eq_abs, abs_of_pos hs.1]
      exact hs.2
    exact lt_of_lt_of_le (by simpa using hδ) (measure_mono hsub)
  rw [integral_sub hib hi, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one, sub_pos] at hpos
  exact hpos

end IsScatteringSource

end PhysicsMath.Astrophysics.RadiativeTransfer
