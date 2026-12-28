module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import PhysicsMath.Mathematics.FlowDerivative

/-!
# The equation of variation of a flow

For an autonomous or time-dependent flow of a Lipschitz field with a continuous derivative, the
derivative of the flow map with respect to the initial point solves the linearized equation
`∂_t DZ_t = Db(Z_t) ∘ DZ_t`. Pure analysis; no physical assumption is used.

## Main results
- `IsFlow.hasDerivAt_fderiv`
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {b Z : ℝ → P → P} {b' : ℝ → P → P →L[ℝ] P} {Λ : ℝ≥0}

/-- **The equation of variation**: `d/dt DZ_t = Db(Z_t z) ∘ DZ_t`. -/
theorem IsFlow.hasDerivAt_fderiv (h : IsFlow b Z) (hb : ∀ t, LipschitzWith Λ (b t))
    (hbc : Continuous fun p : ℝ × P => b p.1 p.2)
    (hd : ∀ t z, HasFDerivAt (b t) (b' t z) z) (hb' : Continuous fun p : ℝ × P => b' p.1 p.2)
    (t : ℝ) (z : P) :
    HasDerivAt (fun s => fderiv ℝ (Z s) z) ((b' t (Z t z)).comp (fderiv ℝ (Z t) z)) t := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  set A : ℝ → P →L[ℝ] P := fun s => b' s (Z s z) with hA
  have hAc : Continuous A := hb'.comp (continuous_id.prodMk (h.continuous_time z))
  have hAn : ∀ s, ‖A s‖ ≤ Λ := fun s => (hd s _).le_of_lipschitz (hb s)
  obtain ⟨W, hW0, hW⟩ := exists_linearized_solution hAc hAn
  -- the derivative in the direction `k` solves the linearized equation
  have key : ∀ k s, fderiv ℝ (Z s) z k = W s k := by
    intro k
    set u : ℝ → P := fun s => fderiv ℝ (Z s) z k with hu
    set q : ℝ → ℝ → P := fun ε s => ε⁻¹ • (Z s (z + ε • k) - Z s z) with hq
    have hlim : ∀ s, Tendsto (fun ε => q ε s) (𝓝[≠] 0) (𝓝 (u s)) := fun s =>
      ((h.differentiable hb hd hb' s z).hasFDerivAt.hasLineDerivAt k).tendsto_slope_zero
    set g : ℝ → ℝ → P := fun ε r =>
      ε⁻¹ • (b r (Z r (z + ε • k)) - b r (Z r z)) with hg
    have hgc : ∀ ε, Continuous (g ε) := fun ε =>
      ((hbc.comp (continuous_id.prodMk (h.continuous_time _))).sub
        (hbc.comp (continuous_id.prodMk (h.continuous_time _)))).const_smul _
    have hglim : ∀ r, Tendsto (fun ε => g ε r) (𝓝[≠] 0) (𝓝 (A r (u r))) := by
      intro r
      have h1 : HasDerivAt (fun ε : ℝ => Z r (z + ε • k)) (u r) 0 := by
        have := (h.differentiable hb hd hb' r z).hasFDerivAt.hasLineDerivAt k
        exact this
      have h2 := (hd r (Z r (z + (0 : ℝ) • k))).comp_hasDerivAt (0 : ℝ) h1
      rw [zero_smul, add_zero] at h2
      have := h2.tendsto_slope_zero
      simpa only [Function.comp_apply, zero_add, zero_smul, add_zero] using this
    have hbound : ∀ ε r, ‖g ε r‖ ≤ Λ * (Real.exp (Λ * |r|) * ‖k‖) := by
      intro ε r
      rcases eq_or_ne ε 0 with rfl | hε
      · simp only [hg, inv_zero, zero_smul, norm_zero]
        positivity
      have h1 := (hb r).norm_sub_le (Z r (z + ε • k)) (Z r z)
      have h2 := h.norm_sub_le hb r (z + ε • k) z
      rw [add_sub_cancel_left, norm_smul] at h2
      rw [hg]
      dsimp only
      rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hε)]
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 Λ.coe_nonneg).trans_eq ?_)
      ring
    have hbc' : ∀ s : ℝ, IntervalIntegrable
        (fun r => (Λ : ℝ) * (Real.exp (Λ * |r|) * ‖k‖)) volume 0 s := fun s =>
      (by fun_prop : Continuous fun r : ℝ => (Λ : ℝ) * (Real.exp (Λ * |r|) * ‖k‖))
        |>.intervalIntegrable _ _
    -- the integral equation for the difference quotient
    have hint : ∀ ε ≠ (0 : ℝ), ∀ s, q ε s = k + ∫ r in (0 : ℝ)..s, g ε r := by
      intro ε hε s
      have hF : ∀ w s, ∫ r in (0 : ℝ)..s, b r (Z r w) = Z s w - w := by
        intro w s
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Z r w)
          (fun r _ => h.hasDerivAt w r)
          ((hbc.comp (continuous_id.prodMk (h.continuous_time w))).intervalIntegrable _ _),
          h.zero]
      have hi : ∀ w, IntervalIntegrable (fun r => b r (Z r w)) volume 0 s := fun w =>
        (hbc.comp (continuous_id.prodMk (h.continuous_time w))).intervalIntegrable _ _
      rw [hg, intervalIntegral.integral_smul, intervalIntegral.integral_sub (hi _) (hi _), hF, hF,
        hq]
      dsimp only
      have e : Z s (z + ε • k) - (z + ε • k) - (Z s z - z)
          = (Z s (z + ε • k) - Z s z) - ε • k := by abel
      rw [e, smul_sub ε⁻¹ _ (ε • k), inv_smul_smul₀ hε, add_sub_cancel]
    have hueq : ∀ s, u s = k + ∫ r in (0 : ℝ)..s, A r (u r) := by
      intro s
      have h1 : Tendsto (fun ε => ∫ r in (0 : ℝ)..s, g ε r) (𝓝[≠] 0)
          (𝓝 (∫ r in (0 : ℝ)..s, A r (u r))) :=
        intervalIntegral.tendsto_integral_filter_of_dominated_convergence _
          (Eventually.of_forall fun ε => (hgc ε).aestronglyMeasurable)
          (Eventually.of_forall fun ε => ae_of_all _ fun r _ => hbound ε r) (hbc' s)
          (ae_of_all _ fun r _ => hglim r)
      refine tendsto_nhds_unique (hlim s) ((h1.const_add k).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with ε hε using (hint ε hε s).symm
    -- the integrand is measurable and bounded, so `u` is continuous, then differentiable
    have hAum : AEStronglyMeasurable (fun r => A r (u r)) volume :=
      aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
        (fun ε => (hgc ε).aestronglyMeasurable) (ae_of_all _ hglim)
    have hAui : ∀ x y : ℝ, IntervalIntegrable (fun r => A r (u r)) volume x y := by
      intro x y
      have hc : Continuous fun r : ℝ => (Λ : ℝ) * (Real.exp (Λ * |r|) * ‖k‖) := by fun_prop
      refine (hc.intervalIntegrable x y).mono_fun' hAum.restrict (ae_of_all _ fun r => ?_)
      exact le_of_tendsto (hglim r).norm (Eventually.of_forall fun ε => hbound ε r)
    have huc : Continuous u := by
      rw [funext hueq]
      exact continuous_const.add (intervalIntegral.continuous_primitive hAui 0)
    have hud : ∀ s, HasDerivAt u (A s (u s)) s := by
      intro s
      have hc : Continuous fun r => A r (u r) := hAc.clm_apply huc
      exact (((hc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add k).congr_of_eventuallyEq
        (Eventually.of_forall hueq)
    have hu0 : u 0 = k := by
      rw [hueq 0, intervalIntegral.integral_same, add_zero]
    have hWk : ∀ s, HasDerivAt (fun s => W s k) (A s (W s k)) s := by
      intro s
      have := (hW s).clm_apply (hasDerivAt_const s k)
      rwa [map_zero, add_zero] at this
    have huniq : u = fun s => W s k :=
      ODE_solution_unique_univ (v := fun s x => A s x) (s := fun _ => Set.univ) (t₀ := 0)
        (fun s => (ContinuousLinearMap.lipschitzWith_of_opNorm_le (hAn s)).lipschitzOnWith)
        (fun s => ⟨hud s, trivial⟩) (fun s => ⟨hWk s, trivial⟩) (by simp [hu0, hW0])
    exact fun s => congrFun huniq s
  have hfW : (fun s => fderiv ℝ (Z s) z) = W :=
    funext fun s => ContinuousLinearMap.ext fun k => key k s
  rw [hfW, show fderiv ℝ (Z t) z = W t from congrFun hfW t]
  exact hW t

end PhysicsMath.Mathematics
