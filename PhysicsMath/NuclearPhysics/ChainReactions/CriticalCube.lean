module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.Wirtinger

/-!
# The critical size of a cube of fissile material

Neutrons that diffuse and multiply, `∂ₜn = D Δn + α n`, in a cube of side `L` with `n = 0` on its
surface. **For `L < π √(3D/α)` every solution tends to zero in the mean square, for
`L > π √(3D/α)` there are solutions that grow.** The critical cube has a larger volume than the
critical ball.

## Physical assumptions
- **Input that describes a model**: neutrons of one energy that diffuse with the constant `D` and
  multiply at the constant net rate `α`, and are lost at the surface.

## Main definitions
- `IsCubeNeutronDiffusion D α L n`, `cubeMode D α L`

## Main results
- `IsCubeNeutronDiffusion.integral_sq_le`, `IsCubeNeutronDiffusion.tendsto_zero`
- `isCubeNeutronDiffusion_cubeMode`, `exists_growing_cube_solution`
- `volume_critical_ball_lt_cube`

## Not covered
As for the ball in `CriticalSize.lean`.

## References
- R. Peierls, *Critical conditions in neutron multiplication*, Proc. Camb. Phil. Soc. **35**, 610
  (1939), doi 10.1017/S030500410002137X
-/

@[expose] public section

open MeasureTheory Set Real Filter Topology PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.NuclearPhysics

variable {D α L : ℝ} {n : ℝ → (Fin 3 → ℝ) → ℝ}

/-- The cube of side `L`. -/
def reactorCube (L : ℝ) : Set (Fin 3 → ℝ) := Icc 0 fun _ => L

/-- A density of neutrons in the cube of side `L`: `C²`, obeying `∂ₜn = D Δn + α n` inside for
`t ≥ 0` and vanishing on the faces. -/
structure IsCubeNeutronDiffusion (D α L : ℝ) (n : ℝ → (Fin 3 → ℝ) → ℝ) : Prop where
  /-- Regularity. -/
  smooth : ContDiff ℝ 2 (Function.uncurry n)
  /-- Diffusion and multiplication. -/
  equation : ∀ t, 0 ≤ t → ∀ x, (∀ i, x i ∈ Ioo 0 L) →
    deriv (fun s => n s x) t = D * laplacian (n t) x + α * n t x
  /-- No neutrons on the surface. -/
  surface : ∀ t, 0 ≤ t → ∀ x ∈ reactorCube L, ∀ i, x i = 0 ∨ x i = L → n t x = 0

/-- The lowest mode `e^{(α - 3Dπ²/L²)t} Π sin(π x_i/L)`. -/
noncomputable def cubeMode (D α L : ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  exp ((α - D * (3 * (π / L) ^ 2)) * t) * ∏ i, sin (π / L * x i)

/-- **The lowest mode** solves the problem. -/
theorem isCubeNeutronDiffusion_cubeMode (hL : L ≠ 0) :
    IsCubeNeutronDiffusion D α L (cubeMode D α L) := by
  set q := π / L with hq
  have hmode : cubeMode D α L = fun t x => exp ((α - D * (3 * q ^ 2)) * t)
      * ∏ i, sin (q * x i) := rfl
  have hqL : q * L = π := by rw [hq]; field_simp
  refine ⟨?_, fun t _ x _ => ?_, fun t _ x _ i hi => ?_⟩
  · rw [hmode]
    unfold Function.uncurry
    fun_prop
  · set c := α - D * (3 * q ^ 2) with hc
    have h1 : deriv (fun s => cubeMode D α L s x) t = c * cubeMode D α L t x := by
      have h := (((hasDerivAt_id t).const_mul c).exp).mul_const (∏ i, sin (q * x i))
      refine HasDerivAt.deriv (h.congr_deriv ?_)
      simp only [hmode, id, mul_one]
      ring
    have hs : ContDiff ℝ 2 (cubeMode D α L t) := by
      rw [hmode]
      dsimp only
      fun_prop
    have h2 : ∀ i, partialDeriv i (partialDeriv i (cubeMode D α L t)) x
        = -(q ^ 2) * cubeMode D α L t x := by
      intro i
      have hline : ∀ (f : (Fin 3 → ℝ) → ℝ), Differentiable ℝ f → ∀ y,
          HasDerivAt (fun s => f (Function.update y i s)) (partialDeriv i f y) (y i) := by
        intro f hf y
        have h := (hf (Function.update y i (y i))).hasFDerivAt.comp_hasDerivAt (y i)
          (hasDerivAt_update y i (y i))
        rwa [Function.update_eq_self] at h
      set P := ∏ j ∈ Finset.univ.erase i, sin (q * x j) with hP
      have hprod : ∀ s, ∏ j, sin (q * Function.update x i s j) = sin (q * s) * P := by
        intro s
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have e1 : (fun s => partialDeriv i (cubeMode D α L t) (Function.update x i s))
          = fun s => exp (c * t) * (cos (q * s) * q * P) := by
        funext s
        have h := hline _ (hs.differentiable two_ne_zero) (Function.update x i s)
        rw [Function.update_self] at h
        simp only [Function.update_idem] at h
        refine h.unique ?_
        have e : (fun r => cubeMode D α L t (Function.update x i r))
            = fun r => exp (c * t) * (sin (q * r) * P) := by
          funext r
          simp only [hmode, hprod]
        rw [e]
        refine (((((hasDerivAt_id s).const_mul q).sin).mul_const P).const_mul _).congr_deriv ?_
        simp only [id, mul_one]
      have h := hline _ ((contDiff_partialDeriv (i := i) (n := 1) hs).differentiable
        one_ne_zero) x
      rw [e1] at h
      refine h.unique ?_
      have h3 := ((((((hasDerivAt_id (x i)).const_mul q).cos).mul_const q).mul_const P).const_mul
        (exp (c * t)))
      refine h3.congr_deriv ?_
      have e : cubeMode D α L t x = exp (c * t) * (sin (q * x i) * P) := by
        rw [← hprod, Function.update_eq_self]
        simp only [hmode]
      rw [e]
      simp only [id, mul_one]
      ring
    rw [h1, laplacian]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc]
    push_cast
    ring
  · have h0 : sin (q * x i) = 0 := by
      rcases hi with h | h
      · rw [h, mul_zero, sin_zero]
      · rw [h, hqL, sin_pi]
    simp only [hmode]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]

/-- Fubini along the coordinate `i`. -/
private theorem integral_reactorCube_eq (i : Fin 3) {F : (Fin 3 → ℝ) → ℝ} (hF : Continuous F) :
    ∫ x in reactorCube L, F x
      = ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => L), ∫ s in Icc (0 : ℝ) L, F (i.insertNth s y) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm ⁻¹' reactorCube L
      = Icc (0 : ℝ) L ×ˢ Icc (0 : Fin 2 → ℝ) fun _ => L := by
    ext p
    exact Fin.insertNth_mem_Icc
  have hcont : Continuous fun p : ℝ × (Fin 2 → ℝ) => F (i.insertNth p.1 p.2) :=
    hF.comp (Continuous.finInsertNth i continuous_fst continuous_snd)
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F, hpre,
    Measure.volume_eq_prod, ← setIntegral_prod_swap]
  refine (setIntegral_prod _ ?_).trans rfl
  exact (hcont.comp continuous_swap).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

namespace IsCubeNeutronDiffusion

variable (h : IsCubeNeutronDiffusion D α L n)

include h

private theorem contDiff_slice (t : ℝ) : ContDiff ℝ 2 (n t) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

/-- **Poincaré's inequality** in one direction: `∫ n ∂ᵢ²n ≤ -(π/L)² ∫ n²`. -/
private theorem integral_mul_partialDeriv_le (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    ∫ x in reactorCube L, n t x * partialDeriv i (partialDeriv i (n t)) x
      ≤ -(π / L) ^ 2 * ∫ x in reactorCube L, n t x ^ 2 := by
  have hs := h.contDiff_slice t
  have h1 : ContDiff ℝ 1 (partialDeriv i (n t)) := contDiff_partialDeriv (n := 1) hs
  have hc0 : Continuous (n t) := hs.continuous
  have hc1 : Continuous (partialDeriv i (n t)) := h1.continuous
  have hc2 : Continuous (partialDeriv i (partialDeriv i (n t))) := continuous_partialDeriv h1
  have hF : Continuous fun x => n t x * partialDeriv i (partialDeriv i (n t)) x := hc0.mul hc2
  have hG : Continuous fun x => -(π / L) ^ 2 * n t x ^ 2 := continuous_const.mul (hc0.pow 2)
  rw [← integral_const_mul, integral_reactorCube_eq i hF, integral_reactorCube_eq i hG]
  have hint : ∀ G : (Fin 3 → ℝ) → ℝ, Continuous G → IntegrableOn
      (fun y => ∫ s in Icc (0 : ℝ) L, G (i.insertNth s y)) (Icc (0 : Fin 2 → ℝ) fun _ => L) := by
    intro G hG
    have hc : Continuous fun p : (Fin 2 → ℝ) × ℝ => G (i.insertNth p.2 p.1) :=
      hG.comp (Continuous.finInsertNth i continuous_snd continuous_fst)
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y s => G (i.insertNth s y)) (μ := volume) hc 0 L
    simp only [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc] at h
    exact h.continuousOn.integrableOn_compact isCompact_Icc
  refine setIntegral_mono_on (hint _ hF) (hint _ hG) measurableSet_Icc fun y hy => ?_
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  have hd : ∀ (f : (Fin 3 → ℝ) → ℝ), ContDiff ℝ 1 f → ∀ s,
      HasDerivAt (fun s => f (i.insertNth s y)) (partialDeriv i f (i.insertNth s y)) s := by
    intro f hf s
    have e : (fun s : ℝ => (i.insertNth s y : Fin 3 → ℝ))
        = Function.update (i.insertNth 0 y : Fin 3 → ℝ) i := by
      funext r
      rw [Fin.update_insertNth]
    have h2 := hasDerivAt_update (i.insertNth 0 y : Fin 3 → ℝ) i s
    rw [← e] at h2
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h2
  have hφ : ContDiff ℝ 1 fun s : ℝ => n t (i.insertNth s y) := by
    have e : (fun s : ℝ => (i.insertNth s y : Fin 3 → ℝ))
        = Function.update (i.insertNth 0 y : Fin 3 → ℝ) i := by
      funext r
      rw [Fin.update_insertNth]
    have h2 : ContDiff ℝ 1 fun s : ℝ => (i.insertNth s y : Fin 3 → ℝ) := by
      rw [e]
      exact contDiff_update 1 _ i
    exact (hs.of_le one_le_two).comp h2
  have h0 : ∀ a : ℝ, a = 0 ∨ a = L → n t (i.insertNth a y) = 0 := by
    intro a ha
    refine h.surface t ht _ (Fin.insertNth_mem_Icc.2 ⟨?_, hy⟩) i
      (by rwa [Fin.insertNth_apply_same])
    rcases ha with rfl | rfl
    exacts [⟨le_rfl, hL.le⟩, ⟨hL.le, le_rfl⟩]
  have hins : Continuous fun s : ℝ => (i.insertNth s y : Fin 3 → ℝ) :=
    Continuous.finInsertNth i continuous_id continuous_const
  have w := wirtinger hφ hL (h0 0 (Or.inl rfl)) (h0 L (Or.inr rfl))
  have e : deriv (fun s : ℝ => n t (i.insertNth s y))
      = fun s => partialDeriv i (n t) (i.insertNth s y) :=
    funext fun s => (hd _ (hs.of_le one_le_two) s).deriv
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
    (fun s _ => hd _ (hs.of_le one_le_two) s) (fun s _ => hd _ h1 s)
    ((hc1.comp hins).intervalIntegrable _ _) ((hc2.comp hins).intervalIntegrable _ _)
  rw [h0 0 (Or.inl rfl), h0 L (Or.inr rfl), zero_mul, zero_mul, sub_zero, zero_sub] at parts
  rw [parts, intervalIntegral.integral_const_mul]
  rw [e] at w
  simp only [← sq]
  linarith

private theorem hasDerivAt_energy (t : ℝ) :
    HasDerivAt (fun s => ∫ x in reactorCube L, n s x ^ 2)
      (∫ x in reactorCube L, 2 * n t x * fderiv ℝ (Function.uncurry n) (t, x) (1, 0)) t := by
  set F' : ℝ → (Fin 3 → ℝ) → ℝ := fun s x =>
    2 * n s x * fderiv ℝ (Function.uncurry n) (s, x) (1, 0) with hF'
  have hF'c : Continuous (Function.uncurry F') :=
    (continuous_const.mul h.smooth.continuous).mul
      ((h.smooth.continuous_fderiv two_ne_zero).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_Icc (a := (0 : Fin 3 → ℝ)) (b := fun _ => L))).exists_bound_of_continuousOn
    hF'c.continuousOn
  have hfin : volume (reactorCube L) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (reactorCube L)) := isFiniteMeasure_restrict.2 hfin
  have hsq : ∀ s, Continuous fun x => n s x ^ 2 := fun s => (h.contDiff_slice s).continuous.pow 2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (reactorCube L)) (F := fun s x => n s x ^ 2) (F' := F') (x₀ := t)
    (bound := fun _ => M) (s := Ioo (t - 1) (t + 1))
    (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t))
    (Eventually.of_forall fun s => (hsq s).aestronglyMeasurable)
    ((hsq t).continuousOn.integrableOn_compact isCompact_Icc)
    (hF'c.comp (Continuous.prodMk_right t)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx s hs =>
      hM (s, x) ⟨Ioo_subset_Icc_self hs, hx⟩))
    (integrable_const _)
    (ae_of_all _ fun x s _ => by
      have hd : HasDerivAt (fun r => n r x)
          (fderiv ℝ (Function.uncurry n) (s, x) (1, 0)) s :=
        (h.smooth.differentiable two_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt
          (f := fun r => (r, x)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
      refine (hd.pow 2).congr_deriv ?_
      simp only [hF']
      push_cast
      ring)).2

private theorem deriv_energy_le (hD : 0 ≤ D) (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in reactorCube L, 2 * n t x * fderiv ℝ (Function.uncurry n) (t, x) (1, 0))
      ≤ 2 * (α - D * (3 * (π / L) ^ 2)) * ∫ x in reactorCube L, n t x ^ 2 := by
  have hs := h.contDiff_slice t
  have hc0 : Continuous (n t) := hs.continuous
  have hc2 : ∀ i, Continuous (partialDeriv i (partialDeriv i (n t))) := fun i =>
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hs)
  have int : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → IntegrableOn f (reactorCube L) := fun f hf =>
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have i1 : ∀ i, IntegrableOn (fun x => n t x * partialDeriv i (partialDeriv i (n t)) x)
      (reactorCube L) := fun i => int _ (hc0.mul (hc2 i))
  have i2 : IntegrableOn (fun x => n t x ^ 2) (reactorCube L) := int _ (hc0.pow 2)
  have hsum : IntegrableOn (fun x => ∑ i, n t x * partialDeriv i (partialDeriv i (n t)) x)
      (reactorCube L) := integrable_finsetSum _ fun i _ => i1 i
  have hinside : ∀ᵐ x ∂volume.restrict (reactorCube L), ∀ i, x i ∈ Ioo 0 L := by
    have e : volume.restrict (reactorCube L)
        = volume.restrict (Set.pi univ fun _ : Fin 3 => Ioo (0 : ℝ) L) :=
      (Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc).symm
    rw [e]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
      with x hx i using hx i (mem_univ i)
  have e : ∫ x in reactorCube L, 2 * n t x * fderiv ℝ (Function.uncurry n) (t, x) (1, 0)
      = 2 * D * (∑ i, ∫ x in reactorCube L, n t x * partialDeriv i (partialDeriv i (n t)) x)
        + 2 * α * ∫ x in reactorCube L, n t x ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hsum.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hinside] with x hx
    have hd : HasDerivAt (fun r => n r x) (fderiv ℝ (Function.uncurry n) (t, x) (1, 0)) t :=
      (h.smooth.differentiable two_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt
        (f := fun r => (r, x)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    rw [← hd.deriv, h.equation t ht x hx, laplacian, ← Finset.mul_sum]
    ring
  have key := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    h.integral_mul_partialDeriv_le hL ht i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  rw [e]
  have := mul_le_mul_of_nonneg_left key hD
  push_cast at this
  linarith

/-- The square integral is bounded by the slowest mode. -/
theorem integral_sq_le (hD : 0 ≤ D) (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in reactorCube L, n t x ^ 2
      ≤ (∫ x in reactorCube L, n 0 x ^ 2) * exp (2 * (α - D * (3 * (π / L) ^ 2)) * t) := by
  have hc : Continuous fun s => ∫ x in reactorCube L, n s x ^ 2 :=
    continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_energy s).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => ∫ x in reactorCube L, n s x ^ 2)
    (f' := fun s => ∫ x in reactorCube L, 2 * n s x * fderiv ℝ (Function.uncurry n) (s, x) (1, 0))
    (δ := ∫ x in reactorCube L, n 0 x ^ 2) (K := 2 * (α - D * (3 * (π / L) ^ 2))) (ε := 0)
    (a := 0) (b := t) hc.continuousOn
    (fun x _ r hr => (h.hasDerivAt_energy x).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
    (fun x hx => by
      rw [add_zero]
      exact h.deriv_energy_le hD hL hx.1) t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0, sub_zero] at key

/-- **Below the critical side** `π √(3D/α)` every solution dies out in the mean square. -/
theorem tendsto_zero (hD : 0 < D) (hL : 0 < L) (hcrit : L < π * √(3 * D / α)) :
    Tendsto (fun t => ∫ x in reactorCube L, n t x ^ 2) atTop (𝓝 0) := by
  have hα : 0 < α := (div_pos_iff_of_pos_left (by positivity)).1
    (Real.sqrt_pos.1 (pos_of_mul_pos_right (hL.trans hcrit) pi_pos.le))
  have hneg : α - D * (3 * (π / L) ^ 2) < 0 := by
    have h1 : (L / π) ^ 2 < 3 * D / α := by
      have h2 : L / π < √(3 * D / α) := by
        rwa [div_lt_iff₀ pi_pos, mul_comm]
      exact (lt_sqrt (div_nonneg hL.le pi_pos.le)).1 h2
    have e : D * (3 * (π / L) ^ 2) = 3 * D * π ^ 2 / L ^ 2 := by ring
    rw [sub_neg, e, lt_div_iff₀ (pow_pos hL 2)]
    rw [div_pow, div_lt_div_iff₀ (pow_pos pi_pos 2) hα] at h1
    linarith
  have hexp : Tendsto (fun t => (∫ x in reactorCube L, n 0 x ^ 2)
      * exp (2 * (α - D * (3 * (π / L) ^ 2)) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => exp (2 * (α - D * (3 * (π / L) ^ 2)) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (by linarith : 2 * (α - D * (3 * (π / L) ^ 2)) < 0))
    simpa using h1.const_mul (∫ x in reactorCube L, n 0 x ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ hexp
  · exact integral_nonneg fun _ => sq_nonneg _
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact h.integral_sq_le hD.le hL ht

end IsCubeNeutronDiffusion

/-- **Above the critical side there are solutions that grow**: the lowest mode. -/
theorem exists_growing_cube_solution (hα : 0 < α) (hL : 0 < L)
    (hcrit : π * √(3 * D / α) < L) :
    ∃ n, IsCubeNeutronDiffusion D α L n ∧
      Tendsto (fun t => ∫ x in reactorCube L, n t x ^ 2) atTop atTop := by
  have hpos : 0 < α - D * (3 * (π / L) ^ 2) := by
    have h1 : 3 * D / α < (L / π) ^ 2 := by
      have h2 : √(3 * D / α) < L / π := by rwa [lt_div_iff₀ pi_pos, mul_comm]
      exact (sqrt_lt' (div_pos hL pi_pos)).1 h2
    have e : D * (3 * (π / L) ^ 2) = 3 * D * π ^ 2 / L ^ 2 := by ring
    rw [sub_pos, e, div_lt_iff₀ (pow_pos hL 2)]
    rw [div_pow, div_lt_div_iff₀ hα (pow_pos pi_pos 2)] at h1
    linarith
  have h := isCubeNeutronDiffusion_cubeMode (D := D) (α := α) hL.ne'
  refine ⟨_, h, ?_⟩
  set E0 := ∫ x in reactorCube L, cubeMode D α L 0 x ^ 2 with hE0
  have hc : Continuous fun x => cubeMode D α L 0 x ^ 2 :=
    (h.contDiff_slice 0).continuous.pow 2
  have h0 : 0 < E0 := by
    have hmid : (fun _ => L / 2 : Fin 3 → ℝ) ∈ interior (reactorCube L) := by
      rw [reactorCube, ← pi_univ_Icc, interior_pi_set finite_univ]
      intro i _
      dsimp only
      rw [interior_Icc]
      exact ⟨half_pos hL, half_lt_self hL⟩
    have hne : cubeMode D α L 0 (fun _ => L / 2) ^ 2 ≠ 0 := by
      have e : π / L * (L / 2) = π / 2 := by field_simp
      simp [cubeMode, e]
    rw [hE0]
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hc.continuousOn.integrableOn_compact (by exact isCompact_Icc))).2 ?_
    refine lt_of_lt_of_le ((hc.isOpen_support.inter isOpen_interior).measure_pos volume
      ⟨_, hne, hmid⟩) (measure_mono (inter_subset_inter_right _ interior_subset))
  have e : ∀ t, ∫ x in reactorCube L, cubeMode D α L t x ^ 2
      = E0 * exp (2 * (α - D * (3 * (π / L) ^ 2)) * t) := by
    intro t
    rw [hE0, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [cubeMode, mul_zero, exp_zero, one_mul, mul_pow, ← exp_natCast_mul]
    push_cast
    rw [mul_comm, mul_assoc 2]
  simp only [e]
  exact (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))).const_mul_atTop h0

/-- **The critical cube is larger than the critical ball.** -/
theorem volume_critical_ball_lt_cube (hD : 0 < D) (hα : 0 < α) :
    4 * π / 3 * (π * √(D / α)) ^ 3 < (π * √(3 * D / α)) ^ 3 := by
  have h1 : √(3 * D / α) = √3 * √(D / α) := by
    rw [mul_div_assoc, sqrt_mul (by norm_num)]
  have h3 : (5 : ℝ) < √3 ^ 3 := by
    have h : √3 ^ 3 = 3 * √3 := by rw [pow_succ, sq_sqrt (by norm_num)]
    have h' : (17 / 10 : ℝ) < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
    rw [h]
    linarith
  have hs : 0 < √(D / α) := sqrt_pos.2 (div_pos hD hα)
  have h4 : 4 * π / 3 < √3 ^ 3 := by
    have := pi_lt_d2
    linarith
  have e : (π * √(3 * D / α)) ^ 3 = √3 ^ 3 * (π * √(D / α)) ^ 3 := by
    rw [h1]
    ring
  rw [e]
  exact mul_lt_mul_of_pos_right h4 (pow_pos (mul_pos pi_pos hs) 3)

end PhysicsMath.NuclearPhysics
