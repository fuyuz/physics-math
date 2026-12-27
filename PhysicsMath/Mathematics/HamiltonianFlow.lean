module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.DrivenEquation

/-!
# The flow of `x' = v`, `v' = G(x)`: Liouville's theorem and conservation of energy

For a Lipschitz field `G : ℝ^d → ℝ^d` the flow of `x' = v`, `v' = G(x)` preserves the Lebesgue
measure of phase space. The field is only Lipschitz, so no Jacobian is computed: the flow is the
limit of the symplectic Euler scheme, each step of which is a composition of two shears. If moreover
`G = -∇U/m`, the energy `m |v|²/2 + U(x)` is conserved, so the flow also preserves the weight
`e^{-(m|v|²/2 + U)/T}`. Pure analysis; no physical assumption is used.

## Main results
- `integral_comp_hamiltonianFlow`: `∫ f(Φ_h z) dz = ∫ f(z) dz`
- `energy_hamiltonianFlow`: conservation of energy
- `exists_norm_hamiltonianFlow_sub_le`: the flow agrees with one Euler step up to `O(h²)`

## References
- E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, Springer (2006), Ch. VI
-/

@[expose] public section

open MeasureTheory Set Filter Metric intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {d : ℕ} {G : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0}

/-- The field `(x, v) ↦ (v, G x)`. -/
def hamiltonianDrift (G : (Fin d → ℝ) → Fin d → ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.2, G z.1)

/-- The flow of `x' = v`, `v' = G(x)`. -/
noncomputable def hamiltonianFlow (G : (Fin d → ℝ) → Fin d → ℝ) (h : ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  drivenSolution (hamiltonianDrift G) 0 z h

theorem exists_lipschitzWith_hamiltonianDrift (hG : LipschitzWith K G) :
    ∃ K', LipschitzWith K' (hamiltonianDrift G) :=
  ⟨_, LipschitzWith.prod_snd.prodMk (hG.comp LipschitzWith.prod_fst)⟩

theorem isDrivenSolution_hamiltonianFlow (hG : LipschitzWith K G)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    IsDrivenSolution (hamiltonianDrift G) 0 z (fun h => hamiltonianFlow G h z) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  exact isDrivenSolution_drivenSolution hK' continuous_const z

theorem continuous_hamiltonianFlow (hG : LipschitzWith K G) {h : ℝ} (hh : 0 ≤ h) :
    Continuous (hamiltonianFlow G h) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  refine (LipschitzWith.of_dist_le_mul (K := (Real.exp (K' * h)).toNNReal)
      fun z z' => ?_).continuous
  have := (isDrivenSolution_hamiltonianFlow hG z).norm_sub_le
    (isDrivenSolution_hamiltonianFlow hG z') hK' (T := h) (δ := 0) (fun s _ => by simp)
    ⟨hh, le_rfl⟩
  rw [add_zero, mul_comm] at this
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- For short times the flow agrees with one Euler step up to `O(h²)`. -/
theorem exists_norm_hamiltonianFlow_sub_le (hG : LipschitzWith K G) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ z : (Fin d → ℝ) × (Fin d → ℝ),
      ‖hamiltonianFlow G h z - z - h • hamiltonianDrift G z‖ ≤ C * h ^ 2 * (1 + ‖z‖) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  set B := ‖hamiltonianDrift G 0‖ + K' with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨K' * Real.exp K' * B, by positivity, fun h hh hh1 z => ?_⟩
  set b := hamiltonianDrift G with hb
  have hsol : IsDrivenSolution b 0 z (fun s => hamiltonianFlow G s z) :=
    isDrivenSolution_hamiltonianFlow hG z
  have hconst : IsDrivenSolution b (fun s => -(s • b z)) z (fun _ => z) := by
    refine ⟨continuousOn_const, fun t _ => ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, add_neg_cancel_right]
  have hbz : ‖b z‖ ≤ B * (1 + ‖z‖) := by
    have h1 := hK'.norm_sub_le z 0
    rw [sub_zero] at h1
    have h2 := norm_le_norm_add_norm_sub' (b z) (b 0)
    nlinarith [norm_nonneg z, norm_nonneg (b 0), K'.coe_nonneg,
      mul_nonneg (norm_nonneg (b 0)) (norm_nonneg z)]
  have hdist : ∀ s ∈ Icc 0 h, ‖hamiltonianFlow G s z - z‖ ≤ h * ‖b z‖ * Real.exp K' := by
    intro s hs
    have := hsol.norm_sub_le hconst hK' (T := h) (δ := h * ‖b z‖) (fun r hr => by
      rw [Pi.zero_apply, zero_sub, neg_neg, norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)) hs
    rw [sub_self, norm_zero, zero_add] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg hh (norm_nonneg _)))
    exact mul_le_of_le_one_right K'.coe_nonneg (hs.2.trans hh1)
  have heq : hamiltonianFlow G h z - z - h • b z
      = ∫ s in 0..h, (b (hamiltonianFlow G s z) - b z) := by
    rw [intervalIntegral.integral_sub (hsol.intervalIntegrable_comp hK' le_rfl hh)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    conv_lhs => rw [hsol.eq h hh]
    rw [Pi.zero_apply, add_zero, add_sub_cancel_left]
  rw [heq]
  have hbound : ∀ s ∈ uIoc 0 h, ‖b (hamiltonianFlow G s z) - b z‖
      ≤ K' * (h * ‖b z‖ * Real.exp K') := by
    intro s hs
    rw [uIoc_of_le hh] at hs
    exact (hK'.norm_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (hdist s ⟨hs.1.le, hs.2⟩) K'.coe_nonneg)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [sub_zero, abs_of_nonneg hh]
  calc K' * (h * ‖b z‖ * Real.exp K') * h = K' * Real.exp K' * h ^ 2 * ‖b z‖ := by ring
    _ ≤ K' * Real.exp K' * h ^ 2 * (B * (1 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left hbz (by positivity)
    _ = K' * Real.exp K' * B * h ^ 2 * (1 + ‖z‖) := by ring

/-! ### The symplectic Euler scheme -/

/-- One step of the symplectic Euler scheme, `x ↦ x + τ v`, then `v ↦ v + τ G(x)`. -/
def symplecticEuler (G : (Fin d → ℝ) → Fin d → ℝ) (τ : ℝ) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (z.1 + τ • z.2, z.2 + τ • G (z.1 + τ • z.2))

theorem measurePreserving_symplecticEuler (hG : Continuous G) (τ : ℝ) :
    MeasurePreserving (symplecticEuler G τ) volume volume := by
  have h1 : MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1, p.2 + τ • p.1)) volume volume := by
    rw [Measure.volume_eq_prod]
    refine (MeasurePreserving.id volume).skew_product (g := fun a b => b + τ • a)
      (by fun_prop) (ae_of_all _ fun a => ?_)
    exact map_add_right_eq_self volume (τ • a)
  have h2 : MeasurePreserving
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => (p.1, p.2 + τ • G p.1)) volume volume := by
    rw [Measure.volume_eq_prod]
    refine (MeasurePreserving.id volume).skew_product (g := fun a b => b + τ • G a)
      (by fun_prop) (ae_of_all _ fun a => ?_)
    exact map_add_right_eq_self volume (τ • G a)
  have hswap : MeasurePreserving (Prod.swap : (Fin d → ℝ) × (Fin d → ℝ) → _) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h := h2.comp ((hswap.comp h1).comp hswap)
  exact h

theorem measurePreserving_symplecticEuler_iterate (hG : Continuous G) (τ : ℝ) (N : ℕ) :
    MeasurePreserving (symplecticEuler G τ)^[N] volume volume :=
  (measurePreserving_symplecticEuler hG τ).iterate N

/-- One step of the scheme agrees with one Euler step up to `O(τ²)`. -/
theorem norm_symplecticEuler_sub_le (hG : LipschitzWith K G) {τ : ℝ} (hτ : 0 ≤ τ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    ‖symplecticEuler G τ z - z - τ • hamiltonianDrift G z‖ ≤ K * τ ^ 2 * (1 + ‖z‖) := by
  have heq : symplecticEuler G τ z - z - τ • hamiltonianDrift G z
      = (0, τ • (G (z.1 + τ • z.2) - G z.1)) := by
    refine Prod.ext ?_ ?_
    · simp [symplecticEuler, hamiltonianDrift]
    · simp [symplecticEuler, hamiltonianDrift, smul_sub]
  rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg hτ]
  have h1 := hG.norm_sub_le (z.1 + τ • z.2) z.1
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ] at h1
  have h2 : ‖z.2‖ ≤ 1 + ‖z‖ := (norm_snd_le z).trans (by linarith)
  calc τ * ‖G (z.1 + τ • z.2) - G z.1‖ ≤ τ * (K * (τ * (1 + ‖z‖))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hτ
        gcongr
    _ = K * τ ^ 2 * (1 + ‖z‖) := by ring

/-- The scheme converges to the flow. -/
theorem tendsto_symplecticEuler (hG : LipschitzWith K G) {h : ℝ} (hh : 0 ≤ h)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    Tendsto (fun N : ℕ => (symplecticEuler G (h / N))^[N] z) atTop
      (𝓝 (hamiltonianFlow G h z)) := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  refine tendsto_of_oneStepScheme (isDrivenSolution_hamiltonianFlow hG z) hK' hh rfl
    (G := fun N => symplecticEuler G (h / N)) (η := fun _ _ => 0)
    (z := fun N i => (symplecticEuler G (h / N))^[i] z) K.2 ?_ ?_ (fun _ => rfl) ?_
  · exact Eventually.of_forall fun N x =>
      norm_symplecticEuler_sub_le hG (div_nonneg hh N.cast_nonneg) x
  · intro ε hε
    refine Eventually.of_forall fun N i _ => ?_
    simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_nonneg hε.le (div_nonneg hh N.cast_nonneg)
  · intro N i _
    simp only [Function.iterate_succ_apply', add_zero]

/-- The steps of the scheme do not bring far points back: `|S z|` grows with `|z|`, uniformly in the
number of steps. -/
theorem exists_norm_le_of_iterate (hG : LipschitzWith K G) {h : ℝ} (hh : 0 ≤ h) (R : ℝ) :
    ∃ R', ∀ᶠ N : ℕ in atTop, ∀ z, ‖(symplecticEuler G (h / N))^[N] z‖ ≤ R → ‖z‖ ≤ R' := by
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  set C : ℝ := K + K' + ‖hamiltonianDrift G 0‖ with hC
  have hC0 : 0 ≤ C := by positivity
  set c := Real.exp (-(h * C)) / 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨(1 + R) / c, ?_⟩
  have hlim : Tendsto (fun N : ℕ => (1 + -(h * C) / N) ^ N) atTop (𝓝 (Real.exp (-(h * C)))) :=
    Real.tendsto_one_add_div_pow_exp _
  have hsmall : Tendsto (fun N : ℕ => h / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat h
  have hsmallC : Tendsto (fun N : ℕ => h / N * C) atTop (𝓝 0) := by
    simpa using hsmall.mul_const C
  filter_upwards [hlim.eventually_const_lt (show c < Real.exp (-(h * C)) by
      rw [hc]; linarith [Real.exp_pos (-(h * C))]),
    hsmall.eventually_le_const one_pos, hsmallC.eventually_le_const one_pos] with N hN hτ1 hτC z hz
  set τ := h / N with hτ
  have hτ0 : 0 ≤ τ := div_nonneg hh N.cast_nonneg
  have hstep : ∀ y, (1 - τ * C) * (1 + ‖y‖) ≤ 1 + ‖symplecticEuler G τ y‖ := by
    intro y
    have h1 := norm_symplecticEuler_sub_le hG hτ0 y
    have h2 : ‖hamiltonianDrift G y‖ ≤ ‖hamiltonianDrift G 0‖ + K' * ‖y‖ := by
      have := hK'.norm_sub_le y 0
      rw [sub_zero] at this
      linarith [norm_le_norm_add_norm_sub' (hamiltonianDrift G y) (hamiltonianDrift G 0)]
    have h3 : ‖symplecticEuler G τ y - y‖ ≤ τ * C * (1 + ‖y‖) := by
      have h4 : ‖τ • hamiltonianDrift G y‖ ≤ τ * (‖hamiltonianDrift G 0‖ + K' * ‖y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hτ0]
        exact mul_le_mul_of_nonneg_left h2 hτ0
      have h5 : K * τ ^ 2 * (1 + ‖y‖) ≤ τ * K * (1 + ‖y‖) := by
        have : τ ^ 2 ≤ τ := by
          rw [sq]
          exact mul_le_of_le_one_left hτ0 hτ1
        calc K * τ ^ 2 * (1 + ‖y‖) ≤ K * τ * (1 + ‖y‖) := by gcongr
          _ = τ * K * (1 + ‖y‖) := by ring
      have h6 : τ * (‖hamiltonianDrift G 0‖ + K' * ‖y‖)
          ≤ τ * ((‖hamiltonianDrift G 0‖ + K') * (1 + ‖y‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ hτ0
        nlinarith [norm_nonneg y, norm_nonneg (hamiltonianDrift G 0), K'.coe_nonneg,
          mul_nonneg (norm_nonneg (hamiltonianDrift G 0)) (norm_nonneg y)]
      have h7 := norm_le_norm_add_norm_sub' (symplecticEuler G τ y - y)
        (τ • hamiltonianDrift G y)
      rw [hC]
      nlinarith
    have h8 := norm_le_norm_add_norm_sub' y (symplecticEuler G τ y)
    rw [norm_sub_rev] at h8
    linarith
  have hq : 0 ≤ 1 - τ * C := by linarith
  have hiter : ∀ n, (1 - τ * C) ^ n * (1 + ‖z‖) ≤ 1 + ‖(symplecticEuler G τ)^[n] z‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hq).trans (hstep _)
  have hpow : (1 + -(h * C) / N) ^ N = (1 - τ * C) ^ N := by
    rw [hτ]
    ring
  rw [hpow] at hN
  have h1 : c * (1 + ‖z‖) ≤ 1 + R :=
    (mul_le_mul_of_nonneg_right hN.le (by positivity)).trans ((hiter N).trans (by linarith))
  rw [le_div_iff₀ hc0]
  nlinarith [norm_nonneg z]

/-- **Liouville's theorem** for a Lipschitz field: the flow preserves the Lebesgue measure of phase
space. -/
theorem integral_comp_hamiltonianFlow (hG : LipschitzWith K G) {h : ℝ} (hh : 0 ≤ h)
    {f : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ z, f (hamiltonianFlow G h z) = ∫ z, f z := by
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨R', hR'⟩ := exists_norm_le_of_iterate hG hh R
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlim : Tendsto (fun N : ℕ => ∫ z, f ((symplecticEuler G (h / N))^[N] z)) atTop
      (𝓝 (∫ z, f (hamiltonianFlow G h z))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (Set.indicator (closedBall 0 R') fun _ => M)
      (Eventually.of_forall fun N => (hf.measurable.comp
        (measurePreserving_symplecticEuler_iterate hG.continuous _ N).measurable
        ).aestronglyMeasurable) ?_ ?_
      (ae_of_all _ fun z => (hf.tendsto _).comp (tendsto_symplecticEuler hG hh z))
    · filter_upwards [hR'] with N hN
      refine ae_of_all _ fun z => ?_
      by_cases hz : f ((symplecticEuler G (h / N))^[N] z) = 0
      · rw [hz, norm_zero]
        exact indicator_nonneg (fun _ _ => hM0) _
      · have h1 := hR (subset_tsupport f hz)
        rw [mem_closedBall_zero_iff] at h1
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 (hN z h1))]
        exact hM _
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => ?_)
  have h := measurePreserving_symplecticEuler_iterate hG.continuous (h / N) N
  conv_lhs => rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hf.aestronglyMeasurable

/-! ### Conservation of energy -/

/-- **Conservation of energy**: for `G = -∇U/m` the energy `m |v|²/2 + U(x)` is constant along the
flow. -/
theorem energy_hamiltonianFlow (hG : LipschitzWith K G) {U : (Fin d → ℝ) → ℝ} {m : ℝ}
    (hm : m ≠ 0) (hU : ContDiff ℝ 1 U) (hGU : ∀ x i, G x i = -fderiv ℝ U x (Pi.single i 1) / m)
    {h : ℝ} (hh : 0 ≤ h) (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    m * (∑ i, (hamiltonianFlow G h z).2 i ^ 2) / 2 + U (hamiltonianFlow G h z).1
      = m * (∑ i, z.2 i ^ 2) / 2 + U z.1 := by
  set Y := fun s => hamiltonianFlow G s z with hY
  have hsol : IsDrivenSolution (hamiltonianDrift G) 0 z Y := isDrivenSolution_hamiltonianFlow hG z
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_hamiltonianDrift hG
  have hYc : ContinuousOn Y (Icc 0 h) := hsol.continuousOn.mono fun _ hs => hs.1
  -- the derivative of the solution
  have hderiv : ∀ t ∈ Ico 0 h, HasDerivWithinAt Y (hamiltonianDrift G (Y t)) (Ici t) t := by
    intro t ht
    have hc : ContinuousOn (fun s => hamiltonianDrift G (Y s)) (Ici 0) :=
      hK'.continuous.comp_continuousOn hsol.continuousOn
    have h1 := integral_hasDerivWithinAt_right (hsol.intervalIntegrable_comp hK' le_rfl ht.1)
      (s := Ici t) (t := Ioi t)
      ((hc.mono (Ioi_subset_Ici_self.trans
        (Ici_subset_Ici.2 ht.1))).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi t)
      ((hc t ht.1).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.2 ht.1)))
    refine (h1.const_add z).congr (fun s hs => ?_) ?_
    · rw [hsol.eq s (ht.1.trans hs), Pi.zero_apply, add_zero]
    · rw [hsol.eq t ht.1, Pi.zero_apply, add_zero]
  set H : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun w => m * (∑ i, w.2 i ^ 2) / 2 + U w.1 with hH
  have hHc : Continuous H := by
    have := hU.continuous
    fun_prop
  have hconst := constant_of_has_deriv_right_zero (f := fun s => H (Y s)) (a := 0) (b := h)
    (hHc.comp_continuousOn hYc) fun t ht => by
      have h1 := hderiv t ht
      have hx : HasDerivWithinAt (fun s => (Y s).1) (Y t).2 (Ici t) t :=
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h1
      have hv : HasDerivWithinAt (fun s => (Y s).2) (G (Y t).1) (Ici t) t :=
        (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h1
      have hvi := fun i => (hasDerivWithinAt_pi.1 hv i).pow 2
      have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => hvi i
      have hUd := (hU.differentiable one_ne_zero (Y t).1).hasFDerivAt.comp_hasDerivWithinAt t hx
      have htot := ((hs.const_mul m).div_const 2).add hUd
      refine htot.congr_deriv ?_
      have hDU : fderiv ℝ U (Y t).1 (Y t).2
          = ∑ i, (Y t).2 i * fderiv ℝ U (Y t).1 (Pi.single i 1) := by
        conv_lhs => rw [pi_eq_sum_univ' (Y t).2]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hDU, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hGU]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      ring
  have h0 : Y 0 = z := by
    rw [hsol.eq 0 le_rfl]
    simp
  have := hconst h ⟨hh, le_rfl⟩
  simp only [h0] at this
  exact this

end PhysicsMath.Mathematics
