module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.NoiseChain
public import PhysicsMath.StatisticalMechanics.BrownianMotion.OnsagerMachlup

/-!
# Where the Onsager–Machlup action comes from

With strong friction, Langevin's equation is `γ x' = -V'(x) + σ ξ` with white noise `ξ` and
`σ² = 2 γ T`. Discretized with the time step `h` (Euler's method) it reads

`x_{k+1} = x_k - (h / γ) V'(x_k) + Δ_k`,

with independent Gaussian increments `Δ_k` of mean `0` and variance `σ² h / γ² = 2 T h / γ`. The
positions `(x_1, …, x_n)` then have the density

`(4 π T h / γ)^(-n/2) exp (-∑ (γ (x_{k+1} - x_k) + h V'(x_k))² / (4 γ T h))`,

and for a fixed `C¹` path the sum tends to the action `S[x]` as `h → 0`.

This is a statement about the discretized equation, and the limit is taken for a fixed smooth path.
A density for paths themselves does not exist: there is no translation invariant measure on a space
of paths, and the paths of the motion with noise are nowhere differentiable.

## Physical assumptions
The discretized equation of motion (`noiseChain` with
`m y = y - (h / γ) V'(y)`) with independent Gaussian increments of the stated
variance is the model. It is not derived here from the Langevin equation with a mass
(`Postulates.lean`): neither the limit of strong friction nor the convergence of Euler's method.

Not covered: other discretizations, and the limit of the path measure. (With `V'` evaluated in the
middle of a step, the density of a smooth path carries the further factor `exp (∫ V'' / 2γ)` in the
limit, which comes from the Jacobian.)

## Main definitions
- `noiseChain` (`Mathematics/NoiseChain.lean`): the positions of the scheme
  `x_{k+1} = m (x_k) + Δ_k`
- `discreteAction γ T V h y`: the sum in the exponent

## Main results
- `map_noiseChain_langevin`: **the density is a constant times `exp (-discreteAction)`**
- `tendsto_discreteAction`: **the discrete action of a `C¹` path tends to `S[x]`**

## References
- L. Onsager, S. Machlup, *Fluctuations and irreversible processes*, Phys. Rev. **91**, 1505 (1953)
-/

@[expose] public section

open Real Set MeasureTheory ProbabilityTheory Filter PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

/-! ### The density and the action of the discretized motion -/

section Action

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The sum `∑ₖ |γ (y_{k+1} - y_k) + h ∇V(y_k)|² / (4 γ T h)` over the steps of the positions
`y_0, …, y_n` with the time step `h`. -/
noncomputable def discreteAction (γ T : ℝ) (V : H → ℝ) (h : ℝ) {n : ℕ} (y : Fin (n + 1) → H) :
    ℝ :=
  ∑ k : Fin n, ‖γ • (y k.succ - y k.castSucc) + h • gradient V (y k.castSucc)‖ ^ 2
    / (4 * γ * T * h)

/-- One step of the discretized equation: the density is a constant times the exponential of the
term of the discrete action. -/
private theorem gaussianPDFReal_step {γ T h : ℝ} (hγ : 0 < γ) (hT : 0 < T) (hh : 0 < h)
    (f a b : ℝ) :
    gaussianPDFReal (a - h / γ * f) (2 * T * h / γ).toNNReal b
      = (√(4 * π * T * h / γ))⁻¹ * exp (-((γ * (b - a) + h * f) ^ 2 / (4 * γ * T * h))) := by
  have hv : (0 : ℝ) ≤ 2 * T * h / γ := by positivity
  rw [gaussianPDFReal, Real.coe_toNNReal _ hv]
  have e1 : 2 * π * (2 * T * h / γ) = 4 * π * T * h / γ := by ring
  have e2 : -(b - (a - h / γ * f)) ^ 2 / (2 * (2 * T * h / γ))
      = -((γ * (b - a) + h * f) ^ 2 / (4 * γ * T * h)) := by
    have := hγ.ne'
    have := hT.ne'
    have := hh.ne'
    field_simp
    ring
  rw [e1, e2]

/-- **The joint density of the discretized Langevin motion** with strong friction is
`(4 π T h / γ)^(-n/2) exp (-discreteAction)`. -/
theorem map_noiseChain_langevin {γ T h : ℝ} (hγ : 0 < γ) (hT : 0 < T) (hh : 0 < h)
    (V : ℝ → ℝ) (n : ℕ) (x₀ : ℝ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 (2 * T * h / γ).toNNReal).map
        (noiseChain (fun y => y - h / γ * deriv V y) n x₀)
      = volume.withDensity fun y => ENNReal.ofReal
          ((√(4 * π * T * h / γ))⁻¹ ^ n
            * exp (-discreteAction γ T V h (Fin.cons (α := fun _ => ℝ) x₀ y))) := by
  have hm : Measurable fun y => y - h / γ * deriv V y :=
    measurable_id.sub ((measurable_deriv V).const_mul _)
  have hv : (2 * T * h / γ).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (by positivity)).ne'
  rw [map_noiseChain hm hv]
  congr 1
  funext y
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _]
  congr 1
  simp only [gaussianPDFReal_step hγ hT hh, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← exp_sum, Finset.sum_neg_distrib]
  congr 3
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gradient_eq_deriv', Real.norm_eq_abs, sq_abs, Fin.cons_succ, smul_eq_mul, smul_eq_mul]

omit [CompleteSpace H] in
/-- On one step the discrete velocity is close to the velocity of a `C¹` path. -/
private theorem norm_sub_sub_smul_le {x v : ℝ → H} {a b ε : ℝ} {w : H} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, ‖v t - w‖ ≤ ε) : ‖x b - x a - (b - a) • w‖ ≤ ε * (b - a) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => x t - t • w) (f' := fun t => v t - w) (C := ε)
    (fun t ht => by
      have h1 := (hasDerivWithinAt_id t (Icc a b)).smul_const w
      rw [one_smul] at h1
      exact (hx t ht).sub h1)
    hv (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  refine le_of_eq_of_le (congrArg _ ?_) h
  rw [sub_smul]
  abel

/-- **The discrete action of a `C¹` path tends to its Onsager–Machlup action** as the time step
goes to `0`. -/
theorem tendsto_discreteAction {γ T τ : ℝ} (hγ : 0 < γ) (hT : 0 < T) (hτ : 0 < τ) {V : H → ℝ}
    (hV : ContDiff ℝ 1 V) {x v : ℝ → H} (hx : IsC1Path τ x v) :
    Tendsto (fun n : ℕ => discreteAction γ T V (τ / n)
        (fun k : Fin (n + 1) => x (k * (τ / n)))) atTop (𝓝 (omAction γ T V τ x v)) := by
  have hD : 0 < 4 * γ * T := mul_pos (mul_pos four_pos hγ) hT
  set F : ℝ → H := fun t => gradient V (x t) with hF
  have hFc : ContinuousOn F (Icc 0 τ) :=
    (continuous_gradient_of_contDiff hV).comp_continuousOn hx.continuousOn
  set G : ℝ → H := fun t => γ • v t + F t with hG
  have hGc : ContinuousOn G (Icc 0 τ) := (hx.continuous.const_smul γ).add hFc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.mpr hτ.le))
  set g : ℝ → ℝ := fun t => ‖G t‖ ^ 2 / (4 * γ * T) with hg
  have hgc : ContinuousOn g (Icc 0 τ) := (hGc.norm.pow 2).div_const _
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  -- choose the accuracy `ε` of the velocity and of the force
  set C := (γ + 1) * (2 * M + γ + 1) / (4 * γ * T) * τ with hC
  have hC0 : 0 < C := by positivity
  set ε := min 1 (η / (2 * C)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have huv := isCompact_Icc.uniformContinuousOn_of_continuous hx.continuous
  have huF := isCompact_Icc.uniformContinuousOn_of_continuous hFc
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff_le.mp huv ε hε0
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff_le.mp huF ε hε0
  obtain ⟨N, hN⟩ := exists_nat_gt (τ / min δ₁ δ₂)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos N) hn)
  set h := τ / n with hh
  have hh0 : 0 < h := div_pos hτ hn0
  have hhδ : h ≤ min δ₁ δ₂ := by
    have h3 : τ / min δ₁ δ₂ < n := hN.trans_le (Nat.cast_le.mpr (Nat.le_of_succ_le hn))
    rw [div_lt_iff₀ (lt_min hδ₁ hδ₂)] at h3
    rw [hh, div_le_iff₀ hn0, mul_comm]
    exact h3.le
  have hnh : (n : ℝ) * h = τ := mul_div_cancel₀ _ hn0.ne'
  have hsub : ∀ k < n, Icc ((k : ℝ) * h) ((k + 1 : ℕ) * h) ⊆ Icc 0 τ := fun k hk => by
    refine Icc_subset_Icc (by positivity) ?_
    rw [← hnh]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh0.le
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * h - k * h = h := fun k => by
    push_cast
    ring
  have hle : ∀ k : ℕ, (k : ℝ) * h ≤ (k + 1 : ℕ) * h := fun k => by
    have := hstep k
    linarith
  have hint : ∀ k < n, IntervalIntegrable g volume (k * h) ((k + 1 : ℕ) * h) := fun k hk =>
    (hgc.mono (hsub k hk)).intervalIntegrable_of_Icc (hle k)
  have hsum : omAction γ T V τ x v
      = ∑ k ∈ Finset.range n, ∫ t in (k : ℝ) * h..(k + 1 : ℕ) * h, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h) hint,
      Nat.cast_zero, zero_mul, hnh]
    simp only [omAction, hg, hG, hF]
  set q : ℕ → H := fun k =>
    γ • (x ((k + 1 : ℕ) * h) - x (k * h)) + h • F (k * h) with hq
  have hdisc : discreteAction γ T V h (fun k : Fin (n + 1) => x (k * h))
      = ∑ k ∈ Finset.range n, ‖q k‖ ^ 2 / (4 * γ * T * h) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ‖q k‖ ^ 2 / (4 * γ * T * h))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hq, hF, Fin.val_succ, Fin.val_castSucc]
  -- the error of one step
  have herr : ∀ k < n, dist (‖q k‖ ^ 2 / (4 * γ * T * h))
      (∫ t in (k : ℝ) * h..(k + 1 : ℕ) * h, g t)
        ≤ ε * ((γ + 1) * (2 * M + γ + 1) / (4 * γ * T)) * h := by
    intro k hk
    set p : H := h⁻¹ • q k with hp
    have hconst : ‖q k‖ ^ 2 / (4 * γ * T * h)
        = ∫ _ in (k : ℝ) * h..(k + 1 : ℕ) * h, ‖p‖ ^ 2 / (4 * γ * T) := by
      rw [intervalIntegral.integral_const, hstep, hp, norm_smul, norm_inv,
        Real.norm_of_nonneg hh0.le, smul_eq_mul]
      have := hh0.ne'
      field_simp
    rw [hconst, dist_eq_norm, ← intervalIntegral.integral_sub
      intervalIntegrable_const (hint k hk)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε * ((γ + 1) * (2 * M + γ + 1) / (4 * γ * T))) fun t ht => ?_).trans
        (le_of_eq (by rw [hstep, abs_of_pos hh0]))
    rw [uIoc_of_le (hle k)] at ht
    have htI := Ioc_subset_Icc_self ht
    have htτ := hsub k hk htI
    have hkτ : (k : ℝ) * h ∈ Icc 0 τ := hsub k hk (left_mem_Icc.mpr (hle k))
    have hdist : ∀ s ∈ Icc ((k : ℝ) * h) ((k + 1 : ℕ) * h), dist s t ≤ min δ₁ δ₂ :=
      fun s hs => ((Real.dist_le_of_mem_Icc hs htI).trans (hstep k).le).trans hhδ
    have hvel : ‖x ((k + 1 : ℕ) * h) - x (k * h) - h • v t‖ ≤ ε * h := by
      have h3 := norm_sub_sub_smul_le (x := x) (v := v) (w := v t) (ε := ε) (hle k)
        (fun s hs => (hx.deriv s (hsub k hk hs)).mono (hsub k hk))
        (fun s hs => by
          rw [← dist_eq_norm]
          exact h1 s (hsub k hk hs) t htτ ((hdist s hs).trans (min_le_left _ _)))
      rwa [hstep] at h3
    have hforce : ‖F (k * h) - F t‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact h2 _ hkτ t htτ ((hdist _ (left_mem_Icc.mpr (hle k))).trans (min_le_right _ _))
    have hpG : ‖p - G t‖ ≤ (γ + 1) * ε := by
      have e : p - G t = (h⁻¹ * γ) • (x ((k + 1 : ℕ) * h) - x (k * h) - h • v t)
          + (F (k * h) - F t) := by
        have e1 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0.ne'
        have e2 : h⁻¹ * γ * h = γ := by rw [mul_right_comm, e1, one_mul]
        simp only [hp, hq, hG, smul_add, smul_sub, smul_smul, e1, e2, one_smul]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hh0.le) hγ.le),
        add_mul, one_mul]
      refine add_le_add ((mul_le_mul_of_nonneg_left hvel
        (mul_nonneg (inv_nonneg.mpr hh0.le) hγ.le)).trans (le_of_eq ?_)) hforce
      have := hh0.ne'
      field_simp
    have hpn : ‖p‖ ≤ M + (γ + 1) * ε := by
      have h3 := norm_le_norm_add_norm_sub' p (G t)
      exact h3.trans (add_le_add (hM t htτ) hpG)
    have hsq : |‖p‖ ^ 2 - ‖G t‖ ^ 2| ≤ (γ + 1) * ε * (2 * M + γ + 1) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm]
      refine mul_le_mul ((abs_norm_sub_norm_le _ _).trans hpG) ?_
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      have h3 : (γ + 1) * ε ≤ γ + 1 := mul_le_of_le_one_right (by positivity) hε1
      linarith [hM t htτ]
    rw [hg]
    dsimp only
    rw [div_sub_div_same, Real.norm_eq_abs, abs_div, abs_of_pos hD]
    refine (div_le_div_of_nonneg_right hsq hD.le).trans (le_of_eq ?_)
    ring
  have htot : dist (discreteAction γ T V h (fun k : Fin (n + 1) => x (k * h)))
      (omAction γ T V τ x v) ≤ ε * C := by
    rw [hdisc, hsum]
    refine (dist_sum_sum_le_of_le _ fun k hk => herr k (Finset.mem_range.mp hk)).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hC, ← hnh]
    ring
  refine htot.trans_lt ?_
  have h3 : ε * C ≤ η / (2 * C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC0.le
  have h4 : η / (2 * C) * C = η / 2 := by
    have := hC0.ne'
    field_simp
  linarith

end Action

end PhysicsMath.StatisticalMechanics.BrownianMotion
