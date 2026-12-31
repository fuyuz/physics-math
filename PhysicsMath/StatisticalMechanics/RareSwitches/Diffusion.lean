module

public import PhysicsMath.StatisticalMechanics.RareSwitches.SwitchingTime

/-!
# The approximation by diffusion gives the barriers wrong

The diffusion process with the same mean `w₊ - w₋` and variance `(w₊ + w₋)/V` of the jumps per time
has the stationary density `e^{-V φ_d}/(w₊ + w₋)` with `φ_d = -∫ 2 (w₊ - w₋)/(w₊ + w₋)`. The jump
process has `φ = -∫ log (w₊/w₋)` (`StationaryDistribution.lean`). Since
`|log r| > 2 |r - 1|/(r + 1)` for `r ≠ 1`, every barrier of `φ_d` is lower than that of `φ`. The
time to switch of the diffusion process itself is not computed here; where it grows like
`e^{V Δφ_d}`, it is too short by a factor that grows exponentially with the volume.

## Physical assumptions
Those of `StationaryDistribution.lean`. The diffusion process is the approximation that is
examined; it enters only through its stationary density, which has no current.

## Main definitions
- `diffusionPotential`, `diffusionDensity`

## Main results
- `diffusionDensity_current_zero`: the density solves the Fokker–Planck equation without current
- `diffusion_barrier_lt`: **`φ_d x₂ - φ_d x₁ < φ x₂ - φ x₁`**

## References
- C. R. Doering, K. V. Sargsyan, L. M. Sander, *Extinction Times for Birth-Death Processes: Exact
  Results, Continuum Asymptotics, and the Failure of the Fokker–Planck Approximation*, Multiscale
  Model. Simul. **3**, 283 (2005), doi 10.1137/030602800
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.StatisticalMechanics.RareSwitches

/-- **The exponent of the diffusion approximation** `-∫₀ˣ 2 (w₊ - w₋)/(w₊ + w₋)`. -/
noncomputable def diffusionPotential (wUp wDown : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..x, 2 * (wUp t - wDown t) / (wUp t + wDown t)

/-- The density `e^{-V φ_d}/(w₊ + w₋)`. -/
noncomputable def diffusionDensity (wUp wDown : ℝ → ℝ) (V x : ℝ) : ℝ :=
  exp (-(V * diffusionPotential wUp wDown x)) / (wUp x + wDown x)

variable {wUp wDown : ℝ → ℝ} {b V x : ℝ}

private theorem sum_pos_of_admissible (h : AdmissibleRates wUp wDown b) (hx : x ∈ Icc 0 b) :
    0 < wUp x + wDown x := by
  obtain ⟨j, m, -, hm, he⟩ := h.down_factor
  rw [he x hx]
  exact add_pos_of_pos_of_nonneg (h.up_pos x hx)
    (mul_nonneg (pow_nonneg hx.1 _) (hm x hx).le)

private theorem continuousOn_drift (h : AdmissibleRates wUp wDown b)
    (hd : ContinuousOn wDown (Icc 0 b)) :
    ContinuousOn (fun t => 2 * (wUp t - wDown t) / (wUp t + wDown t)) (Icc 0 b) :=
  ((h.up_continuous.sub hd).const_smul (2 : ℝ)).div (h.up_continuous.add hd)
    fun _ ht => (sum_pos_of_admissible h ht).ne'

private theorem intervalIntegrable_drift (h : AdmissibleRates wUp wDown b)
    (hd : ContinuousOn wDown (Icc 0 b)) {c d : ℝ} (hc : c ∈ Icc (0 : ℝ) b)
    (hdd : d ∈ Icc (0 : ℝ) b) :
    IntervalIntegrable (fun t => 2 * (wUp t - wDown t) / (wUp t + wDown t)) volume c d :=
  ((continuousOn_drift h hd).mono (uIcc_subset_Icc hc hdd)).intervalIntegrable

theorem hasDerivAt_diffusionPotential (h : AdmissibleRates wUp wDown b)
    (hd : ContinuousOn wDown (Icc 0 b)) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (diffusionPotential wUp wDown)
      (-(2 * (wUp x - wDown x) / (wUp x + wDown x))) x := by
  have hb : 0 ≤ b := hx.1.le.trans hx.2.le
  have hcont := (continuousOn_drift h hd).mono Ioo_subset_Icc_self
  exact (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_drift h hd (left_mem_Icc.2 hb) (Ioo_subset_Icc_self hx))
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2))).neg

/-- **The density has no current**: `(w₊ - w₋) ρ = (1/(2V)) d((w₊ + w₋) ρ)/dx`. -/
theorem diffusionDensity_current_zero (h : AdmissibleRates wUp wDown b)
    (hd : ContinuousOn wDown (Icc 0 b)) (hV : V ≠ 0) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun t => (wUp t + wDown t) * diffusionDensity wUp wDown V t)
      (2 * V * ((wUp x - wDown x) * diffusionDensity wUp wDown V x)) x := by
  have he := (((hasDerivAt_diffusionPotential h hd hx).const_mul V).neg).exp
  have hev : (fun t => (wUp t + wDown t) * diffusionDensity wUp wDown V t)
      =ᶠ[nhds x] fun t => exp (-(V * diffusionPotential wUp wDown t)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have := (sum_pos_of_admissible h (Ioo_subset_Icc_self ht)).ne'
    rw [diffusionDensity]
    field_simp
  refine (he.congr_of_eventuallyEq hev).congr_deriv ?_
  have := (sum_pos_of_admissible h (Ioo_subset_Icc_self hx)).ne'
  simp only [diffusionDensity, Pi.neg_apply]
  field_simp

/-- **The barriers of the diffusion approximation are too low**: if the rate down exceeds the rate
up between `x₁` and `x₂`, then `0 < φ_d x₂ - φ_d x₁ < φ x₂ - φ x₁`. -/
theorem diffusion_barrier_lt (h : AdmissibleRates wUp wDown b)
    (hd : ContinuousOn wDown (Icc 0 b)) {x₁ x₂ : ℝ} (h1 : 0 < x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ b)
    (hlt : ∀ t ∈ Ioo x₁ x₂, wUp t < wDown t) :
    0 < diffusionPotential wUp wDown x₂ - diffusionPotential wUp wDown x₁ ∧
      diffusionPotential wUp wDown x₂ - diffusionPotential wUp wDown x₁
        < quasiPotential wUp wDown x₂ - quasiPotential wUp wDown x₁ := by
  have hb : 0 ≤ b := h1.le.trans (h12.le.trans h2)
  have m0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.2 hb
  have m1 : x₁ ∈ Icc 0 b := ⟨h1.le, h12.le.trans h2⟩
  have m2 : x₂ ∈ Icc 0 b := ⟨h1.le.trans h12.le, h2⟩
  have hsub : Icc x₁ x₂ ⊆ Ioc 0 b := fun t ht => ⟨h1.trans_le ht.1, ht.2.trans h2⟩
  have hsub' := hsub.trans Ioc_subset_Icc_self
  set f : ℝ → ℝ := fun t => -(2 * (wUp t - wDown t) / (wUp t + wDown t)) with hf
  set g : ℝ → ℝ := fun t => -log (wUp t / wDown t) with hg
  have hfc : ContinuousOn f (Icc x₁ x₂) := ((continuousOn_drift h hd).mono hsub').neg
  have hgc : ContinuousOn g (Icc x₁ x₂) := by
    refine (((h.up_continuous.mono hsub').div (hd.mono hsub')
      fun t ht => (h.down_pos (hsub ht)).ne').log fun t ht => ?_).neg
    exact (div_pos (h.up_pos t (hsub' ht)) (h.down_pos (hsub ht))).ne'
  have ed : diffusionPotential wUp wDown x₂ - diffusionPotential wUp wDown x₁
      = ∫ t in x₁..x₂, f t := by
    rw [diffusionPotential, diffusionPotential, neg_sub_neg, hf, intervalIntegral.integral_neg,
      intervalIntegral.integral_interval_sub_left (intervalIntegrable_drift h hd m0 m1)
        (intervalIntegrable_drift h hd m0 m2), intervalIntegral.integral_symm x₁ x₂]
  have eq : quasiPotential wUp wDown x₂ - quasiPotential wUp wDown x₁ = ∫ t in x₁..x₂, g t := by
    rw [quasiPotential, quasiPotential, neg_sub_neg, hg, intervalIntegral.integral_neg,
      intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_log m0 m1)
        (h.intervalIntegrable_log m0 m2), intervalIntegral.integral_symm x₁ x₂]
  -- pointwise, with `r = w₋/w₊ > 1`
  have hpt : ∀ t ∈ Ioo x₁ x₂, 0 < f t ∧ f t < g t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hu := h.up_pos t (hsub' htI)
    have hw := h.down_pos (hsub htI)
    have hr : 0 < wDown t / wUp t - 1 := sub_pos.2 ((one_lt_div hu).2 (hlt t ht))
    have hfe : f t = 2 * (wDown t / wUp t - 1) / (wDown t / wUp t - 1 + 2) := by
      have := (add_pos hu hw).ne'
      have e : wDown t / wUp t - 1 + 2 = (wUp t + wDown t) / wUp t := by
        field_simp
        ring
      rw [e]
      simp only [hf]
      field_simp
      ring
    have hge : g t = log (1 + (wDown t / wUp t - 1)) := by
      rw [add_sub_cancel]
      simp only [hg]
      rw [← log_inv, inv_div]
    rw [hfe, hge]
    exact ⟨div_pos (mul_pos two_pos hr) (add_pos hr two_pos), lt_log_one_add_of_pos hr⟩
  have hfi := hfc.intervalIntegrable_of_Icc (μ := volume) h12.le
  have hgi := hgc.intervalIntegrable_of_Icc (μ := volume) h12.le
  rw [ed, eq]
  refine ⟨intervalIntegral.intervalIntegral_pos_of_pos_on hfi (fun t ht => (hpt t ht).1) h12, ?_⟩
  rw [← sub_pos, ← intervalIntegral.integral_sub hgi hfi]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hgi.sub hfi)
    (fun t ht => sub_pos.2 (hpt t ht).2) h12

end PhysicsMath.StatisticalMechanics.RareSwitches
