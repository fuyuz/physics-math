module

public import PhysicsMath.CondensedMatter.LatticeVibrations.LowFrequency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Counting the modes of the crystal

The fraction of the `N^d` modes with frequency at most `ω` tends, as `N → ∞`, to the volume
`n(ω)` of the set of wave vectors `θ ∈ [0,1)^d` with `ω(θ) ≤ ω` (the *integrated density of
modes*). At low frequency

`n(ω) / ω^d → V_d / (2πc)^d`,

with `V_d` the volume of the unit ball: the density of modes `dn/dω` behaves as `ω^(d-1)`, in the
sense of this limit of its integral. In one dimension `n` and its derivative are explicit,
`dn/dω = (2/π)/√(ω_max² - ω²)`, `ω_max = 2c`.

## Physical assumptions
The model of `Crystal.lean`.

## Not covered
The density of modes itself for `d ≥ 2` (only the behaviour of its integral at low frequency) and
its singularities at higher frequencies (van Hove).

## Main results
- `tendsto_modeFraction`: the modes of the finite crystal, counted, tend to `n(ω)`
- `tendsto_integratedDensity_div`: `n(ω)/ω^d → V_d/(2πc)^d`
- `integratedDensity_one`, `hasDerivAt_integratedDensity_one`: the chain

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 23
-/

@[expose] public section

open Real Filter MeasureTheory Set PhysicsMath.Mathematics
  PhysicsMath.ClassicalMechanics.Oscillations
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d : ℕ}

/-- The volume `V_d` of the unit ball in `d` dimensions. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The **integrated density of modes** per site of the infinite crystal. -/
noncomputable def integratedDensity (d : ℕ) (c w : ℝ) : ℝ :=
  volume.real {θ ∈ unitCube d | dispersion c θ ≤ w}

/-- The level sets of the dispersion relation have volume zero. -/
theorem volume_dispersion_eq [NeZero d] {c : ℝ} (hc : 0 < c) (w : ℝ) :
    volume {θ ∈ unitCube d | dispersion c θ = w} = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  set S : Set (ℝ × (Fin n → ℝ)) :=
    {p | (w / (2 * c)) ^ 2 = Real.sin (π * p.1) ^ 2 + ∑ i, Real.sin (π * p.2 i) ^ 2} with hS
  have hSm : MeasurableSet S := (isClosed_eq continuous_const (by fun_prop)).measurableSet
  have hsub : {θ ∈ unitCube (n + 1) | dispersion c θ = w}
      ⊆ MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹' S := by
    rintro θ ⟨-, h⟩
    have h2 := congrArg (· ^ 2) h
    rw [dispersion_sq, Fin.sum_univ_succ] at h2
    change (w / (2 * c)) ^ 2
      = Real.sin (π * θ 0) ^ 2 + ∑ i : Fin n, Real.sin (π * θ (Fin.succAbove 0 i)) ^ 2
    simp only [Fin.zero_succAbove]
    rw [div_pow, div_eq_iff (by have := hc.ne'; positivity)]
    linear_combination -h2
  refine measure_mono_null hsub ?_
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measure_preimage
    hSm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hSm]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
  -- for fixed other coordinates there are countably many solutions
  set a : ℝ := 1 - 2 * ((w / (2 * c)) ^ 2 - ∑ i, Real.sin (π * y i) ^ 2) with ha
  have hcount : ((fun t => (t, y)) ⁻¹' S).Countable := by
    have h1 : (fun t => (t, y)) ⁻¹' S ⊆ {t | Real.cos (2 * (π * t)) = a} := fun t ht => by
      have ht' : (w / (2 * c)) ^ 2 = Real.sin (π * t) ^ 2 + ∑ i, Real.sin (π * y i) ^ 2 := ht
      change Real.cos (2 * (π * t)) = a
      rw [ha, ht', Real.cos_two_mul']
      linear_combination Real.sin_sq_add_cos_sq (π * t)
    refine Set.Countable.mono h1 ?_
    rcases Set.eq_empty_or_nonempty {t : ℝ | Real.cos (2 * (π * t)) = a} with h | ⟨t₀, h0⟩
    · rw [h]
      exact countable_empty
    have h2 : {t : ℝ | Real.cos (2 * (π * t)) = a}
        ⊆ range (fun k : ℤ => (k : ℝ) + t₀) ∪ range (fun k : ℤ => (k : ℝ) - t₀) := fun t ht => by
      have h3 : Real.cos (2 * (π * t₀)) = Real.cos (2 * (π * t)) := h0.trans (Eq.symm ht)
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h3
      · refine Or.inl ⟨k, ?_⟩
        have : (2 * π) * t = (2 * π) * ((k : ℝ) + t₀) := by linear_combination hk
        exact (mul_left_cancel₀ (by positivity) this).symm
      · refine Or.inr ⟨k, ?_⟩
        have : (2 * π) * t = (2 * π) * ((k : ℝ) - t₀) := by linear_combination hk
        exact (mul_left_cancel₀ (by positivity) this).symm
    exact Set.Countable.mono h2 ((countable_range _).union (countable_range _))
  exact hcount.measure_zero volume

/-- **Counting the modes**: the fraction of the normal modes of the crystal of `N^d` sites with
frequency at most `ω` tends to the integrated density of modes. Here `ω(k/N)² = μ_k` is the squared
frequency of the mode `k` (`eigenvalue_crystalModes_eq`). -/
theorem tendsto_modeFraction [NeZero d] {c : ℝ} (hc : 0 < c) (w : ℝ) :
    Tendsto (fun N : ℕ =>
        (Nat.card {k : Site d (N + 1) // dispersion c (latticePoint k) ≤ w} : ℝ)
          / ((N : ℝ) + 1) ^ d)
      atTop (𝓝 (integratedDensity d c w)) :=
  tendsto_latticeCount (continuous_dispersion c) (volume_dispersion_eq hc w)

/-- The same in terms of the eigenvalues `μ_k` of the normal modes, with `c = √(K/m)`. -/
theorem tendsto_crystalModes_fraction [NeZero d] {m K : ℝ} (hm : 0 < m) (hK : 0 < K) {w : ℝ}
    (hw : 0 ≤ w) :
    Tendsto (fun N : ℕ =>
        (Nat.card {k : Site d (N + 1) // (crystalModes d (N + 1) hm K).eigenvalue k ≤ w ^ 2} : ℝ)
          / ((N : ℝ) + 1) ^ d)
      atTop (𝓝 (integratedDensity d √(K / m) w)) := by
  have hc : 0 < √(K / m) := Real.sqrt_pos.2 (div_pos hK hm)
  refine (tendsto_modeFraction hc w).congr fun N => ?_
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  rw [eigenvalue_crystalModes_eq hm K hK.le, sq_le_sq₀ (dispersion_nonneg hc.le _) hw]

/-- **The density of modes at low frequency**: `n(ω)/ω^d → V_d/(2πc)^d`. -/
theorem tendsto_integratedDensity_div [NeZero d] {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w => integratedDensity d c w / w ^ d) (𝓝[>] 0)
      (𝓝 (unitBallVolume d / (2 * π * c) ^ d)) := by
  set g : ℝ → ℝ := (Iic 1).indicator fun _ => 1 with hg
  have h2πc : 0 < 2 * π * c := by have := pi_pos; positivity
  have h4c : 0 < 4 * c := by positivity
  -- the integrals of `g (a |φ|)` are volumes of balls
  have hball : ∀ a : ℝ, 0 < a → (fun φ : Fin d → ℝ => g (a * radius φ))
      = (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹).indicator 1 := by
    intro a ha
    funext φ
    have : a * radius φ ≤ 1 ↔ WithLp.toLp 2 φ
        ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹ := by
      rw [mem_closedBall_zero_iff, ← radius_eq_norm, inv_eq_one_div, le_div_iff₀' ha]
    by_cases h : a * radius φ ≤ 1
    · have h' : φ ∈ WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹ :=
        this.1 h
      rw [indicator_of_mem h', hg, indicator_of_mem (mem_Iic.2 h), Pi.one_apply]
    · have h' : φ ∉ WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹ :=
        fun h' => h (this.2 h')
      rw [indicator_of_notMem h', hg, indicator_of_notMem (by rwa [mem_Iic])]
  have hm : ∀ a : ℝ, MeasurableSet
      (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹) := fun a =>
    (PiLp.volume_preserving_toLp (Fin d)).measurable Metric.isClosed_closedBall.measurableSet
  have hvol : ∀ a : ℝ, volume
      (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹)
      = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) a⁻¹) := fun a =>
    (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hint : Integrable fun φ : Fin d → ℝ => g (4 * c * radius φ) := by
    rw [hball _ h4c]
    refine (integrable_indicator_iff (hm _)).2 (integrableOn_const ?_)
    rw [hvol]
    exact measure_closedBall_lt_top.ne
  have h := tendsto_integral_dispersion_div (d := d) hc (g := g)
    (measurable_const.indicator measurableSet_Iic)
    (fun x _ => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun a _ b _ hab => by
      simp only [hg, indicator, mem_Iic]
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd (hab.trans h1) h2, zero_le_one, le_rfl])
    1 (fun x hx => by
      rcases lt_or_gt_of_ne hx with h | h
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds h] with y hy
        rw [hg, indicator_of_mem (mem_Iic.2 (le_of_lt hy))]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds h] with y hy
        rw [hg, indicator_of_notMem (notMem_Iic.2 hy)]) hint
  have hlim : ∫ φ : Fin d → ℝ, g (2 * π * c * radius φ) = unitBallVolume d / (2 * π * c) ^ d := by
    rw [hball _ h2πc, integral_indicator_one (hm _), measureReal_def, hvol,
      Measure.addHaar_closedBall _ _ (inv_nonneg.2 h2πc.le), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 h2πc.le) _), inv_pow,
      inv_mul_eq_div]
    rfl
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have e : (fun θ : Fin d → ℝ => g (dispersion c θ / w))
      = {θ | dispersion c θ ≤ w}.indicator 1 := by
    funext θ
    have : dispersion c θ / w ≤ 1 ↔ θ ∈ {θ : Fin d → ℝ | dispersion c θ ≤ w} :=
      div_le_one hw
    simp only [hg, indicator, mem_Iic, this, Pi.one_apply]
  have hms : MeasurableSet {θ : Fin d → ℝ | dispersion c θ ≤ w} :=
    (isClosed_le (continuous_dispersion c) continuous_const).measurableSet
  rw [e, integral_indicator_one hms, measureReal_restrict_apply hms, inter_comm]
  rfl

/-- The integrated density of modes of the chain, `n(ω) = (2/π) arcsin (ω/2c)`. -/
theorem integratedDensity_one {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2 * c) :
    integratedDensity 1 c w = 2 / π * arcsin (w / (2 * c)) := by
  set a := arcsin (w / (2 * c)) / π with ha
  have hπ := pi_pos
  have h2c : 0 < 2 * c := by positivity
  have hx0 : 0 ≤ w / (2 * c) := div_nonneg hw h2c.le
  have hx1 : w / (2 * c) ≤ 1 := (div_le_one h2c).2 hw2
  have ha0 : 0 ≤ a := div_nonneg (arcsin_nonneg.2 hx0) hπ.le
  have ha2 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ hπ]
    linarith [arcsin_le_pi_div_two (w / (2 * c))]
  -- the frequency condition on `[0, 1/2]`
  have key : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (2 * c * |Real.sin (π * t)| ≤ w ↔ t ≤ a) := by
    intro t ht
    have h0 : 0 ≤ π * t := mul_nonneg hπ.le ht.1
    have h1 : π * t ≤ π / 2 := by
      have := mul_le_mul_of_nonneg_left ht.2 hπ.le
      linarith
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)), ← le_div_iff₀' h2c,
      ← le_arcsin_iff_sin_le ⟨by linarith, h1⟩ ⟨by linarith, hx1⟩, ha, le_div_iff₀ hπ,
      mul_comm t]
  have hsym : ∀ t : ℝ, |Real.sin (π * (1 - t))| = |Real.sin (π * t)| := fun t => by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have hset : {t ∈ Ico (0 : ℝ) 1 | 2 * c * |Real.sin (π * t)| ≤ w}
      =ᵐ[volume] (Icc 0 a ∪ Ico (1 - a) 1 : Set ℝ) := by
    refine Filter.eventuallyEqSet_iff.2 (Eventually.of_forall fun t => ?_)
    change (t ∈ Ico (0 : ℝ) 1 ∧ 2 * c * |Real.sin (π * t)| ≤ w)
      ↔ t ∈ Icc 0 a ∨ t ∈ Ico (1 - a) 1
    constructor
    · rintro ⟨ht, h⟩
      rcases le_total t (1 / 2) with h2 | h2
      · exact Or.inl ⟨ht.1, (key t ⟨ht.1, h2⟩).1 h⟩
      · rw [← hsym] at h
        have := (key (1 - t) ⟨by linarith [ht.2], by linarith⟩).1 h
        exact Or.inr ⟨by linarith, ht.2⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, (key t ⟨h0, h1.trans ha2⟩).2 h1⟩
      · refine ⟨⟨by linarith, h1⟩, ?_⟩
        rw [← hsym]
        exact (key (1 - t) ⟨by linarith, by linarith⟩).2 (by linarith)
  have hvol : volume {t ∈ Ico (0 : ℝ) 1 | 2 * c * |Real.sin (π * t)| ≤ w}
      = ENNReal.ofReal (2 * a) := by
    rw [measure_congr hset]
    rcases eq_or_lt_of_le ha2 with h | h
    · have e : (Icc 0 a ∪ Ico (1 - a) 1 : Set ℝ) = Ico 0 1 := by
        rw [h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        ext t
        simp only [mem_union, mem_Icc, mem_Ico]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by linarith⟩
          · exact ⟨by linarith, h2⟩
        · rintro ⟨h1, h2⟩
          rcases le_total t (1 / 2) with h3 | h3
          · exact Or.inl ⟨h1, h3⟩
          · exact Or.inr ⟨h3, h2⟩
      rw [e, Real.volume_Ico, h]
      norm_num
    · have hdis : Disjoint (Icc 0 a) (Ico (1 - a) 1) :=
        Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]
      rw [measure_union hdis measurableSet_Ico, Real.volume_Icc, Real.volume_Ico, sub_zero,
        sub_sub_cancel, ← ENNReal.ofReal_add ha0 ha0, two_mul]
  have e : {θ ∈ unitCube 1 | dispersion c θ ≤ w}
      = MeasurableEquiv.funUnique (Fin 1) ℝ ⁻¹'
        {t ∈ Ico (0 : ℝ) 1 | 2 * c * |Real.sin (π * t)| ≤ w} := by
    ext θ
    have h1 : θ ∈ unitCube 1 ↔ θ 0 ∈ Ico (0 : ℝ) 1 :=
      ⟨fun h => h 0 (mem_univ _), fun h i _ => by rwa [Subsingleton.elim i 0]⟩
    change (θ ∈ unitCube 1 ∧ dispersion c θ ≤ w)
      ↔ (θ 0 ∈ Ico (0 : ℝ) 1 ∧ 2 * c * |Real.sin (π * θ 0)| ≤ w)
    rw [h1, dispersion_one]
  have hm : MeasurableSet {t ∈ Ico (0 : ℝ) 1 | 2 * c * |Real.sin (π * t)| ≤ w} :=
    measurableSet_Ico.inter (isClosed_le
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs)
      continuous_const).measurableSet
  have h := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hm.nullMeasurableSet
  rw [← e, hvol] at h
  refine (congrArg ENNReal.toReal h).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), ha]
  ring

/-- **The density of modes of the chain**, `dn/dω = (2/π)/√(ω_max² - ω²)` with `ω_max = 2c`. -/
theorem hasDerivAt_integratedDensity_one {c w : ℝ} (hw : 0 < w)
    (hw2 : w < 2 * c) :
    HasDerivAt (integratedDensity 1 c) (2 / π / √((2 * c) ^ 2 - w ^ 2)) w := by
  have h2c : 0 < 2 * c := hw.trans hw2
  have hc : 0 < c := by linarith
  have h1 : w / (2 * c) ≠ 1 := ((div_lt_one h2c).2 hw2).ne
  have h2 : w / (2 * c) ≠ -1 :=
    ((by norm_num : (-1 : ℝ) < 0).trans (div_pos hw h2c)).ne'
  have h := ((hasDerivAt_arcsin h2 h1).comp w ((hasDerivAt_id w).div_const (2 * c))).const_mul
    (2 / π)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hw hw2] with v hv
    exact integratedDensity_one hc hv.1.le hv.2.le
  · have e : √((2 * c) ^ 2 - w ^ 2) = 2 * c * √(1 - (w / (2 * c)) ^ 2) := by
      conv_rhs => rw [← Real.sqrt_sq h2c.le]
      rw [← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2c.le]
      congr 1
      field_simp
    rw [e]
    ring

end PhysicsMath.CondensedMatter.LatticeVibrations
