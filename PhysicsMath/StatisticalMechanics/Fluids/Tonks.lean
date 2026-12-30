module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.PoissonWeightLimit
public import PhysicsMath.StatisticalMechanics.Fluids.SecondVirialValues

/-!
# Tonks' gas: hard rods on a segment

`N` rods of length `a > 0` whose centres are on the segment `[0, L]`: two centres keep at least
the distance `a`. The configuration integral is exactly `Q_N = (L - (N - 1) a)^N`. In the limit of
many rods at a fixed length `ℓ > a` per rod the pressure is `p = T/(ℓ - a)`: all virial
coefficients are positive, the free energy is analytic, and there is no phase transition.
Everything is exact.

## Physical assumptions
Hard rods on a segment (an input that describes the system).

## Main results
- `configIntegral_rods`: `Q_N = (L - (N - 1) a)^N`, and `0` if the rods do not fit
- `hasDerivAt_log_configIntegral_rods`: `∂ log Q_N/∂L = N/(L - (N - 1) a)`
- `tendsto_log_configIntegral_rods_div`: `(1/N) log (Q_N/N!) → 1 + log (ℓ - a)`
- `tendsto_tonks_pressure`, `hasDerivAt_tonks_freeEnergy`: `p/T = 1/(ℓ - a)`
- `hasSum_tonks_virial`: `p/T = ∑ aⁿ ρⁿ⁺¹`
- `analyticOnNhd_tonks_freeEnergy`
- `secondVirialCoefficient_rods`: `B₂ = a`

## References
- L. Tonks, *The Complete Equation of State of One, Two and Three-Dimensional Gases of Hard Elastic
  Spheres*, Phys. Rev. **50**, 955 (1936)
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology Nat

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {a L ℓ : ℝ} {N : ℕ}

theorem isStableFactor_rods (a : ℝ) : IsStableFactor (hardSphereFactor (E := ℝ) a) 0 :=
  isStableFactor_of_le_one
    (Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_const
      measurable_const)
    (fun t => by unfold hardSphereFactor; split <;> norm_num)
    (fun t => by simp only [hardSphereFactor, norm_neg])
    fun t => by unfold hardSphereFactor; split <;> norm_num

/-- If the weight of rods does not vanish, the centres are apart. -/
private theorem le_abs_of_weight_ne_zero {x : Fin N → ℝ}
    (h : boltzmannWeight (hardSphereFactor a) x ≠ 0) {i j : Fin N} (hij : i ≠ j) :
    a ≤ |x i - x j| := by
  have key : ∀ i j : Fin N, i < j → a ≤ |x i - x j| := by
    intro i j hij
    rw [boltzmannWeight, Finset.prod_ne_zero_iff] at h
    have h1 := (Finset.prod_ne_zero_iff.1 (h i (Finset.mem_univ _))) j (Finset.mem_Ioi.2 hij)
    by_contra hc
    exact h1 (ite_eq_left (by rwa [Real.norm_eq_abs, ← not_le]))
  rcases hij.lt_or_gt with h1 | h1
  · exact key i j h1
  · rw [abs_sub_comm]; exact key j i h1

/-- The weight is carried by exactly one "last rod". -/
private theorem sum_last_rod (ha : 0 < a) (x : Fin (N + 1) → ℝ) :
    boltzmannWeight (hardSphereFactor a) x
      = ∑ k, (if ∀ i, i ≠ k → x i < x k then boltzmannWeight (hardSphereFactor a) x else 0) := by
  classical
  by_cases h : boltzmannWeight (hardSphereFactor a) x = 0
  · simp [h]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hlt : ∀ i, i ≠ k → x i < x k := fun i hi => by
    refine (hk i (Finset.mem_univ _)).lt_of_ne fun he => ?_
    have := le_abs_of_weight_ne_zero h hi
    rw [he, sub_self, abs_zero] at this
    exact ha.not_ge this
  rw [Finset.sum_eq_single k, ite_eq_left hlt]
  · exact fun j _ hj => ite_eq_right fun hc => (hc k hj.symm).not_gt (hlt j hj)
  · exact fun hc => (hc (Finset.mem_univ _)).elim

/-- With the rod `0` last, at `y`, the weight of `N + 1` rods is the weight of `N` rods, and it
vanishes unless these are all below `y - a`. -/
private theorem ite_weight_cons_eq_indicator {N : ℕ} (ha : 0 < a) (y : ℝ) (x : Fin N → ℝ) :
    (if ∀ i : Fin (N + 1), i ≠ 0 → (Fin.cons y x : Fin (N + 1) → ℝ) i
          < (Fin.cons y x : Fin (N + 1) → ℝ) 0
        then boltzmannWeight (hardSphereFactor a) (Fin.cons y x : Fin (N + 1) → ℝ) else 0)
      = (univ.pi fun _ => Iic (y - a)).indicator (boltzmannWeight (hardSphereFactor a)) x := by
  have h1 : (∀ i : Fin (N + 1), i ≠ 0 → (Fin.cons y x : Fin (N + 1) → ℝ) i
      < (Fin.cons y x : Fin (N + 1) → ℝ) 0) ↔ ∀ i, x i < y := by
    constructor
    · intro h i
      simpa using h i.succ (Fin.succ_ne_zero i)
    · intro h i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      simpa using h j
  have h2 : x ∈ univ.pi (fun _ => Iic (y - a)) ↔ ∀ i, x i ≤ y - a := by
    simp [Pi.le_def]
  simp only [h1, boltzmannWeight_cons]
  by_cases h3 : ∀ i, x i ≤ y - a
  · have h4 : ∀ i, x i < y := fun i => (h3 i).trans_lt (sub_lt_self _ ha)
    have h5 : ∏ i, hardSphereFactor a (y - x i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ite_eq_right (not_lt.2 ?_)
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 (h4 i))]
      linarith [h3 i]
    rw [ite_eq_left h4, indicator_of_mem (h2.2 h3), h5, one_mul]
  · rw [indicator_of_notMem (mt h2.1 h3)]
    split_ifs with h4
    · obtain ⟨i, hi⟩ := not_forall.1 h3
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      refine ite_eq_left ?_
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 (h4 i))]
      linarith [not_le.1 hi]
    · rfl

/-- The configurations in which the rod `k` is the last one have the same weight for every
`k`. -/
private theorem integral_ite_last_rod {N : ℕ} (μ : Measure ℝ) [SigmaFinite μ] (a : ℝ)
    (k : Fin (N + 1)) :
    ∫ x : Fin (N + 1) → ℝ,
        (if ∀ i, i ≠ k → x i < x k then boltzmannWeight (hardSphereFactor a) x else 0)
        ∂(Measure.pi fun _ => μ)
      = ∫ x : Fin (N + 1) → ℝ,
        (if ∀ i, i ≠ 0 → x i < x 0 then boltzmannWeight (hardSphereFactor a) x else 0)
        ∂(Measure.pi fun _ => μ) := by
  have hs := isStableFactor_rods a
  rw [← PhysicsMath.Mathematics.integral_pi_comp_perm (Equiv.swap 0 k)
    (fun x => if ∀ i, i ≠ 0 → x i < x 0 then boltzmannWeight (hardSphereFactor a) x else 0)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hiff : (∀ i, i ≠ 0 → (x ∘ Equiv.swap 0 k) i < (x ∘ Equiv.swap 0 k) 0)
      ↔ ∀ i, i ≠ k → x i < x k := by
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    constructor
    · intro h i hi
      have := h (Equiv.swap 0 k i) fun hc => hi (by
        have := congrArg (Equiv.swap 0 k) hc
        simpa using this)
      simpa using this
    · intro h i hi
      exact h _ fun hc => hi (by
        have := congrArg (Equiv.swap 0 k) hc
        simpa using this)
  simp only [hiff, boltzmannWeight_comp_perm hs.nonneg hs.even]

/-- **The last rod is split off**: if it is at `y`, the other rods are on `[0, y - a]`. -/
private theorem configIntegral_rods_succ (ha : 0 < a) (N : ℕ) (L : ℝ) :
    configIntegral (volume.restrict (Icc 0 L)) (hardSphereFactor a) (N + 1)
      = (N + 1) * ∫ y in Icc 0 L,
        configIntegral (volume.restrict (Icc 0 (y - a))) (hardSphereFactor a) N := by
  set μ := volume.restrict (Icc (0 : ℝ) L) with hμ
  set e := hardSphereFactor (E := ℝ) a with he
  have hs := isStableFactor_rods a
  set F : Fin (N + 1) → (Fin (N + 1) → ℝ) → ℝ := fun k x =>
    if ∀ i, i ≠ k → x i < x k then boltzmannWeight e x else 0 with hF
  have hFm : ∀ k, Measurable (F k) := fun k => by
    refine Measurable.ite ?_ hs.measurable_weight measurable_const
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply k)
  have hFi : ∀ k, Integrable (F k) (Measure.pi fun _ => μ) := fun k => by
    refine hs.integrable_weight.mono (hFm k).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [hF]
    split_ifs
    · exact le_rfl
    · simp
  -- every rod may be the last one
  have hsum : configIntegral μ e (N + 1) = (N + 1) * ∫ x, F 0 x ∂(Measure.pi fun _ => μ) := by
    have h1 : configIntegral μ e (N + 1)
        = ∫ x, ∑ k, F k x ∂(Measure.pi fun _ : Fin (N + 1) => μ) :=
      integral_congr_ae (ae_of_all _ fun x => sum_last_rod ha x)
    rw [h1, integral_finsetSum _ fun k _ => hFi k,
      Finset.sum_congr rfl fun k _ => integral_ite_last_rod μ a k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  rw [hsum, PhysicsMath.Mathematics.integral_pi_fin_cons (hFi 0)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have hrestr : μ.restrict (Iic (y - a)) = volume.restrict (Icc 0 (y - a)) := by
    rw [hμ, Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.trans (by linarith [hy.2])⟩
  simp only [hF, he, ite_weight_cons_eq_indicator ha]
  rw [integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
    Measure.restrict_pi_pi, hrestr, configIntegral]

private theorem setIntegral_max_pow (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (L : ℝ) :
    ∫ y in Icc 0 L, max (y - c) 0 ^ (N + 1) = max (L - c) 0 ^ (N + 2) / (N + 2) := by
  rcases lt_or_ge L 0 with hL | hL
  · rw [Icc_eq_empty hL.not_ge, max_eq_right (by linarith), Measure.restrict_empty,
      integral_zero_measure, zero_pow (Nat.succ_ne_zero _), zero_div]
  have hd : ∀ y : ℝ, HasDerivAt (fun y => max (y - c) 0 ^ (N + 2) / (N + 2))
      (max (y - c) 0 ^ (N + 1)) y := by
    intro y
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have hpow : ∀ z : ℝ, HasDerivAt (fun z => (z - c) ^ (N + 2) / (N + 2)) ((z - c) ^ (N + 1)) z :=
      fun z => by
        refine ((((hasDerivAt_id z).sub_const c).pow (N + 2)).div_const _).congr_deriv ?_
        rw [show N + 2 - 1 = N + 1 by omega]
        simp only [id, mul_one]
        push_cast
        field_simp
    rcases lt_trichotomy y c with h | rfl | h
    · have h0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 y] fun y => max (y - c) 0 ^ (N + 2) / (N + 2) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        rw [max_eq_right (by linarith), zero_pow (Nat.succ_ne_zero _), zero_div]
      rw [max_eq_right (by linarith), zero_pow (Nat.succ_ne_zero _)]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h0.symm
    · rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero _)]
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := y)]
      refine HasDerivWithinAt.union ?_ ?_
      · refine (hasDerivWithinAt_const y _ (0 : ℝ)).congr (fun z hz => ?_) ?_
        · rw [max_eq_right (sub_nonpos.2 hz), zero_pow (Nat.succ_ne_zero _), zero_div]
        · rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero _), zero_div]
      · have h1 := (hpow y).hasDerivWithinAt (s := Ici y)
        rw [sub_self, zero_pow (Nat.succ_ne_zero _)] at h1
        refine h1.congr (fun z hz => ?_) ?_
        · rw [max_eq_left (sub_nonneg.2 hz)]
        · rw [sub_self, max_self]
    · have h0 : (fun y => (y - c) ^ (N + 2) / (N + 2))
          =ᶠ[𝓝 y] fun y => max (y - c) 0 ^ (N + 2) / (N + 2) := by
        filter_upwards [eventually_gt_nhds h] with z hz
        rw [max_eq_left (by linarith)]
      rw [max_eq_left (by linarith)]
      exact (hpow y).congr_of_eventuallyEq h0.symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [zero_sub, max_eq_right (neg_nonpos.2 hc), zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero]

private theorem configIntegral_rods_eq_max (ha : 0 < a) (N : ℕ) (L : ℝ) :
    configIntegral (volume.restrict (Icc 0 L)) (hardSphereFactor a) (N + 1)
      = max (L - N * a) 0 ^ (N + 1) := by
  induction N generalizing L with
  | zero =>
    rw [configIntegral_rods_succ ha]
    simp [configIntegral_zero]
  | succ N ih =>
    have h1 : ∀ y : ℝ, max (y - a - N * a) 0 = max (y - (N + 1 : ℕ) * a) 0 := fun y => by
      push_cast; ring_nf
    rw [configIntegral_rods_succ ha]
    simp only [ih, h1]
    rw [setIntegral_max_pow N (by positivity)]
    push_cast
    field_simp
    ring

/-- **Tonks' configuration integral**: `Q_N = (L - (N - 1) a)^N` if `N` rods fit on the segment,
`(N - 1) a ≤ L`, and `0` otherwise. -/
theorem configIntegral_rods (ha : 0 < a) (hL : 0 ≤ L) (N : ℕ) :
    configIntegral (volume.restrict (Icc 0 L)) (hardSphereFactor a) N
      = if ((N : ℝ) - 1) * a ≤ L then (L - ((N : ℝ) - 1) * a) ^ N else 0 := by
  cases N with
  | zero =>
    rw [ite_eq_left (by simp; linarith), pow_zero, configIntegral_zero]
  | succ N =>
    rw [configIntegral_rods_eq_max ha]
    have h1 : ((N + 1 : ℕ) : ℝ) - 1 = N := by push_cast; ring
    rw [h1]
    split_ifs with h
    · rw [max_eq_left (sub_nonneg.2 h)]
    · rw [max_eq_right (by linarith [not_le.1 h]), zero_pow (Nat.succ_ne_zero _)]

/-- **The pressure of finitely many rods**: `p/T = ∂ log Q_N/∂L = N/(L - (N - 1) a)`. -/
theorem hasDerivAt_log_configIntegral_rods (ha : 0 < a) (hL : 0 < L)
    (hfit : ((N : ℝ) - 1) * a < L) :
    HasDerivAt (fun x => log (configIntegral (volume.restrict (Icc 0 x)) (hardSphereFactor a) N))
      (N / (L - ((N : ℝ) - 1) * a)) L := by
  have h : (fun x : ℝ => N * log (x - ((N : ℝ) - 1) * a))
      =ᶠ[𝓝 L] fun x => log (configIntegral (volume.restrict (Icc 0 x)) (hardSphereFactor a) N) := by
    filter_upwards [eventually_gt_nhds hL, eventually_gt_nhds hfit] with x h0 h1
    rw [configIntegral_rods ha h0.le, ite_eq_left h1.le, log_pow]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h.symm
  refine ((((hasDerivAt_id L).sub_const _).log (sub_pos.2 hfit).ne').const_mul (N : ℝ)).congr_deriv
    ?_
  rw [id, mul_one_div]

/-! ### Many rods -/

/-- `log N - log N!/N → 1`. -/
private theorem tendsto_log_sub_log_factorial_div :
    Tendsto (fun N : ℕ => log N - log N ! / N) atTop (𝓝 1) := by
  set c := log (Stirling.stirlingSeq 1) + log 2 with hc
  have h0 : Tendsto (fun N : ℕ => (c + log (N + 1)) / N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have h4 : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      field_simp
    have h5 := (h1.comp h2).mul h3
    rw [zero_mul] at h5
    have h6 : Tendsto (fun N : ℕ => c / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat c
    have h7 := h6.add h5
    rw [add_zero] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℝ) + 1 ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp
  have h1 : Tendsto (fun N : ℕ => (log N - log N ! / N) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h2 : (log N - log N ! / N) - 1 = -(log N ! - (N * log N - N)) / N := by
      field_simp
      ring
    rw [h2, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hN']
    exact div_le_div_of_nonneg_right
      (PhysicsMath.Mathematics.abs_log_factorial_sub_le N) hN'.le
  simpa using h1.add_const 1

private theorem tendsto_free_length {L : ℕ → ℝ} (hL : Tendsto (fun N => L N / N) atTop (𝓝 ℓ)) :
    Tendsto (fun N : ℕ => (L N - ((N : ℝ) - 1) * a) / N) atTop (𝓝 (ℓ - a)) := by
  have h := (hL.sub_const a).add (tendsto_const_div_atTop_nhds_zero_nat a)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  field_simp
  ring

/-- **The free energy per rod**: if the length per rod tends to `ℓ > a`, then
`(1/N) log (Q_N/N!) → 1 + log (ℓ - a)`. -/
theorem tendsto_log_configIntegral_rods_div (ha : 0 < a) (hℓ : a < ℓ) {L : ℕ → ℝ}
    (hL : Tendsto (fun N => L N / N) atTop (𝓝 ℓ)) :
    Tendsto (fun N : ℕ =>
      log (configIntegral (volume.restrict (Icc 0 (L N))) (hardSphereFactor a) N / N !) / N)
      atTop (𝓝 (1 + log (ℓ - a))) := by
  have hf := tendsto_free_length (a := a) hL
  have h1 := tendsto_log_sub_log_factorial_div.add (hf.log (sub_pos.2 hℓ).ne')
  refine h1.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_nhds (sub_pos.2 hℓ)),
    hL.eventually (eventually_gt_nhds (ha.trans hℓ)), eventually_gt_atTop 0] with N h2 h3 hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h4 : 0 < L N - ((N : ℝ) - 1) * a := (div_pos_iff_of_pos_right hN').1 h2
  have h5 : 0 ≤ L N := ((div_pos_iff_of_pos_right hN').1 h3).le
  have hf' : ((N ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  rw [configIntegral_rods ha h5, ite_eq_left (sub_pos.1 h4).le,
    log_div (pow_ne_zero _ h4.ne') hf', log_pow, log_div h4.ne' hN'.ne']
  field_simp
  ring

/-- **The pressure of Tonks' gas**: `p/T → 1/(ℓ - a)`. -/
theorem tendsto_tonks_pressure (hℓ : a < ℓ) {L : ℕ → ℝ}
    (hL : Tendsto (fun N => L N / N) atTop (𝓝 ℓ)) :
    Tendsto (fun N : ℕ => (N : ℝ) / (L N - ((N : ℝ) - 1) * a)) atTop (𝓝 (ℓ - a)⁻¹) := by
  refine ((tendsto_free_length hL).inv₀ (sub_pos.2 hℓ).ne').congr fun N => ?_
  rw [inv_div]

/-- The same pressure from the limiting free energy: `p/T = ∂(1 + log (ℓ - a))/∂ℓ`. -/
theorem hasDerivAt_tonks_freeEnergy (hℓ : a < ℓ) :
    HasDerivAt (fun x => 1 + log (x - a)) (ℓ - a)⁻¹ ℓ := by
  refine ((((hasDerivAt_id ℓ).sub_const a).log (sub_pos.2 hℓ).ne').const_add 1).congr_deriv ?_
  rw [id, one_div]

/-- **All virial coefficients** of Tonks' gas: `p/T = ∑ aⁿ ρⁿ⁺¹` for `0 ≤ a ρ < 1`, where
`p/T = 1/(1/ρ - a)`. -/
theorem hasSum_tonks_virial {ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (h : a * ρ < 1) :
    HasSum (fun n => a ^ n * ρ ^ (n + 1)) (ρ⁻¹ - a)⁻¹ := by
  have h1 : (ρ⁻¹ - a)⁻¹ = ρ * (1 - a * ρ)⁻¹ := by
    have : ρ⁻¹ - a = (1 - a * ρ) / ρ := by field_simp
    rw [this, inv_div, div_eq_mul_inv]
  have h2 := (hasSum_geometric_of_lt_one (mul_nonneg ha hρ.le) h).mul_left ρ
  rw [h1]
  refine h2.congr_fun fun n => ?_
  rw [mul_pow, pow_succ]
  ring

/-- **No phase transition**: the free energy is analytic at every length `ℓ > a` per rod. -/
theorem analyticOnNhd_tonks_freeEnergy (a : ℝ) :
    AnalyticOnNhd ℝ (fun x => 1 + log (x - a)) (Ioi a) := fun _ hx =>
  analyticAt_const.add ((analyticAt_id.sub analyticAt_const).log (sub_pos.2 hx))

/-- **The second virial coefficient of rods** is their length, `B₂ = a`. -/
theorem secondVirialCoefficient_rods (ha : 0 ≤ a) :
    secondVirialCoefficient (hardSphereFactor (E := ℝ) a) = a := by
  have h : (fun t : ℝ => hardSphereFactor a t - 1) = (Ioo (-a) a).indicator fun _ => -1 := by
    funext t
    have h1 : t ∈ Ioo (-a) a ↔ |t| < a := by rw [abs_lt, mem_Ioo]
    by_cases h2 : |t| < a <;> simp [hardSphereFactor, h1, h2]
  rw [secondVirialCoefficient, h, integral_indicator_const _ measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

end PhysicsMath.StatisticalMechanics.Fluids
