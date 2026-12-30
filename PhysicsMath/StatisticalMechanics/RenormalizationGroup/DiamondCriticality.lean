module

public import Mathlib.Dynamics.FixedPoints.Topology
public import PhysicsMath.Mathematics.EscapeTime
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.DiamondLattice

/-!
# The phase transition on the diamond lattice and its critical exponent

The renormalization map `g t = 2t² / (1 + t⁴)` of the Ising model on the diamond hierarchical
lattice has the fixed points `0`, `1` and `t* ≈ 0.5437` in `[0, 1]`. Below `t*` the correlation of
the end sites tends to `0` on large lattices, above it to `1`: there are two phases, and at `t*`
the system is the same on all scales. The fixed point `t*` repels with the multiplier
`Λ ≈ 1.68`. A system with `t` near `t*` looks critical for `n(t)` steps, up to the length
`ξ = 2^{n(t)}`, and `ξ` grows like `|t - t*|^{-ν}` with `ν = log 2 / log Λ ≈ 1.338`. The exponent
does not depend on the neighbourhood of `t*` that is used to define `n(t)`, and it is the same
for the coupling `K = J / T` in place of `t`.

## Physical assumptions
As in `DiamondLattice.lean`. That `ξ = 2^{n(t)}` is the correlation length is the meaning given to
it here: `2^n` is the distance of the end sites of the lattice of step `n` (`dist_endSite` in
`DiamondDistance.lean`).

## Main definitions
- `diamondCritical`: the fixed point `t*`; `diamondCriticalCoupling = artanh t*`
- `diamondMultiplier`: the derivative of the map at `t*`
- `diamondExponent = log 2 / log Λ`

## Main results
- `diamondMap_eq_self_iff`: the fixed points
- `tendsto_diamondCorrelation_of_lt`, `tendsto_diamondCorrelation_of_gt`,
  `diamondCorrelation_critical`: the two phases
- `hasDerivAt_diamondMap_critical`, `diamondMultiplier_bounds`
- `tendsto_log_diamondLength`: `log ξ / (-log |t - t*|) → ν` for every neighbourhood
- `tendsto_log_diamondLength_coupling`: the same in terms of `K`

## Not covered
The other critical exponents and the singularity of the free energy.

## References
- A. N. Berker, S. Ostlund, *Renormalisation-group calculations of finite systems: order
  parameter and specific heat for epitaxial ordering*, J. Phys. C: Solid State Phys. 12, 4961
  (1979)
- R. B. Griffiths, M. Kaufman, *Spin systems on hierarchical lattices. Introduction and
  thermodynamic limit*, Phys. Rev. B 26, 5022 (1982)
-/

@[expose] public section

open Real Set Filter Function PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-! ### Fixed points -/

/-- The cubic has a root near `0.5437`. -/
theorem exists_diamondCritical :
    ∃ t ∈ Ioo (0.5436 : ℝ) 0.5438, t ^ 3 + t ^ 2 + t = 1 := by
  have h := intermediate_value_Ioo (f := fun t : ℝ => t ^ 3 + t ^ 2 + t)
    (by norm_num : (0.5436 : ℝ) ≤ 0.5438) (by fun_prop)
  exact h ⟨by norm_num, by norm_num⟩

/-- The nontrivial fixed point `t* ≈ 0.5437`, the root of `t³ + t² + t = 1`. -/
noncomputable def diamondCritical : ℝ := exists_diamondCritical.choose

theorem diamondCritical_mem : diamondCritical ∈ Ioo (0.5436 : ℝ) 0.5438 :=
  exists_diamondCritical.choose_spec.1

theorem diamondCritical_cubic :
    diamondCritical ^ 3 + diamondCritical ^ 2 + diamondCritical = 1 :=
  exists_diamondCritical.choose_spec.2

theorem diamondCritical_pos : 0 < diamondCritical :=
  lt_trans (by norm_num) diamondCritical_mem.1

theorem diamondCritical_lt_one : diamondCritical < 1 :=
  diamondCritical_mem.2.trans (by norm_num)

private theorem cubic_strictMonoOn : StrictMonoOn (fun t : ℝ => t ^ 3 + t ^ 2 + t) (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  have h3 := pow_lt_pow_left₀ hab ha three_ne_zero
  have h2 := pow_lt_pow_left₀ hab ha two_ne_zero
  dsimp only
  linarith

private theorem diamondMap_sub_self (t : ℝ) :
    diamondMap t - t = t * (1 - t) * (t ^ 3 + t ^ 2 + t - 1) / (1 + t ^ 4) := by
  have : (0 : ℝ) < 1 + t ^ 4 := by positivity
  rw [diamondMap]
  field_simp
  ring

/-- **The fixed points** of the map in `[0, 1]`: infinite temperature, zero temperature and the
critical point. -/
theorem diamondMap_eq_self_iff {t : ℝ} (ht : 0 ≤ t) :
    diamondMap t = t ↔ t = 0 ∨ t = 1 ∨ t = diamondCritical := by
  have h4 : (0 : ℝ) < 1 + t ^ 4 := by positivity
  rw [← sub_eq_zero, diamondMap_sub_self, div_eq_zero_iff, or_iff_left h4.ne', mul_eq_zero,
    mul_eq_zero, sub_eq_zero, sub_eq_zero (b := (1 : ℝ)), eq_comm (a := (1 : ℝ)), or_assoc]
  refine or_congr_right (or_congr_right ⟨fun h => ?_, fun h => h ▸ diamondCritical_cubic⟩)
  exact cubic_strictMonoOn.injOn ht diamondCritical_pos.le (h.trans diamondCritical_cubic.symm)

theorem diamondMap_critical : diamondMap diamondCritical = diamondCritical :=
  (diamondMap_eq_self_iff diamondCritical_pos.le).2 (Or.inr (Or.inr rfl))

/-! ### The two phases -/

theorem diamondMap_monotoneOn : MonotoneOn diamondMap (Icc 0 1) := by
  intro a ⟨ha, ha1⟩ b ⟨hb, hb1⟩ hab
  have h : diamondMap b - diamondMap a
      = 2 * (b ^ 2 - a ^ 2) * (1 - (a * b) ^ 2) / ((1 + a ^ 4) * (1 + b ^ 4)) := by
    have h1 : (0 : ℝ) < 1 + a ^ 4 := by positivity
    have h2 : (0 : ℝ) < 1 + b ^ 4 := by positivity
    rw [diamondMap, diamondMap]
    field_simp
    ring
  rw [← sub_nonneg, h]
  refine div_nonneg (mul_nonneg (mul_nonneg two_pos.le ?_) ?_) (by positivity)
  · exact sub_nonneg.2 (pow_le_pow_left₀ ha hab 2)
  · exact sub_nonneg.2 (pow_le_one₀ (mul_nonneg ha hb) ((mul_le_of_le_one_left hb ha1).trans hb1))

theorem diamondMap_mapsTo : MapsTo diamondMap (Icc 0 1) (Icc 0 1) := by
  intro t _
  have h : (0 : ℝ) < 1 + t ^ 4 := by positivity
  refine ⟨div_nonneg (by positivity) h.le, (div_le_one h).2 ?_⟩
  nlinarith [sq_nonneg (t ^ 2 - 1)]

private theorem iterate_diamondMap_mono (n : ℕ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) : diamondMap^[n] a ≤ diamondMap^[n] b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact diamondMap_monotoneOn (diamondMap_mapsTo.iterate n ha) (diamondMap_mapsTo.iterate n hb)
      ih

private theorem continuous_diamondMap : Continuous diamondMap :=
  (continuous_const.mul (continuous_pow 2)).div (continuous_const.add (continuous_pow 4))
    fun t => ne_of_gt (by positivity)

/-- Below `t*` the orbit tends to `0`. -/
theorem tendsto_iterate_diamondMap_of_lt {t : ℝ} (ht : 0 ≤ t) (htc : t < diamondCritical) :
    Tendsto (fun n => diamondMap^[n] t) atTop (𝓝 0) := by
  have hc1 := diamondCritical_lt_one
  have ht1 : t ≤ 1 := (htc.trans hc1).le
  have hmem : ∀ n, diamondMap^[n] t ∈ Icc (0 : ℝ) 1 := fun n =>
    diamondMap_mapsTo.iterate n ⟨ht, ht1⟩
  have hle : diamondMap t ≤ t := by
    have h3 : t ^ 3 + t ^ 2 + t < 1 :=
      diamondCritical_cubic ▸ cubic_strictMonoOn ht diamondCritical_pos.le htc
    rw [← sub_nonpos, diamondMap_sub_self]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ht (sub_nonneg.2 ht1)) (by linarith)) (by positivity)
  have hanti : Antitone fun n => diamondMap^[n] t := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => exact hle
    | succ n ih =>
      rw [iterate_succ_apply' diamondMap (n + 1)]
      conv_rhs => rw [iterate_succ_apply']
      exact diamondMap_monotoneOn (hmem _) (hmem _) ih
  have hbdd : BddBelow (range fun n => diamondMap^[n] t) :=
    ⟨0, forall_mem_range.2 fun n => (hmem n).1⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, diamondMap^[n] t with hL
  have hL0 : 0 ≤ L := le_ciInf fun n => (hmem n).1
  have hLt : L ≤ t := ciInf_le hbdd 0
  have hfix := isFixedPt_of_tendsto_iterate hlim continuous_diamondMap.continuousAt
  rcases (diamondMap_eq_self_iff hL0).1 hfix with h | h | h
  · rwa [h] at hlim
  · linarith
  · linarith

/-- Above `t*` the orbit tends to `1`. -/
theorem tendsto_iterate_diamondMap_of_gt {t : ℝ} (htc : diamondCritical < t) (ht1 : t ≤ 1) :
    Tendsto (fun n => diamondMap^[n] t) atTop (𝓝 1) := by
  have ht : 0 ≤ t := (diamondCritical_pos.trans htc).le
  have hmem : ∀ n, diamondMap^[n] t ∈ Icc (0 : ℝ) 1 := fun n =>
    diamondMap_mapsTo.iterate n ⟨ht, ht1⟩
  have hle : t ≤ diamondMap t := by
    have h3 : 1 < t ^ 3 + t ^ 2 + t :=
      diamondCritical_cubic ▸ cubic_strictMonoOn diamondCritical_pos.le ht htc
    rw [← sub_nonneg, diamondMap_sub_self]
    exact div_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.2 ht1)) (by linarith))
      (by positivity)
  have hmono : Monotone fun n => diamondMap^[n] t := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact hle
    | succ n ih =>
      rw [iterate_succ_apply' diamondMap (n + 1)]
      conv_lhs => rw [iterate_succ_apply']
      exact diamondMap_monotoneOn (hmem _) (hmem _) ih
  have hbdd : BddAbove (range fun n => diamondMap^[n] t) :=
    ⟨1, forall_mem_range.2 fun n => (hmem n).2⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n, diamondMap^[n] t with hL
  have hLt : t ≤ L := le_ciSup hbdd 0
  have hfix := isFixedPt_of_tendsto_iterate hlim continuous_diamondMap.continuousAt
  rcases (diamondMap_eq_self_iff (ht.trans hLt)).1 hfix with h | h | h
  · linarith [diamondCritical_pos]
  · rwa [h] at hlim
  · linarith

/-- The critical coupling `K_c = artanh t*`. -/
noncomputable def diamondCriticalCoupling : ℝ := artanh diamondCritical

theorem tanh_diamondCriticalCoupling : tanh diamondCriticalCoupling = diamondCritical :=
  tanh_artanh ⟨by linarith [diamondCritical_pos], diamondCritical_lt_one⟩

/-- **The disordered phase**: for `tanh K < t*` the correlation of the end sites tends to `0`. -/
theorem tendsto_diamondCorrelation_of_lt {K : ℝ} (hK : 0 ≤ K) (h : tanh K < diamondCritical) :
    Tendsto (fun n => diamondCorrelation n K) atTop (𝓝 0) := by
  have ht : 0 ≤ tanh K := by
    rcases hK.eq_or_lt with rfl | hK
    · rw [tanh_zero]
    · exact (tanh_pos_of_pos hK).le
  simp_rw [diamondCorrelation_eq_iterate]
  exact tendsto_iterate_diamondMap_of_lt ht h

/-- **The ordered phase**: for `tanh K > t*` the correlation of the end sites tends to `1`. -/
theorem tendsto_diamondCorrelation_of_gt {K : ℝ} (h : diamondCritical < tanh K) :
    Tendsto (fun n => diamondCorrelation n K) atTop (𝓝 1) := by
  simp_rw [diamondCorrelation_eq_iterate]
  exact tendsto_iterate_diamondMap_of_gt h (tanh_lt_one K).le

/-- **At the critical point** the correlation of the end sites is the same on all scales. -/
theorem diamondCorrelation_critical (n : ℕ) :
    diamondCorrelation n diamondCriticalCoupling = diamondCritical := by
  rw [diamondCorrelation_eq_iterate, tanh_diamondCriticalCoupling]
  exact iterate_fixed diamondMap_critical n

/-! ### The critical exponent -/

/-- The multiplier `Λ = 4t* (1 - t*⁴) / (1 + t*⁴)² ≈ 1.679` of the critical fixed point. -/
noncomputable def diamondMultiplier : ℝ :=
  4 * diamondCritical * (1 - diamondCritical ^ 4) / (1 + diamondCritical ^ 4) ^ 2

theorem hasDerivAt_diamondMap_critical :
    HasDerivAt diamondMap diamondMultiplier diamondCritical := by
  have h4 : (0 : ℝ) < 1 + diamondCritical ^ 4 := by positivity
  have h := ((hasDerivAt_pow 2 diamondCritical).const_mul 2).div
    ((hasDerivAt_pow 4 diamondCritical).const_add 1) h4.ne'
  refine h.congr_deriv ?_
  rw [diamondMultiplier]
  push_cast
  ring

theorem diamondMultiplier_bounds : 1.67 < diamondMultiplier ∧ diamondMultiplier < 1.69 := by
  obtain ⟨h1, h2⟩ := diamondCritical_mem
  have h0 := diamondCritical_pos
  have l4 : (0.5436 : ℝ) ^ 4 ≤ diamondCritical ^ 4 := pow_le_pow_left₀ (by norm_num) h1.le 4
  have u4 : diamondCritical ^ 4 ≤ (0.5438 : ℝ) ^ 4 := pow_le_pow_left₀ h0.le h2.le 4
  have l4' : (0.0873 : ℝ) ≤ diamondCritical ^ 4 := le_trans (by norm_num) l4
  have u4' : diamondCritical ^ 4 ≤ 0.0875 := u4.trans (by norm_num)
  have h4 : (0 : ℝ) < (1 + diamondCritical ^ 4) ^ 2 := by positivity
  have dl : (1.0873 : ℝ) ^ 2 ≤ (1 + diamondCritical ^ 4) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have du : (1 + diamondCritical ^ 4) ^ 2 ≤ (1.0875 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have nl : 4 * 0.5436 * (1 - 0.0875)
      ≤ 4 * diamondCritical * (1 - diamondCritical ^ 4) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have nu : 4 * diamondCritical * (1 - diamondCritical ^ 4)
      ≤ 4 * 0.5438 * (1 - 0.0873) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  rw [diamondMultiplier, lt_div_iff₀ h4, div_lt_iff₀ h4]
  constructor <;> linarith

theorem one_lt_diamondMultiplier : 1 < diamondMultiplier :=
  lt_trans (by norm_num) diamondMultiplier_bounds.1

/-- The critical exponent `ν = log 2 / log Λ ≈ 1.338`. -/
noncomputable def diamondExponent : ℝ := log 2 / log diamondMultiplier

/-- The length up to which the system looks critical: `ξ = 2^{n}`, where `n` is the number of
steps after which `t` has left the neighbourhood of radius `δ` of `t*`. -/
noncomputable def diamondLength (δ t : ℝ) : ℝ := 2 ^ escapeTime diamondMap diamondCritical δ t

private theorem tendsto_escapeTime_diamond {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 - diamondCritical) :
    Tendsto (fun t => escapeTime diamondMap diamondCritical δ t / -log |t - diamondCritical|)
      (𝓝[≠] diamondCritical) (𝓝 (log diamondMultiplier)⁻¹) := by
  have hΛ := one_lt_diamondMultiplier
  have hδ0 : δ < diamondCritical := by linarith [diamondCritical_mem.1]
  have habs : |diamondMultiplier| = diamondMultiplier := abs_of_pos (by linarith)
  obtain ⟨r, hr, h⟩ := exists_radius_tendsto_escapeTime diamondMap_critical
    hasDerivAt_diamondMap_critical (habs.symm ▸ hΛ)
  set δ₀ := min r δ with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hr hδ
  have hδ₀δ : δ₀ ≤ δ := min_le_right _ _
  obtain ⟨hesc, hlim⟩ := h δ₀ ⟨hδ₀0, min_le_left _ _⟩
  rw [habs] at hlim
  have hlow := tendsto_iterate_diamondMap_of_lt (t := diamondCritical - δ₀) (by linarith)
    (by linarith)
  have hhigh := tendsto_iterate_diamondMap_of_gt (t := diamondCritical + δ₀) (by linarith)
    (by linarith)
  obtain ⟨K, hK1, hK2⟩ := ((hlow.eventually
    (gt_mem_nhds (show (0 : ℝ) < diamondCritical - δ by linarith))).and (hhigh.eventually
      (lt_mem_nhds (show diamondCritical + δ < 1 by linarith)))).exists
  refine tendsto_escapeTime_of_le (K := K) hδ₀δ ?_ hlim
  have hnear : ∀ᶠ t in 𝓝[≠] diamondCritical, t ∈ Icc (0 : ℝ) 1
      ∧ |t - diamondCritical| ≤ δ₀ := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.ball_mem_nhds diamondCritical hδ₀0] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_lt.1 ht
    exact ⟨⟨by linarith, by linarith⟩, ht.le⟩
  filter_upwards [hnear, self_mem_nhdsWithin] with t ⟨ht, htδ⟩ htc
  refine ⟨K, le_rfl, ?_⟩
  have hout := lt_abs_iterate_escapeTime (hesc t htc htδ)
  set M := escapeTime diamondMap diamondCritical δ₀ t
  have hy : diamondMap^[M] t ∈ Icc (0 : ℝ) 1 := diamondMap_mapsTo.iterate M ht
  rw [iterate_add_apply]
  rcases lt_abs.1 hout with h1 | h1
  · have h2 := iterate_diamondMap_mono K (a := diamondCritical + δ₀) ⟨by linarith, by linarith⟩
      hy (by linarith)
    exact lt_abs.2 (Or.inl (by linarith))
  · have h2 := iterate_diamondMap_mono K (b := diamondCritical - δ₀) hy
      ⟨by linarith, by linarith⟩ (by linarith)
    exact lt_abs.2 (Or.inr (by linarith))

/-- **The critical exponent of the length**: `log ξ / (-log |t - t*|) → ν = log 2 / log Λ`, for
every neighbourhood of `t*` of radius `δ < 1 - t*` that is used to define `ξ`. -/
theorem tendsto_log_diamondLength {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 - diamondCritical) :
    Tendsto (fun t => log (diamondLength δ t) / -log |t - diamondCritical|)
      (𝓝[≠] diamondCritical) (𝓝 diamondExponent) := by
  have h := (tendsto_escapeTime_diamond hδ hδ1).const_mul (log 2)
  rw [← div_eq_mul_inv] at h
  refine h.congr fun t => ?_
  rw [diamondLength, log_pow]
  ring

/-- The same exponent governs the coupling `K = J / T`, hence the temperature. -/
theorem tendsto_log_diamondLength_coupling {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 - diamondCritical) :
    Tendsto (fun K => log (diamondLength δ (tanh K)) / -log |K - diamondCriticalCoupling|)
      (𝓝[≠] diamondCriticalCoupling) (𝓝 diamondExponent) := by
  set Kc := diamondCriticalCoupling with hKc
  have htc : tanh Kc = diamondCritical := tanh_diamondCriticalCoupling
  have htanh : HasDerivAt tanh (1 / cosh Kc ^ 2) Kc := by
    have h := (hasDerivAt_sinh Kc).div (hasDerivAt_cosh Kc) (cosh_pos Kc).ne'
    rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
    refine h.congr_deriv ?_
    rw [← cosh_sq_sub_sinh_sq Kc]
    ring
  have hd : (1 / cosh Kc ^ 2 : ℝ) ≠ 0 := by
    have := cosh_pos Kc
    positivity
  have hmap : Tendsto tanh (𝓝[≠] Kc) (𝓝[≠] diamondCritical) := by
    refine tendsto_nhdsWithin_iff.2 ⟨htc ▸ htanh.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with K hK
    exact fun h => hK (tanh_injective (h.trans htc.symm))
  have h1 := (tendsto_log_diamondLength hδ hδ1).comp hmap
  have hL : Tendsto (fun K => log |K - Kc|) (𝓝[≠] Kc) atBot := by
    refine tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun K => |K - Kc|) (𝓝 Kc) (𝓝 |Kc - Kc|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto Kc
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with K hK
      exact abs_pos.2 (sub_ne_zero.2 hK)
  have hslope : Tendsto (fun K => log |slope tanh Kc K|) (𝓝[≠] Kc) (𝓝 (log |1 / cosh Kc ^ 2|)) :=
    (hasDerivAt_iff_tendsto_slope.1 htanh).abs.log (abs_ne_zero.2 hd)
  have h2 : Tendsto (fun K => log |tanh K - diamondCritical| / log |K - Kc|) (𝓝[≠] Kc) (𝓝 1) := by
    have h := (hslope.div_atBot hL).add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hL.eventually_lt_atBot 0] with K hK hK0
    have hne : K - Kc ≠ 0 := sub_ne_zero.2 hK
    have hne' : tanh K - diamondCritical ≠ 0 :=
      sub_ne_zero.2 fun h => hK (tanh_injective (h.trans htc.symm))
    rw [slope_def_field, htc, abs_div, log_div (abs_ne_zero.2 hne') (abs_ne_zero.2 hne)]
    have := hK0.ne
    field_simp
    ring
  have h := h1.mul h2
  rw [mul_one] at h
  have hsmall : ∀ᶠ K in 𝓝[≠] Kc, |tanh K - diamondCritical| < 1 :=
    ((hmap.mono_right nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds diamondCritical one_pos)).mono fun K hK => hK
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsmall, hmap.eventually self_mem_nhdsWithin] with K _ h3 hK
  have h4 : log |tanh K - diamondCritical| ≠ 0 :=
    log_ne_zero_of_pos_of_ne_one (abs_pos.2 (sub_ne_zero.2 hK)) h3.ne
  rw [comp_apply]
  field_simp

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
