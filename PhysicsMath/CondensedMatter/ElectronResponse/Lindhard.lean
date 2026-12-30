module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lindhard's function

For free electrons with the energy `ε_k = ħ²k²/(2m)` at zero temperature, filled up to the wave
number `k_F`, the susceptibility to a static potential of wave vector `q` is the sum of
`(f_i - f_j)/(ε_j - ε_i)` of `DensityMatrix.lean` over the plane waves,

`χ(q) = 2 ∫ d^dk/(2π)^d (f_k - f_{k+q})/(ε_{k+q} - ε_k)`,

with the factor `2` of the spin. The integrand is integrable; no principal value is needed.

In one dimension `χ(q) = (2m/(π ħ² q)) log |(2k_F + q)/(2k_F - q)|`: it diverges at `q = 2k_F`,
the wave number of Peierls's distortion. In three dimensions
`χ(q) = (m k_F/(π² ħ²)) F(q/2k_F)` with `F(x) = ½ + ((1 - x²)/(4x)) log |(1 + x)/(1 - x)|`.

## Physical assumptions
- Those of `DensityMatrix.lean`, at zero temperature.
- The formula for `χ(q)` as an integral over `k`: the thermodynamic limit of the sum over the
  plane waves of a large box is assumed, not derived. An input.
- In three dimensions `q` points in the first direction; the integral does not depend on the
  direction by rotational invariance, which is not proven here.

## Main results
- `integrable_lindhardIntegrand₁`, `lindhard₁_eq`
- `tendsto_lindhard₁_twoFermi`: **the divergence at `2k_F`**
- `integrable_lindhardIntegrand₃`, `lindhard₃_eq`

The properties of `F` are in `LindhardFunction.lean`.

## References
- J. Lindhard, Mat. Fys. Medd. Dan. Vid. Selsk. **28**, no. 8 (1954)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 17
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronResponse

open MeasureTheory Set Filter intervalIntegral
open scoped Real Topology

/-- The occupation of the momentum `k` in the Fermi sea of radius `k_F` in one dimension. -/
noncomputable def fermiSea (kF k : ℝ) : ℝ := if |k| < kF then 1 else 0

/-- The integrand `(f_k - f_{k+q})/(ε_{k+q} - ε_k)` in one dimension. -/
noncomputable def lindhardIntegrand₁ (ħ m kF q k : ℝ) : ℝ :=
  (fermiSea kF k - fermiSea kF (k + q))
    / (ħ ^ 2 * (k + q) ^ 2 / (2 * m) - ħ ^ 2 * k ^ 2 / (2 * m))

/-- **Lindhard's function in one dimension** `2 ∫ dk/(2π) (f_k - f_{k+q})/(ε_{k+q} - ε_k)`. -/
noncomputable def lindhard₁ (ħ m kF q : ℝ) : ℝ :=
  2 * (∫ k, lindhardIntegrand₁ ħ m kF q k) / (2 * π)

variable {ħ m kF q : ℝ}

/-- The half of `(f_k - f_{k+q})/(2k + q)` above the point of symmetry `-q/2`. -/
private theorem integral_eq_two_mul_of_reflect {g G : ℝ → ℝ} (q : ℝ) (hG : Integrable G)
    (h : ∀ᵐ k, g k = G k + G (-q - k)) : Integrable g ∧ ∫ k, g k = 2 * ∫ k, G k := by
  have hG' : Integrable fun k => G (-q - k) := hG.comp_sub_left (-q)
  refine ⟨(hG.add hG').congr (h.mono fun k hk => hk.symm), ?_⟩
  rw [integral_congr_ae h, integral_add hG hG', integral_sub_left_eq_self G volume (-q), two_mul]

private theorem sea_reflect (hq : 0 < q) (h2 : q ≠ 2 * kF) :
    let G := (Ioc (if q < 2 * kF then kF - q else -kF) kF).indicator fun k => (2 * k + q)⁻¹
    ∀ᵐ k, (fermiSea kF k - fermiSea kF (k + q)) / (2 * k + q) = G k + G (-q - k) := by
  intro G
  set L := if q < 2 * kF then kF - q else -kF with hL
  have hLq : -q / 2 < L := by
    rw [hL]
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 h) h2.symm
      linarith
  have hG : G = (Ioc L kF).indicator fun k => (2 * k + q)⁻¹ := rfl
  clear_value G
  -- the statement above the point of symmetry
  have key : ∀ k, -q / 2 < k → k ≠ kF → k ≠ -kF → k ≠ kF - q →
      (fermiSea kF k - fermiSea kF (k + q)) / (2 * k + q) = G k := by
    intro k hk h1 h3 h4
    have hkq : |k| < k + q := abs_lt.2 ⟨by linarith, by linarith⟩
    have hsea : fermiSea kF (k + q) = if k + q < kF then 1 else 0 := by
      rw [fermiSea, abs_of_pos ((abs_nonneg k).trans_lt hkq)]
    have hmem : k ∈ Ioc L kF ↔ |k| < kF ∧ ¬k + q < kF := by
      rw [mem_Ioc, abs_lt, not_lt, hL]
      split_ifs with h
      · constructor
        · rintro ⟨a, b⟩
          exact ⟨⟨by linarith, lt_of_le_of_ne b h1⟩, by linarith⟩
        · rintro ⟨⟨a, b⟩, c⟩
          exact ⟨lt_of_le_of_ne (by linarith) h4.symm, b.le⟩
      · constructor
        · rintro ⟨a, b⟩
          have := not_lt.1 h
          exact ⟨⟨a, lt_of_le_of_ne b h1⟩, by linarith⟩
        · rintro ⟨⟨a, b⟩, -⟩
          exact ⟨a, b.le⟩
    have hind : fermiSea kF k - fermiSea kF (k + q) = if k ∈ Ioc L kF then 1 else 0 := by
      rw [hsea, fermiSea]
      by_cases ha : |k| < kF
      · by_cases hb : k + q < kF
        · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_right (fun h => (hmem.1 h).2 hb), sub_self]
        · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left (hmem.2 ⟨ha, hb⟩), sub_zero]
      · have hb : ¬k + q < kF := fun hb => ha (hkq.trans hb)
        rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (fun h => ha (hmem.1 h).1), sub_zero]
    rw [hind, hG]
    simp only [indicator_apply]
    split_ifs
    · rw [one_div]
    · rw [zero_div]
  have hfin : ∀ᵐ k : ℝ, k ∉ ({kF, -kF, kF - q, -q - kF, -q - -kF, -q - (kF - q), -q / 2}
      : Set ℝ) :=
    (Set.toFinite _).countable.ae_notMem _
  filter_upwards [hfin] with k hk
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hk
  obtain ⟨h1, h3, h4, h5, h6, h7, h8⟩ := hk
  have hzero : ∀ k, k ≤ -q / 2 → G k = 0 := fun k hk => by
    rw [hG]
    exact indicator_of_notMem (fun h : k ∈ Ioc L kF => absurd (h.1.trans_le hk) (not_lt.2 hLq.le)) _
  rcases lt_or_gt_of_ne h8 with h | h
  · have h' : -q / 2 < -q - k := by linarith
    have hr := key (-q - k) h' (fun e => h5 (by linarith)) (fun e => h6 (by linarith))
      (fun e => h7 (by linarith))
    rw [hzero k h.le, zero_add, ← hr]
    have e1 : fermiSea kF (-q - k) = fermiSea kF (k + q) := by
      rw [fermiSea, fermiSea, show -q - k = -(k + q) by ring, abs_neg]
    have e2 : fermiSea kF (-q - k + q) = fermiSea kF k := by
      rw [fermiSea, fermiSea, show -q - k + q = -k by ring, abs_neg]
    have e3 : 2 * (-q - k) + q = -(2 * k + q) := by ring
    rw [e1, e2, e3, div_neg, ← neg_div, neg_sub]
  · rw [hzero (-q - k) (by linarith), add_zero]
    exact key k h h1 h3 h4

private theorem integral_sea (hq : 0 < q) (hkF : 0 < kF) (h2 : q ≠ 2 * kF) :
    Integrable (fun k => (fermiSea kF k - fermiSea kF (k + q)) / (2 * k + q)) ∧
      ∫ k, (fermiSea kF k - fermiSea kF (k + q)) / (2 * k + q)
        = Real.log |(2 * kF + q) / (2 * kF - q)| := by
  set L := if q < 2 * kF then kF - q else -kF with hL
  have hL2 : 2 * L + q = |2 * kF - q| := by
    rw [hL]
    split_ifs with h
    · rw [abs_of_pos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have habs : 0 < |2 * kF - q| := abs_pos.2 (sub_ne_zero.2 h2.symm)
  have hLk : L ≤ kF := by
    rw [hL]
    split_ifs <;> linarith
  have hpos : ∀ k ∈ Icc L kF, 0 < 2 * k + q := fun k hk => by linarith [hk.1]
  have hcont : ContinuousOn (fun k : ℝ => (2 * k + q)⁻¹) (Icc L kF) :=
    ContinuousOn.inv₀ (by fun_prop) fun k hk => (hpos k hk).ne'
  have hG : Integrable ((Ioc L kF).indicator fun k => (2 * k + q)⁻¹) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  obtain ⟨hi, he⟩ := integral_eq_two_mul_of_reflect q hG (sea_reflect hq h2)
  refine ⟨hi, he.trans ?_⟩
  rw [MeasureTheory.integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hLk,
    intervalIntegral.integral_comp_mul_add (fun t => t⁻¹) two_ne_zero,
    integral_inv_of_pos (by rw [hL2]; exact habs) (by positivity), hL2, smul_eq_mul,
    abs_div, abs_of_pos (by positivity : 0 < 2 * kF + q)]
  ring

private theorem lindhardIntegrand₁_eq (ħ m kF q k : ℝ) :
    lindhardIntegrand₁ ħ m kF q k
      = 2 * m / (ħ ^ 2 * q) * ((fermiSea kF k - fermiSea kF (k + q)) / (2 * k + q)) := by
  have e : ħ ^ 2 * (k + q) ^ 2 / (2 * m) - ħ ^ 2 * k ^ 2 / (2 * m)
      = ħ ^ 2 * q * (2 * k + q) / (2 * m) := by ring
  rw [lindhardIntegrand₁, e, div_div_eq_mul_div, div_mul_div_comm, mul_comm (2 * m)]

theorem integrable_lindhardIntegrand₁ (ħ m : ℝ) (hq : 0 < q) (hkF : 0 < kF) (h2 : q ≠ 2 * kF) :
    Integrable (lindhardIntegrand₁ ħ m kF q) :=
  ((integral_sea hq hkF h2).1.const_mul (2 * m / (ħ ^ 2 * q))).congr
    (ae_of_all _ fun k => (lindhardIntegrand₁_eq ħ m kF q k).symm)

/-- **Lindhard's function in one dimension**:
`χ(q) = (2m/(π ħ² q)) log |(2k_F + q)/(2k_F - q)|`. -/
theorem lindhard₁_eq (ħ m : ℝ) (hq : 0 < q) (hkF : 0 < kF) (h2 : q ≠ 2 * kF) :
    lindhard₁ ħ m kF q
      = 2 * m / (π * ħ ^ 2 * q) * Real.log |(2 * kF + q) / (2 * kF - q)| := by
  simp only [lindhard₁, lindhardIntegrand₁_eq, MeasureTheory.integral_const_mul,
    (integral_sea hq hkF h2).2]
  ring

/-- **The susceptibility of a one-dimensional metal diverges at `q = 2k_F`**, the wave number of
Peierls's distortion. -/
theorem tendsto_lindhard₁_twoFermi (hħ : 0 < ħ) (hm : 0 < m) (hkF : 0 < kF) :
    Tendsto (lindhard₁ ħ m kF) (𝓝[≠] (2 * kF)) atTop := by
  have h2k : (0 : ℝ) < 2 * kF := by positivity
  have hpos : ∀ᶠ q in 𝓝[≠] (2 * kF), 0 < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2k)
  have hlog : Tendsto (fun q => Real.log |(2 * kF + q) / (2 * kF - q)|) (𝓝[≠] (2 * kF))
      atTop := by
    have h1 : Tendsto (fun q => Real.log |2 * kF + q|) (𝓝[≠] (2 * kF))
        (𝓝 (Real.log |2 * kF + 2 * kF|)) := by
      have hne : |2 * kF + 2 * kF| ≠ 0 := (abs_pos.2 (by positivity)).ne'
      exact (((continuous_const.add continuous_id).abs.tendsto _).log hne).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun q => Real.log (2 * kF - q)) (𝓝[≠] (2 * kF)) atBot := by
      refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h : Tendsto (fun q => 2 * kF - q) (𝓝 (2 * kF)) (𝓝 (2 * kF - 2 * kF)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun q hq => sub_ne_zero.2 (Ne.symm hq)
    refine (h1.add_atTop (tendsto_neg_atBot_atTop.comp h2)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hpos] with q (hq : q ≠ 2 * kF) hq0
    have ha : |2 * kF + q| ≠ 0 := (abs_pos.2 (by positivity)).ne'
    have hb : |2 * kF - q| ≠ 0 := (abs_pos.2 (sub_ne_zero.2 hq.symm)).ne'
    rw [abs_div, Real.log_div ha hb, Real.log_abs (2 * kF - q), Function.comp_apply]
    ring
  have hc : Tendsto (fun q => 2 * m / (π * ħ ^ 2 * q)) (𝓝[≠] (2 * kF))
      (𝓝 (2 * m / (π * ħ ^ 2 * (2 * kF)))) := by
    have hne : π * ħ ^ 2 * (2 * kF) ≠ 0 := by positivity
    exact (tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_id) hne).mono_left
      nhdsWithin_le_nhds
  refine (hc.pos_mul_atTop (by positivity) hlog).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hpos] with q (hq : q ≠ 2 * kF) hq0
  rw [lindhard₁_eq ħ m hq0 hkF hq]

/-! ### Three dimensions -/

/-- The momentum `(z, p)` with the component `z` along `q` and `p` perpendicular to it. -/
abbrev Momentum₃ := ℝ × EuclideanSpace ℝ (Fin 2)

/-- The occupation of the momentum `(z, p)` in the Fermi sea of radius `k_F`. -/
noncomputable def fermiBall (kF z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z ^ 2 + ‖p‖ ^ 2 < kF ^ 2 then 1 else 0

/-- The integrand `(f_k - f_{k+q})/(ε_{k+q} - ε_k)` in three dimensions, `q` in the first
direction. -/
noncomputable def lindhardIntegrand₃ (ħ m kF q : ℝ) (k : Momentum₃) : ℝ :=
  (fermiBall kF k.1 k.2 - fermiBall kF (k.1 + q) k.2)
    / (ħ ^ 2 * ((k.1 + q) ^ 2 + ‖k.2‖ ^ 2) / (2 * m) - ħ ^ 2 * (k.1 ^ 2 + ‖k.2‖ ^ 2) / (2 * m))

/-- **Lindhard's function in three dimensions**
`2 ∫ d³k/(2π)³ (f_k - f_{k+q})/(ε_{k+q} - ε_k)`. -/
noncomputable def lindhard₃ (ħ m kF q : ℝ) : ℝ :=
  2 * (∫ k, lindhardIntegrand₃ ħ m kF q k) / (2 * π) ^ 3

/-- The area `π (k_F² - z²)₊` of the slice of the Fermi ball. -/
private noncomputable def sliceArea (kF z : ℝ) : ℝ := π * max (kF ^ 2 - z ^ 2) 0

private theorem fermiBall_eq (kF z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fermiBall kF z p
      = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(kF ^ 2 - z ^ 2)).indicator
        (fun _ => 1) p := by
  have key : z ^ 2 + ‖p‖ ^ 2 < kF ^ 2
      ↔ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(kF ^ 2 - z ^ 2) := by
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_sub_iff_add_lt']
  rw [fermiBall]
  split_ifs with h
  · rw [indicator_of_mem (key.1 h)]
  · rw [indicator_of_notMem (mt key.2 h)]

private theorem integrable_fermiBall (kF z : ℝ) : Integrable (fermiBall kF z) := by
  have h : fermiBall kF z = (Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
      √(kF ^ 2 - z ^ 2)).indicator fun _ => 1 := funext (fermiBall_eq kF z)
  rw [h, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  exact integrableOn_const measure_ball_lt_top.ne

private theorem integral_fermiBall (kF z : ℝ) : ∫ p, fermiBall kF z p = sliceArea kF z := by
  simp only [fermiBall_eq]
  rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one,
    measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal Real.pi_pos.le,
    sliceArea, mul_comm]
  congr 1
  rcases le_total 0 (kF ^ 2 - z ^ 2) with h | h
  · rw [Real.sq_sqrt h, max_eq_left h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, max_eq_right h, zero_pow two_ne_zero]

/-- The slices of the two Fermi balls are nested discs. -/
private theorem integral_abs_fermiBall_sub (kF z w : ℝ) :
    ∫ p, |fermiBall kF z p - fermiBall kF w p| = |sliceArea kF z - sliceArea kF w| := by
  have key : ∀ z w : ℝ, w ^ 2 ≤ z ^ 2 →
      ∫ p, |fermiBall kF z p - fermiBall kF w p| = |sliceArea kF z - sliceArea kF w| := by
    intro z w h
    have hle : ∀ p, fermiBall kF z p ≤ fermiBall kF w p := fun p => by
      unfold fermiBall
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1 (fun h1 => h2 (by linarith))
      · exact zero_le_one
      · exact le_rfl
    have hA : sliceArea kF z ≤ sliceArea kF w :=
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) Real.pi_pos.le
    have e : ∀ p, |fermiBall kF z p - fermiBall kF w p| = fermiBall kF w p - fermiBall kF z p :=
      fun p => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle p))]
    simp only [e]
    rw [integral_sub (integrable_fermiBall _ _) (integrable_fermiBall _ _), integral_fermiBall,
      integral_fermiBall, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hA)]
  rcases le_total (w ^ 2) (z ^ 2) with h | h
  · exact key z w h
  · simp only [abs_sub_comm (fermiBall kF z _), abs_sub_comm (sliceArea kF z)]
    exact key w z h

private theorem abs_sliceArea_sub_le (kF z w : ℝ) :
    |sliceArea kF z - sliceArea kF w| ≤ π * |w ^ 2 - z ^ 2| := by
  rw [sliceArea, sliceArea, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) Real.pi_pos.le
  rw [sub_sub_sub_cancel_left]

private theorem sliceArea_eq_zero {z : ℝ} (hkF : 0 ≤ kF) (h : kF ≤ |z|) : sliceArea kF z = 0 := by
  have h' := pow_le_pow_left₀ hkF h 2
  rw [sq_abs] at h'
  rw [sliceArea, max_eq_right (sub_nonpos.2 h'), mul_zero]

private theorem measurable_sliceArea (kF : ℝ) : Measurable (sliceArea kF) := by
  unfold sliceArea
  fun_prop

private theorem measurable_fermiBall (kF c : ℝ) :
    Measurable fun k : Momentum₃ => fermiBall kF (k.1 + c) k.2 := by
  have h : Measurable fun k : Momentum₃ => (k.1 + c) ^ 2 + ‖k.2‖ ^ 2 :=
    ((measurable_fst.add_const c).pow_const 2).add (measurable_snd.norm.pow_const 2)
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const

private theorem integral_norm_slice (kF q z : ℝ) :
    ∫ p, ‖(fermiBall kF z p - fermiBall kF (z + q) p) / (2 * z + q)‖
      = |sliceArea kF z - sliceArea kF (z + q)| / |2 * z + q| := by
  simp only [Real.norm_eq_abs, abs_div]
  rw [MeasureTheory.integral_div, integral_abs_fermiBall_sub]

private theorem integral_slice (kF q z : ℝ) :
    ∫ p, (fermiBall kF z p - fermiBall kF (z + q) p) / (2 * z + q)
      = (sliceArea kF z - sliceArea kF (z + q)) / (2 * z + q) := by
  rw [MeasureTheory.integral_div, integral_sub (integrable_fermiBall _ _)
    (integrable_fermiBall _ _), integral_fermiBall, integral_fermiBall]

private theorem abs_slice_le (hkF : 0 ≤ kF) (hq : 0 < q) (z : ℝ) :
    |sliceArea kF z - sliceArea kF (z + q)| / |2 * z + q|
      ≤ (Icc (-kF - q) kF).indicator (fun _ => π * q) z := by
  by_cases hz : z ∈ Icc (-kF - q) kF
  · rw [indicator_of_mem hz]
    refine div_le_of_le_mul₀ (abs_nonneg _) (by positivity)
      ((abs_sliceArea_sub_le _ _ _).trans_eq ?_)
    have e : (z + q) ^ 2 - z ^ 2 = q * (2 * z + q) := by ring
    rw [e, abs_mul, abs_of_pos hq, mul_assoc]
  · have h1 : kF ≤ |z| ∧ kF ≤ |z + q| := by
      rcases not_and_or.1 hz with h | h
      · rw [not_le] at h
        exact ⟨(by linarith : kF ≤ -z).trans (neg_le_abs z),
          (by linarith : kF ≤ -(z + q)).trans (neg_le_abs _)⟩
      · rw [not_le] at h
        exact ⟨h.le.trans (le_abs_self z), (by linarith : kF ≤ z + q).trans (le_abs_self _)⟩
    rw [indicator_of_notMem hz, sliceArea_eq_zero hkF h1.1, sliceArea_eq_zero hkF h1.2,
      sub_self, abs_zero, zero_div]

attribute [local irreducible] fermiBall in
/-- The integral of `(f_k - f_{k+q})/(2z + q)` over the ball, sliced perpendicular to `q`. -/
private theorem integrable_slices (hkF : 0 ≤ kF) (hq : 0 < q) :
    Integrable (fun k : Momentum₃ =>
      (fermiBall kF k.1 k.2 - fermiBall kF (k.1 + q) k.2) / (2 * k.1 + q)) := by
  have hmeas : Measurable fun k : Momentum₃ =>
      (fermiBall kF k.1 k.2 - fermiBall kF (k.1 + q) k.2) / (2 * k.1 + q) := by
    have h0 := measurable_fermiBall kF 0
    simp only [add_zero] at h0
    exact (h0.sub (measurable_fermiBall kF q)).div
      ((measurable_fst.const_mul 2).add_const q)
  rw [Measure.volume_eq_prod]
  have hslice : ∀ z, Integrable fun p =>
      (fermiBall kF z p - fermiBall kF (z + q) p) / (2 * z + q) := fun z =>
    ((integrable_fermiBall kF z).sub (integrable_fermiBall kF (z + q))).div_const (2 * z + q)
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ hslice, ?_⟩
  simp only [integral_norm_slice]
  refine Integrable.mono' (g := (Icc (-kF - q) kF).indicator fun _ => π * q) ?_ ?_
    (ae_of_all _ fun z => ?_)
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const measure_Icc_lt_top.ne
  · have h1 := measurable_sliceArea kF
    exact (((h1.sub (h1.comp (measurable_add_const q))).norm).div
      ((measurable_id.const_mul 2).add_const q).norm).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact abs_slice_le hkF hq z

private theorem integral_slices_eq (hkF : 0 ≤ kF) (hq : 0 < q) :
    ∫ k : Momentum₃, (fermiBall kF k.1 k.2 - fermiBall kF (k.1 + q) k.2) / (2 * k.1 + q)
      = ∫ z, (sliceArea kF z - sliceArea kF (z + q)) / (2 * z + q) := by
  have hint := integrable_slices hkF hq
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp only [integral_slice]

/-- `∫_L^{k_F} π (k_F² - z²)/(2z + q) dz`, also at `q = 2k_F`. -/
private theorem integral_cap (hkF : 0 < kF) (hq : 0 < q) :
    let L := if q < 2 * kF then kF - q else -kF
    ∫ z in L..kF, (kF ^ 2 - z ^ 2) / (2 * z + q)
      = (kF ^ 2 - q ^ 2 / 4) / 2 * Real.log |(2 * kF + q) / (2 * kF - q)|
        - (kF ^ 2 - L ^ 2) / 4 + q * (kF - L) / 4 := by
  intro L
  rcases eq_or_ne q (2 * kF) with h2 | h2
  · have hL : L = -kF := by simp [L, h2]
    have e : ∫ z in L..kF, (kF ^ 2 - z ^ 2) / (2 * z + q) = ∫ z in L..kF, (kF - z) / 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ z : ℝ, z ≠ -kF := Measure.ae_ne volume (-kF)
      filter_upwards [this] with z hz _
      have h : z + kF ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
      have e1 : kF ^ 2 - z ^ 2 = (kF - z) * (z + kF) := by ring
      have e2 : 2 * z + q = 2 * (z + kF) := by
        rw [h2]
        ring
      rw [e1, e2, mul_div_mul_right _ _ h]
    rw [e, intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id, hL, h2,
      smul_eq_mul]
    ring
  have hL2 : 2 * L + q = |2 * kF - q| := by
    simp only [L]
    split_ifs with h
    · rw [abs_of_pos (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have habs : 0 < |2 * kF - q| := abs_pos.2 (sub_ne_zero.2 h2.symm)
  have hLk : L ≤ kF := by
    simp only [L]
    split_ifs <;> linarith
  have hpos : ∀ z ∈ uIcc L kF, 2 * z + q ≠ 0 := fun z hz => by
    rw [uIcc_of_le hLk] at hz
    exact (by linarith [hz.1] : 0 < 2 * z + q).ne'
  have e : ∫ z in L..kF, (kF ^ 2 - z ^ 2) / (2 * z + q)
      = ∫ z in L..kF, ((kF ^ 2 - q ^ 2 / 4) * (2 * z + q)⁻¹ - z / 2 + q / 4) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    have h : (2 * z + q) * (2 * z + q)⁻¹ = 1 := mul_inv_cancel₀ (hpos z hz)
    rw [div_eq_mul_inv]
    linear_combination (q / 4 - z / 2) * h
  have hi : IntervalIntegrable (fun z => (kF ^ 2 - q ^ 2 / 4) * (2 * z + q)⁻¹) volume L kF :=
    (ContinuousOn.intervalIntegrable ((ContinuousOn.inv₀ (by fun_prop) hpos))).const_mul _
  have hz : IntervalIntegrable (fun z : ℝ => z / 2) volume L kF :=
    intervalIntegral.intervalIntegrable_id.div_const 2
  have hlog : ∫ z in L..kF, (2 * z + q)⁻¹
      = Real.log |(2 * kF + q) / (2 * kF - q)| / 2 := by
    rw [intervalIntegral.integral_comp_mul_add (fun t => t⁻¹) two_ne_zero,
      integral_inv_of_pos (by rw [hL2]; exact habs) (by positivity), hL2, smul_eq_mul, abs_div,
      abs_of_pos (by positivity : 0 < 2 * kF + q)]
    ring
  rw [e, intervalIntegral.integral_add (hi.sub hz) intervalIntegrable_const,
    intervalIntegral.integral_sub hi hz, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const, hlog, smul_eq_mul]
  ring

private theorem integral_slices (hkF : 0 < kF) (hq : 0 < q) :
    ∫ z, (sliceArea kF z - sliceArea kF (z + q)) / (2 * z + q)
      = π * (kF * q + (kF ^ 2 - q ^ 2 / 4) * Real.log |(2 * kF + q) / (2 * kF - q)|) := by
  set g := fun z => (sliceArea kF z - sliceArea kF (z + q)) / (2 * z + q) with hg
  set G := (Ioi (-q / 2)).indicator g with hG
  -- `g` is symmetric about `-q/2`
  have hsym : ∀ z, g (-q - z) = g z := by
    intro z
    have h1 : sliceArea kF (-q - z) = sliceArea kF (z + q) := by
      rw [sliceArea, sliceArea, show -q - z = -(z + q) by ring, neg_sq]
    have h2 : sliceArea kF (-q - z + q) = sliceArea kF z := by
      rw [sliceArea, sliceArea, show -q - z + q = -z by ring, neg_sq]
    have h3 : 2 * (-q - z) + q = -(2 * z + q) := by ring
    rw [hg]
    dsimp only
    rw [h1, h2, h3, div_neg, ← neg_div, neg_sub]
  have hGint : Integrable g := by
    have hint := integrable_slices hkF.le hq
    rw [Measure.volume_eq_prod] at hint
    have h := hint.integral_prod_left
    simp only [integral_slice] at h
    exact h
  have hGG : Integrable G := hGint.indicator measurableSet_Ioi
  have href : ∀ᵐ z, g z = G z + G (-q - z) := by
    have : ∀ᵐ z : ℝ, z ≠ -q / 2 := Measure.ae_ne volume (-q / 2)
    filter_upwards [this] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · rw [hG, indicator_of_notMem (notMem_Ioi.2 h.le),
        indicator_of_mem (mem_Ioi.2 (by linarith)), zero_add, hsym]
    · rw [hG, indicator_of_mem (mem_Ioi.2 h),
        indicator_of_notMem (notMem_Ioi.2 (by linarith)), add_zero]
  rw [(integral_eq_two_mul_of_reflect q hGG href).2, hG,
    MeasureTheory.integral_indicator measurableSet_Ioi]
  -- the half above `-q/2`
  set L := if q < 2 * kF then kF - q else -kF with hL
  have hLk : L ≤ kF := by
    rw [hL]
    split_ifs <;> linarith
  have hLq : -q / 2 ≤ L := by
    rw [hL]
    split_ifs <;> linarith
  have htail : ∫ z in Ioi (-q / 2), g z = ∫ z in Ioc (-q / 2) kF, g z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun z hz => ?_
    have h1 : -q / 2 < z := hz.1
    have h2 : kF < z := lt_of_not_ge fun h => hz.2 ⟨h1, h⟩
    rw [hg]
    dsimp only
    rw [sliceArea_eq_zero hkF.le (h2.le.trans (le_abs_self z)),
      sliceArea_eq_zero hkF.le ((by linarith : kF ≤ z + q).trans (le_abs_self _)), sub_self,
      zero_div]
  rw [htail, ← intervalIntegral.integral_of_le (hLq.trans hLk),
    ← intervalIntegral.integral_add_adjacent_intervals (b := L) hGint.intervalIntegrable
      hGint.intervalIntegrable]
  -- below `L`: both momenta are inside, or both outside
  have hlow : ∫ z in (-q / 2)..L, g z = π * q * (if q < 2 * kF then kF - q / 2 else 0) := by
    have hsq : ∀ a : ℝ, |a| ≤ kF → sliceArea kF a = π * (kF ^ 2 - a ^ 2) := fun a ha => by
      have h := pow_le_pow_left₀ (abs_nonneg a) ha 2
      rw [sq_abs] at h
      rw [sliceArea, max_eq_left (sub_nonneg.2 h)]
    have hae : ∀ᵐ z : ℝ, z ≠ -q / 2 := Measure.ae_ne volume (-q / 2)
    split_ifs with h
    · have hLe : L = kF - q := by rw [hL, ite_eq_left h]
      have e : ∫ z in (-q / 2)..L, g z = ∫ _ in (-q / 2)..L, π * q := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hae] with z hz hmem
        rw [uIoc_of_le hLq] at hmem
        have h1 := hmem.1
        have h2 := hmem.2
        have h0 : 2 * z + q ≠ 0 := (by linarith : 0 < 2 * z + q).ne'
        rw [hg]
        dsimp only
        rw [hsq z (abs_le.2 ⟨by linarith, by linarith⟩),
          hsq (z + q) (abs_le.2 ⟨by linarith, by linarith⟩), div_eq_iff h0]
        ring
      rw [e, intervalIntegral.integral_const, smul_eq_mul, hLe]
      ring
    · have hLe : L = -kF := by rw [hL, ite_eq_right h]
      rw [mul_zero]
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hmem => ?_)
      rw [uIoc_of_le hLq] at hmem
      have h1 := hmem.1
      have h2 := hmem.2
      rw [not_lt] at h
      rw [hg]
      dsimp only
      rw [sliceArea_eq_zero hkF.le ((by linarith : kF ≤ -z).trans (neg_le_abs z)),
        sliceArea_eq_zero hkF.le ((by linarith : kF ≤ z + q).trans (le_abs_self _)), sub_self,
        zero_div]
  have hhigh : ∫ z in L..kF, g z = π * ∫ z in L..kF, (kF ^ 2 - z ^ 2) / (2 * z + q) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hmem => ?_)
    rw [uIoc_of_le hLk] at hmem
    have h1 := hmem.1
    have h2 := hmem.2
    have hz : |z| ≤ kF := abs_le.2 ⟨by
      have : -kF ≤ L := by
        rw [hL]
        split_ifs <;> linarith
      linarith, h2⟩
    have hz' : kF ≤ |z + q| := by
      have : kF ≤ L + q := by
        rw [hL]
        split_ifs with h
        · linarith
        · linarith [not_lt.1 h]
      exact (by linarith : kF ≤ z + q).trans (le_abs_self _)
    have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rw [sq_abs] at h
    rw [hg]
    dsimp only
    rw [sliceArea_eq_zero hkF.le hz', sub_zero, sliceArea, max_eq_left (sub_nonneg.2 h),
      mul_div_assoc]
  rw [hlow, hhigh, integral_cap hkF hq]
  rcases lt_or_ge q (2 * kF) with h | h
  · simp only [ite_eq_left h]
    ring
  · simp only [ite_eq_right h.not_gt]
    ring

private theorem lindhardIntegrand₃_eq (ħ m kF q : ℝ) (k : Momentum₃) :
    lindhardIntegrand₃ ħ m kF q k = 2 * m / (ħ ^ 2 * q)
      * ((fermiBall kF k.1 k.2 - fermiBall kF (k.1 + q) k.2) / (2 * k.1 + q)) := by
  have e : ħ ^ 2 * ((k.1 + q) ^ 2 + ‖k.2‖ ^ 2) / (2 * m)
        - ħ ^ 2 * (k.1 ^ 2 + ‖k.2‖ ^ 2) / (2 * m)
      = ħ ^ 2 * q * (2 * k.1 + q) / (2 * m) := by ring
  rw [lindhardIntegrand₃, e, div_div_eq_mul_div, div_mul_div_comm, mul_comm (2 * m)]

theorem integrable_lindhardIntegrand₃ (ħ m : ℝ) (hkF : 0 ≤ kF) (hq : 0 < q) :
    Integrable (lindhardIntegrand₃ ħ m kF q) :=
  ((integrable_slices hkF hq).const_mul (2 * m / (ħ ^ 2 * q))).congr
    (ae_of_all _ fun k => (lindhardIntegrand₃_eq ħ m kF q k).symm)

/-- **Lindhard's function in three dimensions**:
`χ(q) = (m k_F/(π² ħ²)) (½ + ((1 - x²)/(4x)) log |(1 + x)/(1 - x)|)`, `x = q/(2k_F)`. -/
theorem lindhard₃_eq (ħ m : ℝ) (hkF : 0 < kF) (hq : 0 < q) :
    lindhard₃ ħ m kF q = m * kF / (π ^ 2 * ħ ^ 2)
      * (1 / 2 + (1 - (q / (2 * kF)) ^ 2) / (4 * (q / (2 * kF)))
        * Real.log |(1 + q / (2 * kF)) / (1 - q / (2 * kF))|) := by
  have hratio : (1 + q / (2 * kF)) / (1 - q / (2 * kF)) = (2 * kF + q) / (2 * kF - q) := by
    have h2 : (2 * kF) ≠ 0 := by positivity
    have e1 : 1 + q / (2 * kF) = (2 * kF + q) / (2 * kF) := by
      field_simp
    have e2 : 1 - q / (2 * kF) = (2 * kF - q) / (2 * kF) := by
      field_simp
    rw [e1, e2, div_div_div_cancel_right₀ h2]
  simp only [lindhard₃, lindhardIntegrand₃_eq, MeasureTheory.integral_const_mul,
    integral_slices_eq hkF.le hq, integral_slices hkF hq, hratio]
  have := Real.pi_ne_zero
  have := hkF.ne'
  have := hq.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.ElectronResponse
