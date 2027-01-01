module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.ReflectionIntegral

/-!
# Lindhard's function of a chain

For free electrons with the energy `ε_k = ħ²k²/(2m)` at zero temperature, filled up to the wave
number `k_F`, the susceptibility to a static potential of wave vector `q` is the sum of
`(f_i - f_j)/(ε_j - ε_i)` of `DensityMatrix.lean` over the plane waves,

`χ(q) = 2 ∫ d^dk/(2π)^d (f_k - f_{k+q})/(ε_{k+q} - ε_k)`,

with the factor `2` of the spin. In one dimension the integrand is integrable for `q ≠ 2k_F`, and
in three dimensions for every `q > 0`; no principal value is needed.

In one dimension `χ(q) = (2m/(π ħ² q)) log |(2k_F + q)/(2k_F - q)|`: it diverges at `q = 2k_F`,
the wave number of Peierls's distortion.

## Physical assumptions
- Those of `DensityMatrix.lean`, at zero temperature.
- The formula for `χ(q)` as an integral over `k`: the thermodynamic limit of the sum over the
  plane waves of a large box is assumed, not derived. An input.

## Main results
- `integrable_lindhardIntegrand₁`, `lindhard₁_eq`
- `tendsto_lindhard₁_twoFermi`: **the divergence at `2k_F`**

Three dimensions are in `Lindhard3D.lean`.

## References
- J. Lindhard, *On the properties of a gas of charged particles*, Mat. Fys. Medd. Dan. Vid. Selsk.
  **28**, no. 8 (1954)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 17
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronResponse

open MeasureTheory Set Filter intervalIntegral
open PhysicsMath.Mathematics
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

private theorem integral_sea (hq : 0 < q) (hkF : 0 ≤ kF) (h2 : q ≠ 2 * kF) :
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

theorem integrable_lindhardIntegrand₁ (ħ m : ℝ) (hq : 0 < q) (hkF : 0 ≤ kF) (h2 : q ≠ 2 * kF) :
    Integrable (lindhardIntegrand₁ ħ m kF q) :=
  ((integral_sea hq hkF h2).1.const_mul (2 * m / (ħ ^ 2 * q))).congr
    (ae_of_all _ fun k => (lindhardIntegrand₁_eq ħ m kF q k).symm)

/-- **Lindhard's function in one dimension**:
`χ(q) = (2m/(π ħ² q)) log |(2k_F + q)/(2k_F - q)|`. -/
theorem lindhard₁_eq (ħ m : ℝ) (hq : 0 < q) (hkF : 0 ≤ kF) (h2 : q ≠ 2 * kF) :
    lindhard₁ ħ m kF q
      = 2 * m / (π * ħ ^ 2 * q) * Real.log |(2 * kF + q) / (2 * kF - q)| := by
  simp only [lindhard₁, lindhardIntegrand₁_eq, MeasureTheory.integral_const_mul,
    (integral_sea hq hkF h2).2]
  ring

/-- **The susceptibility of a one-dimensional metal diverges at `q = 2k_F`**, the wave number of
Peierls's distortion. -/
theorem tendsto_lindhard₁_twoFermi (hħ : ħ ≠ 0) (hm : 0 < m) (hkF : 0 < kF) :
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
  rw [lindhard₁_eq ħ m hq0 hkF.le hq]

end PhysicsMath.CondensedMatter.ElectronResponse
