module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.Monotone.Union
public import PhysicsMath.CondensedMatter.ElectronResponse.Lindhard3D
public import PhysicsMath.CondensedMatter.Electrons.FreeElectronGas

/-!
# Screening and Kohn's anomaly

Lindhard's function in three dimensions is `χ(q) = (m k_F/(π² ħ²)) F(q/2k_F)` with

`F(x) = ½ + ((1 - x²)/(4x)) log |(1 + x)/(1 - x)|`.

For long waves `F → 1`: `χ(0)` is the density of states at the Fermi energy, so that a slowly
varying potential changes the local filling as in Thomas and Fermi's theory. `F` decreases from
`1` through `F(1) = ½`; it is continuous, but its slope is infinite at `x = 1`, at the diameter
`q = 2k_F` of the Fermi sphere (Kohn's anomaly).

## Physical assumptions
Those of `Lindhard3D.lean`.

## Main results
- `lindhard₃_eq_lindhardF`, `tendsto_lindhard₃_zero`: **`χ(0)` is the density of states**
- `lindhardF_one`, `continuousOn_lindhardF`, `strictAntiOn_lindhardF`
- `hasDerivAt_lindhardF`, `tendsto_deriv_lindhardF_one`: **Kohn's anomaly**

## Not covered
The screening of a charge by interacting electrons, the length `1/k_TF` with
`k_TF² = e² g(ε_F)`, and Friedel's oscillations. Electrons on a line, where the anomaly is a
divergence, are in `ChargeDensityWaves/LineResponse.lean`.

## References
- W. Kohn, *Image of the Fermi Surface in the Vibration Spectrum of a Metal*, Phys. Rev. Lett.
  **2**, 393 (1959)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 17
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronResponse

open Set Filter
open PhysicsMath.CondensedMatter.Electrons
open scoped Real Topology

/-- `F(x) = ½ + ((1 - x²)/(4x)) log |(1 + x)/(1 - x)|`. The formula gives `F(0) = ½`, which has no
meaning: the limit at `0` is `1` (`tendsto_lindhardF_zero`). -/
noncomputable def lindhardF (x : ℝ) : ℝ :=
  1 / 2 + (1 - x ^ 2) / (4 * x) * Real.log |(1 + x) / (1 - x)|

theorem lindhard₃_eq_lindhardF (ħ m : ℝ) {kF q : ℝ} (hkF : 0 < kF) (hq : 0 < q) :
    lindhard₃ ħ m kF q = m * kF / (π ^ 2 * ħ ^ 2) * lindhardF (q / (2 * kF)) :=
  lindhard₃_eq ħ m hkF hq

theorem lindhardF_one : lindhardF 1 = 1 / 2 := by
  simp [lindhardF]

private theorem log_ratio {x : ℝ} (h1 : 1 + x ≠ 0) (h2 : 1 - x ≠ 0) :
    Real.log |(1 + x) / (1 - x)| = Real.log (1 + x) - Real.log (1 - x) := by
  rw [Real.log_abs, Real.log_div h1 h2]

theorem tendsto_lindhardF_zero : Tendsto lindhardF (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) 2 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hs := hd.tendsto_slope_zero
  have h0 : Tendsto (fun x : ℝ => (1 - x ^ 2) / 4) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
    have h : Continuous fun x : ℝ => (1 - x ^ 2) / 4 := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have h := (h0.mul hs).const_add (1 / 2)
  have e : (1 : ℝ) / 2 + 1 / 4 * 2 = 1 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  have hsmall : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ Ioo (-1 : ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) one_pos)
  filter_upwards [hsmall] with x hx
  have h1 : 1 + x ≠ 0 := by linarith [hx.1]
  have h2 : 1 - x ≠ 0 := by linarith [hx.2]
  simp only [lindhardF, log_ratio h1 h2, zero_add, add_zero, sub_zero, Real.log_one, sub_self,
    smul_eq_mul]
  ring

/-- **For long waves the susceptibility is the density of states at the Fermi energy**. -/
theorem tendsto_lindhard₃_zero {ħ m kF : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hkF : 0 < kF) :
    Tendsto (lindhard₃ ħ m kF) (𝓝[>] 0)
      (𝓝 (freeDensity 1 m ħ (fermiEnergy m ħ kF))) := by
  have e : freeDensity 1 m ħ (fermiEnergy m ħ kF) = m * kF / (π ^ 2 * ħ ^ 2) * 1 := by
    rw [freeDensity_fermiEnergy 1 hm hħ hkF, statesBelow_fermiEnergy 1 hm hħ hkF.le,
      fermiEnergy]
    have := Real.pi_ne_zero
    have := hħ.ne'
    have := hm.ne'
    have := hkF.ne'
    field_simp
  rw [e]
  have hx : Tendsto (fun q => q / (2 * kF)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun q : ℝ => q / (2 * kF) := by fun_prop
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · exact eventually_mem_nhdsWithin.mono fun q (hq : 0 < q) =>
        (div_pos hq (by positivity)).ne'
  refine ((tendsto_lindhardF_zero.comp hx).const_mul _).congr' ?_
  exact eventually_mem_nhdsWithin.mono fun q (hq : 0 < q) =>
    (lindhard₃_eq_lindhardF ħ m hkF hq).symm

/-- A form of `F` for `x > 0` that shows its continuity at `x = 1`. -/
private theorem lindhardF_eq {x : ℝ} (hx : 0 < x) :
    lindhardF x = 1 / 2 + (1 + x) / (4 * x)
      * ((1 - x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x)) := by
  rcases eq_or_ne x 1 with rfl | h
  · simp [lindhardF_one]
  · rw [lindhardF, log_ratio (by positivity) (sub_ne_zero.2 h.symm)]
    ring

theorem continuousOn_lindhardF : ContinuousOn lindhardF (Ioi 0) := by
  refine ContinuousOn.congr (f := fun x => 1 / 2 + (1 + x) / (4 * x)
      * ((1 - x) * Real.log (1 + x) - (1 - x) * Real.log (1 - x))) ?_ fun x hx => lindhardF_eq hx
  have h1 : ContinuousOn (fun x => Real.log (1 + x)) (Ioi (0 : ℝ)) :=
    ContinuousOn.log (by fun_prop) fun x (hx : 0 < x) => (by linarith : 0 < 1 + x).ne'
  have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : ContinuousOn (fun x : ℝ => (1 + x) / (4 * x)) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x (hx : 0 < x) => (by positivity : 4 * x ≠ 0)
  exact continuousOn_const.add
    (h3.mul (((continuousOn_const.sub continuousOn_id).mul h1).sub h2.continuousOn))

/-- The derivative of `F` away from `x = 0` and `x = ±1`. -/
theorem hasDerivAt_lindhardF {x : ℝ} (hx : x ≠ 0) (h1 : 1 + x ≠ 0) (h2 : 1 - x ≠ 0) :
    HasDerivAt lindhardF
      (1 / (2 * x) - (1 + x ^ 2) / (4 * x ^ 2) * Real.log |(1 + x) / (1 - x)|) x := by
  have hl : HasDerivAt (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y))
      (1 / (1 + x) - -1 / (1 - x)) x :=
    (((hasDerivAt_id x).const_add 1).log h1).sub (((hasDerivAt_id x).const_sub 1).log h2)
  have hr : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / (4 * y))
      ((-(2 * x) * (4 * x) - (1 - x ^ 2) * 4) / (4 * x) ^ 2) x := by
    have hn := (hasDerivAt_pow 2 x).const_sub 1
    have hd := (hasDerivAt_id x).const_mul 4
    exact (hn.div hd (mul_ne_zero four_ne_zero hx)).congr_deriv (by simp)
  have h := (hr.mul hl).const_add (1 / 2)
  have e : lindhardF =ᶠ[𝓝 x] fun y =>
      1 / 2 + (1 - y ^ 2) / (4 * y) * (Real.log (1 + y) - Real.log (1 - y)) := by
    have c1 : Continuous fun y : ℝ => 1 + y := by fun_prop
    have c2 : Continuous fun y : ℝ => 1 - y := by fun_prop
    filter_upwards [c1.continuousAt.eventually_ne h1, c2.continuousAt.eventually_ne h2]
      with y hy1 hy2
    rw [lindhardF, log_ratio hy1 hy2]
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  rw [log_ratio h1 h2]
  have : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [this]
  field_simp
  ring

private theorem two_mul_div_lt_log {x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    2 * x / (1 + x ^ 2) < Real.log |(1 + x) / (1 - x)| := by
  have hsq : 0 < 1 + x ^ 2 := by positivity
  rcases lt_or_gt_of_ne h with h | h
  · have h' : 0 < 1 - x := sub_pos.2 h
    have hlog := Real.lt_log_one_add_of_pos (div_pos (mul_pos two_pos hx) h')
    have e1 : 1 + 2 * x / (1 - x) = (1 + x) / (1 - x) := by
      field_simp
      ring
    have e2 : 2 * (2 * x / (1 - x)) / (2 * x / (1 - x) + 2) = 2 * x := by
      have e3 : 2 * x / (1 - x) + 2 = 2 / (1 - x) := by
        field_simp
        ring
      rw [e3]
      field_simp
    rw [e1, e2] at hlog
    rw [abs_of_pos (div_pos (by linarith) h')]
    refine lt_of_le_of_lt ?_ hlog
    exact div_le_self (by positivity) (by linarith [sq_nonneg x])
  · have h' : 0 < x - 1 := sub_pos.2 h
    have hlog := Real.lt_log_one_add_of_pos (div_pos two_pos h')
    have e1 : 1 + 2 / (x - 1) = (x + 1) / (x - 1) := by
      field_simp
      ring
    have e2 : 2 * (2 / (x - 1)) / (2 / (x - 1) + 2) = 2 / x := by
      have e3 : 2 / (x - 1) + 2 = 2 * x / (x - 1) := by
        field_simp
        ring
      rw [e3]
      field_simp
    rw [e1, e2] at hlog
    have e4 : |(1 + x) / (1 - x)| = (x + 1) / (x - 1) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + x), abs_sub_comm, abs_of_pos h', add_comm]
    rw [e4]
    refine lt_of_le_of_lt ?_ hlog
    rw [div_le_div_iff₀ hsq hx]
    linarith

private theorem deriv_lindhardF_neg {x : ℝ} (hx : 0 < x) (h : x ≠ 1) : deriv lindhardF x < 0 := by
  rw [(hasDerivAt_lindhardF hx.ne' (by positivity) (sub_ne_zero.2 h.symm)).deriv, sub_neg]
  have hlog := two_mul_div_lt_log hx h
  have hc : 0 < (1 + x ^ 2) / (4 * x ^ 2) := by positivity
  have e : (1 + x ^ 2) / (4 * x ^ 2) * (2 * x / (1 + x ^ 2)) = 1 / (2 * x) := by
    have := hx.ne'
    have : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [← e]
  exact mul_lt_mul_of_pos_left hlog hc

/-- **Lindhard's function decreases**: shorter waves are screened less. -/
theorem strictAntiOn_lindhardF : StrictAntiOn lindhardF (Ioi 0) := by
  have h1 : StrictAntiOn lindhardF (Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (continuousOn_lindhardF.mono Ioc_subset_Ioi_self) fun x hx => ?_
    rw [interior_Ioc] at hx
    exact deriv_lindhardF_neg hx.1 hx.2.ne
  have h2 : StrictAntiOn lindhardF (Ici 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 1)
      (continuousOn_lindhardF.mono fun x (hx : 1 ≤ x) => lt_of_lt_of_le one_pos hx)
      fun x hx => ?_
    rw [interior_Ici] at hx
    exact deriv_lindhardF_neg (one_pos.trans hx) hx.ne'
  have h := StrictAntiOn.union h1 h2 (isGreatest_Ioc one_pos) isLeast_Ici
  rwa [Ioc_union_Ici_eq_Ioi one_pos] at h

/-- **Kohn's anomaly**: the slope of Lindhard's function is infinite at the diameter of the Fermi
sphere. -/
theorem tendsto_deriv_lindhardF_one : Tendsto (deriv lindhardF) (𝓝[≠] 1) atBot := by
  have hlog : Tendsto (fun x : ℝ => Real.log |(1 + x) / (1 - x)|) (𝓝[≠] 1) atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[≠] 1) (𝓝 (Real.log (1 + 1))) := by
      have c : Continuous fun x : ℝ => 1 + x := by fun_prop
      exact ((c.tendsto 1).log (by norm_num)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[≠] 1) atBot := by
      refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have c : Continuous fun x : ℝ => 1 - x := by fun_prop
        have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
        simpa using this
      · exact eventually_mem_nhdsWithin.mono fun x hx => sub_ne_zero.2 (Ne.symm hx)
    refine (h1.add_atTop (tendsto_neg_atBot_atTop.comp h2)).congr' ?_
    have hpos : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)
    filter_upwards [eventually_mem_nhdsWithin, hpos] with x (hx : x ≠ 1) hx0
    rw [log_ratio (by positivity) (sub_ne_zero.2 hx.symm), Function.comp_apply, sub_eq_add_neg
      (Real.log (1 + x))]
  have hc : Tendsto (fun x : ℝ => (1 + x ^ 2) / (4 * x ^ 2)) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
    have h : ContinuousAt (fun x : ℝ => (1 + x ^ 2) / (4 * x ^ 2)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have e : ((1 : ℝ) + 1 ^ 2) / (4 * 1 ^ 2) = 1 / 2 := by norm_num
    exact e ▸ h.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto (fun x : ℝ => 1 / (2 * x)) (𝓝[≠] 1) (𝓝 (1 / (2 * 1))) := by
    have h : ContinuousAt (fun x : ℝ => 1 / (2 * x)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  refine (hb.add_atBot (tendsto_neg_atTop_atBot.comp (hc.pos_mul_atTop (by norm_num) hlog))).congr'
    ?_
  have hpos : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)
  filter_upwards [eventually_mem_nhdsWithin, hpos] with x (hx : x ≠ 1) hx0
  rw [(hasDerivAt_lindhardF hx0.ne' (by positivity) (sub_ne_zero.2 hx.symm)).deriv,
    Function.comp_apply]
  ring

end PhysicsMath.CondensedMatter.ElectronResponse
