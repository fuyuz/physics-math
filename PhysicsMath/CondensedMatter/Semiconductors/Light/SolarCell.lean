module

public import PhysicsMath.CondensedMatter.Semiconductors.Light.Emission

/-!
# The solar cell in detailed balance

A cell with the gap `E_g` at the temperature `T_c` sees the sun, a black body at `T_s > T_c`, in
the part `0 < f ≤ 1` of the half space, and surroundings at `T_c` in the rest. It absorbs every
photon above the gap, emits according to its voltage `V = μ/e`, and each absorbed photon that is
not emitted again delivers one electron:

`J/e = f Φ(T_s, 0) + (1 - f) Φ(T_c, 0) - Φ(T_c, eV)`

(up to the factor `1/(4π² ħ³ c²)` of `Φ`). Then there is exactly one open-circuit voltage, with
`0 < eV_oc < E_g`, and **Carnot's bound**: the electrical work is at most `1 - T_c/T_s` times the
net energy received from the sun. For light of one energy `E` alone the bound is reached:
`eV_oc = E (1 - T_c/T_s)`.

## Physical assumptions
- The cell absorbs every photon above the gap and none below, and its only loss is emission
  (radiative recombination): inputs that describe the ideal cell (Shockley and Queisser).
- One electron for every absorbed photon, and the same `μ = eV` everywhere in the cell: inputs.

## Main definitions
- `cellCurrent`

## Main results
- `existsUnique_openCircuit`, `openCircuit_ge` (for `f = 1`)
- `carnot_bound`
- `openCircuit_monochromatic`

## References
- W. Shockley, H. J. Queisser, *Detailed Balance Limit of Efficiency of p-n Junction Solar Cells*,
  J. Appl. Phys. **32**, 510 (1961)
- P. Würfel, *The chemical potential of radiation*, J. Phys. C **15**, 3967 (1982)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- The current of the cell, `J/e` up to the factor `1/(4π² ħ³ c²)`, at `μ = eV`. -/
noncomputable def cellCurrent (Eg Ts Tc f μ : ℝ) : ℝ :=
  f * photonIntegral Eg Ts 0 + (1 - f) * photonIntegral Eg Tc 0 - photonIntegral Eg Tc μ

variable {Eg Ts Tc f μ : ℝ}

/-- A hotter body emits more photons above the gap. -/
theorem photonIntegral_lt_of_lt (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) :
    photonIntegral Eg Tc 0 < photonIntegral Eg Ts 0 := by
  have hTs := hTc.trans h
  have i1 := integrableOn_pow_mul_bose 2 hEg.le hTc hEg
  have i2 := integrableOn_pow_mul_bose 2 hEg.le hTs hEg
  have := setIntegral_Ioi_pos_of_pos (Eg := Eg) (i2.sub i1) fun E (hE : Eg < E) => by
    have E0 : 0 < E := hEg.trans hE
    simp only [Pi.sub_apply, ← mul_sub, sub_zero]
    refine mul_pos (pow_pos E0 2) (sub_pos.2 (strictAntiOn_bose (div_pos E0 hTs)
      (div_pos E0 hTc) (div_lt_div_of_pos_left E0 hTc h)))
  simp only [Pi.sub_apply] at this
  rw [integral_sub i2 i1] at this
  exact sub_pos.1 this

theorem strictAntiOn_cellCurrent (hEg : 0 < Eg) (hTc : 0 < Tc) (Ts f : ℝ) :
    StrictAntiOn (cellCurrent Eg Ts Tc f) (Iio Eg) := fun _ ha _ hb h =>
  sub_lt_sub_left (strictMonoOn_photonIntegral hEg hTc ha hb h) _

/-- Without a voltage the current is positive. -/
theorem cellCurrent_zero_pos (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) (hf : 0 < f) :
    0 < cellCurrent Eg Ts Tc f 0 := by
  have e : cellCurrent Eg Ts Tc f 0
      = f * (photonIntegral Eg Ts 0 - photonIntegral Eg Tc 0) := by
    unfold cellCurrent
    ring
  exact e ▸ mul_pos hf (sub_pos.2 (photonIntegral_lt_of_lt hEg hTc h))

/-- **There is exactly one open-circuit voltage** below the gap, `eV_oc < E_g` (it is positive by
`openCircuit_pos`). -/
theorem existsUnique_openCircuit (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) (hf : 0 < f) :
    ∃! μ, μ < Eg ∧ cellCurrent Eg Ts Tc f μ = 0 := by
  have mono := strictAntiOn_cellCurrent hEg hTc Ts f
  have h0 := cellCurrent_zero_pos hEg hTc h hf
  have lim : Tendsto (fun μ => cellCurrent Eg Ts Tc f μ) (𝓝[<] Eg) atBot := by
    have := tendsto_neg_atTop_atBot.comp (tendsto_photonIntegral_atTop hEg hTc)
    exact (tendsto_atBot_add_const_left (𝓝[<] Eg)
      (f * photonIntegral Eg Ts 0 + (1 - f) * photonIntegral Eg Tc 0) this).congr fun μ => by
      simp only [Function.comp_apply, ← sub_eq_add_neg, cellCurrent]
  obtain ⟨b, hb, hb0⟩ := ((lim.eventually_lt_atBot 0).and (Ioo_mem_nhdsLT hEg)).exists
  have cont : ContinuousOn (cellCurrent Eg Ts Tc f) (Icc 0 b) :=
    continuousOn_const.sub ((continuousOn_photonIntegral hEg hTc).mono
      fun x hx => hx.2.trans_lt hb0.2)
  obtain ⟨μ, hμ, e⟩ := intermediate_value_Icc' hb0.1.le cont ⟨hb.le, h0.le⟩
  have hμE : μ < Eg := hμ.2.trans_lt hb0.2
  exact ⟨μ, ⟨hμE, e⟩, fun ν hν => mono.injOn hν.1 hμE (hν.2.trans e.symm)⟩

/-- The open-circuit voltage is positive: `0 < eV_oc`. -/
theorem openCircuit_pos (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) (hf : 0 < f) (hμ : μ < Eg)
    (e : cellCurrent Eg Ts Tc f μ = 0) : 0 < μ := by
  by_contra hc
  have := (strictAntiOn_cellCurrent hEg hTc Ts f).antitoneOn hμ hEg (not_lt.1 hc)
  linarith [cellCurrent_zero_pos hEg hTc h hf]

/-- **In full sunlight** `eV_oc ≥ E_g (1 - T_c/T_s)`. -/
theorem openCircuit_ge (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) (hμ : μ < Eg)
    (e : cellCurrent Eg Ts Tc 1 μ = 0) : Eg * (1 - Tc / Ts) ≤ μ := by
  have hTs := hTc.trans h
  set μ₀ := Eg * (1 - Tc / Ts) with hμ₀
  have r : 0 < Tc / Ts := div_pos hTc hTs
  have h0 : μ₀ < Eg := by
    rw [hμ₀]
    nlinarith
  have le : photonIntegral Eg Tc μ₀ ≤ photonIntegral Eg Ts 0 := by
    refine setIntegral_mono_on (integrableOn_pow_mul_bose 2 hEg.le hTc h0)
      (integrableOn_pow_mul_bose 2 hEg.le hTs hEg) measurableSet_Ioi fun E (hE : Eg < E) => ?_
    have E0 : 0 < E := hEg.trans hE
    have arg : (E - 0) / Ts ≤ (E - μ₀) / Tc := by
      have diff : (E - μ₀) / Tc - (E - 0) / Ts = (E - Eg) * (Ts - Tc) / (Tc * Ts) := by
        rw [hμ₀]
        field_simp
        ring
      have : 0 ≤ (E - Eg) * (Ts - Tc) / (Tc * Ts) :=
        div_nonneg (mul_nonneg (sub_nonneg.2 hE.le) (sub_nonneg.2 h.le))
          (mul_pos hTc hTs).le
      linarith
    have p : 0 < (E - 0) / Ts := by
      rw [sub_zero]
      exact div_pos E0 hTs
    exact mul_le_mul_of_nonneg_left (strictAntiOn_bose.antitoneOn p (p.trans_le arg) arg)
      (sq_nonneg E)
  by_contra hc
  have := (strictAntiOn_cellCurrent hEg hTc Ts 1) hμ h0 (not_le.1 hc)
  unfold cellCurrent at this e
  linarith

/-- For light of the photon energy `E` the excess of the sun's occupation has the sign of
`E (1 - T_c/T_s) - μ`. -/
private theorem mul_bose_sub_nonpos {E : ℝ} (hTc : 0 < Tc) (hTs : 0 < Ts) (hE : 0 < E)
    (hμ : μ < E) :
    (μ - E * (1 - Tc / Ts)) * (bose (E / Ts) - bose ((E - μ) / Tc)) ≤ 0 := by
  have a : 0 < E / Ts := div_pos hE hTs
  have b : 0 < (E - μ) / Tc := div_pos (sub_pos.2 hμ) hTc
  have diff : (E - μ) / Tc - E / Ts = (E * (1 - Tc / Ts) - μ) / Tc := by
    field_simp
    ring
  rcases le_total (E * (1 - Tc / Ts)) μ with h | h
  · have : (E - μ) / Tc ≤ E / Ts := by
      have : (E * (1 - Tc / Ts) - μ) / Tc ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hTc.le
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h)
      (sub_nonpos.2 (strictAntiOn_bose.antitoneOn b a this))
  · have : E / Ts ≤ (E - μ) / Tc := by
      have : 0 ≤ (E * (1 - Tc / Ts) - μ) / Tc := div_nonneg (by linarith) hTc.le
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h)
      (sub_nonneg.2 (strictAntiOn_bose.antitoneOn a b this))

/-- **Carnot's bound**: the electrical work `eV J/e` is at most `(1 - T_c/T_s)` times the net
energy `f ∫ E³ (n_s - n_e) dE` received from the sun, where `n_s` is the occupation of the sun and
`n_e` that of the emitted light. -/
theorem carnot_bound (hEg : 0 < Eg) (hTc : 0 < Tc) (h : Tc < Ts) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hμ : μ < Eg) :
    μ * cellCurrent Eg Ts Tc f μ
      ≤ (1 - Tc / Ts) * (f * ∫ E in Ioi Eg, E ^ 3 * (bose (E / Ts) - bose ((E - μ) / Tc))) := by
  have hTs := hTc.trans h
  have s2 := integrableOn_pow_mul_bose 2 hEg.le hTs hEg
  have c2 := integrableOn_pow_mul_bose 2 hEg.le hTc hEg
  have e2 := integrableOn_pow_mul_bose 2 hEg.le hTc hμ
  have s3 := integrableOn_pow_mul_bose 3 hEg.le hTs hEg
  have e3 := integrableOn_pow_mul_bose 3 hEg.le hTc hμ
  simp only [sub_zero] at s2 c2 s3
  have P0 : ∀ T, photonIntegral Eg T 0 = ∫ E in Ioi Eg, E ^ 2 * bose (E / T) := fun T => by
    simp only [photonIntegral, sub_zero]
  -- the surroundings: `μ (n_c - n_e) ≤ 0`
  have other : μ * (photonIntegral Eg Tc 0 - photonIntegral Eg Tc μ) ≤ 0 := by
    rcases le_total 0 μ with h0 | h0
    · refine mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 ?_)
      exact (strictMonoOn_photonIntegral hEg hTc).monotoneOn hEg hμ h0
    · refine mul_nonpos_of_nonpos_of_nonneg h0 (sub_nonneg.2 ?_)
      exact (strictMonoOn_photonIntegral hEg hTc).monotoneOn hμ hEg h0
  have sun : μ * (photonIntegral Eg Ts 0 - photonIntegral Eg Tc μ)
      ≤ (1 - Tc / Ts) * ∫ E in Ioi Eg, E ^ 3 * (bose (E / Ts) - bose ((E - μ) / Tc)) := by
    rw [P0, photonIntegral, ← integral_sub s2 e2, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono_on ((s2.sub e2).const_mul _) ?_ measurableSet_Ioi
      fun E (hE : Eg < E) => ?_
    · have hint : IntegrableOn
          (fun E => (1 - Tc / Ts) * (E ^ 3 * bose (E / Ts) - E ^ 3 * bose ((E - μ) / Tc)))
          (Ioi Eg) := (s3.sub e3).const_mul _
      simpa only [mul_sub] using hint
    · have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg E)
        (mul_bose_sub_nonpos (μ := μ) hTc hTs (hEg.trans hE) (hμ.trans hE))
      linear_combination this
  have split : μ * cellCurrent Eg Ts Tc f μ
      = f * (μ * (photonIntegral Eg Ts 0 - photonIntegral Eg Tc μ))
        + (1 - f) * (μ * (photonIntegral Eg Tc 0 - photonIntegral Eg Tc μ)) := by
    unfold cellCurrent
    ring
  rw [split]
  have h1 := mul_le_mul_of_nonneg_left sun hf
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hf1) other
  linear_combination h1 + h2

/-- **For light of one energy the open-circuit voltage is Carnot's**: the occupation of the sun
and of the emitted light agree exactly if `eV = E (1 - T_c/T_s)`. -/
theorem openCircuit_monochromatic {E : ℝ} (hTc : 0 < Tc) (hTs : 0 < Ts) (hE : 0 < E)
    (hμ : μ < E) : bose (E / Ts) = bose ((E - μ) / Tc) ↔ μ = E * (1 - Tc / Ts) := by
  have a : 0 < E / Ts := div_pos hE hTs
  have b : 0 < (E - μ) / Tc := div_pos (sub_pos.2 hμ) hTc
  rw [strictAntiOn_bose.injOn.eq_iff a b, div_eq_div_iff hTs.ne' hTc.ne']
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

end PhysicsMath.CondensedMatter.Semiconductors
