module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.ScalarLinearODE
public import PhysicsMath.Optics.Lasers.Einstein

/-!
# Amplification of light in a medium, with and without saturation

The intensity `I(z)` of a beam in a medium with `N₁`, `N₂` atoms per volume in the two levels obeys
`I' = σ (N₂ - (g₂/g₁) N₁) I`: it grows exactly if there is inversion, `N₂/g₂ > N₁/g₁`, which no
equilibrium at a positive temperature has. A strong beam uses up the inversion,
`I' = g₀ I/(1 + I/I_s)`: there is exactly one solution, given implicitly by Frantz and Nodvik,
`log (I/I₀) + (I - I₀)/I_s = g₀ z`. It grows exponentially at first and in the end linearly,
`I/z → g₀ I_s`: every atom gives what the pump supplies to it.

## Physical assumptions
The equations of the beam (`IsAmplifiedBeam`, `IsSaturatedBeam`) are inputs: the cross section
`σ`, the gain without the beam `g₀` and the saturation intensity `I_s` describe the medium.

## Main results
- `IsAmplifiedBeam.eq_exp`, `exists_isAmplifiedBeam`
- `IsAmplifiedBeam.lt_iff_inversion`: **amplification exactly for inversion**
- `not_amplified_of_equilibrium`
- `existsUnique_saturatedBeam`: exactly one solution
- `IsSaturatedBeam.frantz_nodvik`: **the relation of Frantz and Nodvik**
- `IsSaturatedBeam.exp_bounds`: exponential growth at first
- `IsSaturatedBeam.tendsto_div`: linear growth in the end

## Not covered
Losses of the medium; pulses in space and time; the dependence on the frequency.

## References
- L. M. Frantz, J. S. Nodvik, *Theory of Pulse Propagation in a Laser Amplifier*, J. Appl. Phys.
  34, 2346 (1963)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Optics.Lasers

/-! ### The weak beam -/

/-- The gain per length `σ (N₂ - (g₂/g₁) N₁)` of a medium with `N₁` atoms per volume in the lower
and `N₂` in the upper level, of `g₁` and `g₂` states; `σ` is the cross section. -/
noncomputable def gainCoefficient (σ g₁ g₂ N₁ N₂ : ℝ) : ℝ := σ * (N₂ - g₂ / g₁ * N₁)

/-- The intensity of a weak beam in a medium of gain `g` per length: `I' = g I` for `z ≥ 0`. -/
def IsAmplifiedBeam (g : ℝ) (I : ℝ → ℝ) : Prop :=
  ∀ z, 0 ≤ z → HasDerivWithinAt I (g * I z) (Ici 0) z

variable {g z : ℝ} {I : ℝ → ℝ}

/-- `I(z) = I(0) e^{gz}`. -/
theorem IsAmplifiedBeam.eq_exp (h : IsAmplifiedBeam g I) (hz : 0 ≤ z) :
    I z = I 0 * exp (g * z) := by
  have := Mathematics.eq_of_hasDerivWithinAt_affine (p := I) (β := 0) (γ := -g) (q := 0)
    (mul_zero _).symm (fun t ht => (h t ht).congr_deriv (by ring)) hz
  simpa using this

/-- A solution with any intensity at the entrance. -/
theorem exists_isAmplifiedBeam (g I₀ : ℝ) : ∃ I : ℝ → ℝ, I 0 = I₀ ∧ IsAmplifiedBeam g I := by
  refine ⟨fun z => I₀ * exp (g * z), by simp, fun z _ => ?_⟩
  exact ((((hasDerivAt_id z).const_mul g).exp.const_mul I₀).congr_deriv
    (by simp only [id_eq]; ring)).hasDerivWithinAt

/-- The beam is amplified exactly if the gain is positive. -/
theorem IsAmplifiedBeam.lt_iff_pos (h : IsAmplifiedBeam g I) (h0 : 0 < I 0) (hz : 0 < z) :
    I 0 < I z ↔ 0 < g := by
  rw [h.eq_exp hz.le, lt_mul_iff_one_lt_right h0, one_lt_exp_iff, mul_pos_iff_of_pos_right hz]

/-- The gain is positive exactly for inversion, `N₂/g₂ > N₁/g₁`. -/
theorem gainCoefficient_pos_iff {σ g₁ g₂ N₁ N₂ : ℝ} (hσ : 0 < σ) (h2 : 0 < g₂) :
    0 < gainCoefficient σ g₁ g₂ N₁ N₂ ↔ N₁ / g₁ < N₂ / g₂ := by
  rw [gainCoefficient, mul_pos_iff_of_pos_left hσ, sub_pos, lt_div_iff₀ h2, mul_comm (N₁ / g₁),
    mul_div_left_comm, mul_div_assoc']
  ring_nf

/-- **A beam is amplified exactly if there is inversion.** -/
theorem IsAmplifiedBeam.lt_iff_inversion {σ g₁ g₂ N₁ N₂ : ℝ} (hσ : 0 < σ) (h2 : 0 < g₂)
    (h : IsAmplifiedBeam (gainCoefficient σ g₁ g₂ N₁ N₂) I) (h0 : 0 < I 0)
    (hz : 0 < z) : I 0 < I z ↔ N₁ / g₁ < N₂ / g₂ := by
  rw [h.lt_iff_pos h0 hz, gainCoefficient_pos_iff hσ h2]

/-- **A medium in equilibrium at a positive temperature weakens every beam**: with `n` atoms per
volume occupied according to Boltzmann. -/
theorem not_amplified_of_equilibrium {g₁ g₂ : ℕ} [NeZero g₁] [NeZero g₂] {σ n q β : ℝ}
    (hσ : 0 < σ) (hn : 0 < n) (hq : 0 < q) (hβ : 0 < β)
    (h : IsAmplifiedBeam (gainCoefficient σ g₁ g₂ (n * lowerOccupation g₁ g₂ q β)
      (n * upperOccupation g₁ g₂ q β)) I) (h0 : 0 < I 0) (hz : 0 < z) : I z < I 0 := by
  have hg1 : (0 : ℝ) < g₁ := Nat.cast_pos.mpr (NeZero.pos _)
  have hg2 : (0 : ℝ) < g₂ := Nat.cast_pos.mpr (NeZero.pos _)
  have hinv : n * upperOccupation g₁ g₂ q β / g₂ < n * lowerOccupation g₁ g₂ q β / g₁ := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left (upperOccupation_div_lt hq hβ) hn
  have hg : gainCoefficient σ g₁ g₂ (n * lowerOccupation g₁ g₂ q β)
      (n * upperOccupation g₁ g₂ q β) < 0 := by
    refine mul_neg_of_pos_of_neg hσ (sub_neg.mpr ?_)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hg1]
    rw [div_lt_div_iff₀ hg2 hg1] at hinv
    linarith
  rw [h.eq_exp hz.le]
  exact mul_lt_of_lt_one_right h0 (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hg hz))

/-! ### Saturation -/

/-- The intensity of a beam that saturates the gain: `I' = g₀ I/(1 + I/I_s)` for `z ≥ 0`. -/
def IsSaturatedBeam (g₀ Is : ℝ) (I : ℝ → ℝ) : Prop :=
  ∀ z, 0 ≤ z → HasDerivWithinAt I (g₀ * I z / (1 + I z / Is)) (Ici 0) z

variable {g₀ Is I₀ : ℝ}

/-- A solution of the saturated equation that starts with `I₀ > 0` never falls to `I₀/2`. -/
private theorem IsSaturatedBeam.half_lt (h : IsSaturatedBeam g₀ Is I) (hg : 0 ≤ g₀)
    (hs : 0 < Is) (h0 : 0 < I 0) (hz : 0 ≤ z) : I 0 / 2 < I z := by
  by_contra hc
  have hcont : ContinuousOn I (Ici 0) := fun t ht => (h t ht).continuousWithinAt
  set S := Icc 0 z ∩ I ⁻¹' Iic (I 0 / 2) with hS
  have hScl : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨z, ⟨hz, le_rfl⟩, not_lt.1 hc⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  obtain ⟨⟨ht0, htz⟩, htI⟩ := hScl.csInf_mem hSne hSbdd
  set t := sInf S
  have hbefore : ∀ s ∈ Ico 0 t, I 0 / 2 < I s := fun s hs' => by
    by_contra hc'
    exact hs'.2.not_ge (csInf_le hSbdd ⟨⟨hs'.1, hs'.2.le.trans htz⟩, not_lt.1 hc'⟩)
  have hmono : MonotoneOn I (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hcont.mono Icc_subset_Ici_self) (f' := fun s => g₀ * I s / (1 + I s / Is))
      (fun s hs' => ?_) (fun s hs' => ?_)
    · rw [interior_Icc] at hs' ⊢
      exact (h s hs'.1.le).mono fun u hu => hu.1.le
    · rw [interior_Icc] at hs'
      have hI : 0 < I s := (half_pos h0).trans (hbefore s ⟨hs'.1.le, hs'.2⟩)
      positivity
  have := hmono (left_mem_Icc.2 ht0) (right_mem_Icc.2 ht0) ht0
  exact absurd (this.trans htI) (not_le.2 (half_lt_self h0))

/-- A solution stays positive. -/
theorem IsSaturatedBeam.pos (h : IsSaturatedBeam g₀ Is I) (hg : 0 ≤ g₀) (hs : 0 < Is)
    (h0 : 0 < I 0) (hz : 0 ≤ z) : 0 < I z :=
  (half_pos h0).trans (h.half_lt hg hs h0 hz)

/-- **The relation of Frantz and Nodvik**: `log (I/I₀) + (I - I₀)/I_s = g₀ z`. -/
theorem IsSaturatedBeam.frantz_nodvik (h : IsSaturatedBeam g₀ Is I) (hg : 0 ≤ g₀) (hs : 0 < Is)
    (h0 : 0 < I 0) (hz : 0 ≤ z) : log (I z / I 0) + (I z - I 0) / Is = g₀ * z := by
  set F : ℝ → ℝ := fun t => log (I t) + I t / Is - g₀ * t with hF
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt F 0 (Ici 0) t := fun t ht => by
    have hI := h.pos hg hs h0 ht
    have hden : 1 + I t / Is ≠ 0 := by positivity
    have := (((h t ht).log hI.ne').add ((h t ht).div_const Is)).sub
      ((hasDerivWithinAt_id t (Ici 0)).const_mul g₀)
    refine this.congr_deriv ?_
    have h1 := hI.ne'
    have h2 := hs.ne'
    have h3 : Is + I t ≠ 0 := by positivity
    field_simp
    ring
  have hconst : F z = F 0 := by
    refine constant_of_has_deriv_right_zero (a := 0) (b := z) (f := F)
      (fun t ht => (hder t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hder t ht.1).mono (Ici_subset_Ici.2 ht.1)) z ⟨hz, le_rfl⟩
  simp only [hF, mul_zero, sub_zero] at hconst
  rw [log_div (h.pos hg hs h0 hz).ne' h0.ne', sub_div]
  linarith

/-- The function `w + e^w/I_s` of the logarithm `w = log I`, a bijection of `ℝ`. -/
private noncomputable def logGain (Is w : ℝ) : ℝ := w + exp w / Is

private theorem logGain_strictMono (hs : 0 < Is) : StrictMono (logGain Is) := fun _ _ hab =>
  add_lt_add hab (div_lt_div_of_pos_right (exp_lt_exp.2 hab) hs)

private theorem logGain_surjective (hs : 0 < Is) : Function.Surjective (logGain Is) := by
  have hc : Continuous (logGain Is) := continuous_id.add (continuous_exp.div_const _)
  refine hc.surjective ?_ ?_
  · exact tendsto_atTop_mono (fun w => le_add_of_nonneg_right (by positivity)) tendsto_id
  · exact tendsto_id.atBot_add (tendsto_exp_atBot.div_const Is)

/-- **Existence and uniqueness** of the saturated beam with the intensity `I₀ > 0` at the
entrance. -/
theorem existsUnique_saturatedBeam (hg : 0 ≤ g₀) (hs : 0 < Is) (h0 : 0 < I₀) :
    ∃ I : ℝ → ℝ, (I 0 = I₀ ∧ IsSaturatedBeam g₀ Is I) ∧
      ∀ J : ℝ → ℝ, J 0 = I₀ → IsSaturatedBeam g₀ Is J → EqOn J I (Ici 0) := by
  set e := StrictMono.orderIsoOfSurjective (logGain Is) (logGain_strictMono hs)
    (logGain_surjective hs) with he
  set w : ℝ → ℝ := fun z => e.symm (g₀ * z + logGain Is (log I₀)) with hw
  have hew : ∀ y, logGain Is (e.symm y) = y := fun y => e.apply_symm_apply y
  have hw0 : w 0 = log I₀ := by
    simp only [hw, mul_zero, zero_add]
    exact e.symm_apply_apply _
  have hwd : ∀ z, HasDerivAt w (g₀ / (1 + exp (w z) / Is)) z := fun z => by
    have hd : HasDerivAt (logGain Is) (1 + exp (w z) / Is) (w z) :=
      (hasDerivAt_id (w z)).add ((hasDerivAt_exp (w z)).div_const Is)
    have hinv : HasDerivAt e.symm (1 + exp (w z) / Is)⁻¹ (g₀ * z + logGain Is (log I₀)) :=
      HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hd
        (by positivity) (Eventually.of_forall hew)
    have := hinv.comp z (((hasDerivAt_id z).const_mul g₀).add_const (logGain Is (log I₀)))
    exact this.congr_deriv (by rw [mul_one, inv_mul_eq_div])
  refine ⟨fun z => exp (w z), ⟨by simp only [hw0, exp_log h0], fun z _ => ?_⟩,
    fun J hJ0 hJ z hz => ?_⟩
  · exact ((hwd z).exp.congr_deriv (by ring)).hasDerivWithinAt
  · have hJp : 0 < J 0 := by rwa [hJ0]
    have h1 := hJ.frantz_nodvik hg hs hJp hz
    have hJz := hJ.pos hg hs hJp hz
    rw [log_div hJz.ne' hJp.ne', sub_div, hJ0] at h1
    have h2 : logGain Is (log (J z)) = logGain Is (w z) := by
      rw [show logGain Is (w z) = g₀ * z + logGain Is (log I₀) from hew _]
      simp only [logGain, exp_log hJz, exp_log h0]
      linarith
    change J z = exp (w z)
    rw [← (logGain_strictMono hs).injective h2, exp_log hJz]

/-- The beam does not get weaker. -/
theorem IsSaturatedBeam.le (h : IsSaturatedBeam g₀ Is I) (hg : 0 ≤ g₀) (hs : 0 < Is)
    (h0 : 0 < I 0) (hz : 0 ≤ z) : I 0 ≤ I z := by
  by_contra hc
  have hc := not_le.1 hc
  have hI := h.pos hg hs h0 hz
  have h1 : log (I z / I 0) < 0 := log_neg (div_pos hI h0) ((div_lt_one h0).2 hc)
  have h2 : (I z - I 0) / Is < 0 := div_neg_of_neg_of_pos (sub_neg.2 hc) hs
  linarith [h.frantz_nodvik hg hs h0 hz, mul_nonneg hg hz]

/-- **At first the beam grows exponentially**: `I₀ e^{g₀z/(1 + I(z)/I_s)} ≤ I(z) ≤ I₀ e^{g₀z}`. -/
theorem IsSaturatedBeam.exp_bounds (h : IsSaturatedBeam g₀ Is I) (hg : 0 ≤ g₀) (hs : 0 < Is)
    (h0 : 0 < I 0) (hz : 0 ≤ z) :
    I 0 * exp (g₀ * z / (1 + I z / Is)) ≤ I z ∧ I z ≤ I 0 * exp (g₀ * z) := by
  have hI := h.pos hg hs h0 hz
  have hle := h.le hg hs h0 hz
  have hr : 0 < I z / I 0 := div_pos hI h0
  have hL : 0 ≤ log (I z / I 0) := log_nonneg ((one_le_div h0).2 hle)
  have hfn := h.frantz_nodvik hg hs h0 hz
  have hexp : I z = I 0 * exp (log (I z / I 0)) := by
    rw [exp_log hr, mul_div_cancel₀ _ h0.ne']
  have hub : log (I z / I 0) ≤ g₀ * z := by
    have : 0 ≤ (I z - I 0) / Is := div_nonneg (sub_nonneg.2 hle) hs.le
    linarith
  -- `I - I₀ ≤ I log (I/I₀)`
  have hkey : I z - I 0 ≤ I z * log (I z / I 0) := by
    have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hr) hI.le
    rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hI.ne'] at this
  have hlb : g₀ * z / (1 + I z / Is) ≤ log (I z / I 0) := by
    rw [div_le_iff₀ (by positivity), ← hfn, mul_add, mul_one, mul_div_assoc',
      mul_comm (log _) (I z)]
    exact add_le_add_right (div_le_div_of_nonneg_right hkey hs.le) _
  constructor
  · exact (mul_le_mul_of_nonneg_left (exp_le_exp.2 hlb) h0.le).trans_eq hexp.symm
  · exact hexp.le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hub) h0.le)

/-- **In the end the beam grows linearly**, `I(z)/z → g₀ I_s`. -/
theorem IsSaturatedBeam.tendsto_div (h : IsSaturatedBeam g₀ Is I) (hg : 0 < g₀) (hs : 0 < Is)
    (h0 : 0 < I 0) : Tendsto (fun z => I z / z) atTop (𝓝 (g₀ * Is)) := by
  have htop : Tendsto I atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (max 0 ((log (max M (I 0) / I 0)
      + (max M (I 0) - I 0) / Is) / g₀))] with z hz
    have hz0 : 0 ≤ z := (le_max_left _ _).trans hz
    refine (le_max_left M (I 0)).trans (not_lt.1 fun hlt => ?_)
    have hI := h.pos hg.le hs h0 hz0
    have h1 : log (I z / I 0) < log (max M (I 0) / I 0) :=
      log_lt_log (div_pos hI h0) (div_lt_div_of_pos_right hlt h0)
    have h2 : (I z - I 0) / Is < (max M (I 0) - I 0) / Is :=
      div_lt_div_of_pos_right (sub_lt_sub_right hlt _) hs
    have h3 := (div_le_iff₀ hg).1 ((le_max_right _ _).trans hz)
    linarith [h.frantz_nodvik hg.le hs h0 hz0, mul_comm g₀ z]
  -- `g₀ z / I → 1/I_s`
  have hlog : Tendsto (fun z => log (I z) / I z) atTop (𝓝 0) := by
    have := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp htop
    simpa only [Function.comp_def, id_eq] using this
  have hlim : Tendsto (fun z => (log (I z) / I z - (log (I 0) + I 0 / Is) * (I z)⁻¹ + Is⁻¹) / g₀)
      atTop (𝓝 ((0 - (log (I 0) + I 0 / Is) * 0 + Is⁻¹) / g₀)) :=
    ((hlog.sub (htop.inv_tendsto_atTop.const_mul _)).add_const _).div_const _
  rw [mul_zero, sub_zero, zero_add] at hlim
  have := hlim.inv₀ (by positivity)
  rw [inv_div, div_inv_eq_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have hI := h.pos hg.le hs h0 hz.le
  have hfn := h.frantz_nodvik hg.le hs h0 hz.le
  rw [log_div hI.ne' h0.ne', sub_div] at hfn
  have : log (I z) / I z - (log (I 0) + I 0 / Is) * (I z)⁻¹ + Is⁻¹ = g₀ * z / I z := by
    have h1 := hI.ne'
    have h2 := hs.ne'
    rw [← hfn]
    field_simp
    ring
  rw [this, mul_div_assoc, mul_div_cancel_left₀ _ hg.ne', inv_div]

end PhysicsMath.Optics.Lasers
