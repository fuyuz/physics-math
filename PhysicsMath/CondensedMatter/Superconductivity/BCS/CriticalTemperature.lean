module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.GapEquation

/-!
# The critical temperature

Whether the free energy has its minimum at `Δ = 0` is decided by

`S(T) = (G/2) ∑ tanh (ξ_k/2T) / ξ_k`,

with `1/2T` for `ξ_k = 0`. `S` decreases strictly with the temperature and tends to `0`. There is a
**critical temperature** `T_c > 0`, with `S(T_c) = 1`, exactly if some `ξ_k = 0` or
`(G/2) ∑ 1/|ξ_k| > 1`. Below `T_c` the minimum of the free energy is at a unique `|Δ| > 0`, at and
above `T_c` at `Δ = 0`. The **gap** `|Δ|(T)` decreases with `T` and is continuous, also at `T_c`.
If the condition fails, `Δ = 0` at every temperature `T > 0`.

## Physical assumptions
Those of `GapEquation.lean`: the statements are about the minimum of the mean-field free energy.
`k_B = 1`. That the exact free energy of finitely many pairs has no phase transition is consistent
with this: the transition is a property of the mean-field approximation.

## Main definitions
- `critSum ξ G T`: the function `S(T)`
- `CanPair ξ G`: the condition for a transition
- `criticalTemperature ξ G`, `gap ξ G T`

## Main results
- `existsUnique_criticalTemperature`, `exists_critSum_eq_one_iff`
- `gap_pos_iff`, `gap_eq_zero_of_criticalTemperature_le`, `gap_eq_zero_of_not_canPair`
- `bcsFreeEnergy_gap_lt`: the minimum of the free energy is unique in `|Δ|`
- `antitoneOn_gap`, `strictAntiOn_gap`, `continuousOn_gap`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {ι : Type*} [Fintype ι] {ξ : ι → ℝ} {G T Tc E x : ℝ}

/-! ### The temperature dependence of the kernel -/

/-- The kernel `tanh (E/2T) / E` decreases strictly with the temperature. -/
theorem strictAntiOn_pairKernel_temperature (E : ℝ) :
    StrictAntiOn (fun T => pairKernel T E) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  change pairKernel b E < pairKernel a E
  rw [← pairKernel_abs hb, ← pairKernel_abs ha]
  rcases (abs_nonneg E).eq_or_lt with h | h
  · rw [← h, pairKernel_zero, pairKernel_zero]
    exact one_div_lt_one_div_of_lt (mul_pos two_pos ha) (by linarith)
  · rw [pairKernel_of_ne_zero h.ne', pairKernel_of_ne_zero h.ne']
    refine div_lt_div_of_pos_right (strictMono_tanh ?_) h
    exact div_lt_div_of_pos_left h (mul_pos two_pos ha) (by linarith)

theorem continuousOn_pairKernel_temperature (E : ℝ) :
    ContinuousOn (fun T => pairKernel T E) (Ioi 0) := by
  have h : ContinuousOn (fun T : ℝ => 2 * T) (Ioi 0) := by fun_prop
  have h0 : ∀ T ∈ Ioi (0 : ℝ), 2 * T ≠ 0 := fun T hT => mul_ne_zero two_ne_zero (ne_of_gt hT)
  exact (continuous_tanhc.comp_continuousOn (continuousOn_const.div h h0)).div h h0

theorem continuousOn_pairSum_temperature (ξ : ι → ℝ) (x : ℝ) :
    ContinuousOn (fun T => pairSum ξ T x) (Ioi 0) :=
  continuousOn_finsetSum _ fun _ _ => continuousOn_pairKernel_temperature _

theorem strictAntiOn_pairSum_temperature [Nonempty ι] (ξ : ι → ℝ) (x : ℝ) :
    StrictAntiOn (fun T => pairSum ξ T x) (Ioi 0) := fun _ ha _ hb hab =>
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun _ _ =>
    strictAntiOn_pairKernel_temperature _ ha hb hab

/-! ### The function that decides the transition -/

/-- `S(T) = (G/2) ∑ tanh (ξ_k/2T) / ξ_k`, the right side of the gap equation at `Δ = 0`. -/
noncomputable def critSum (ξ : ι → ℝ) (G T : ℝ) : ℝ := G / 2 * pairSum ξ T 0

theorem critSum_eq (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    critSum ξ G T = G / 2 * ∑ k, pairKernel T (ξ k) := by
  simp only [critSum, pairSum, add_zero, sqrt_sq_eq_abs, pairKernel_abs hT]

theorem strictAntiOn_critSum [Nonempty ι] (hG : 0 < G) (ξ : ι → ℝ) :
    StrictAntiOn (critSum ξ G) (Ioi 0) := fun _ ha _ hb hab =>
  mul_lt_mul_of_pos_left (strictAntiOn_pairSum_temperature ξ 0 ha hb hab) (half_pos hG)

theorem continuousOn_critSum (ξ : ι → ℝ) (G : ℝ) : ContinuousOn (critSum ξ G) (Ioi 0) :=
  continuousOn_const.mul (continuousOn_pairSum_temperature ξ 0)

/-- `S(T) → 0` as `T → ∞`. -/
theorem tendsto_critSum_atTop (hG : 0 < G) (ξ : ι → ℝ) :
    Tendsto (critSum ξ G) atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => G / 2 * (Fintype.card ι * (1 / (2 * T)))) atTop (𝓝 0) := by
    have := ((tendsto_id.const_mul_atTop (two_pos (α := ℝ))).const_div_atTop 1).const_mul
      (Fintype.card ι : ℝ)
    simpa using this.const_mul (G / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    exact mul_nonneg (half_pos hG).le (pairSum_nonneg hT _ _)
  · filter_upwards [eventually_gt_atTop 0] with T hT
    refine mul_le_mul_of_nonneg_left ?_ (half_pos hG).le
    refine (Finset.sum_le_sum fun k _ => pairKernel_le hT _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The **condition for a transition**: a state at the chemical potential, or a coupling with
`(G/2) ∑ 1/|ξ_k| > 1`. -/
def CanPair (ξ : ι → ℝ) (G : ℝ) : Prop := (∃ k, ξ k = 0) ∨ 1 < G / 2 * ∑ k, 1 / |ξ k|

/-- If the condition holds, `S(T) > 1` at low temperatures. -/
theorem exists_one_lt_critSum (hG : 0 < G) (h : CanPair ξ G) : ∃ T, 0 < T ∧ 1 < critSum ξ G T := by
  by_cases h0 : ∃ k, ξ k = 0
  · obtain ⟨k, hk⟩ := h0
    have hT : 0 < G / 8 := by positivity
    refine ⟨G / 8, hT, ?_⟩
    rw [critSum_eq hT]
    have hle : pairKernel (G / 8) (ξ k) ≤ ∑ k, pairKernel (G / 8) (ξ k) :=
      Finset.single_le_sum (fun j _ => (pairKernel_pos hT (ξ j)).le) (Finset.mem_univ k)
    have h2 : G / 2 * pairKernel (G / 8) (ξ k) = 2 := by
      rw [hk, pairKernel_zero]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hle (half_pos hG).le
    linarith
  have hne : ∀ k, |ξ k| ≠ 0 := fun k => abs_ne_zero.2 fun hk => h0 ⟨k, hk⟩
  have hlim : Tendsto (fun T => G / 2 * ∑ k, tanh (|ξ k| / (2 * T)) / |ξ k|) (𝓝[>] 0)
      (𝓝 (G / 2 * ∑ k, 1 / |ξ k|)) := by
    refine (tendsto_finsetSum _ fun k _ => ?_).const_mul _
    refine (tendsto_tanh_atTop.comp ?_).div_const _
    have h2 : Tendsto (fun T : ℝ => |ξ k| / 2 * T⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos (lt_of_le_of_ne (abs_nonneg _)
        (hne k).symm))
    exact h2.congr fun T => by rw [← div_eq_mul_inv, div_div]
  obtain ⟨T, hT1, hT⟩ := ((hlim.eventually_const_lt (h.resolve_left h0)).and
    self_mem_nhdsWithin).exists
  refine ⟨T, hT, hT1.trans_eq ?_⟩
  rw [critSum_eq hT]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← pairKernel_abs hT, pairKernel_of_ne_zero (hne k)]

/-- If the condition fails, `S(T) < 1` at every temperature `T > 0`. -/
theorem critSum_lt_one_of_not_canPair (hG : 0 < G) (h : ¬CanPair ξ G) (hT : 0 < T) :
    critSum ξ G T < 1 := by
  rw [CanPair, not_or, not_exists, not_lt] at h
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [critSum, pairSum]
  | inr _ =>
    refine lt_of_lt_of_le ?_ h.2
    rw [critSum_eq hT]
    refine mul_lt_mul_of_pos_left ?_ (half_pos hG)
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
    rw [← pairKernel_abs hT]
    exact pairKernel_lt_inv T (abs_pos.2 (h.1 k))

theorem nonempty_of_critSum_eq_one (h : critSum ξ G T = 1) : Nonempty ι := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  simp [critSum, pairSum] at h

/-- **There is exactly one critical temperature** if the condition holds. -/
theorem existsUnique_criticalTemperature (hG : 0 < G) (h : CanPair ξ G) :
    ∃! Tc, 0 < Tc ∧ critSum ξ G Tc = 1 := by
  obtain ⟨T₁, hT₁, h1⟩ := exists_one_lt_critSum hG h
  obtain ⟨T₂, h2, h12⟩ := (((tendsto_critSum_atTop hG ξ).eventually_lt_const one_pos).and
    (eventually_ge_atTop T₁)).exists
  obtain ⟨Tc, hTc, hfTc⟩ := intermediate_value_Icc' h12
    ((continuousOn_critSum ξ G).mono fun T hT => hT₁.trans_le hT.1) ⟨h2.le, h1.le⟩
  have hpos : 0 < Tc := hT₁.trans_le hTc.1
  have := nonempty_of_critSum_eq_one hfTc
  refine ⟨Tc, ⟨hpos, hfTc⟩, fun T hT => ?_⟩
  exact (strictAntiOn_critSum hG ξ).injOn hT.1 hpos (hT.2.trans hfTc.symm)

/-- There is a critical temperature exactly if the condition holds. -/
theorem exists_critSum_eq_one_iff (hG : 0 < G) :
    (∃ Tc, 0 < Tc ∧ critSum ξ G Tc = 1) ↔ CanPair ξ G := by
  refine ⟨fun ⟨Tc, hTc, h⟩ => ?_, fun h => (existsUnique_criticalTemperature hG h).exists⟩
  by_contra hn
  exact (critSum_lt_one_of_not_canPair hG hn hTc).ne h

open Classical in
/-- The **critical temperature** `T_c`, the solution of `S(T_c) = 1`; `0` if there is none. -/
noncomputable def criticalTemperature (ξ : ι → ℝ) (G : ℝ) : ℝ :=
  if h : ∃ Tc, 0 < Tc ∧ critSum ξ G Tc = 1 then h.choose else 0

theorem criticalTemperature_spec (hG : 0 < G) (h : CanPair ξ G) :
    0 < criticalTemperature ξ G ∧ critSum ξ G (criticalTemperature ξ G) = 1 := by
  have he := (exists_critSum_eq_one_iff hG).2 h
  rw [criticalTemperature, dite_eq_left he]
  exact he.choose_spec

/-- `S(T) > 1` exactly below `T_c`. -/
theorem one_lt_critSum_iff (hG : 0 < G) (h : CanPair ξ G) (hT : 0 < T) :
    1 < critSum ξ G T ↔ T < criticalTemperature ξ G := by
  obtain ⟨hTc, he⟩ := criticalTemperature_spec hG h
  have := nonempty_of_critSum_eq_one he
  rw [← (strictAntiOn_critSum hG ξ).lt_iff_gt hTc hT, he]

/-! ### The gap -/

/-- The **energy gap** `|Δ|` at the temperature `T`: the absolute value of `Δ` at the minimum of
the free energy. -/
noncomputable def gap (ξ : ι → ℝ) (G T : ℝ) : ℝ := √(gapSq ξ G T)

theorem gap_nonneg (ξ : ι → ℝ) (G T : ℝ) : 0 ≤ gap ξ G T := sqrt_nonneg _

theorem gap_sq (ξ : ι → ℝ) (G T : ℝ) : gap ξ G T ^ 2 = gapSq ξ G T :=
  sq_sqrt (gapSq_nonneg _ _ _)

/-- **The minimum of the free energy is unique in `|Δ|`**: it is at `|Δ| = gap ξ G T`. -/
theorem bcsFreeEnergy_gap_lt (hT : 0 < T) (hG : 0 < G) {Δ : ℂ} (h : ‖Δ‖ ≠ gap ξ G T) :
    bcsFreeEnergy ξ G T (gap ξ G T ^ 2) < bcsFreeEnergy ξ G T (‖Δ‖ ^ 2) := by
  rw [gap_sq]
  refine bcsFreeEnergy_gapSq_lt hT hG (sq_nonneg _) fun he => h ?_
  rw [gap, ← he, sqrt_sq (norm_nonneg _)]

/-- **Below `T_c` the minimum is at `|Δ| > 0`**, and only there. -/
theorem gap_pos_iff (hG : 0 < G) (h : CanPair ξ G) (hT : 0 < T) :
    0 < gap ξ G T ↔ T < criticalTemperature ξ G := by
  rw [gap, sqrt_pos, gapSq_pos_iff hT hG, ← one_lt_critSum_iff hG h hT, critSum]

/-- **At and above `T_c` the minimum is at `Δ = 0`.** -/
theorem gap_eq_zero_of_criticalTemperature_le (hG : 0 < G) (h : CanPair ξ G)
    (hT : criticalTemperature ξ G ≤ T) : gap ξ G T = 0 := by
  have hpos : 0 < T := (criticalTemperature_spec hG h).1.trans_le hT
  exact (gap_nonneg ξ G T).antisymm' (not_lt.1 ((gap_pos_iff hG h hpos).not.2 hT.not_gt))

/-- Without the condition `Δ = 0` at every temperature. -/
theorem gap_eq_zero_of_not_canPair (hG : 0 < G) (h : ¬CanPair ξ G) (hT : 0 < T) :
    gap ξ G T = 0 := by
  rw [gap, gapSq_eq_zero hT hG (critSum_lt_one_of_not_canPair hG h hT).le, sqrt_zero]

/-- **The gap decreases with the temperature.** -/
theorem antitoneOn_gap (hG : 0 < G) (ξ : ι → ℝ) : AntitoneOn (gap ξ G) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  refine sqrt_le_sqrt (le_of_forall_lt fun x hx => ?_)
  rcases lt_or_ge x 0 with h0 | h0
  · exact h0.trans_le (gapSq_nonneg _ _ _)
  rw [lt_gapSq_iff ha hG h0]
  rw [lt_gapSq_iff hb hG h0] at hx
  refine hx.trans_le (mul_le_mul_of_nonneg_left ?_ (half_pos hG).le)
  exact Finset.sum_le_sum fun k _ =>
    (strictAntiOn_pairKernel_temperature _).antitoneOn ha hb hab

/-- Below `T_c` the gap decreases strictly. -/
theorem strictAntiOn_gap (hG : 0 < G) (h : CanPair ξ G) :
    StrictAntiOn (gap ξ G) (Ioc 0 (criticalTemperature ξ G)) := by
  intro a ha b hb hab
  have hapos : 0 < gap ξ G a := (gap_pos_iff hG h ha.1).2 (hab.trans_le hb.2)
  refine lt_of_le_of_ne (antitoneOn_gap hG ξ ha.1 hb.1 hab.le) fun he => ?_
  have hbpos : 0 < gapSq ξ G b := by rw [← gap_sq, he]; positivity
  have hga : 0 < gapSq ξ G a := by rw [← gap_sq]; positivity
  have h1 := gapSq_spec ha.1 hG ((gapSq_pos_iff ha.1 hG).1 hga)
  have h2 := gapSq_spec hb.1 hG ((gapSq_pos_iff hb.1 hG).1 hbpos)
  have heq : gapSq ξ G b = gapSq ξ G a := by rw [← gap_sq, ← gap_sq, he]
  have : Nonempty ι := nonempty_of_critSum_eq_one (criticalTemperature_spec hG h).2
  have hlt : pairSum ξ b (gapSq ξ G a) < pairSum ξ a (gapSq ξ G a) :=
    strictAntiOn_pairSum_temperature ξ _ ha.1 hb.1 hab
  rw [heq] at h2
  exact (mul_lt_mul_of_pos_left hlt (half_pos hG)).ne (h2.2.trans h1.2.symm)

/-- **The gap is continuous in the temperature**, also at `T_c`. -/
theorem continuousOn_gap (hG : 0 < G) (ξ : ι → ℝ) : ContinuousOn (gap ξ G) (Ioi 0) := by
  refine ContinuousOn.sqrt fun T (hT : 0 < T) => ContinuousAt.continuousWithinAt ?_
  have hc : ∀ x, ContinuousAt (fun T => G / 2 * pairSum ξ T x) T := fun x =>
    continuousAt_const.mul ((continuousOn_pairSum_temperature ξ x).continuousAt (Ioi_mem_nhds hT))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun T => h0.trans_le (gapSq_nonneg _ _ _)
    rw [lt_gapSq_iff hT hG h0] at ha
    filter_upwards [(hc a).eventually_const_lt ha, Ioi_mem_nhds hT] with S hS hSpos
    exact (lt_gapSq_iff hSpos hG h0).2 hS
  · have h0 : 0 < b := (gapSq_nonneg _ _ _).trans_lt hb
    rw [gt_iff_lt, gapSq_lt_iff hT hG h0] at hb
    filter_upwards [(hc b).eventually_lt_const hb, Ioi_mem_nhds hT] with S hS hSpos
    exact (gapSq_lt_iff hSpos hG h0).2 hS

end PhysicsMath.CondensedMatter.Superconductivity.BCS
