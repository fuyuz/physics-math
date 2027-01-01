module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The field-effect transistor in the approximation of the gradual channel

In the channel between source (`x = 0`) and drain (`x = L`) the voltage against the source is
`V(x)`. The gate holds there the charge `C(V_G - V_T - V)` per area, and the current of the channel
of the width `w`, `I = μwC(V_G - V_T - V) V'`, is the same in every cross section. With
`U = V_G - V_T` and the drain voltage `V_D = V(L)`,

`I = μC (w/L) (U V_D - V_D²/2)` for `0 ≤ V_D ≤ U`,

which grows with `V_D` up to `½μC(w/L)U²` at `V_D = U`, where the channel is empty at its end, and
`V(x) = U - √(U² - (x/L)(2UV_D - V_D²))`. For small `V_D` the channel is a resistance `1/(μC(w/L)U)`
that the gate controls.

## Physical assumptions
- The gradual channel: the charge at each place is that of a capacitor with the local voltage, above
  a threshold `V_T`; drift with a constant mobility `μ`, no diffusion current, no charge of the
  depletion layer that varies along the channel, no saturation of the velocity: inputs that describe
  the model.
- Beyond `V_D = U` (saturation) the model is not used here.

## Main definitions
- `IsChannel`, `gradualCurrent`, `channelVoltage`

## Main results
- `IsChannel.current_mul`, `IsChannel.current_eq`: **the characteristic**
- `IsChannel.eq_channelVoltage`, `isChannel_channelVoltage`: the voltage along the channel exists
  and is unique
- `strictMonoOn_gradualCurrent`, `gradualCurrent_le`, `gradualCurrent_self`: saturation
- `tendsto_gradualCurrent_div`: the resistance that the gate controls

## References
- C. T. Sah, *Characteristics of the metal-oxide-semiconductor transistors*, IEEE Trans. Electron
  Devices **11**, 324 (1964), doi 10.1109/T-ED.1964.15336
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set Filter
open scoped Topology

/-- **The channel** of the length `L`: the voltage `V` with the derivative `V'`, the source at `0`
and the drain voltage `V_D` at `L`, carrying the current `I` in every cross section. `U` is the gate
voltage above the threshold. -/
structure IsChannel (μ w C U L VD I : ℝ) (V V' : ℝ → ℝ) : Prop where
  /-- The voltage is continuous from source to drain. -/
  continuousOn : ContinuousOn V (Icc 0 L)
  /-- `V'` is its derivative. -/
  hasDerivAt : ∀ x ∈ Ioo 0 L, HasDerivAt V (V' x) x
  /-- The source. -/
  source : V 0 = 0
  /-- The drain. -/
  drain : V L = VD
  /-- Drift of the charge `C(U - V)` per area in the field `V'`. -/
  current : ∀ x ∈ Ioo 0 L, μ * w * (C * (U - V x)) * V' x = I

/-- The current `μC(w/L)(U V_D - V_D²/2)`. -/
noncomputable def gradualCurrent (μ w C L U VD : ℝ) : ℝ :=
  μ * C * (w / L) * (U * VD - VD ^ 2 / 2)

/-- The voltage `U - √(U² - (x/L)(2UV_D - V_D²))` along the channel. -/
noncomputable def channelVoltage (U VD L x : ℝ) : ℝ :=
  U - √(U ^ 2 - x / L * (2 * U * VD - VD ^ 2))

variable {μ w C U L VD I x : ℝ} {V V' : ℝ → ℝ}

/-- `I x = μwC (U V(x) - V(x)²/2)`. -/
theorem IsChannel.current_mul (h : IsChannel μ w C U L VD I V V') (hx : x ∈ Icc 0 L) :
    I * x = μ * w * C * (U * V x - V x ^ 2 / 2) := by
  set G := fun y => μ * w * C * (U * V y - V y ^ 2 / 2) - I * y with hG
  have cont : ContinuousOn G (Icc 0 L) :=
    (continuousOn_const.mul ((continuousOn_const.mul h.continuousOn).sub
      ((h.continuousOn.pow 2).div_const 2))).sub (continuousOn_const.mul continuousOn_id)
  have d : ∀ y ∈ Ioo 0 L, HasDerivAt G 0 y := fun y hy => by
    have v := h.hasDerivAt y hy
    refine ((((v.const_mul U).sub ((v.pow 2).div_const 2)).const_mul (μ * w * C)).sub
      ((hasDerivAt_id y).const_mul I)).congr_deriv ?_
    rw [← h.current y hy]
    push_cast
    ring
  have const : G x = G 0 := by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]
    obtain ⟨c, -, e⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) h0
      (cont.mono (Icc_subset_Icc_right hx.2)) fun y hy => d y ⟨hy.1, hy.2.trans_le hx.2⟩
    rw [eq_comm, div_eq_zero_iff, sub_zero] at e
    exact sub_eq_zero.1 (e.resolve_right h0.ne')
  simp only [hG, h.source, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero] at const
  linear_combination -const

/-- **The characteristic of the transistor**: `I = μC(w/L)(U V_D - V_D²/2)`. -/
theorem IsChannel.current_eq (h : IsChannel μ w C U L VD I V V') (hL : 0 < L) :
    I = gradualCurrent μ w C L U VD := by
  have main := h.current_mul (right_mem_Icc.2 hL.le)
  rw [h.drain] at main
  have := hL.ne'
  rw [gradualCurrent]
  field_simp
  linear_combination 2 * main

/-- **The voltage along the channel is unique**, for `0 ≤ V_D ≤ U`. -/
theorem IsChannel.eq_channelVoltage (h : IsChannel μ w C U L VD I V V') (hμ : μ ≠ 0)
    (hw : w ≠ 0) (hC : C ≠ 0) (hL : 0 < L) (h0 : 0 ≤ VD) (h1 : VD ≤ U) (hx : x ∈ Icc 0 L) :
    V x = channelVoltage U VD L x := by
  set R := fun y => U ^ 2 - y / L * (2 * U * VD - VD ^ 2) with hR
  have U0 : 0 ≤ U := h0.trans h1
  have s : 0 ≤ 2 * U * VD - VD ^ 2 := by
    have : 0 ≤ VD * (2 * U - VD) := mul_nonneg h0 (by linarith)
    linear_combination this
  have square : ∀ y ∈ Icc 0 L, (U - V y) ^ 2 = R y := fun y hy => by
    have m := h.current_mul hy
    rw [h.current_eq hL, gradualCurrent] at m
    have k : μ * w * C ≠ 0 := mul_ne_zero (mul_ne_zero hμ hw) hC
    have : y / L * (U * VD - VD ^ 2 / 2) = U * V y - V y ^ 2 / 2 :=
      mul_left_cancel₀ k (by linear_combination m)
    simp only [hR]
    linear_combination 2 * this
  have nonneg : 0 ≤ U - V x := by
    by_contra neg
    obtain ⟨c, hc, zero⟩ := intermediate_value_Icc' hx.1
      ((continuousOn_const.sub h.continuousOn).mono (Icc_subset_Icc_right hx.2))
      (show (0 : ℝ) ∈ Icc (U - V x) (U - V 0) from
        ⟨(not_le.1 neg).le, by rw [h.source, sub_zero]; exact U0⟩)
    have Rc := square c ⟨hc.1, hc.2.trans hx.2⟩
    simp only [Pi.sub_apply] at zero
    rw [zero, zero_pow two_ne_zero] at Rc
    have anti : R x ≤ R c := by
      refine sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ s) _
      exact div_le_div_of_nonneg_right hc.2 hL.le
    rw [← square x hx, ← Rc] at anti
    exact neg (by nlinarith [sq_nonneg (U - V x)])
  have root : U - V x = √(R x) := by rw [← square x hx, sqrt_sq nonneg]
  simp only [hR] at root
  rw [channelVoltage, ← root, sub_sub_cancel]

/-- **The channel exists** for `0 ≤ V_D ≤ U`. -/
theorem isChannel_channelVoltage (μ w C : ℝ) (hL : 0 < L) (h0 : 0 ≤ VD) (h1 : VD ≤ U) :
    ∃ V', IsChannel μ w C U L VD (gradualCurrent μ w C L U VD) (channelVoltage U VD L) V' := by
  have U0 : 0 ≤ U := h0.trans h1
  set s := 2 * U * VD - VD ^ 2 with hs
  have source : channelVoltage U VD L 0 = 0 := by
    rw [channelVoltage, zero_div, zero_mul, sub_zero, sqrt_sq U0, sub_self]
  have drain : channelVoltage U VD L L = VD := by
    rw [channelVoltage, div_self hL.ne', one_mul,
      show U ^ 2 - (2 * U * VD - VD ^ 2) = (U - VD) ^ 2 by ring, sqrt_sq (sub_nonneg.2 h1),
      sub_sub_cancel]
  have cont : Continuous (channelVoltage U VD L) := by
    unfold channelVoltage
    fun_prop
  rcases h0.eq_or_lt with h | h
  · have zero : channelVoltage U VD L = fun _ => 0 := funext fun x => by
      rw [channelVoltage, ← h]
      simp [sqrt_sq U0]
    refine ⟨fun _ => 0, cont.continuousOn, fun x _ => ?_, source, drain, fun x _ => ?_⟩
    · rw [zero]
      exact hasDerivAt_const _ _
    · rw [gradualCurrent, ← h]
      ring
  · refine ⟨fun x => s / L / (2 * √(U ^ 2 - x / L * s)), cont.continuousOn, fun x hx => ?_,
      source, drain, fun x hx => ?_⟩
    all_goals
      have s0 : 0 < s := by
        have : 0 < VD * (2 * U - VD) := mul_pos h (by linarith)
        rw [hs]
        linear_combination this
      have le : s ≤ U ^ 2 := by
        have := sq_nonneg (U - VD)
        rw [hs]
        linear_combination this
      have pos : 0 < U ^ 2 - x / L * s := by
        have : x / L * s < 1 * s :=
          mul_lt_mul_of_pos_right ((div_lt_one hL).2 hx.2) s0
        linarith
    · have d := (((((hasDerivAt_id x).div_const L).mul_const s).const_sub (U ^ 2)).sqrt
        pos.ne').const_sub U
      refine d.congr_deriv ?_
      simp only [id_eq]
      ring
    · have root := (sqrt_pos.2 pos).ne'
      rw [channelVoltage, ← hs, sub_sub_cancel, gradualCurrent]
      generalize √(U ^ 2 - x / L * s) = r at root ⊢
      have := hL.ne'
      field_simp
      rw [hs]
      ring

/-- **The current grows with the drain voltage** up to `V_D = U`. -/
theorem strictMonoOn_gradualCurrent (hμ : 0 < μ) (hw : 0 < w) (hC : 0 < C) (hL : 0 < L) :
    StrictMonoOn (gradualCurrent μ w C L U) (Iic U) := by
  intro a ha b hb hab
  have k : 0 < μ * C * (w / L) := by positivity
  refine mul_lt_mul_of_pos_left (sub_pos.1 ?_) k
  have : 0 < (b - a) * (U - (a + b) / 2) :=
    mul_pos (sub_pos.2 hab) (by linarith [mem_Iic.1 hb])
  linear_combination this

/-- **Saturation**: at `V_D = U`, where the charge `C(U - V(L))` at the drain vanishes, the current
is `½μC(w/L)U²`. -/
theorem gradualCurrent_self (μ w C L U : ℝ) :
    gradualCurrent μ w C L U U = μ * C * (w / L) * U ^ 2 / 2 := by
  rw [gradualCurrent]
  ring

/-- No drain voltage gives a larger value of the formula. -/
theorem gradualCurrent_le (hμ : 0 ≤ μ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hL : 0 ≤ L) (VD : ℝ) :
    gradualCurrent μ w C L U VD ≤ gradualCurrent μ w C L U U := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hμ hC) (div_nonneg hw hL))
  have := sq_nonneg (U - VD)
  linear_combination this / 2

/-- **For small drain voltages the channel is a resistance that the gate controls**:
`I/V_D → μC(w/L)U`. -/
theorem tendsto_gradualCurrent_div (μ w C L U : ℝ) :
    Tendsto (fun VD => gradualCurrent μ w C L U VD / VD) (𝓝[≠] 0) (𝓝 (μ * C * (w / L) * U)) := by
  have lim : Tendsto (fun VD : ℝ => μ * C * (w / L) * (U - VD / 2)) (𝓝[≠] 0)
      (𝓝 (μ * C * (w / L) * U)) := by
    have := ((continuous_const (y := μ * C * (w / L))).mul
      ((continuous_const (y := U)).sub (continuous_id.div_const (2 : ℝ)))).tendsto (0 : ℝ)
    simp only [Pi.mul_apply, Pi.sub_apply, id_eq, zero_div, sub_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun VD hV => ?_)
  have : VD ≠ 0 := hV
  dsimp only
  rw [gradualCurrent]
  field_simp

end PhysicsMath.CondensedMatter.Semiconductors
