module

public import PhysicsMath.CondensedMatter.Semiconductors.FieldEffect.GradualChannel
public import PhysicsMath.Mathematics.DecreasingPeriodTwo

/-!
# An inverter and a memory

A transistor with its source on ground and a resistance `R` to the supply `V_DD`: the output
voltage `v` at the drain is given by `v + R I(V_in, v) = V_DD`. The current of the transistor is
that of the gradual channel up to saturation and constant beyond it,

`I = k (U m - m²/2)`, `U = max(V_in - V_T, 0)`, `m = min(v, U)`, `k = μCw/L`.

There is exactly one output, it is a continuous decreasing function of the input: an inverter. Two
inverters in a ring give a memory: if `V_DD - V_T > 3/(2Rk)`, the inverter is steeper than `-1` at
the voltage that it reproduces, and there are two states `(a, b)` and `(b, a)` with `a < b` of the
ring besides the symmetric one.

## Physical assumptions
- The transistor of `GradualChannel.lean`, with a current that stays constant beyond `V_D = U` and
  vanishes below the threshold `V_T > 0`; Kirchhoff's law with an ideal resistance: inputs.
- Static states only. That the two asymmetric states are stable in time needs the capacitances of
  the circuit and is not shown here.

## Main definitions
- `transistorCurrent`, `inverterOutput`

## Main results
- `transistorCurrent_eq_gradualCurrent`
- `existsUnique_inverterOutput`, `antitone_inverterOutput`, `continuous_inverterOutput`
- `exists_two_states`: **three solutions of the ring**

## References
- C. T. Sah, *Characteristics of the metal-oxide-semiconductor transistors*, IEEE Trans. Electron
  Devices **11**, 324 (1964), doi 10.1109/T-ED.1964.15336
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- The current of a transistor with the threshold `V_T` at the gate voltage `x` and the drain
voltage `v ≥ 0`. -/
noncomputable def transistorCurrent (k VT x v : ℝ) : ℝ :=
  k * (max (x - VT) 0 * min v (max (x - VT) 0) - min v (max (x - VT) 0) ^ 2 / 2)

variable {k VT R VDD x v : ℝ}

/-- Up to saturation it is the current of the gradual channel. -/
theorem transistorCurrent_eq_gradualCurrent (μ w C L VT : ℝ) (h : 0 ≤ x - VT)
    (hv : v ≤ x - VT) :
    transistorCurrent (μ * C * (w / L)) VT x v = gradualCurrent μ w C L (x - VT) v := by
  rw [transistorCurrent, max_eq_left h, min_eq_left hv, gradualCurrent]

/-- The current does not decrease with the drain voltage. -/
theorem monotone_transistorCurrent_drain (hk : 0 ≤ k) (VT x : ℝ) :
    Monotone (transistorCurrent k VT x) := by
  intro a b hab
  have m : min a (max (x - VT) 0) ≤ min b (max (x - VT) 0) := min_le_min_right _ hab
  have h1 : min a (max (x - VT) 0) ≤ max (x - VT) 0 := min_le_right _ _
  have h2 : min b (max (x - VT) 0) ≤ max (x - VT) 0 := min_le_right _ _
  refine mul_le_mul_of_nonneg_left ?_ hk
  nlinarith [mul_nonneg (sub_nonneg.2 m) (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]

/-- The current does not decrease with the gate voltage. -/
theorem monotone_transistorCurrent_gate (hk : 0 ≤ k) (hv : 0 ≤ v) (VT : ℝ) :
    Monotone fun x => transistorCurrent k VT x v := by
  intro a b hab
  have U : max (a - VT) 0 ≤ max (b - VT) 0 := max_le_max_right _ (sub_le_sub_right hab _)
  have m : min v (max (a - VT) 0) ≤ min v (max (b - VT) 0) := min_le_min_left _ U
  have h1 : 0 ≤ min v (max (a - VT) 0) := le_min hv (le_max_right _ _)
  have h2 : min v (max (b - VT) 0) ≤ max (b - VT) 0 := min_le_right _ _
  refine mul_le_mul_of_nonneg_left ?_ hk
  nlinarith [mul_nonneg h1 (sub_nonneg.2 U),
    mul_nonneg (sub_nonneg.2 m) (add_nonneg (sub_nonneg.2 (m.trans h2)) (sub_nonneg.2 h2))]

private theorem transistorCurrent_zero (k VT x : ℝ) : transistorCurrent k VT x 0 = 0 := by
  rw [transistorCurrent, min_eq_left (le_max_right _ _)]
  ring

/-- **The inverter has exactly one output** between ground and supply. -/
theorem existsUnique_inverterOutput (hk : 0 ≤ k) (hR : 0 ≤ R) (hV : 0 ≤ VDD) (VT x : ℝ) :
    ∃! v, v ∈ Icc 0 VDD ∧ v + R * transistorCurrent k VT x v = VDD := by
  set F := fun v => v + R * transistorCurrent k VT x v with hF
  have mono : StrictMono F := fun a b hab =>
    add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left
      (monotone_transistorCurrent_drain hk VT x hab.le) hR)
  have cont : Continuous F := by
    simp only [hF, transistorCurrent]
    fun_prop
  have top : VDD ≤ F VDD := by
    have := monotone_transistorCurrent_drain hk VT x hV
    rw [transistorCurrent_zero] at this
    exact le_add_of_nonneg_right (mul_nonneg hR this)
  obtain ⟨v, hv, e⟩ := intermediate_value_Icc hV cont.continuousOn
    (show VDD ∈ Icc (F 0) (F VDD) from
      ⟨by simpa only [hF, transistorCurrent_zero, mul_zero, add_zero] using hV, top⟩)
  exact ⟨v, ⟨hv, e⟩, fun y hy => mono.injective (hy.2.trans e.symm)⟩

/-- The output voltage of the inverter at the input voltage `x`. -/
noncomputable def inverterOutput (k VT R VDD x : ℝ) : ℝ :=
  Classical.epsilon fun v => v ∈ Icc 0 VDD ∧ v + R * transistorCurrent k VT x v = VDD

theorem inverterOutput_spec (hk : 0 ≤ k) (hR : 0 ≤ R) (hV : 0 ≤ VDD) (VT x : ℝ) :
    inverterOutput k VT R VDD x ∈ Icc 0 VDD ∧
      inverterOutput k VT R VDD x + R * transistorCurrent k VT x (inverterOutput k VT R VDD x)
        = VDD :=
  Classical.epsilon_spec (existsUnique_inverterOutput hk hR hV VT x).exists

theorem eq_inverterOutput (hk : 0 ≤ k) (hR : 0 ≤ R) (hV : 0 ≤ VDD) (h0 : v ∈ Icc 0 VDD)
    (h : v + R * transistorCurrent k VT x v = VDD) : v = inverterOutput k VT R VDD x :=
  (existsUnique_inverterOutput hk hR hV VT x).unique ⟨h0, h⟩ (inverterOutput_spec hk hR hV VT x)

/-- **The output falls when the input rises.** -/
theorem antitone_inverterOutput (hk : 0 ≤ k) (hR : 0 ≤ R) (hV : 0 ≤ VDD) (VT : ℝ) :
    Antitone (inverterOutput k VT R VDD) := by
  intro a b hab
  obtain ⟨ma, ea⟩ := inverterOutput_spec hk hR hV VT a
  obtain ⟨mb, eb⟩ := inverterOutput_spec hk hR hV VT b
  by_contra h
  rw [not_le] at h
  have h1 := monotone_transistorCurrent_gate hk ma.1 VT hab
  have h2 := monotone_transistorCurrent_drain hk VT b h.le
  have := mul_le_mul_of_nonneg_left (h1.trans h2) hR
  linarith

/-- **The output depends continuously on the input.** -/
theorem continuous_inverterOutput (hk : 0 ≤ k) (hR : 0 ≤ R) (hV : 0 ≤ VDD) (VT : ℝ) :
    Continuous (inverterOutput k VT R VDD) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set f := inverterOutput k VT R VDD with hf
  have bound : ∀ y, ‖f y - f x‖
      ≤ R * |transistorCurrent k VT y (f x) - transistorCurrent k VT x (f x)| := by
    intro y
    have ey := (inverterOutput_spec hk hR hV VT y).2
    have ex := (inverterOutput_spec hk hR hV VT x).2
    rw [← hf] at ey ex
    rw [norm_eq_abs, ← abs_of_nonneg hR, ← abs_mul, mul_sub]
    rcases le_total (f x) (f y) with h | h
    · have := mul_le_mul_of_nonneg_left (monotone_transistorCurrent_drain hk VT y h) hR
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact le_trans (by linarith) (neg_le_abs _)
    · have := mul_le_mul_of_nonneg_left (monotone_transistorCurrent_drain hk VT y h) hR
      rw [abs_of_nonpos (sub_nonpos.2 h)]
      exact le_trans (by linarith) (le_abs_self _)
  have cont : Continuous fun y => transistorCurrent k VT y (f x) := by
    unfold transistorCurrent
    fun_prop
  have zero := (((cont.tendsto x).sub_const
    (transistorCurrent k VT x (f x))).abs).const_mul R
  rw [sub_self, abs_zero, mul_zero] at zero
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) bound zero)

/-- **A memory of two inverters.** For `V_DD - V_T > 3/(2Rk)` there are voltages `a < m < b` with
`f(m) = m`, `f(a) = b` and `f(b) = a`: the ring of two inverters has the states `(a, b)`, `(m, m)`
and `(b, a)`. -/
theorem exists_two_states (hk : 0 < k) (hR : 0 < R) (hT : 0 < VT)
    (gain : 3 / (2 * (R * k)) < VDD - VT) :
    ∃ a m b, a < m ∧ m < b ∧ inverterOutput k VT R VDD m = m
      ∧ inverterOutput k VT R VDD a = b ∧ inverterOutput k VT R VDD b = a := by
  set K := R * k with hK
  have K0 : 0 < K := mul_pos hR hk
  have three : 0 < 3 / (2 * K) := by positivity
  have hV : 0 ≤ VDD := by linarith
  -- the voltage above the threshold that is reproduced
  set D := VDD - VT with hD
  have D0 : 0 < D := three.trans gain
  set U := (√(1 + 2 * K * D) - 1) / K with hU
  have root : √(1 + 2 * K * D) ^ 2 = 1 + 2 * K * D := sq_sqrt (by positivity)
  have eqU : U + K * U ^ 2 / 2 = D := by
    rw [hU]
    field_simp
    linear_combination root
  have big : 1 < K * U := by
    have two : 2 < √(1 + 2 * K * D) := by
      rw [lt_sqrt zero_le_two]
      rw [div_lt_iff₀ (by positivity)] at gain
      linarith
    rw [hU, mul_div_cancel₀ _ K0.ne']
    linarith
  have U0 : 0 < U := pos_of_mul_pos_right (one_pos.trans big) K0.le
  set m := VT + U with hm
  set g := fun x => VDD - K * (x - VT) ^ 2 / 2 with hg
  have gm : g m = m := by
    simp only [hg, hm, add_sub_cancel_left]
    linear_combination -eqU + hD
  -- near `m` the transistor is saturated
  have saturated : ∀ᶠ x in 𝓝 m, inverterOutput k VT R VDD x = g x := by
    have c : Continuous g := by
      rw [hg]
      fun_prop
    have h1 : ∀ᶠ x in 𝓝 m, VT < x := eventually_gt_nhds (by linarith)
    have h2 : ∀ᶠ x in 𝓝 m, x - VT < g x :=
      (isOpen_lt (continuous_id.sub continuous_const) c).mem_nhds
        (show m - VT < g m by rw [gm]; linarith)
    have h3 : ∀ᶠ x in 𝓝 m, g x ≤ VDD := Eventually.of_forall fun x => by
      have : 0 ≤ K * (x - VT) ^ 2 / 2 := by positivity
      simp only [hg]
      linarith
    filter_upwards [h1, h2, h3] with x a b d
    have u0 : 0 ≤ x - VT := (sub_pos.2 a).le
    refine (eq_inverterOutput hk.le hR.le hV ⟨u0.trans b.le, d⟩ ?_).symm
    rw [transistorCurrent, max_eq_left u0, min_eq_right b.le]
    simp only [hg, hK]
    ring
  have fixed : inverterOutput k VT R VDD m = m := saturated.self_of_nhds.trans gm
  have slope : HasDerivAt (inverterOutput k VT R VDD) (-(K * U)) m := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ saturated
    refine ((((((hasDerivAt_id m).sub_const VT).pow 2).const_mul K).div_const 2).const_sub
      VDD).congr_deriv ?_
    simp only [id_eq, hm, add_sub_cancel_left]
    push_cast
    ring
  have mV : m < VDD := by
    have : 0 < K * U ^ 2 / 2 := by positivity
    linarith
  obtain ⟨a, b, am, mb, -, fa, fb⟩ := exists_two_cycle_of_deriv_lt_neg_one
    (continuous_inverterOutput hk.le hR.le hV VT) (antitone_inverterOutput hk.le hR.le hV VT)
    fixed mV (inverterOutput_spec hk.le hR.le hV VT _).1.2 slope (neg_lt_neg big)
  exact ⟨a, m, b, am, mb, fixed, fa, fb⟩

end PhysicsMath.CondensedMatter.Semiconductors
