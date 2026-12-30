module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhysicsMath.QuantumMechanics.Semiclassics.BohrSommerfeld

/-!
# Weyl's law and the correspondence principle between two walls

For a particle between two walls, above the maximum of the potential: the number of energy levels
in an interval is `(S(E₂) - S(E₁))/(πħ)` up to a bounded error, and neighbouring levels near the
energy `E` are `2πħ/T(E)` apart in the limit `ħ → 0`, where `T(E) = 2 S'(E)` is the period of the
classical motion from one wall to the other and back.

## Physical assumptions
- The time-independent Schrödinger equation.
- The potential and the two walls are inputs that describe the system.

## Main definitions
- `WalledWell.period`: `T(E) = 2 ∫₀^L m/√(2m(E - V)) dx`

## Main results
- `WalledWell.hasDerivAt_action`: `dS/dE = T/2`
- `WalledWell.abs_ncard_eigenvalues_sub_le`: **Weyl's law**
- `WalledWell.tendsto_level_spacing`: **the correspondence principle**

## References
- H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*, Math. Ann. **71**, 441 (1912)
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. **356**, 1 (1916)
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Real Topology

namespace PhysicsMath.QuantumMechanics.Semiclassics

open OneDimension

namespace WalledWell

variable (W : WalledWell)

/-- The period of the classical motion at the energy `E`, `2 ∫₀^L dx/v` with the speed
`v = √(2m(E - V))/m`. -/
noncomputable def period (E : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..W.width, W.mass / √(2 * W.mass * (E - W.V x))

private theorem margin {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ Icc 0 W.width, δ ≤ E - W.V x := by
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 W.width_pos.le)
    (continuousOn_const.sub W.continuous_V.continuousOn (f := fun _ => E))
  exact ⟨E - W.V y, sub_pos.2 (hE y hy), fun x hx => hmin hx⟩

/-- The derivative of the action with respect to the energy is half the period. -/
theorem hasDerivAt_action {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) :
    HasDerivAt W.action (W.period E / 2) E := by
  have hm := W.mass_pos
  obtain ⟨δ, δ0, hδ⟩ := W.margin hE
  have c : ∀ e, Continuous fun x => √(2 * W.mass * (e - W.V x)) := fun e =>
    (continuous_const.mul (continuous_const.sub W.continuous_V)).sqrt
  have sub : uIoc 0 W.width ⊆ Icc 0 W.width := by
    rw [uIoc_of_le W.width_pos.le]
    exact Ioc_subset_Icc_self
  have pos : ∀ x ∈ uIoc 0 W.width, ∀ e ∈ Metric.ball E (δ / 2),
      2 * W.mass * (δ / 2) ≤ 2 * W.mass * (e - W.V x) := fun x hx e he => by
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos hm).le
    rw [Metric.mem_ball, Real.dist_eq] at he
    linarith [(abs_lt.1 he).1, hδ x (sub hx)]
  have b0 : 0 < 2 * W.mass * (δ / 2) := mul_pos (mul_pos two_pos hm) (half_pos δ0)
  have m : Measurable fun x => W.mass / √(2 * W.mass * (E - W.V x)) :=
    measurable_const.div (c E).measurable
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := W.width) (x₀ := E)
    (F := fun e x => √(2 * W.mass * (e - W.V x)))
    (F' := fun e x => W.mass / √(2 * W.mass * (e - W.V x)))
    (bound := fun _ => W.mass / √(2 * W.mass * (δ / 2)))
    (Metric.ball_mem_nhds E (half_pos δ0))
    (Eventually.of_forall fun e => (c e).aestronglyMeasurable)
    ((c E).intervalIntegrable _ _) m.aestronglyMeasurable
    (Eventually.of_forall fun x hx e he => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm.le (Real.sqrt_nonneg _))]
      exact div_le_div_of_nonneg_left hm.le (Real.sqrt_pos.2 b0)
        (Real.sqrt_le_sqrt (pos x hx e he)))
    intervalIntegrable_const
    (Eventually.of_forall fun x hx e he => by
      have p : 0 < 2 * W.mass * (e - W.V x) := b0.trans_le (pos x hx e he)
      refine ((((hasDerivAt_id e).sub_const (W.V x)).const_mul (2 * W.mass)).sqrt
        p.ne').congr_deriv ?_
      have s := (Real.sqrt_pos.2 p).ne'
      simp only [id_eq, mul_one]
      field_simp)
  refine h.2.congr_deriv ?_
  rw [period, mul_div_cancel_left₀ _ two_ne_zero]

theorem period_pos {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) : 0 < W.period E := by
  have hm := W.mass_pos
  have p : ∀ x ∈ Icc 0 W.width, 0 < √(2 * W.mass * (E - W.V x)) := fun x hx =>
    Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hm) (sub_pos.2 (hE x hx)))
  refine mul_pos two_pos (intervalIntegral.intervalIntegral_pos_of_pos_on
    (ContinuousOn.intervalIntegrable_of_Icc W.width_pos.le ?_)
    (fun x hx => div_pos hm (p x (Ioo_subset_Icc_self hx))) W.width_pos)
  exact continuousOn_const.div (continuous_const.mul
    (continuous_const.sub W.continuous_V)).sqrt.continuousOn fun x hx => (p x hx).ne'

/-- The action increases strictly with the energy above the potential. -/
theorem strictMonoOn_action {E₁ : ℝ} (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁) :
    StrictMonoOn W.action (Ici E₁) := by
  have above : ∀ E ∈ Ici E₁, ∀ x ∈ Icc 0 W.width, W.V x < E := fun E h x hx =>
    (h₁ x hx).trans_le h
  refine strictMonoOn_of_deriv_pos (convex_Ici E₁)
    (fun E hE => (W.hasDerivAt_action (above E hE)).continuousAt.continuousWithinAt)
    fun E hE => ?_
  rw [(W.hasDerivAt_action (above E (interior_subset hE))).deriv]
  exact half_pos (W.period_pos (above E (interior_subset hE)))

/-- **Weyl's law**: the number of eigenvalues in `[E₁, E₂]` is `(S(E₂) - S(E₁))/(πħ)` up to an
error that stays bounded as `ħ → 0`. -/
theorem abs_ncard_eigenvalues_sub_le {ħ E₁ E₂ C : ℝ} (hħ : 0 < ħ) (h12 : E₁ ≤ E₂)
    (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁)
    (hC : ∀ (E : ℝ) (_ : E₁ ≤ E) (hE : ∀ x ∈ Icc 0 W.width, W.V x < E),
      (W.momentum hE).control W.width ≤ C) :
    |({E | E ∈ Icc E₁ E₂ ∧ W.IsEigenvalue ħ E}.ncard : ℝ)
      - (W.action E₂ - W.action E₁) / (π * ħ)| ≤ 3 + 2 * C * ħ / π := by
  have h₂ : ∀ x ∈ Icc 0 W.width, W.V x < E₂ := fun x hx => (h₁ x hx).trans_le h12
  have mono := W.endAngle_strictMono hħ
  set a := W.endAngle ħ E₁ / π with ha
  set b := W.endAngle ħ E₂ / π with hb
  have a0 : 0 < a := div_pos (W.pruefer_facts ħ E₁).2.1 Real.pi_pos
  have ab : a ≤ b := div_le_div_of_nonneg_right (mono.monotone h12) Real.pi_pos.le
  have b0 : 0 ≤ b := a0.le.trans ab
  have level : ∀ E (n : ℕ), W.HasLevel ħ E n ↔ W.endAngle ħ E / π = n := fun E n => by
    rw [W.hasLevel_iff_endAngle, div_eq_iff Real.pi_ne_zero]
  have bij : BijOn (fun E => ⌊W.endAngle ħ E / π⌋₊)
      {E | E ∈ Icc E₁ E₂ ∧ W.IsEigenvalue ħ E} (Icc ⌈a⌉₊ ⌊b⌋₊) := by
    have val : ∀ E, W.IsEigenvalue ħ E →
        W.endAngle ħ E / π = ⌊W.endAngle ħ E / π⌋₊ := fun E h => by
      obtain ⟨n, hn⟩ := (W.isEigenvalue_iff_exists_hasLevel ħ E).1 h
      rw [(level E n).1 hn, Nat.floor_natCast]
    refine ⟨fun E h => ?_, fun E h E' h' e => ?_, fun n hn => ?_⟩
    · have v := val E h.2
      refine ⟨Nat.ceil_le.2 ?_, Nat.le_floor ?_⟩
      · rw [← v]
        exact div_le_div_of_nonneg_right (mono.monotone h.1.1) Real.pi_pos.le
      · rw [← v]
        exact div_le_div_of_nonneg_right (mono.monotone h.1.2) Real.pi_pos.le
    · have v := val E h.2
      have v' := val E' h'.2
      simp only at e
      rw [e, ← v', div_left_inj₀ Real.pi_ne_zero] at v
      exact mono.injective v
    · have l : a ≤ n := Nat.ceil_le.1 hn.1
      have u : (n : ℝ) ≤ b := (Nat.le_floor_iff b0).1 hn.2
      rw [ha, div_le_iff₀ Real.pi_pos] at l
      rw [hb, le_div_iff₀ Real.pi_pos] at u
      obtain ⟨E, hE, h⟩ := intermediate_value_Icc h12 (W.continuous_endAngle ħ).continuousOn
        ⟨l, u⟩
      have hl := (W.hasLevel_iff_endAngle ħ E n).2 h
      refine ⟨E, ⟨hE, (W.isEigenvalue_iff_exists_hasLevel ħ E).2 ⟨n, hl⟩⟩, ?_⟩
      simp only
      rw [(level E n).1 hl, Nat.floor_natCast]
  have count : |({E | E ∈ Icc E₁ E₂ ∧ W.IsEigenvalue ħ E}.ncard : ℝ) - (b - a)| ≤ 1 := by
    have card : {E | E ∈ Icc E₁ E₂ ∧ W.IsEigenvalue ħ E}.ncard = ⌊b⌋₊ + 1 - ⌈a⌉₊ := by
      rw [← Nat.card_Icc, ← ncard_coe_finset, Finset.coe_Icc, ← bij.image_eq,
        bij.injOn.ncard_image]
    have le : ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 :=
      Nat.ceil_le.2 (ab.trans (by exact_mod_cast (Nat.lt_floor_add_one b).le))
    rw [card, Nat.cast_sub le, Nat.cast_add, Nat.cast_one, abs_le]
    have f1 := Nat.floor_le b0
    have f2 := Nat.lt_floor_add_one b
    have c1 := Nat.le_ceil a
    have c2 := Nat.ceil_lt_add_one a0.le
    constructor <;> linarith
  -- Prüfer's angle differs from the action over `ħ` by a bounded amount
  have near : ∀ E, E₁ ≤ E → ∀ hE : ∀ x ∈ Icc 0 W.width, W.V x < E,
      |W.endAngle ħ E / π - W.action E / (π * ħ)| ≤ 1 + C * ħ / π := by
    intro E h1E hE
    have est := abs_phase_sub_le hħ (W.momentum_sq hE)
    have act : (W.momentum hE).action W.width = W.action E := rfl
    rw [act] at est
    set φ := W.phase ħ (W.momentum hE) E with hφ
    have fl := (floor_endAngle_and_phase_eq_iff hħ (W.momentum_sq hE)).1
    rw [← hφ] at fl
    have θ0 : 0 ≤ W.endAngle ħ E / π := (div_pos (W.pruefer_facts ħ E).2.1 Real.pi_pos).le
    have φ0 : 0 ≤ φ / π := (div_pos (phase_counts hħ (W.momentum_sq hE)).2.1 Real.pi_pos).le
    have d1 : |W.endAngle ħ E / π - φ / π| ≤ 1 := by
      have f1 := Nat.floor_le θ0
      have f2 := Nat.lt_floor_add_one (W.endAngle ħ E / π)
      have g1 := Nat.floor_le φ0
      have g2 := Nat.lt_floor_add_one (φ / π)
      rw [fl] at f1 f2
      rw [abs_le]
      constructor <;> linarith
    have d2 : |φ / π - W.action E / (π * ħ)| ≤ C * ħ / π := by
      have e : φ / π - W.action E / (π * ħ) = (φ - W.action E / ħ) / π := by
        field_simp
      rw [e, abs_div, abs_of_pos Real.pi_pos]
      refine div_le_div_of_nonneg_right (est.trans ?_) Real.pi_pos.le
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC E h1E hE) hħ.le
    exact (abs_sub_le _ _ _).trans (add_le_add d1 d2)
  have n1 := abs_le.1 (near E₁ le_rfl h₁)
  have n2 := abs_le.1 (near E₂ h12 h₂)
  have c := abs_le.1 count
  have e1 : (W.action E₂ - W.action E₁) / (π * ħ)
      = W.action E₂ / (π * ħ) - W.action E₁ / (π * ħ) := sub_div _ _ _
  have e2 : 3 + 2 * C * ħ / π = 3 + 2 * (C * ħ / π) := by ring
  rw [e1, e2, abs_le]
  rw [← ha] at n1
  rw [← hb] at n2
  constructor <;> linarith [n1.1, n1.2, n2.1, n2.2, c.1, c.2]

/-- **The correspondence principle**: if levels with `n` and `n + 1` zeros approach the energy
`E` as `ħ → 0`, their distance divided by `ħ` tends to `2π/T(E)`: the quantum frequency is the
classical one. Only the lower level is assumed to approach `E`. -/
theorem tendsto_level_spacing {ι : Type*} {l : Filter ι} {ħ a b : ι → ℝ} {n : ι → ℕ}
    {E₁ E : ℝ} (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁) (hE : E₁ ≤ E) (hħ : ∀ i, 0 < ħ i)
    (hħ0 : Tendsto ħ l (𝓝 0)) (ha : ∀ i, E₁ ≤ a i ∧ W.HasLevel (ħ i) (a i) (n i))
    (hb : ∀ i, E₁ ≤ b i ∧ W.HasLevel (ħ i) (b i) (n i + 1)) (hlim : Tendsto a l (𝓝 E)) :
    Tendsto (fun i => (b i - a i) / ħ i) l (𝓝 (2 * π / W.period E)) := by
  have above : ∀ e, E₁ ≤ e → ∀ x ∈ Icc 0 W.width, W.V x < e := fun e h x hx =>
    (h₁ x hx).trans_le h
  have mono := W.strictMonoOn_action h₁
  obtain ⟨C, -, hC⟩ := W.exists_control_le h₁
  have est : ∀ (e : ι → ℝ) (k : ι → ℕ), (∀ i, E₁ ≤ e i ∧ W.HasLevel (ħ i) (e i) (k i)) →
      Tendsto (fun i => (W.action (e i) - k i * π * ħ i) / ħ i) l (𝓝 0) := fun e k h => by
    refine squeeze_zero_norm (a := fun i => C * ħ i) (fun i => ?_) (by
      simpa using hħ0.const_mul C)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hħ i), div_le_iff₀ (hħ i), mul_assoc C, ← pow_two]
    exact abs_action_sub_le (hħ i) (above _ (h i).1) (hC _ (h i).1 (above _ (h i).1)) (h i).2
  have diff : Tendsto (fun i => (W.action (b i) - W.action (a i)) / ħ i) l (𝓝 π) := by
    have h := ((est b (fun i => n i + 1) hb).sub (est a n ha)).add_const π
    rw [sub_zero, zero_add] at h
    refine h.congr fun i => ?_
    have := (hħ i).ne'
    push_cast
    field_simp
    ring
  have Sa : Tendsto (fun i => W.action (a i)) l (𝓝 (W.action E)) :=
    (W.hasDerivAt_action (above E hE)).continuousAt.tendsto.comp hlim
  have Sb : Tendsto (fun i => W.action (b i)) l (𝓝 (W.action E)) := by
    have h := (diff.mul hħ0).add Sa
    rw [mul_zero, zero_add] at h
    refine h.congr fun i => ?_
    rw [div_mul_cancel₀ _ (hħ i).ne', sub_add_cancel]
  have blim : Tendsto b l (𝓝 E) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases lt_or_ge c E₁ with h | h
      · exact Eventually.of_forall fun i => h.trans_le (hb i).1
      filter_upwards [Sb.eventually_const_lt (mono h hE hc)] with i hi
      exact (mono.lt_iff_lt h (hb i).1).1 hi
    · have c1 : E₁ ≤ c := hE.trans hc.le
      filter_upwards [Sb.eventually_lt_const (mono hE c1 hc)] with i hi
      exact (mono.lt_iff_lt (hb i).1 c1).1 hi
  -- the mean value theorem
  have lt : ∀ i, a i < b i := fun i => by
    have h1 := (W.hasLevel_iff_endAngle _ _ _).1 (ha i).2
    have h2 := (W.hasLevel_iff_endAngle _ _ _).1 (hb i).2
    refine (W.endAngle_strictMono (hħ i)).lt_iff_lt.1 ?_
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) Real.pi_pos
  have mvt : ∀ i, ∃ c ∈ Ioo (a i) (b i),
      W.period c / 2 = (W.action (b i) - W.action (a i)) / (b i - a i) := fun i => by
    have d : ∀ x ∈ Icc (a i) (b i), HasDerivAt W.action (W.period x / 2) x := fun x hx =>
      W.hasDerivAt_action (above x ((ha i).1.trans hx.1))
    exact exists_hasDerivAt_eq_slope _ _ (lt i)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      fun x hx => d x (Ioo_subset_Icc_self hx)
  choose c hc slope using mvt
  have clim : Tendsto c l (𝓝 E) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim blim (fun i => (hc i).1.le)
      fun i => (hc i).2.le
  have S' : Tendsto (fun i => W.period (c i) / 2) l (𝓝 (W.period E / 2)) := by
    have cont : ContinuousAt W.period E := by
      have hm := W.mass_pos
      obtain ⟨δ, δ0, hδ⟩ := W.margin (above E hE)
      have b0 : 0 < 2 * W.mass * (δ / 2) := mul_pos (mul_pos two_pos hm) (half_pos δ0)
      have sub : uIoc 0 W.width ⊆ Icc 0 W.width := by
        rw [uIoc_of_le W.width_pos.le]
        exact Ioc_subset_Icc_self
      have pos : ∀ x ∈ uIoc 0 W.width, ∀ e ∈ Metric.ball E (δ / 2),
          2 * W.mass * (δ / 2) ≤ 2 * W.mass * (e - W.V x) := fun x hx e he => by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos two_pos hm).le
        rw [Metric.mem_ball, Real.dist_eq] at he
        linarith [(abs_lt.1 he).1, hδ x (sub hx)]
      refine continuousAt_const.mul (intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => W.mass / √(2 * W.mass * (δ / 2)))
        (Eventually.of_forall fun e => (measurable_const.div (continuous_const.mul
          (continuous_const.sub W.continuous_V)).sqrt.measurable).aestronglyMeasurable)
        ?_ intervalIntegrable_const (Eventually.of_forall fun x hx => ?_))
      · filter_upwards [Metric.ball_mem_nhds E (half_pos δ0)] with e he
        refine Eventually.of_forall fun x hx => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm.le (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_left hm.le (Real.sqrt_pos.2 b0)
          (Real.sqrt_le_sqrt (pos x hx e he))
      · have p := b0.trans_le (pos x hx E (Metric.mem_ball_self (half_pos δ0)))
        exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).const_mul
          (2 * W.mass)).sqrt (Real.sqrt_pos.2 p).ne'
    exact (cont.tendsto.comp clim).div_const 2
  have T0 := W.period_pos (above E hE)
  have h := diff.div S' (half_pos T0).ne'
  have e : π / (W.period E / 2) = 2 * π / W.period E := by
    field_simp
  rw [e] at h
  have Tc : ∀ i, 0 < W.period (c i) := fun i =>
    W.period_pos (above _ ((ha i).1.trans (hc i).1.le))
  refine h.congr fun i => ?_
  have h1 := (sub_pos.2 (lt i)).ne'
  have h2 := (hħ i).ne'
  have h3 : W.action (b i) - W.action (a i) ≠ 0 := by
    have := slope i ▸ half_pos (Tc i)
    exact fun z => by
      rw [z, zero_div] at this
      exact lt_irrefl 0 this
  rw [Pi.div_apply, slope i]
  field_simp

end WalledWell

end PhysicsMath.QuantumMechanics.Semiclassics
