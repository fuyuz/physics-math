module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import PhysicsMath.Mathematics.ScalarLinearODE

/-!
# The integrate-and-fire neuron

The membrane of a nerve cell is a capacitor with a leak: below the threshold its voltage obeys
`τ V' = -V + R I`, where `R` is the resistance, `τ = R C` the time constant and `I` the current
that is injected. When `V` reaches the threshold `V_t`, the neuron emits a pulse and `V` is set
back to `0` (Lapicque's model).

## Physical assumptions
The linear membrane, the sharp threshold and the instantaneous reset are inputs that describe the
system: a caricature of a nerve. The pulse itself is not described, there is no refractory time,
and the resistance does not depend on the voltage.

## Main definitions
- `SolvesMembrane τ R I V s`: `τ V' = -V + R I` on `s`
- `IsFiringMotion τ R I V_t S V`: successive charging, firing at the times `S n` and reset
- `firingPeriod τ R I V_t = τ log (R I / (R I - V_t))`

## Main results
- `exists_isFiringMotion_iff`: the neuron fires again and again exactly if `R I > V_t`
- `IsFiringMotion.time_eq`: it fires at the times `n T`, `T` the period
- `strictAntiOn_firingPeriod`, `tendsto_inv_firingPeriod_threshold`,
  `tendsto_inv_firingPeriod_mul`: the rate grows with the current, vanishes at the threshold and is
  asymptotically `I / (C V_t)`
- `exists_threshold_le_iff`: the weakest pulse of length `d` that makes the neuron fire is
  `I_r / (1 - e^{-d/τ})`, `I_r = V_t / R`
- `exists_threshold_le_two_mul_iff`: at the current `2 I_r` the needed length is `τ log 2`

## References
The strength–duration law goes back to L. Lapicque (1907).
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ExcitableMedia

open Mathematics

/-- The voltage `V` obeys `τ V' = -V + R I` on the set `s`. -/
def SolvesMembrane (τ R I : ℝ) (V : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt V ((-V t + R * I) / τ) s t

/-- **Successive firing**: the neuron charges from `0` at the time `S n`, reaches the threshold
for the first time at `S (n + 1)`, fires and is set back to `0`. `V n` is the voltage during the
`n`-th charging. -/
structure IsFiringMotion (τ R I Vt : ℝ) (S : ℕ → ℝ) (V : ℕ → ℝ → ℝ) : Prop where
  /-- The first charging starts at the time `0`. -/
  start : S 0 = 0
  /-- A pulse is emitted after a positive time. -/
  lt_succ : ∀ n, S n < S (n + 1)
  /-- Between two pulses the voltage obeys the equation of the membrane. -/
  solves : ∀ n, SolvesMembrane τ R I (V n) (Ici (S n))
  /-- After a pulse the voltage is zero. -/
  reset : ∀ n, V n (S n) = 0
  /-- A pulse is emitted when the threshold is reached, -/
  fires : ∀ n, V n (S (n + 1)) = Vt
  /-- and not before. -/
  below : ∀ n, ∀ t ∈ Ico (S n) (S (n + 1)), V n t < Vt

/-- The time between two pulses at a current above the threshold. -/
noncomputable def firingPeriod (τ R I Vt : ℝ) : ℝ := τ * log (R * I / (R * I - Vt))

variable {τ R I Vt : ℝ}

/-- The charging curve from `0` solves the equation of the membrane. -/
theorem solvesMembrane_charging (hτ : τ ≠ 0) (R I t₀ : ℝ) (s : Set ℝ) :
    SolvesMembrane τ R I (fun t => R * I * (1 - exp (-((t - t₀) / τ)))) s := by
  intro t _
  have h : HasDerivAt (fun t => exp (-((t - t₀) / τ))) (exp (-((t - t₀) / τ)) * -(1 / τ)) t := by
    simpa using (((hasDerivAt_id t).sub_const t₀).div_const τ).neg.exp
  refine (((h.const_sub 1).const_mul (R * I)).congr_deriv ?_).hasDerivWithinAt
  field_simp
  ring

/-- **The solution of the equation of the membrane**. -/
theorem SolvesMembrane.eq {V : ℝ → ℝ} {t₀ t : ℝ}
    (h : SolvesMembrane τ R I V (Ici t₀)) (ht : t₀ ≤ t) :
    V t = R * I + (V t₀ - R * I) * exp (-((t - t₀) / τ)) := by
  have hp : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u => V (t₀ + u))
      (R * I / τ - 1 / τ * V (t₀ + u)) (Ici 0) u := fun u (hu : 0 ≤ u) => by
    have h1 := (h (t₀ + u) (le_add_of_nonneg_right hu)).comp u
      ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt
      (fun v hv => le_add_of_nonneg_right (mem_Ici.1 hv))
    refine h1.congr_deriv ?_
    ring
  have := eq_of_hasDerivWithinAt_affine (q := R * I) (by ring) hp (sub_nonneg.2 ht)
  rw [add_sub_cancel, add_zero] at this
  rw [this, one_div_mul_eq_div]

private theorem charging_lt_iff (hRI : 0 < R * I) (hlt : Vt < R * I) (hτ : 0 < τ) (t : ℝ) :
    R * I * (1 - exp (-(t / τ))) < Vt ↔ t < firingPeriod τ R I Vt := by
  have hd : 0 < R * I - Vt := sub_pos.2 hlt
  have e : log (R * I / (R * I - Vt)) = -log ((R * I - Vt) / (R * I)) := by
    rw [← log_inv, inv_div]
  have h : R * I * (1 - exp (-(t / τ))) < Vt ↔ (R * I - Vt) / (R * I) < exp (-(t / τ)) := by
    rw [div_lt_iff₀ hRI]
    constructor <;> intro h <;> linarith
  rw [h, ← log_lt_iff_lt_exp (div_pos hd hRI), firingPeriod, e, lt_neg, div_lt_iff₀' hτ]

theorem firingPeriod_pos (hτ : 0 < τ) (hVt : 0 < Vt) (h : Vt < R * I) :
    0 < firingPeriod τ R I Vt := by
  have hd : 0 < R * I - Vt := sub_pos.2 h
  exact mul_pos hτ (log_pos ((one_lt_div hd).2 (by linarith)))

private theorem charging_firingPeriod (hτ : 0 < τ) (hVt : 0 < Vt) (h : Vt < R * I) :
    R * I * (1 - exp (-(firingPeriod τ R I Vt / τ))) = Vt := by
  have hRI : 0 < R * I := hVt.trans h
  have hd : 0 < R * I - Vt := sub_pos.2 h
  rw [firingPeriod, mul_div_cancel_left₀ _ hτ.ne', exp_neg, exp_log (div_pos hRI hd), inv_div]
  have := hRI.ne'
  have hR : R ≠ 0 := left_ne_zero_of_mul this
  have hI : I ≠ 0 := right_ne_zero_of_mul this
  field_simp
  ring

/-- Below the threshold current the voltage never reaches the threshold. -/
theorem SolvesMembrane.lt_threshold (hτ : 0 < τ) (hVt : 0 < Vt) (h : R * I ≤ Vt) {V : ℝ → ℝ}
    {t₀ t : ℝ} (hV : SolvesMembrane τ R I V (Ici t₀)) (h0 : V t₀ = 0) (ht : t₀ ≤ t) :
    V t < Vt := by
  rw [hV.eq ht, h0, zero_sub, neg_mul, ← sub_eq_add_neg, ← mul_one_sub]
  have he : 0 < exp (-((t - t₀) / τ)) := exp_pos _
  have he1 : exp (-((t - t₀) / τ)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sub_nonneg.2 ht) hτ.le))
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 he1), mul_pos hVt he]

/-- **The neuron fires at regular times**: in every firing motion the current is above the
threshold and the pulses come at the multiples of `firingPeriod`. -/
theorem IsFiringMotion.time_eq (hτ : 0 < τ) (hVt : 0 < Vt) {S : ℕ → ℝ} {V : ℕ → ℝ → ℝ}
    (h : IsFiringMotion τ R I Vt S V) :
    Vt < R * I ∧ ∀ n : ℕ, S n = n * firingPeriod τ R I Vt := by
  have hlt : Vt < R * I := by
    by_contra hle
    have := (h.solves 0).lt_threshold hτ hVt (not_lt.1 hle) (h.reset 0) (h.lt_succ 0).le
    exact this.ne (h.fires 0)
  have hRI : 0 < R * I := hVt.trans hlt
  refine ⟨hlt, fun n => ?_⟩
  have hV : ∀ n t, S n ≤ t → V n t = R * I * (1 - exp (-((t - S n) / τ))) := fun n t ht => by
    rw [(h.solves n).eq ht, h.reset n]
    ring
  have hstep : ∀ n, S (n + 1) - S n = firingPeriod τ R I Vt := fun n => by
    refine le_antisymm (not_lt.1 fun hgt => ?_) (not_lt.1 fun hgt => ?_)
    · have hT := firingPeriod_pos hτ hVt hlt
      have h1 := h.below n (S n + firingPeriod τ R I Vt)
        ⟨le_add_of_nonneg_right hT.le, by linarith⟩
      rw [hV n _ (le_add_of_nonneg_right hT.le), add_sub_cancel_left,
        charging_firingPeriod hτ hVt hlt] at h1
      exact h1.false
    · have h1 := (charging_lt_iff hRI hlt hτ _).2 hgt
      rw [← hV n _ (h.lt_succ n).le, h.fires n] at h1
      exact h1.false
  induction n with
  | zero => rw [h.start, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, ← ih, ← hstep n]
    ring

/-- **The neuron fires again and again exactly if `R I > V_t`.** -/
theorem exists_isFiringMotion_iff (hτ : 0 < τ) (hVt : 0 < Vt) :
    (∃ S V, IsFiringMotion τ R I Vt S V) ↔ Vt < R * I := by
  refine ⟨fun ⟨S, V, h⟩ => (h.time_eq hτ hVt).1, fun h => ?_⟩
  set T := firingPeriod τ R I Vt with hT
  have hT0 : 0 < T := firingPeriod_pos hτ hVt h
  refine ⟨fun n => n * T, fun n t => R * I * (1 - exp (-((t - n * T) / τ))), ?_⟩
  have hsucc : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * T - n * T = T := fun n => by
    push_cast
    ring
  refine ⟨by simp, fun n => by linarith [hsucc n], fun n =>
    solvesMembrane_charging hτ.ne' R I _ _, fun n => by simp, fun n => ?_, fun n t ht => ?_⟩
  · rw [hsucc n]
    exact charging_firingPeriod hτ hVt h
  · exact (charging_lt_iff (hVt.trans h) h hτ _).2 (by linarith [ht.2, hsucc n])

/-! ### The rate as a function of the current -/

/-- The period falls, and so the rate of firing grows, with the current. -/
theorem strictAntiOn_firingPeriod (hτ : 0 < τ) (hR : 0 < R) (hVt : 0 < Vt) :
    StrictAntiOn (fun I => firingPeriod τ R I Vt) (Ioi (Vt / R)) := by
  intro a ha b hb hab
  have ha' : Vt < R * a := (div_lt_iff₀' hR).1 ha
  have hb' : Vt < R * b := (div_lt_iff₀' hR).1 hb
  have hRab : R * a < R * b := mul_lt_mul_of_pos_left hab hR
  have h1 : 0 < R * a - Vt := sub_pos.2 ha'
  have h2 : 0 < R * b - Vt := sub_pos.2 hb'
  refine mul_lt_mul_of_pos_left (log_lt_log (div_pos (hVt.trans hb') h2) ?_) hτ
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith [mul_lt_mul_of_pos_left hRab hVt]

/-- At the threshold current the rate vanishes. -/
theorem tendsto_inv_firingPeriod_threshold (hτ : 0 < τ) (hR : 0 < R) (hVt : 0 < Vt) :
    Tendsto (fun I => (firingPeriod τ R I Vt)⁻¹) (𝓝[>] (Vt / R)) (𝓝 0) := by
  have h0 : Tendsto (fun I => R * I - Vt) (𝓝[>] (Vt / R)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun I => R * I - Vt) (𝓝 (Vt / R)) (𝓝 (R * (Vt / R) - Vt)) :=
        (tendsto_id.const_mul R).sub_const Vt
      rw [mul_div_cancel₀ _ hR.ne', sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with I (hI : Vt / R < I)
      exact sub_pos.2 ((div_lt_iff₀' hR).1 hI)
  have h1 : Tendsto (fun I => R * I / (R * I - Vt)) (𝓝[>] (Vt / R)) atTop := by
    have h : Tendsto (fun I => R * I) (𝓝[>] (Vt / R)) (𝓝 Vt) := by
      have h : Tendsto (fun I => R * I) (𝓝 (Vt / R)) (𝓝 (R * (Vt / R))) :=
        tendsto_id.const_mul R
      rw [mul_div_cancel₀ _ hR.ne'] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact h.pos_mul_atTop hVt h0.inv_tendsto_nhdsGT_zero
  exact ((tendsto_log_atTop.comp h1).const_mul_atTop hτ).inv_tendsto_atTop

/-- **At large currents the rate is `I / (C V_t)`**, with the capacitance `C = τ / R`: the leak
does not matter. -/
theorem tendsto_inv_firingPeriod_mul (hτ : τ ≠ 0) (hR : 0 < R) (hVt : Vt ≠ 0) :
    Tendsto (fun I => (firingPeriod τ R I Vt)⁻¹ / (I / (τ / R * Vt))) atTop (𝓝 1) := by
  have h := (tendsto_mul_log_one_add_div_atTop (-Vt)).comp (tendsto_id.const_mul_atTop hR)
  have h2 := (h.neg.inv₀ (by rwa [neg_neg])).const_mul Vt
  rw [neg_neg, mul_inv_cancel₀ hVt] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (|Vt| / R), eventually_gt_atTop 0] with I hI hI0
  have hRI : |Vt| < R * I := (div_lt_iff₀' hR).1 hI
  have hRI0 : 0 < R * I := mul_pos hR hI0
  have hd : R * I - Vt ≠ 0 := (sub_pos.2 ((le_abs_self _).trans_lt hRI)).ne'
  have e : log (1 + -Vt / (R * I)) = -log (R * I / (R * I - Vt)) := by
    rw [← log_inv, inv_div]
    congr 1
    have hR0 := hR.ne'
    have hI1 := hI0.ne'
    field_simp
    ring
  simp only [Function.comp_apply, id, firingPeriod, e, mul_neg, neg_neg]
  have := hR.ne'
  have := hI0.ne'
  field_simp

/-! ### The strength of a short pulse -/

/-- **The strength–duration law**: a current `I` that is switched on for the time `d` brings the
neuron to the threshold exactly if `I ≥ I_r / (1 - e^{-d/τ})`, `I_r = V_t / R`. -/
theorem exists_threshold_le_iff (hτ : 0 < τ) (hR : 0 < R) (hVt : 0 < Vt) {d : ℝ} (hd : 0 < d)
    {V : ℝ → ℝ} (hV : SolvesMembrane τ R I V (Ici 0)) (h0 : V 0 = 0) :
    (∃ t ∈ Icc 0 d, Vt ≤ V t) ↔ Vt / R / (1 - exp (-(d / τ))) ≤ I := by
  have hform : ∀ t, 0 ≤ t → V t = R * I * (1 - exp (-(t / τ))) := fun t ht => by
    rw [hV.eq ht, h0, sub_zero]
    ring
  have hpos : 0 < 1 - exp (-(d / τ)) :=
    sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hd hτ)))
  have key : Vt ≤ V d ↔ Vt / R / (1 - exp (-(d / τ))) ≤ I := by
    rw [hform d hd.le, div_le_iff₀ hpos, div_le_iff₀' hR, mul_assoc]
  refine ⟨fun ⟨t, ht, h⟩ => key.1 (h.trans ?_), fun h => ⟨d, ⟨hd.le, le_rfl⟩, key.2 h⟩⟩
  have hmono : 1 - exp (-(t / τ)) ≤ 1 - exp (-(d / τ)) :=
    sub_le_sub_left (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ht.2 hτ.le))) 1
  have h1 : 0 ≤ 1 - exp (-(t / τ)) :=
    sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg ht.1 hτ.le)))
  rw [hform t ht.1] at h
  have hRI : 0 < R * I := pos_of_mul_pos_left (hVt.trans_le h) h1
  rw [hform t ht.1, hform d hd.le]
  exact mul_le_mul_of_nonneg_left hmono hRI.le

/-- At twice the weakest current that ever makes the neuron fire, the needed length of the pulse
is `τ log 2`. -/
theorem exists_threshold_le_two_mul_iff (hτ : 0 < τ) (hR : 0 < R) (hVt : 0 < Vt) {d : ℝ}
    (hd : 0 < d) {V : ℝ → ℝ} (hV : SolvesMembrane τ R (2 * (Vt / R)) V (Ici 0))
    (h0 : V 0 = 0) : (∃ t ∈ Icc 0 d, Vt ≤ V t) ↔ τ * log 2 ≤ d := by
  have hpos : 0 < 1 - exp (-(d / τ)) :=
    sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hd hτ)))
  have h : τ * log 2 ≤ d ↔ exp (-(d / τ)) ≤ 1 / 2 := by
    rw [← le_div_iff₀' hτ, ← le_log_iff_exp_le one_half_pos, one_div, log_inv, neg_le_neg_iff]
  rw [exists_threshold_le_iff hτ hR hVt hd hV h0, div_le_iff₀ hpos, h, mul_assoc,
    mul_comm (Vt / R), ← mul_assoc]
  have hc : 0 < Vt / R := div_pos hVt hR
  constructor
  · intro h1
    nlinarith
  · intro h1
    nlinarith

end PhysicsMath.StatisticalMechanics.ExcitableMedia
