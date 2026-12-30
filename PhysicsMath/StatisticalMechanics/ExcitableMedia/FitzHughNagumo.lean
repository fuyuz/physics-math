module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.MonotoneContinuity
public import PhysicsMath.ClassicalMechanics.ForcedMotion.Resonance

/-!
# The model of FitzHugh and Nagumo

Two variables, a voltage `v` and a slow recovery `w`, caricature the membrane of a nerve:
`v' = v - v³/3 - w + I`, `w' = ε (v + a - b w)`, with the injected current `I`. For every current
there is exactly one state of rest, whose voltage increases with the current. It is unstable exactly
for the currents in an interval, and every motion stays bounded.

## Physical assumptions
The equations are inputs that describe the system: a caricature of the equations of Hodgkin and
Huxley, not derived from the ion channels. Here `ε > 0` and `0 < b < 1`.

## Main definitions
- `IsFHNMotion ε a b I v w s`: the equations hold on `s`; `IsRestPoint a b I v w`
- `restCurrent a b v`: the current at which `v` is at rest; `restVoltage a b I`: its inverse
- `IsLinearizedMotion ε b v₀ x y`: the equations linearized at a rest of voltage `v₀`

## Main results
- `isRestPoint_iff`, `strictMono_restVoltage`: one rest, increasing in the current
- `fhn_field_sub_rest`: the linearization, with the exact remainder
- `IsLinearizedMotion.tendsto_zero`: the linearized rest is stable if `v*² > 1 - ε b`
- `exists_unbounded_isLinearizedMotion`: and unstable if `v*² < 1 - ε b`
- `restVoltage_sq_lt_iff`: the unstable currents form an open interval (empty if `ε b ≥ 1`)
- `IsFHNMotion.energy_le`, `IsFHNMotion.eventually_mem`: every motion stays bounded and enters a
  fixed bounded set

## Not covered
Periodic motion: for currents in the unstable interval it would follow from the theorem of
Poincaré and Bendixson, which Mathlib does not have, and it is **not** claimed here. Stability
of the nonlinear equations; the border cases `v*² = 1 - ε b`; existence of the motions.

## References
- R. FitzHugh, *Impulses and Physiological States in Theoretical Models of Nerve Membrane*,
  Biophys. J. **1**, 445 (1961), doi 10.1016/S0006-3495(61)86902-6
- J. Nagumo, S. Arimoto, S. Yoshizawa, *An Active Pulse Transmission Line Simulating Nerve Axon*,
  Proc. IRE **50**, 2061 (1962), doi 10.1109/JRPROC.1962.288235
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ExcitableMedia

open ClassicalMechanics.ForcedMotion

/-- The equations of FitzHugh and Nagumo on the set `s`. -/
def IsFHNMotion (ε a b I : ℝ) (v w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt v (v t - v t ^ 3 / 3 - w t + I) s t ∧
    HasDerivWithinAt w (ε * (v t + a - b * w t)) s t

/-- A state of rest: both rates of change vanish (for `ε ≠ 0`). -/
def IsRestPoint (a b I v w : ℝ) : Prop := v - v ^ 3 / 3 - w + I = 0 ∧ v + a - b * w = 0

/-- The current at which the voltage `v` is at rest. -/
noncomputable def restCurrent (a b v : ℝ) : ℝ := ((1 - b) * v + b * v ^ 3 / 3 + a) / b

/-- The voltage of the state of rest at the current `I`. -/
noncomputable def restVoltage (a b I : ℝ) : ℝ := Function.invFun (restCurrent a b) I

/-- The equations linearized at a state of rest with the voltage `v₀`. -/
def IsLinearizedMotion (ε b v₀ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x ((1 - v₀ ^ 2) * x t - y t) t ∧ HasDerivAt y (ε * (x t - b * y t)) t

variable {ε a b I v₀ : ℝ}

theorem strictMono_restCurrent (hb0 : 0 < b) (hb1 : b < 1) : StrictMono (restCurrent a b) := by
  intro x y h
  have h3 : x ^ 3 ≤ y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone h.le
  refine div_lt_div_of_pos_right ?_ hb0
  nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hb1), mul_le_mul_of_nonneg_left h3 hb0.le]

theorem surjective_restCurrent (hb0 : 0 < b) (hb1 : b < 1) :
    Function.Surjective (restCurrent a b) := by
  have hc : Continuous (restCurrent a b) := by
    unfold restCurrent
    fun_prop
  have hk : 0 < (1 - b) / b := div_pos (sub_pos.2 hb1) hb0
  have e : ∀ v, restCurrent a b v = (1 - b) / b * v + a / b + v ^ 3 / 3 := fun v => by
    unfold restCurrent
    have := hb0.ne'
    field_simp
    ring
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right _ (a / b) (tendsto_id.const_mul_atTop hk))
    filter_upwards [eventually_ge_atTop 0] with v hv
    rw [e, id]
    exact le_add_of_nonneg_right (div_nonneg (pow_nonneg hv 3) zero_le_three)
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_right _ (a / b) (tendsto_id.const_mul_atBot hk))
    filter_upwards [eventually_le_atBot 0] with v hv
    rw [e, id]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (Odd.pow_nonpos (by decide : Odd 3) hv) zero_le_three)

theorem restCurrent_restVoltage (hb0 : 0 < b) (hb1 : b < 1) (I : ℝ) :
    restCurrent a b (restVoltage a b I) = I :=
  Function.rightInverse_invFun (surjective_restCurrent hb0 hb1) I

theorem restVoltage_eq_iff (hb0 : 0 < b) (hb1 : b < 1) {v : ℝ} :
    restVoltage a b I = v ↔ restCurrent a b v = I := by
  refine ⟨fun h => h ▸ restCurrent_restVoltage hb0 hb1 I, fun h => ?_⟩
  exact (strictMono_restCurrent hb0 hb1).injective
    ((restCurrent_restVoltage hb0 hb1 I).trans h.symm)

/-- **For every current there is exactly one state of rest.** -/
theorem isRestPoint_iff (hb0 : 0 < b) (hb1 : b < 1) {v w : ℝ} :
    IsRestPoint a b I v w ↔ v = restVoltage a b I ∧ w = (v + a) / b := by
  have hb := hb0.ne'
  have h : v + a - b * w = 0 ↔ w = (v + a) / b := by
    rw [sub_eq_zero, eq_div_iff hb, eq_comm, mul_comm]
  rw [IsRestPoint, h, and_congr_left_iff]
  intro hw
  rw [eq_comm (a := v), restVoltage_eq_iff hb0 hb1, restCurrent, div_eq_iff hb, hw]
  have e : (v - v ^ 3 / 3 - (v + a) / b + I) * b
      = I * b - ((1 - b) * v + b * v ^ 3 / 3 + a) := by
    field_simp
    ring
  rw [← mul_left_inj' hb, zero_mul, e, sub_eq_zero, eq_comm]

/-- **The voltage at rest increases with the current.** -/
theorem strictMono_restVoltage (hb0 : 0 < b) (hb1 : b < 1) : StrictMono (restVoltage a b) := by
  intro I J h
  rw [← (strictMono_restCurrent (a := a) hb0 hb1).lt_iff_lt, restCurrent_restVoltage hb0 hb1,
    restCurrent_restVoltage hb0 hb1]
  exact h

/-- **The linearization**: near a state of rest `(v₀, w₀)` the rates of change are linear in the
deviations `(x, y)`, up to `-v₀ x² - x³/3`. -/
theorem fhn_field_sub_rest {v₀ w₀ : ℝ} (h : IsRestPoint a b I v₀ w₀) (ε x y : ℝ) :
    (v₀ + x) - (v₀ + x) ^ 3 / 3 - (w₀ + y) + I
        = ((1 - v₀ ^ 2) * x - y) - (v₀ * x ^ 2 + x ^ 3 / 3) ∧
      ε * ((v₀ + x) + a - b * (w₀ + y)) = ε * (x - b * y) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · linear_combination h1
  · linear_combination ε * h2

/-- **The rest is linearly stable** if `v₀² > 1 - ε b`: every solution of the linearized equations
tends to it. -/
theorem IsLinearizedMotion.tendsto_zero (hε : 0 < ε) (hb0 : 0 < b) (hb1 : b < 1)
    (hv : 1 - ε * b < v₀ ^ 2) {x y : ℝ → ℝ} (h : IsLinearizedMotion ε b v₀ x y) :
    Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) := by
  set tr := 1 - v₀ ^ 2 - ε * b with htr
  set det := ε * (1 - b + b * v₀ ^ 2) with hdet
  have hdet0 : 0 < det := by
    have : 0 ≤ b * v₀ ^ 2 := mul_nonneg hb0.le (sq_nonneg _)
    exact mul_pos hε (by linarith)
  have hγ : 0 < -tr / 2 := by linarith
  have hsq : √det ^ 2 = det := sq_sqrt hdet0.le
  set x' : ℝ → ℝ := fun t => (1 - v₀ ^ 2) * x t - y t with hx'
  have hosc : IsOscillatorMotion (-tr / 2) (√det) (cosineDrive 0 0) x x' := by
    refine ⟨fun t => (h t).1, fun t => ?_⟩
    refine (((h t).1.const_mul (1 - v₀ ^ 2)).sub (h t).2).congr_deriv ?_
    rw [hsq]
    simp only [cosineDrive, zero_mul, zero_sub, hx', htr, hdet]
    ring
  have hlim := tendsto_sub_steady hγ (sqrt_pos.2 hdet0) hosc
  simp only [steadyPosition, steadyVelocity, zero_div, zero_mul, sub_zero] at hlim
  refine ⟨hlim.1, ?_⟩
  have := (hlim.1.const_mul (1 - v₀ ^ 2)).sub hlim.2
  rw [mul_zero, sub_zero] at this
  exact this.congr fun t => by
    simp only [hx']
    ring

private theorem unbounded_of_tendsto {x : ℝ → ℝ} {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (h : Tendsto (fun n => x (t n)) atTop atTop) (M : ℝ) : ∃ s, 0 ≤ s ∧ M < |x s| := by
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop M).exists
  exact ⟨t n, ht n, hn.trans_le (le_abs_self _)⟩

/-- **The rest is linearly unstable** if `v₀² < 1 - ε b`: a solution of the linearized equations is
unbounded. -/
theorem exists_unbounded_isLinearizedMotion (hε : 0 < ε) (hb0 : 0 < b) (hb1 : b < 1)
    (hv : v₀ ^ 2 < 1 - ε * b) :
    ∃ x y, IsLinearizedMotion ε b v₀ x y ∧ ∀ M, ∃ t, 0 ≤ t ∧ M < |x t| := by
  set tr := 1 - v₀ ^ 2 - ε * b with htr
  set det := ε * (1 - b + b * v₀ ^ 2) with hdet
  have htr0 : 0 < tr := by linarith
  have hdet0 : 0 < det := by
    have : 0 ≤ b * v₀ ^ 2 := mul_nonneg hb0.le (sq_nonneg _)
    exact mul_pos hε (by linarith)
  have hexp : ∀ k t : ℝ, HasDerivAt (fun t => exp (k * t)) (exp (k * t) * k) t := fun k t => by
    simpa using ((hasDerivAt_id t).const_mul k).exp
  rcases le_or_gt 0 (tr ^ 2 - 4 * det) with hd | hd
  · set z := (tr + √(tr ^ 2 - 4 * det)) / 2 with hz
    have hz0 : 0 < z := by
      have := sqrt_nonneg (tr ^ 2 - 4 * det)
      linarith
    have hroot : z ^ 2 - tr * z + det = 0 := by
      have := sq_sqrt hd
      rw [hz]
      linear_combination this / 4
    refine ⟨fun t => exp (z * t), fun t => (1 - v₀ ^ 2 - z) * exp (z * t),
      fun t => ⟨(hexp z t).congr_deriv (by ring), ?_⟩, ?_⟩
    · refine ((hexp z t).const_mul (1 - v₀ ^ 2 - z)).congr_deriv ?_
      rw [htr, hdet] at hroot
      linear_combination -exp (z * t) * hroot
    · refine unbounded_of_tendsto (t := fun n : ℕ => (n : ℝ)) (fun n => n.cast_nonneg) ?_
      exact tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hz0)
  · set α := tr / 2 with hα
    set β := √(4 * det - tr ^ 2) / 2 with hβ
    have hβ0 : 0 < β := div_pos (sqrt_pos.2 (by linarith)) two_pos
    have hroot : β ^ 2 = det - α ^ 2 := by
      rw [hβ, hα, div_pow, sq_sqrt (by linarith)]
      ring
    have hcos : ∀ t, HasDerivAt (fun t => cos (β * t)) (-sin (β * t) * β) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul β).cos
    have hsin : ∀ t, HasDerivAt (fun t => sin (β * t)) (cos (β * t) * β) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul β).sin
    refine ⟨fun t => exp (α * t) * cos (β * t),
      fun t => exp (α * t) * ((1 - v₀ ^ 2 - α) * cos (β * t) + β * sin (β * t)),
      fun t => ⟨((hexp α t).mul (hcos t)).congr_deriv (by ring), ?_⟩, ?_⟩
    · refine ((hexp α t).mul (((hcos t).const_mul (1 - v₀ ^ 2 - α)).add
        ((hsin t).const_mul β))).congr_deriv ?_
      simp only [Pi.add_apply]
      have e : ε * (1 - b + b * v₀ ^ 2) = β ^ 2 + α ^ 2 := by linarith
      have e1 : v₀ ^ 2 = 1 - 2 * α - ε * b := by linarith
      rw [e1] at e ⊢
      linear_combination -(exp (α * t) * cos (β * t)) * e
    · have hper : ∀ n : ℕ, β * (n * (2 * π / β)) = n * (2 * π) := fun n => by
        field_simp
      refine unbounded_of_tendsto (t := fun n : ℕ => n * (2 * π / β))
        (fun n => by positivity) ?_
      have h : Tendsto (fun n : ℕ => exp (α * (n * (2 * π / β)))) atTop atTop :=
        tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.atTop_mul_const
          (by positivity : (0 : ℝ) < 2 * π / β)).const_mul_atTop (by positivity))
      exact h.congr fun n => by rw [hper, cos_nat_mul_two_pi, mul_one]

/-- **The unstable currents form an interval**, which is empty if `ε b ≥ 1`. -/
theorem restVoltage_sq_lt_iff (hb0 : 0 < b) (hb1 : b < 1) (ε I : ℝ) :
    restVoltage a b I ^ 2 < 1 - ε * b ↔
      I ∈ Ioo (restCurrent a b (-√(1 - ε * b))) (restCurrent a b (√(1 - ε * b))) := by
  have h := strictMono_restCurrent (a := a) hb0 hb1
  rw [sq_lt, mem_Ioo, ← h.lt_iff_lt (a := -√(1 - ε * b)),
    ← h.lt_iff_lt (a := restVoltage a b I), restCurrent_restVoltage hb0 hb1]

/-! ### Every motion stays bounded -/

/-- The bound `(a²/(2b) + I²/2 + 3 (3/2 + ε b/2)²/4) / b` for the function `(ε v² + w²)/2`. -/
noncomputable def energyBound (ε a b I : ℝ) : ℝ :=
  (a ^ 2 / (2 * b) + I ^ 2 / 2 + 3 * (3 / 2 + ε * b / 2) ^ 2 / 4) / b

private theorem energy_rate_le (hb : 0 < b) (v w : ℝ) :
    v * (v - v ^ 3 / 3 - w + I) + w * (v + a - b * w)
      ≤ b * (energyBound ε a b I - (ε * v ^ 2 + w ^ 2) / 2) := by
  have e : b * (energyBound ε a b I - (ε * v ^ 2 + w ^ 2) / 2)
        - (v * (v - v ^ 3 / 3 - w + I) + w * (v + a - b * w))
      = (b * w - a) ^ 2 / (2 * b) + (v - I) ^ 2 / 2
        + (v ^ 2 - 3 * (3 / 2 + ε * b / 2) / 2) ^ 2 / 3 := by
    have := hb.ne'
    unfold energyBound
    field_simp
    ring
  have h0 : 0 ≤ (b * w - a) ^ 2 / (2 * b) + (v - I) ^ 2 / 2
      + (v ^ 2 - 3 * (3 / 2 + ε * b / 2) / 2) ^ 2 / 3 := by positivity
  linarith

/-- **Every motion stays bounded**: `(ε v² + w²)/2` approaches the region below `energyBound`
exponentially. -/
theorem IsFHNMotion.energy_le (hε : 0 ≤ ε) (hb : 0 < b) {v w : ℝ → ℝ}
    (h : IsFHNMotion ε a b I v w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (ε * v t ^ 2 + w t ^ 2) / 2 ≤ energyBound ε a b I
      + ((ε * v 0 ^ 2 + w 0 ^ 2) / 2 - energyBound ε a b I) * exp (-(ε * b * t)) := by
  set M := energyBound ε a b I with hM
  set g : ℝ → ℝ := fun s => ((ε * v s ^ 2 + w s ^ 2) / 2 - M) * exp (ε * b * s) with hg
  have hgd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g
      (ε * (v s * (v s - v s ^ 3 / 3 - w s + I) + w s * (v s + a - b * w s)
        - b * (M - (ε * v s ^ 2 + w s ^ 2) / 2)) * exp (ε * b * s)) (Ici 0) s := fun s hs => by
    have he : HasDerivAt (fun s => exp (ε * b * s)) (exp (ε * b * s) * (ε * b)) s := by
      simpa using ((hasDerivAt_id s).const_mul (ε * b)).exp
    refine ((((((h s hs).1.pow 2).const_mul ε).add ((h s hs).2.pow 2)).div_const 2).sub_const M
      |>.mul he.hasDerivWithinAt).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]
    push_cast
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => (hgd s hs).continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).mono interior_subset) fun s _ => ?_
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hε ?_) (exp_pos _).le
    exact sub_nonpos.2 (energy_rate_le hb _ _)
  have h1 := hanti self_mem_Ici ht ht
  simp only [hg, mul_zero, exp_zero, mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-(ε * b * t))).le
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h2
  linarith

/-- **Every motion enters a fixed bounded set** and stays there: the set does not depend on the
initial state. -/
theorem IsFHNMotion.eventually_mem (hε : 0 < ε) (hb : 0 < b) {v w : ℝ → ℝ}
    (h : IsFHNMotion ε a b I v w (Ici 0)) :
    ∀ᶠ t in atTop, (ε * v t ^ 2 + w t ^ 2) / 2 ≤ energyBound ε a b I + 1 := by
  set c := (ε * v 0 ^ 2 + w 0 ^ 2) / 2 - energyBound ε a b I
  have h0 : Tendsto (fun t => c * exp (-(ε * b * t))) atTop (𝓝 (c * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (mul_pos hε hb))).const_mul _
  rw [mul_zero] at h0
  filter_upwards [h0.eventually_le_const one_pos, eventually_ge_atTop 0] with t h1 ht
  exact (h.energy_le hε.le hb ht).trans (add_le_add le_rfl h1)

/-- The state of rest is a motion. -/
theorem isFHNMotion_rest {v w : ℝ} (h : IsRestPoint a b I v w) (ε : ℝ) (s : Set ℝ) :
    IsFHNMotion ε a b I (fun _ => v) (fun _ => w) s := fun t _ => by
  obtain ⟨h1, h2⟩ := h
  rw [h1, h2, mul_zero]
  exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

end PhysicsMath.StatisticalMechanics.ExcitableMedia
