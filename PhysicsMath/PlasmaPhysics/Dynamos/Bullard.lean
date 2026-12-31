module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The disc dynamo of Bullard

A conducting disc turns with the angular velocity `ω` on an axle. A current `I` from the axle to
the rim is led through a coil around the axle, whose field acts back on the disc:
`L I' = (Mω - R) I`, `J ω' = G - M I²`, with the self-inductance `L`, the mutual inductance `M` of
coil and disc, the resistance `R`, the moment of inertia `J` and the driving torque `G`.

For `G > 0` there are three kinds of motion. Without a current the disc spins ever faster; this is
unstable, since once `ω > R/M` every current, however small, grows until `I² ≥ G/M`. And there
are the steady currents `I = ±√(G/M)` at `ω = R/M`: a dynamo. Around them
`½J (ω - R/M)² + ½L I² - (GL/M) ln |I|` is conserved, so a disturbed motion does not come to
rest, and the current never changes its sign.

## Physical assumptions
The equations describe a system (`IsBullardMotion`); they are not postulates.
- A circuit of the given inductances and resistance, with the electromotive force `M ω I` of the
  disc that turns in the field of the coil, and the torque `-M I²` of the field on the disc.
- No friction of the axle and a constant driving torque `G`.
- The solution is given for all times.

## Main definitions
- `IsBullardMotion`, `bullardInvariant`

## Main results
- `isBullardMotion_spinUp`, `isBullardMotion_const_iff`
- `IsBullardMotion.current_eq_mul_exp`: the current keeps its sign
- `IsBullardMotion.exists_le_current_sq`: the instability of the motion without current
- `IsBullardMotion.bullardInvariant_eq`: the conserved quantity
- `IsBullardMotion.not_tendsto_steady`: the motion does not settle down

## Not covered
That the motions around the steady state are periodic, friction, coupled discs and reversals of
the field.

## References
- E. C. Bullard, *The stability of a homopolar dynamo*, Math. Proc. Camb. Phil. Soc. **51**, 744
  (1955)
-/

@[expose] public section

open Real Filter Set MeasureTheory
open scoped Topology

namespace PhysicsMath.PlasmaPhysics

/-- A motion of **Bullard's disc dynamo** with the current `I` and the angular velocity `ω`. -/
structure IsBullardMotion (L M R J G : ℝ) (I ω : ℝ → ℝ) : Prop where
  /-- The circuit. -/
  current : ∀ t, HasDerivAt I ((M * ω t - R) * I t / L) t
  /-- The disc. -/
  speed : ∀ t, HasDerivAt ω ((G - M * I t ^ 2) / J) t

/-- The quantity `½J (ω - R/M)² + ½L I² - (GL/M) ln |I|`; `Real.log I` is `ln |I|`. -/
noncomputable def bullardInvariant (L M R J G I ω : ℝ) : ℝ :=
  J * (ω - R / M) ^ 2 / 2 + L * I ^ 2 / 2 - G * L / M * log I

variable {L M R J G : ℝ} {I ω : ℝ → ℝ}

/-- Without a current the disc spins ever faster, `ω = ω₀ + Gt/J`. -/
theorem isBullardMotion_spinUp (L M R J G ω₀ : ℝ) :
    IsBullardMotion L M R J G (fun _ => 0) fun t => ω₀ + G / J * t where
  current t := by simpa using hasDerivAt_const t (0 : ℝ)
  speed t := by
    refine (((hasDerivAt_id' t).const_mul (G / J)).const_add ω₀).congr_deriv ?_
    ring

/-- **The stationary states** for `G > 0`: the steady currents `±√(G/M)` at `ω = R/M`. -/
theorem isBullardMotion_const_iff (hL : L ≠ 0) (hM : 0 < M) (hJ : J ≠ 0) (hG : 0 < G)
    (I₀ ω₀ : ℝ) :
    IsBullardMotion L M R J G (fun _ => I₀) (fun _ => ω₀)
      ↔ (I₀ = √(G / M) ∨ I₀ = -√(G / M)) ∧ ω₀ = R / M := by
  have hs : √(G / M) ^ 2 = G / M := sq_sqrt (div_pos hG hM).le
  have hsq : G - M * I₀ ^ 2 = 0 ↔ I₀ = √(G / M) ∨ I₀ = -√(G / M) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hs, eq_div_iff hM.ne', sub_eq_zero, mul_comm, eq_comm]
  constructor
  · rintro ⟨hc, hv⟩
    have h1 := (hc 0).unique (hasDerivAt_const _ _)
    have h2 := (hv 0).unique (hasDerivAt_const _ _)
    rw [div_eq_zero_iff, or_iff_left hJ] at h2
    rw [div_eq_zero_iff, or_iff_left hL, mul_eq_zero] at h1
    have hI : I₀ ≠ 0 := fun h => by
      rw [h] at h2
      exact hG.ne' (by linear_combination h2)
    refine ⟨hsq.1 h2, ?_⟩
    rw [eq_div_iff hM.ne']
    linear_combination h1.resolve_right hI
  · rintro ⟨hI, hω⟩
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have : M * ω₀ - R = 0 := by
        rw [hω]
        field_simp
        ring
      simpa [this] using hasDerivAt_const t I₀
    · simpa [hsq.2 hI] using hasDerivAt_const t ω₀

theorem IsBullardMotion.continuous_speed (h : IsBullardMotion L M R J G I ω) : Continuous ω :=
  continuous_iff_continuousAt.2 fun t => (h.speed t).continuousAt

/-- **The current never changes its sign**: it is its value at the time `0` times an
exponential. -/
theorem IsBullardMotion.current_eq_mul_exp (h : IsBullardMotion L M R J G I ω) (t : ℝ) :
    I t = I 0 * exp (∫ s in (0)..t, (M * ω s - R) / L) := by
  have hc : Continuous fun s => (M * ω s - R) / L :=
    ((continuous_const.mul h.continuous_speed).sub continuous_const).div_const L
  set P : ℝ → ℝ := fun t => ∫ s in (0)..t, (M * ω s - R) / L with hP
  have hPd : ∀ t, HasDerivAt P ((M * ω t - R) / L) t := fun t => hc.integral_hasStrictDerivAt
    0 t |>.hasDerivAt
  have hd : ∀ t, HasDerivAt (fun t => I t * exp (-P t)) 0 t := by
    intro t
    refine ((h.current t).mul (hPd t).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have h0 : P 0 = 0 := intervalIntegral.integral_same
  simp only [h0, neg_zero, exp_zero, mul_one] at hconst
  have he : exp (-P t) * exp (P t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  calc I t = I t * (exp (-P t) * exp (P t)) := by rw [he, mul_one]
    _ = I 0 * exp (P t) := by rw [← mul_assoc, hconst]

theorem IsBullardMotion.current_ne_zero (h : IsBullardMotion L M R J G I ω) (h0 : I 0 ≠ 0)
    (t : ℝ) : I t ≠ 0 := by
  rw [h.current_eq_mul_exp t]
  exact mul_ne_zero h0 (exp_pos _).ne'

theorem IsBullardMotion.current_pos (h : IsBullardMotion L M R J G I ω) (h0 : 0 < I 0)
    (t : ℝ) : 0 < I t := by
  rw [h.current_eq_mul_exp t]
  exact mul_pos h0 (exp_pos _)

/-- **The conserved quantity** of the disc dynamo. -/
theorem IsBullardMotion.bullardInvariant_eq (h : IsBullardMotion L M R J G I ω) (hL : L ≠ 0)
    (hM : M ≠ 0) (hJ : J ≠ 0) (h0 : I 0 ≠ 0) (t : ℝ) :
    bullardInvariant L M R J G (I t) (ω t) = bullardInvariant L M R J G (I 0) (ω 0) := by
  have hd : ∀ t, HasDerivAt (fun t => bullardInvariant L M R J G (I t) (ω t)) 0 t := by
    intro t
    obtain ⟨w, hw⟩ : ∃ w, R = M * w := ⟨R / M, (mul_div_cancel₀ R hM).symm⟩
    have hw' : R / M = w := by rw [hw, mul_div_cancel_left₀ w hM]
    have hI := h.current_ne_zero h0 t
    have h1 := ((((h.speed t).sub_const (R / M)).fun_pow 2).const_mul J).div_const 2
    have h2 := (((h.current t).fun_pow 2).const_mul L).div_const 2
    have h3 := ((h.current t).log hI).const_mul (G * L / M)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    have e : G * L / M * ((M * ω t - R) * I t / L / I t) = G * (ω t - w) := by
      rw [hw]
      field_simp
    rw [e, hw', hw]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **The motion without a current is unstable**: from `ω(0) > R/M` every current, however small,
grows until `I² ≥ G/M`. -/
theorem IsBullardMotion.exists_le_current_sq (h : IsBullardMotion L M R J G I ω) (hL : 0 < L)
    (hM : 0 < M) (hJ : 0 < J) (h0 : I 0 ≠ 0) (hω : R / M < ω 0) :
    ∃ t, 0 ≤ t ∧ G / M ≤ I t ^ 2 := by
  by_contra! hcon
  -- while `I² < G/M` the disc speeds up
  have hmono : MonotoneOn ω (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      h.continuous_speed.continuousOn (fun t _ => (h.speed t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have := (lt_div_iff₀ hM).1 (hcon t (le_of_lt ht))
    exact div_nonneg (by linarith) hJ.le
  set c := 2 * (M * ω 0 - R) / L with hc
  have c0 : 0 < c := by
    have := (div_lt_iff₀ hM).1 hω
    exact div_pos (by linarith) hL
  have hd : ∀ t, HasDerivAt (fun t => I t ^ 2 * exp (-(c * t)))
      (I t ^ 2 * exp (-(c * t)) * (2 * (M * ω t - R) / L - c)) t := by
    intro t
    have he := ((hasDerivAt_id' t).const_mul c).neg.exp
    refine (((h.current t).fun_pow 2).mul he).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hg : MonotoneOn (fun t => I t ^ 2 * exp (-(c * t))) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have hω' := hmono self_mem_Ici (le_of_lt ht : (0 : ℝ) ≤ t) (le_of_lt ht)
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    rw [hc]
    gcongr
  have I0 : 0 < I 0 ^ 2 := by positivity
  have hbig : Tendsto (fun t => I 0 ^ 2 * exp (c * t)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop c0)).const_mul_atTop I0
  obtain ⟨t, hlarge, ht⟩ := ((hbig.eventually_ge_atTop (G / M)).and
    (eventually_ge_atTop 0)).exists
  have key := hg self_mem_Ici ht ht
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at key
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at key
  exact (hcon t ht).not_ge (hlarge.trans key)

/-- **The motion does not settle down**: a motion with a current that is not one of the steady
states does not tend to them. -/
theorem IsBullardMotion.not_tendsto_steady (h : IsBullardMotion L M R J G I ω) (hL : 0 < L)
    (hM : 0 < M) (hJ : 0 < J) (hG : 0 < G) (h0 : I 0 ≠ 0)
    (hne : I 0 ^ 2 ≠ G / M ∨ ω 0 ≠ R / M) :
    ¬(Tendsto (fun t => I t ^ 2) atTop (𝓝 (G / M)) ∧ Tendsto ω atTop (𝓝 (R / M))) := by
  rintro ⟨hI, hω⟩
  set c := G / M with hc
  have c0 : 0 < c := div_pos hG hM
  -- the invariant in terms of `u = I²`
  set F : ℝ → ℝ → ℝ := fun u w => J * (w - R / M) ^ 2 / 2 + L / 2 * (u - c * log u) with hF
  have hH : ∀ t, F (I t ^ 2) (ω t) = F (I 0 ^ 2) (ω 0) := by
    have e : ∀ x w, F (x ^ 2) w = bullardInvariant L M R J G x w := by
      intro x w
      simp only [hF, hc, bullardInvariant, log_pow]
      push_cast
      ring
    intro t
    rw [e, e, h.bullardInvariant_eq hL.ne' hM.ne' hJ.ne' h0 t]
  have hlim : Tendsto (fun t => F (I t ^ 2) (ω t)) atTop (𝓝 (F c (R / M))) :=
    (((hω.sub_const _).pow 2).const_mul J |>.div_const 2).add
      ((hI.sub ((hI.log c0.ne').const_mul c)).const_mul (L / 2))
  simp only [hH] at hlim
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  -- but the minimum is attained only at the steady state
  have hu : 0 < I 0 ^ 2 := by positivity
  have hlog : ∀ u, 0 < u → u ≠ c → c - c * log c < u - c * log u := by
    intro u hu huc
    have h1 := log_lt_sub_one_of_pos (div_pos hu c0) fun h => huc
      (by rwa [div_eq_one_iff_eq c0.ne'] at h)
    rw [log_div hu.ne' c0.ne', lt_sub_iff_add_lt, lt_div_iff₀ c0] at h1
    linear_combination h1
  have hle : c - c * log c ≤ I 0 ^ 2 - c * log (I 0 ^ 2) := by
    rcases eq_or_ne (I 0 ^ 2) c with h | h
    · rw [h]
    · exact (hlog _ hu h).le
  have hw : 0 ≤ J * (ω 0 - R / M) ^ 2 / 2 := by positivity
  have hstrict : F c (R / M) < F (I 0 ^ 2) (ω 0) := by
    simp only [hF, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, zero_add]
    rcases hne with hne | hne
    · exact (mul_lt_mul_of_pos_left (hlog _ hu hne) (half_pos hL)).trans_le
        (le_add_of_nonneg_left hw)
    · have : 0 < J * (ω 0 - R / M) ^ 2 / 2 := by
        have := sub_ne_zero.2 hne
        positivity
      exact (mul_le_mul_of_nonneg_left hle (half_pos hL).le).trans_lt
        (lt_add_of_pos_left _ this)
  exact hstrict.ne heq

end PhysicsMath.PlasmaPhysics
