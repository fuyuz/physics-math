module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.FixedPointStability

/-!
# The logistic map: from a stable state to period doubling

The map `x ↦ r x (1 - x)` of `[0, 1]`. For `r ≤ 1` every orbit dies out, for `1 < r ≤ 3` every
orbit that starts inside `(0, 1)` tends to the steady state `1 - 1/r`, and for `r > 3` this state
repels. `LogisticPeriodTwo` treats the first period doubling and `LogisticFour` the case `r = 4`.

## Physical assumptions
The map is a model (of a population from one generation to the next), not derived. Time is
discrete.

## Main definitions
- `logistic`, `logisticFixedPoint`

## Main results
- `tendsto_iterate_logistic_zero`, `tendsto_iterate_logistic_fixedPoint`
- `exists_iterate_eq_logisticFixedPoint_of_tendsto`: for `r > 3` the steady state repels

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
-/

@[expose] public section

open Filter Function Set Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Chaos

/-- The logistic map. -/
def logistic (r x : ℝ) : ℝ := r * x * (1 - x)

/-- The steady state `1 - 1/r`. -/
noncomputable def logisticFixedPoint (r : ℝ) : ℝ := 1 - 1 / r

variable {r x : ℝ}

theorem continuous_logistic (r : ℝ) : Continuous (logistic r) := by
  unfold logistic
  fun_prop

theorem isFixedPt_logisticFixedPoint (hr : r ≠ 0) :
    IsFixedPt (logistic r) (logisticFixedPoint r) := by
  unfold IsFixedPt logistic logisticFixedPoint
  field_simp
  ring

theorem hasDerivAt_logistic (r x : ℝ) : HasDerivAt (logistic r) (r * (1 - 2 * x)) x := by
  have h := ((hasDerivAt_id x).const_mul r).mul ((hasDerivAt_id x).const_sub 1)
  refine h.congr_deriv ?_
  simp only [id]
  ring

/-- **Extinction**: for `0 ≤ r ≤ 1` every orbit in `[0, 1]` tends to `0`. -/
theorem tendsto_iterate_logistic_zero (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => (logistic r)^[n] x) atTop (𝓝 0) := by
  have hstep : ∀ y ∈ Icc (0 : ℝ) 1, logistic r y ∈ Icc (0 : ℝ) 1 ∧ logistic r y ≤ y := by
    intro y hy
    have h1 : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (sub_nonneg.2 hy.2)
    have h2 : logistic r y ≤ y * (1 - y) := by
      rw [logistic, mul_assoc]
      exact mul_le_of_le_one_left h1 hr1
    have h3 : logistic r y ≤ y := h2.trans (by nlinarith [sq_nonneg y])
    exact ⟨⟨by rw [logistic, mul_assoc]; positivity, h3.trans hy.2⟩, h3⟩
  have hmem : ∀ n, (logistic r)^[n] x ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (hstep _ ih).1
  have hanti : Antitone fun n => (logistic r)^[n] x := antitone_nat_of_succ_le fun n => by
    rw [iterate_succ_apply']
    exact (hstep _ (hmem n)).2
  have hbdd : BddBelow (range fun n => (logistic r)^[n] x) :=
    ⟨0, forall_mem_range.2 fun n => (hmem n).1⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set a := ⨅ n, (logistic r)^[n] x
  have hfix := isFixedPt_of_tendsto_iterate hlim (continuous_logistic r).continuousAt
  have ha0 : 0 ≤ a := le_ciInf fun n => (hmem n).1
  have ha1 : a ≤ 1 := (ciInf_le hbdd 0).trans hx.2
  have h0 : a = 0 := by
    have h : a * (r - 1 - r * a) = 0 := by
      unfold IsFixedPt logistic at hfix
      linear_combination hfix
    rcases mul_eq_zero.1 h with h | h
    · exact h
    have : 0 ≤ r * a := mul_nonneg hr0 ha0
    have hra : r * a = 0 := by linarith
    have hr : r = 1 := by linarith
    rwa [hr, one_mul] at hra
  rwa [h0] at hlim

/-- Every orbit that starts in `(0, 1)` tends to the steady state for `1 < r ≤ 2`. -/
private theorem tendsto_fixedPoint_of_le_two (hr1 : 1 < r) (hr2 : r ≤ 2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (logistic r)^[n] x) atTop (𝓝 (logisticFixedPoint r)) := by
  have hr0 : 0 < r := by linarith
  set p := logisticFixedPoint r with hp
  have hp0 : 0 < p := by
    rw [hp, logisticFixedPoint, sub_pos, div_lt_one hr0]
    exact hr1
  have hp2 : p ≤ 1 / 2 := by
    have h : (1 : ℝ) / 2 ≤ 1 / r := one_div_le_one_div_of_le hr0 hr2
    rw [hp, logisticFixedPoint]
    linarith
  have hrp : r * (1 - p) = 1 := by
    rw [hp, logisticFixedPoint]
    field_simp
    ring
  -- after one step the orbit is in `(0, 1/2]`
  set y := logistic r x with hy
  have hy0 : 0 < y := mul_pos (mul_pos hr0 hx.1) (sub_pos.2 hx.2)
  have hy2 : y ≤ 1 / 2 := by
    rw [hy, logistic]
    nlinarith [sq_nonneg (x - 1 / 2)]
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [iterate_succ_apply, ← hy]
  -- there the map is increasing and moves towards the steady state
  have hmono : MonotoneOn (logistic r) (Icc 0 (1 / 2)) := by
    intro a ha b hb hab
    have h : logistic r b - logistic r a = r * (b - a) * (1 - a - b) := by
      unfold logistic
      ring
    have : 0 ≤ r * (b - a) * (1 - a - b) :=
      mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hab)) (by linarith [ha.2, hb.2])
    linarith
  have hdiff : ∀ z, logistic r z - z = r * z * (p - z) := by
    intro z
    unfold logistic
    linear_combination z * hrp
  have hfix : logistic r p = p := isFixedPt_logisticFixedPoint hr0.ne'
  have hpI : p ∈ Icc (0 : ℝ) (1 / 2) := ⟨hp0.le, hp2⟩
  have hconv : ∀ s : Set ℝ, IsCompact s → s ⊆ Ioc 0 (1 / 2) → MapsTo (logistic r) s s → y ∈ s →
      (Monotone (fun n => (logistic r)^[n] y) ∨ Antitone fun n => (logistic r)^[n] y) →
      Tendsto (fun n => (logistic r)^[n] y) atTop (𝓝 p) := by
    intro s hs hsub hmaps hys hm
    have hmem : ∀ n, (logistic r)^[n] y ∈ s := fun n => hmaps.iterate n hys
    obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun n => (logistic r)^[n] y) atTop (𝓝 a) := by
      have hb : range (fun n => (logistic r)^[n] y) ⊆ s := range_subset_iff.2 hmem
      rcases hm with hm | hm
      · exact ⟨_, tendsto_atTop_ciSup hm (hs.bddAbove.mono hb)⟩
      · exact ⟨_, tendsto_atTop_ciInf hm (hs.bddBelow.mono hb)⟩
    have has : a ∈ s := hs.isClosed.mem_of_tendsto ha (Eventually.of_forall hmem)
    have hfa := isFixedPt_of_tendsto_iterate ha (continuous_logistic r).continuousAt
    have h : r * a * (p - a) = 0 := by rw [← hdiff, hfa, sub_self]
    have ha0 : r * a ≠ 0 := (mul_pos hr0 (hsub has).1).ne'
    have : a = p := (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ha0)).symm
    rwa [this] at ha
  rcases le_total y p with hyp | hpy
  · have hmaps : MapsTo (logistic r) (Icc y p) (Icc y p) := by
      intro z hz
      have hz0 : 0 ≤ z := hy0.le.trans hz.1
      have hzI : z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hz0, hz.2.trans hp2⟩
      refine ⟨?_, hfix ▸ hmono hzI hpI hz.2⟩
      have : 0 ≤ r * z * (p - z) := mul_nonneg (mul_nonneg hr0.le hz0) (sub_nonneg.2 hz.2)
      linarith [hdiff z, hz.1]
    refine hconv _ isCompact_Icc (fun z hz => ⟨hy0.trans_le hz.1, hz.2.trans hp2⟩) hmaps
      ⟨le_rfl, hyp⟩ (Or.inl (monotone_nat_of_le_succ fun n => ?_))
    have hz := hmaps.iterate n ⟨le_rfl, hyp⟩
    have : 0 ≤ r * (logistic r)^[n] y * (p - (logistic r)^[n] y) :=
      mul_nonneg (mul_nonneg hr0.le (hy0.le.trans hz.1)) (sub_nonneg.2 hz.2)
    rw [iterate_succ_apply']
    linarith [hdiff ((logistic r)^[n] y)]
  · have hmaps : MapsTo (logistic r) (Icc p y) (Icc p y) := by
      intro z hz
      have hz0 : 0 ≤ z := hp0.le.trans hz.1
      have hzI : z ∈ Icc (0 : ℝ) (1 / 2) := ⟨hz0, hz.2.trans hy2⟩
      refine ⟨by simpa only [hfix] using hmono hpI hzI hz.1, ?_⟩
      have : r * z * (p - z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0.le hz0) (sub_nonpos.2 hz.1)
      linarith [hdiff z, hz.2]
    refine hconv _ isCompact_Icc (fun z hz => ⟨hp0.trans_le hz.1, hz.2.trans hy2⟩) hmaps
      ⟨hpy, le_rfl⟩ (Or.inr (antitone_nat_of_succ_le fun n => ?_))
    have hz := hmaps.iterate n ⟨hpy, le_rfl⟩
    have : r * (logistic r)^[n] y * (p - (logistic r)^[n] y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0.le (hp0.le.trans hz.1))
        (sub_nonpos.2 hz.1)
    rw [iterate_succ_apply']
    linarith [hdiff ((logistic r)^[n] y)]

/-- The second iterate, minus the identity, factorizes. -/
theorem logistic_logistic_sub (r x : ℝ) :
    logistic r (logistic r x) - x
      = -x * (r * x - (r - 1)) * (r ^ 2 * x ^ 2 - r * (r + 1) * x + (r + 1)) := by
  unfold logistic
  ring

/-- Every orbit that starts in `(0, 1)` tends to the steady state for `2 < r ≤ 3`. -/
private theorem tendsto_fixedPoint_of_two_lt (hr2 : 2 < r) (hr3 : r ≤ 3) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (logistic r)^[n] x) atTop (𝓝 (logisticFixedPoint r)) := by
  have hr0 : 0 < r := by linarith
  set p := logisticFixedPoint r with hp
  have hrp : r * p = r - 1 := by
    rw [hp, logisticFixedPoint]
    field_simp
  set I : Set ℝ := Icc (1 / 2) (r / 4) with hI
  have hr4 : r / 4 < 1 := by linarith
  -- the interval `I` is invariant, and the map is decreasing on it
  have hanti : AntitoneOn (logistic r) I := by
    intro a ha b hb hab
    have h : logistic r a - logistic r b = r * (b - a) * (a + b - 1) := by
      unfold logistic
      ring
    have : 0 ≤ r * (b - a) * (a + b - 1) :=
      mul_nonneg (mul_nonneg hr0.le (sub_nonneg.2 hab)) (by linarith [ha.1, hb.1])
    linarith
  have hle : ∀ z, logistic r z ≤ r / 4 := by
    intro z
    unfold logistic
    nlinarith [mul_nonneg hr0.le (sq_nonneg (z - 1 / 2))]
  have hmaps : MapsTo (logistic r) I I := by
    intro z hz
    refine ⟨?_, hle z⟩
    have h := hanti hz ⟨by linarith, le_rfl⟩ hz.2
    have h2 : (1 : ℝ) / 2 ≤ logistic r (r / 4) := by
      unfold logistic
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hr2.le) (sub_nonneg.2 hr3))
        (by linarith : (0 : ℝ) ≤ r + 1)]
    exact h2.trans h
  -- every orbit enters `I`
  have henter : ∃ N, (logistic r)^[N] x ∈ I := by
    set y := logistic r x with hy
    have hy0 : 0 < y := mul_pos (mul_pos hr0 hx.1) (sub_pos.2 hx.2)
    have : ∃ n, 1 / 2 ≤ (logistic r)^[n] y := by
      by_contra h
      simp only [not_exists, not_le] at h
      have hgrow : ∀ n, (r / 2) ^ n * y ≤ (logistic r)^[n] y := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          set z := (logistic r)^[n] y with hz
          have hz0 : 0 ≤ z := le_trans (by positivity) ih
          rw [iterate_succ_apply', ← hz, pow_succ', mul_assoc]
          refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
          have h1 : 0 ≤ r * z * (1 / 2 - z) :=
            mul_nonneg (mul_nonneg hr0.le hz0) (sub_nonneg.2 (h n).le)
          unfold logistic
          nlinarith
      have hq : 1 < r / 2 := by linarith
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / 2 / y) hq
      rw [div_lt_iff₀ hy0] at hn
      exact (h n).not_ge (hn.le.trans (hgrow n))
    obtain ⟨n, hn⟩ := this
    refine ⟨n + 1, ?_⟩
    rw [iterate_succ_apply, ← hy]
    refine ⟨hn, ?_⟩
    cases n with
    | zero => exact hle x
    | succ n =>
      rw [iterate_succ_apply']
      exact hle _
  obtain ⟨N, hN⟩ := henter
  -- on `I` the second iterate is increasing
  set g : ℝ → ℝ := (logistic r)^[2] with hg
  have hg2 : ∀ z, g z = logistic r (logistic r z) := fun z => rfl
  have hgmaps : MapsTo g I I := hmaps.iterate 2
  have hgmono : MonotoneOn g I := fun a ha b hb hab =>
    hanti (hmaps hb) (hmaps ha) (hanti ha hb hab)
  have hlim : ∀ z ∈ I, Tendsto (fun n => g^[n] z) atTop (𝓝 p) := by
    intro z hz
    have hmem : ∀ n, g^[n] z ∈ I := fun n => hgmaps.iterate n hz
    have hb : range (fun n => g^[n] z) ⊆ I := range_subset_iff.2 hmem
    obtain ⟨a, ha⟩ : ∃ a, Tendsto (fun n => g^[n] z) atTop (𝓝 a) := by
      have hstep : ∀ n, g^[n + 1] z = g (g^[n] z) := fun n => iterate_succ_apply' g n z
      rcases le_total z (g z) with h | h
      · have hm : Monotone fun n => g^[n] z := monotone_nat_of_le_succ fun n => by
          induction n with
          | zero => exact h
          | succ n ih =>
            rw [hstep n] at ih
            rw [hstep (n + 1), hstep n]
            exact hgmono (hmem n) (hgmaps (hmem n)) ih
        exact ⟨_, tendsto_atTop_ciSup hm (bddAbove_Icc.mono hb)⟩
      · have hm : Antitone fun n => g^[n] z := antitone_nat_of_succ_le fun n => by
          induction n with
          | zero => exact h
          | succ n ih =>
            rw [hstep n] at ih
            rw [hstep (n + 1), hstep n]
            exact hgmono (hgmaps (hmem n)) (hmem n) ih
        exact ⟨_, tendsto_atTop_ciInf hm (bddBelow_Icc.mono hb)⟩
    have haI : a ∈ I := isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall hmem)
    have hfa := isFixedPt_of_tendsto_iterate ha ((continuous_logistic r).iterate 2).continuousAt
    have h0 : -a * (r * a - (r - 1)) * (r ^ 2 * a ^ 2 - r * (r + 1) * a + (r + 1)) = 0 := by
      rw [← logistic_logistic_sub, ← hg2, hfa, sub_self]
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) haI.1
    have hap : r * a - (r - 1) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 ha0.ne')
      -- the quadratic factor has no root below the steady state for `r ≤ 3`
      have hsq : (2 * (r * a) - (r + 1)) ^ 2 = (r + 1) * (r - 3) := by linear_combination 4 * h
      have h3 : (r + 1) * (r - 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h4 : 2 * (r * a) - (r + 1) = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hsq.le.trans h3) (sq_nonneg _))
      have h5 : (r + 1) * (r - 3) = 0 := by rw [← hsq, h4, zero_pow two_ne_zero]
      have h6 : r - 3 = 0 := (mul_eq_zero.1 h5).resolve_left (by linarith)
      linarith
    have : a = p := mul_left_cancel₀ hr0.ne' (by rw [hrp]; linarith)
    rwa [this] at ha
  -- the even and the odd steps
  rw [← tendsto_add_atTop_iff_nat N]
  simp only [iterate_add_apply]
  set z := (logistic r)^[N] x with hz
  have heven := hlim z hN
  have hodd := hlim _ (hmaps hN)
  have e : ∀ k w, g^[k] w = (logistic r)^[2 * k] w := fun k w => by rw [hg, ← iterate_mul]
  refine tendsto_nhds.2 fun s hs hps => ?_
  obtain ⟨K1, h1⟩ := eventually_atTop.1 (heven.eventually (hs.mem_nhds hps))
  obtain ⟨K2, h2⟩ := eventually_atTop.1 (hodd.eventually (hs.mem_nhds hps))
  refine mem_atTop_sets.2 ⟨2 * (K1 + K2) + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have := h1 k (by omega)
    rwa [e] at this
  · have := h2 k (by omega)
    rwa [e, ← iterate_succ_apply] at this

/-- **The stable steady state**: for `1 < r ≤ 3` every orbit that starts in `(0, 1)` tends to
`1 - 1/r`. -/
theorem tendsto_iterate_logistic_fixedPoint (hr1 : 1 < r) (hr3 : r ≤ 3)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (logistic r)^[n] x) atTop (𝓝 (logisticFixedPoint r)) := by
  rcases le_or_gt r 2 with h | h
  · exact tendsto_fixedPoint_of_le_two hr1 h hx
  · exact tendsto_fixedPoint_of_two_lt h hr3 hx

/-- **The steady state repels** for `r > 3`: an orbit tends to it only if it hits it. -/
theorem exists_iterate_eq_logisticFixedPoint_of_tendsto (hr : 3 < r)
    (hx : Tendsto (fun n => (logistic r)^[n] x) atTop (𝓝 (logisticFixedPoint r))) :
    ∃ n, (logistic r)^[n] x = logisticFixedPoint r := by
  have hr0 : r ≠ 0 := by linarith
  refine exists_iterate_eq_of_tendsto_of_one_lt_abs_deriv (isFixedPt_logisticFixedPoint hr0)
    (hasDerivAt_logistic r _) ?_ hx
  have h : r * (1 - 2 * logisticFixedPoint r) = 2 - r := by
    rw [logisticFixedPoint]
    field_simp
    ring
  rw [h, abs_of_neg (by linarith)]
  linarith

end PhysicsMath.ClassicalMechanics.Chaos
