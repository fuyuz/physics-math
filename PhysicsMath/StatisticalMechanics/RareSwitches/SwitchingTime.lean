module

public import PhysicsMath.StatisticalMechanics.RareSwitches.StationaryDistribution

/-!
# The time to switch

The mean first passage time of the chain of `StationaryDistribution.lean` from `⌊xV⌋` to `⌊yV⌋`
grows exponentially with the volume:

`(1/V) log T → max {φ v - φ u : 0 ≤ u ≤ v, x ≤ v ≤ y}`,

the largest rise of the quasi-potential that has to be climbed. If `x₁` and `x₃` are stable fixed
points of the rate equation and `x₂` the unstable one between them, this is `φ x₂ - φ x₁`: a
bistable system stays in one state for a time that grows exponentially with its size.

## Physical assumptions
Those of `StationaryDistribution.lean`. The state `0` is reflecting.

## Main definitions
- `largestRise φ x y`

## Main results
- `tendsto_log_switchingTime`: **the limit of `(1/V) log T`**
- `tendsto_log_integral_survivalProbability`: the same for solutions of the master equation
- `largestRise_bistable`: the value `φ x₂ - φ x₁`
- `quasiPotential_barrier_pos`: the barrier is positive

Not covered: the prefactor, the distribution of the switching time.

## References
- C. R. Doering, K. V. Sargsyan, L. M. Sander, *Extinction Times for Birth-Death Processes: Exact
  Results, Continuum Asymptotics, and the Failure of the Fokker–Planck Approximation*, Multiscale
  Model. Simul. **3**, 283 (2005), doi 10.1137/030602800
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RareSwitches

open StochasticThermodynamics EscapeRates

/-- **The largest rise** `max (φ v - φ u)` over `0 ≤ u ≤ v` with `v ∈ [x, y]`. -/
noncomputable def largestRise (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => φ p.2 - φ p.1) '' {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ∈ Icc x y})

variable {wUp wDown φ : ℝ → ℝ} {b x y : ℝ}

/-- The maximum is attained. -/
theorem exists_isLargestRise (hφ : ContinuousOn φ (Icc 0 y)) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ∈ Icc x y ∧ largestRise φ x y = φ v - φ u
      ∧ ∀ u' v' : ℝ, 0 ≤ u' → u' ≤ v' → v' ∈ Icc x y → φ v' - φ u' ≤ φ v - φ u := by
  set S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ∈ Icc x y} with hS
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 y ×ˢ Icc x y)).of_isClosed_subset
      ?_ fun p hp => ⟨⟨hp.1, hp.2.1.trans hp.2.2.2⟩, hp.2.2⟩
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_Icc.preimage continuous_snd))
  have hne : S.Nonempty := ⟨(x, x), hx, le_rfl, le_rfl, hxy⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => φ p.2 - φ p.1) S := by
    refine (hφ.comp continuousOn_snd fun p hp => ?_).sub (hφ.comp continuousOn_fst fun p hp => ?_)
    · exact ⟨hp.1.trans hp.2.1, hp.2.2.2⟩
    · exact ⟨hp.1, hp.2.1.trans hp.2.2.2⟩
  obtain ⟨p, hp, hmax⟩ := hSc.exists_isMaxOn hne hc
  have hgr : IsGreatest ((fun p : ℝ × ℝ => φ p.2 - φ p.1) '' S) (φ p.2 - φ p.1) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2, hgr.csSup_eq, fun u' v' h1 h2 h3 =>
    hmax (a := (u', v')) ⟨h1, h2, h3⟩⟩

/-! ### The mean first passage time -/

/-- The mean first passage time with the weights and rates of the volume `V`. -/
noncomputable def switchingTime (wUp wDown : ℝ → ℝ) (V x y : ℝ) : ℝ :=
  chainPassageTime (volumeWeight wUp wDown V) (fun i => V * wUp (i / V)) ⌊y * V⌋₊ ⌊x * V⌋₊

private theorem term_eq {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (V : ℝ) :
    p / (q * c) = exp (log p - log q) / c ∧ (V ≠ 0 → log p - log q
      = (-log q / V - -log p / V) * V) := by
  refine ⟨?_, fun hV => by field_simp; ring⟩
  rw [exp_sub, exp_log hp, exp_log hq, div_div]

/-- The number of terms and the prefactor do not contribute to the exponential rate. -/
private theorem tendsto_count_div {b w : ℝ} (hb : 0 < b) (hw : 0 < w) :
    Tendsto (fun V : ℝ => (log (b * V + 1) * 2 - log (V * w)) / V) atTop (𝓝 0) := by
  have hl : ∀ c d : ℝ, 0 < c → Tendsto (fun V : ℝ => log (c * V + d) / V) atTop (𝓝 0) := by
    intro c d hc
    have h1 : Tendsto (fun V : ℝ => c * V + d) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)
    have h2 : Tendsto (fun z : ℝ => log z / z) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h3 : Tendsto (fun V : ℝ => c + d / V) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have := (h2.comp h1).mul h3
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h1.eventually_gt_atTop 0] with V hV hV'
    have := hV'.ne'
    simp only [Function.comp_def]
    field_simp
  have := ((hl b 1 hb).mul_const 2).sub (hl w 0 hw)
  rw [zero_mul, sub_zero] at this
  refine this.congr fun V => ?_
  rw [add_zero, mul_comm w]
  ring

/-- One term of the passage time is at most `e^{(M + ε)V}/(V w₀)`, where `M` bounds the rise of
the quasi-potential and `w₀` the rate up from below. -/
private theorem volumeWeight_ratio_le {V : ℝ} (h : AdmissibleRates wUp wDown b) (hV : 0 < V)
    {z k : ℕ}
    (hz : (z : ℝ) ≤ b * V) (hk : (k : ℝ) ≤ b * V) {v M η ε w₀ : ℝ}
    (h1 : |quasiPotential wUp wDown (z / V)
      - -log (volumeWeight wUp wDown V ⌊(z : ℝ) / V * V⌋₊) / V| < η)
    (h2 : |quasiPotential wUp wDown (k / V)
      - -log (volumeWeight wUp wDown V ⌊(k : ℝ) / V * V⌋₊) / V| < η)
    (hM : quasiPotential wUp wDown v - quasiPotential wUp wDown (z / V) ≤ M)
    (hkv : quasiPotential wUp wDown (k / V) - quasiPotential wUp wDown v < η)
    (hw : 0 < w₀) (hw₀ : w₀ ≤ wUp (k / V)) (hε : 3 * η ≤ ε) :
    volumeWeight wUp wDown V z / (volumeWeight wUp wDown V k * (V * wUp (k / V)))
      ≤ exp ((M + ε) * V) / (V * w₀) := by
  rw [div_mul_cancel₀ _ hV.ne', Nat.floor_natCast, abs_lt] at h1 h2
  obtain ⟨he, hl⟩ := term_eq (c := V * wUp (k / V)) (h.volumeWeight_pos hV hz)
    (h.volumeWeight_pos hV hk) V
  rw [he]
  refine div_le_div₀ (exp_pos _).le (exp_le_exp.2 ?_) (mul_pos hV hw)
    (mul_le_mul_of_nonneg_left hw₀ hV.le)
  rw [hl hV.ne']
  refine mul_le_mul_of_nonneg_right ?_ hV.le
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- Every single term is a lower bound for the passage time. -/
private theorem volumeWeight_ratio_le_switchingTime {V : ℝ} (h : AdmissibleRates wUp wDown b)
    (hV : 0 < V)
    (hNb : (⌊y * V⌋₊ : ℝ) ≤ b * V) {z k : ℕ} (hzk : z ≤ k) (hXk : ⌊x * V⌋₊ ≤ k)
    (hkN : k < ⌊y * V⌋₊) :
    volumeWeight wUp wDown V z / (volumeWeight wUp wDown V k * (V * wUp (k / V)))
      ≤ switchingTime wUp wDown V x y := by
  have hcast : ∀ i < ⌊y * V⌋₊, (i : ℝ) ≤ b * V := fun i hi =>
    le_trans (by exact_mod_cast hi.le) hNb
  have hpos : ∀ i < ⌊y * V⌋₊, 0 < volumeWeight wUp wDown V i := fun i hi =>
    h.volumeWeight_pos hV (hcast i hi)
  have hup : ∀ i < ⌊y * V⌋₊, 0 < wUp (i / V) := fun i hi =>
    h.up_pos _ ⟨by positivity, (div_le_iff₀ hV).2 (hcast i hi)⟩
  have hsum : ∀ i < ⌊y * V⌋₊, ∀ j ∈ Finset.range (i + 1), 0 ≤ volumeWeight wUp wDown V j :=
    fun i hi j hj => (hpos j (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hi)).le
  have hsummand : ∀ i ∈ Finset.Ico ⌊x * V⌋₊ ⌊y * V⌋₊,
      0 ≤ (∑ j ∈ Finset.range (i + 1), volumeWeight wUp wDown V j)
        / (volumeWeight wUp wDown V i * (V * wUp (i / V))) := fun i hi => by
    have hiN := (Finset.mem_Ico.1 hi).2
    exact div_nonneg (Finset.sum_nonneg (hsum i hiN))
      (mul_nonneg (hpos i hiN).le (mul_nonneg hV.le (hup i hiN).le))
  refine le_trans ?_ (Finset.single_le_sum hsummand (Finset.mem_Ico.2 ⟨hXk, hkN⟩))
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (hsum k hkN) (Finset.mem_range.2 (Nat.lt_succ_of_le hzk)))
    (mul_nonneg (hpos k hkN).le (mul_nonneg hV.le (hup k hkN).le))

private theorem tendsto_log_mul_div {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun V : ℝ => log (V * w) / V) atTop (𝓝 0) := by
  have h1 : Tendsto (fun V : ℝ => log V / V) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.add (tendsto_const_nhds.div_atTop tendsto_id
    : Tendsto (fun V : ℝ => log w / V) atTop (𝓝 0))
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  rw [log_mul hV.ne' hw, add_div]

/-- The upper bound: all terms are at most `e^{V (M + ε)}/(V min w₊)`. -/
private theorem eventually_switchingTime_le (h : AdmissibleRates wUp wDown b) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ b) {M ε : ℝ} (hε : 0 < ε)
    (hM : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ∈ Icc x y →
      quasiPotential wUp wDown v - quasiPotential wUp wDown u ≤ M) :
    ∀ᶠ V in atTop, log (switchingTime wUp wDown V x y) / V ≤ M + ε ∨
      switchingTime wUp wDown V x y ≤ 0 := by
  have hb : 0 ≤ b := hx.trans (hxy.le.trans hy)
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hb) h.up_continuous
  have hw0 : 0 < wUp z₀ := h.up_pos _ hz₀
  have hW := tendstoUniformlyOn_log_volumeWeight h
  rw [Metric.tendstoUniformlyOn_iff] at hW
  have hcount := tendsto_count_div (hx.trans_lt (hxy.trans_le hy)) hw0
  -- the primitive is uniformly continuous, for the first term, which may lie below `x`
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (h.continuousOn_quasiPotential hb))
    (ε / 4) (by positivity)
  have hsmall : ∀ᶠ V : ℝ in atTop, 1 / V < δ :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const hδ
  filter_upwards [hW (ε / 4) (by positivity), hcount.eventually_lt_const (show (0 : ℝ) < ε / 4 by
    positivity), eventually_gt_atTop 0, hsmall] with V e1 e2 hV hVδ
  set N := ⌊y * V⌋₊ with hN
  have hNV : (N : ℝ) ≤ y * V := Nat.floor_le (mul_nonneg (hx.trans hxy.le) hV.le)
  have hNb : (N : ℝ) ≤ b * V := hNV.trans (mul_le_mul_of_nonneg_right hy hV.le)
  set B := exp ((M + 3 * ε / 4) * V) / (V * wUp z₀) with hB
  have hB0 : 0 < B := div_pos (exp_pos _) (mul_pos hV hw0)
  have hterm : ∀ k ∈ Finset.Ico ⌊x * V⌋₊ N,
      (∑ z ∈ Finset.range (k + 1), volumeWeight wUp wDown V z)
        / (volumeWeight wUp wDown V k * (V * wUp (k / V))) ≤ (b * V + 1) * B := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk.2
    have hkV : (k : ℝ) / V ≤ y := by
      rw [div_le_iff₀ hV]
      linarith
    have hxk : x - 1 / V ≤ k / V := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hV]
      refine (Nat.lt_floor_add_one (x * V)).le.trans ?_
      exact_mod_cast Nat.add_le_add_right hk.1 1
    have hky : (k : ℝ) / V ∈ Icc 0 b := ⟨by positivity, hkV.trans hy⟩
    set v := max ((k : ℝ) / V) x with hv
    have hvI : v ∈ Icc x y := ⟨le_max_right _ _, max_le hkV hxy.le⟩
    have hkv : quasiPotential wUp wDown (k / V) - quasiPotential wUp wDown v < ε / 4 := by
      have hdist : dist ((k : ℝ) / V) v < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
        refine lt_of_le_of_lt ?_ hVδ
        rw [sub_le_iff_le_add, hv]
        refine max_le (le_add_of_nonneg_left (by positivity)) ?_
        linarith
      have := huc _ hky v ⟨hx.trans hvI.1, hvI.2.trans hy⟩ hdist
      rw [Real.dist_eq] at this
      exact (le_abs_self _).trans_lt this
    have hkb : (k : ℝ) ≤ b * V := (div_le_iff₀ hV).1 hky.2
    have hsum : ∀ z ∈ Finset.range (k + 1), volumeWeight wUp wDown V z
        / (volumeWeight wUp wDown V k * (V * wUp (k / V))) ≤ B := by
      intro z hz
      rw [Finset.mem_range, Nat.lt_succ_iff] at hz
      have hzk : (z : ℝ) / V ≤ k / V := div_le_div_of_nonneg_right (by exact_mod_cast hz) hV.le
      have hzb : (z : ℝ) / V ∈ Icc 0 b := ⟨by positivity, hzk.trans hky.2⟩
      have hzV : (z : ℝ) ≤ b * V := (div_le_iff₀ hV).1 hzb.2
      have h1 := e1 _ hzb
      have h2 := e1 _ hky
      rw [Real.dist_eq] at h1 h2
      exact volumeWeight_ratio_le h hV hzV hkb h1 h2
        (hM (z / V) v hzb.1 (hzk.trans (le_max_left _ _)) hvI) hkv hw0 (hmin hky)
        (by linarith)
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum hsum).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
    exact mul_le_mul_of_nonneg_right (by linarith [hkN.trans hNb]) hB0.le
  have htotal : switchingTime wUp wDown V x y ≤ (b * V + 1) ^ 2 * B := by
    rw [switchingTime, chainPassageTime]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sq, mul_assoc]
    have hbV : 0 ≤ b * V + 1 := by positivity
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hbV hB0.le)
    have : ((N - ⌊x * V⌋₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    linarith
  rcases le_or_gt (switchingTime wUp wDown V x y) 0 with h0 | h0
  · exact Or.inr h0
  left
  have h1 := log_le_log h0 htotal
  have hbV : 0 < b * V + 1 := by positivity
  rw [log_mul (pow_pos hbV 2).ne' hB0.ne', hB,
    log_div (exp_ne_zero _) (mul_pos hV hw0).ne', log_exp, log_pow, Nat.cast_ofNat] at h1
  rw [div_lt_iff₀ hV] at e2
  rw [div_le_iff₀ hV]
  linarith

/-- The lower bound: one term near the maximum is at least `e^{V (M - ε)}/(V max w₊)`. -/
private theorem eventually_le_switchingTime (h : AdmissibleRates wUp wDown b) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ b) {u v ε : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) (huv : u ≤ v)
    (hxv : x ≤ v) (hvy : v < y) :
    ∀ᶠ V in atTop, 0 < switchingTime wUp wDown V x y ∧
      quasiPotential wUp wDown v - quasiPotential wUp wDown u - ε
        ≤ log (switchingTime wUp wDown V x y) / V := by
  have hb : 0 ≤ b := hx.trans (hxy.le.trans hy)
  obtain ⟨z₁, hz₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hb) h.up_continuous
  have hw1 : 0 < wUp z₁ := h.up_pos _ hz₁
  have hW := tendstoUniformlyOn_log_volumeWeight h
  rw [Metric.tendstoUniformlyOn_iff] at hW
  have hcount := tendsto_log_mul_div hw1.ne'
  filter_upwards [hW (ε / 3) (by positivity), hcount.eventually_lt_const (show (0 : ℝ) < ε / 3 by
    positivity), eventually_gt_atTop 0, eventually_gt_atTop (1 / (y - v))] with V e1 e2 hV hVy
  set N := ⌊y * V⌋₊ with hN
  set k := ⌊v * V⌋₊ with hk
  set z := ⌊u * V⌋₊ with hz
  have hNb : (N : ℝ) ≤ b * V :=
    (Nat.floor_le (mul_nonneg (hx.trans hxy.le) hV.le)).trans (mul_le_mul_of_nonneg_right hy hV.le)
  have hzk : z ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right huv hV.le)
  have hXk : ⌊x * V⌋₊ ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_right hxv hV.le)
  have hkN : k < N := by
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    have h1 : (k : ℝ) ≤ v * V := Nat.floor_le (mul_nonneg (hx.trans hxv) hV.le)
    have h2 := (div_lt_iff₀ (sub_pos.2 hvy)).1 hVy
    rw [Nat.cast_succ]
    linear_combination h1 + h2.le
  have hcast : ∀ i < N, (i : ℝ) ≤ b * V := fun i hi =>
    le_trans (by exact_mod_cast hi.le) hNb
  have hpos : ∀ i < N, 0 < volumeWeight wUp wDown V i := fun i hi =>
    h.volumeWeight_pos hV (hcast i hi)
  have hmem : ∀ i < N, (i : ℝ) / V ∈ Icc 0 b := fun i hi =>
    ⟨by positivity, (div_le_iff₀ hV).2 (hcast i hi)⟩
  have hzN : z < N := hzk.trans_lt hkN
  have pz := hpos z hzN
  have pk := hpos k hkN
  have hlow : volumeWeight wUp wDown V z / (volumeWeight wUp wDown V k * (V * wUp (k / V)))
      ≤ switchingTime wUp wDown V x y :=
    volumeWeight_ratio_le_switchingTime h hV hNb hzk hXk hkN
  have hwk := h.up_pos _ (hmem k hkN)
  have hT : 0 < switchingTime wUp wDown V x y :=
    lt_of_lt_of_le (div_pos pz (mul_pos pk (mul_pos hV hwk))) hlow
  refine ⟨hT, ?_⟩
  have h1 := log_le_log (div_pos pz (mul_pos pk (mul_pos hV hwk))) hlow
  rw [log_div pz.ne' (mul_pos pk (mul_pos hV hwk)).ne', log_mul pk.ne' (mul_pos hV hwk).ne',
    ← sub_sub] at h1
  have h2 : log (V * wUp (k / V)) ≤ log (V * wUp z₁) :=
    log_le_log (mul_pos hV hwk) (mul_le_mul_of_nonneg_left (hmax (hmem k hkN)) hV.le)
  have hub : u ∈ Icc (0 : ℝ) b := ⟨hu, huv.trans (hvy.le.trans hy)⟩
  have hvb : v ∈ Icc (0 : ℝ) b := ⟨hu.trans huv, hvy.le.trans hy⟩
  have d1 := e1 u hub
  have d2 := e1 v hvb
  rw [← hz, Real.dist_eq, abs_lt] at d1
  rw [← hk, Real.dist_eq, abs_lt] at d2
  have d1' : -log (volumeWeight wUp wDown V z) / V ≤ quasiPotential wUp wDown u + ε / 3 := by
    linarith [d1.1]
  have d2' : quasiPotential wUp wDown v - ε / 3 ≤ -log (volumeWeight wUp wDown V k) / V := by
    linarith [d2.2]
  rw [div_le_iff₀ hV] at d1'
  rw [le_div_iff₀ hV] at d2'
  rw [div_lt_iff₀ hV] at e2
  rw [le_div_iff₀ hV]
  linarith

/-- **The time to switch**: `(1/V) log T → max (φ v - φ u)`. -/
theorem tendsto_log_switchingTime (h : AdmissibleRates wUp wDown b) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ b) :
    Tendsto (fun V => log (switchingTime wUp wDown V x y) / V) atTop
      (𝓝 (largestRise (quasiPotential wUp wDown) x y)) := by
  set φ := quasiPotential wUp wDown with hφ
  have hb : 0 ≤ b := hx.trans (hxy.le.trans hy)
  have hφc : ContinuousOn φ (Icc 0 y) :=
    (h.continuousOn_quasiPotential hb).mono (Icc_subset_Icc le_rfl hy)
  obtain ⟨u, v, hu, huv, hv, hM, hmax⟩ := exists_isLargestRise hφc hx hxy.le
  rw [hM, Metric.tendsto_nhds]
  intro ε hε
  -- a point below `y` where the rise is nearly the largest
  have hnear : ∃ u' v' : ℝ, 0 ≤ u' ∧ u' ≤ v' ∧ x ≤ v' ∧ v' < y
      ∧ φ v - φ u - ε / 3 ≤ φ v' - φ u' := by
    have hc : ContinuousWithinAt (fun t => φ t - φ (min u t)) (Icc x y) v := by
      have h1 : ContinuousOn (fun t => φ t - φ (min u t)) (Icc x y) := by
        refine (hφc.mono (Icc_subset_Icc hx le_rfl)).sub
          (hφc.comp (continuous_const.min continuous_id).continuousOn fun t ht => ?_)
        exact ⟨le_min hu (hx.trans ht.1), (min_le_right _ _).trans ht.2⟩
      exact h1 v hv
    have hev : ∀ᶠ t in 𝓝[Ico x y] v, φ v - φ u - ε / 3 < φ t - φ (min u t) := by
      have h1 := (hc.mono (Ico_subset_Icc_self : Ico x y ⊆ Icc x y)).tendsto
      rw [min_eq_left huv] at h1
      exact h1.eventually_const_lt (by linarith)
    have hne : (𝓝[Ico x y] v).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hxy.ne]
      exact hv
    obtain ⟨t, ht, htm⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨min u t, t, le_min hu (hx.trans htm.1), min_le_right _ _, htm.1, htm.2, ht.le⟩
  obtain ⟨u', v', hu', huv', hxv', hvy', hclose⟩ := hnear
  filter_upwards [eventually_switchingTime_le h hx hxy hy (half_pos hε) hmax,
    eventually_le_switchingTime h hx hxy hy (show 0 < ε / 3 by positivity) hu' huv' hxv' hvy']
    with V hup hlow
  have hup' := hup.resolve_right hlow.1.not_ge
  have hlow' := hlow.2
  rw [← hφ] at hlow'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The same for solutions of the master equation**: let `p V` solve the master equation of the
chain that stops at `⌊yV⌋`, with the system at `⌊xV⌋` at the start. Then
`(1/V) log ∫₀^∞ S_V → max (φ v - φ u)`. -/
theorem tendsto_log_integral_survivalProbability (h : AdmissibleRates wUp wDown b) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ b)
    {p : (V : ℝ) → ℝ → Fin (⌊y * V⌋₊ + 1) → ℝ}
    (hp : ∀ V, 0 < V → SolvesMasterEquation
      (fun _ => absorbingRates {Fin.last ⌊y * V⌋₊} (volumeRates wUp wDown V ⌊y * V⌋₊)) (p V)
      (Ici 0))
    (h0 : ∀ V, 0 < V → ∀ i : Fin (⌊y * V⌋₊ + 1), (i : ℕ) = ⌊x * V⌋₊ → p V 0 = Pi.single i 1) :
    Tendsto (fun V => log (∫ t in Ioi 0, survivalProbability {Fin.last ⌊y * V⌋₊} (p V) t) / V)
      atTop (𝓝 (largestRise (quasiPotential wUp wDown) x y)) := by
  refine (tendsto_log_switchingTime h hx hxy hy).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  have hX : ⌊x * V⌋₊ < ⌊y * V⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy.le hV.le))
  have hNb : (⌊y * V⌋₊ : ℝ) ≤ b * V :=
    (Nat.floor_le (mul_nonneg (hx.trans hxy.le) hV.le)).trans (mul_le_mul_of_nonneg_right hy hV.le)
  have hcast : ∀ i ≤ ⌊y * V⌋₊, (i : ℝ) ≤ b * V := fun i hi => le_trans (by exact_mod_cast hi) hNb
  have hmem : ∀ i ≤ ⌊y * V⌋₊, (i : ℝ) / V ∈ Icc 0 b := fun i hi =>
    ⟨by positivity, (div_le_iff₀ hV).2 (hcast i hi)⟩
  rw [(integral_survivalProbability_chain («π» := volumeWeight wUp wDown V)
    (u := fun i => V * wUp (i / V)) (v := fun i => V * wDown (i / V))
    (fun i hi => h.volumeWeight_pos hV (hcast i hi.le))
    (fun i hi => mul_pos hV (h.up_pos _ (hmem i hi.le)))
    (fun i hi => by
      have hw : 0 < wDown (((i : ℝ) + 1) / V) := by
        refine h.down_pos ⟨by positivity, ?_⟩
        have := (hmem (i + 1) hi.le).2
        rwa [Nat.cast_add_one] at this
      have := hw.ne'
      rw [volumeWeight, volumeWeight, Finset.prod_range_succ, Nat.cast_add_one]
      field_simp)
    (hp V hV) (h0 V hV ⟨_, hX⟩ rfl)).2]
  simp only [switchingTime]

/-! ### Bistability -/

/-- **The rise of a bistable system**: if `φ` falls up to `x₁`, rises to `x₂` and falls up to
`x₃`, then the largest rise on the way from `x₁` to `x₃` is `φ x₂ - φ x₁`. -/
theorem largestRise_bistable {x₁ x₂ x₃ : ℝ} (h1 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (ha : AntitoneOn φ (Icc 0 x₁)) (hm : MonotoneOn φ (Icc x₁ x₂))
    (hd : AntitoneOn φ (Icc x₂ x₃)) : largestRise φ x₁ x₃ = φ x₂ - φ x₁ := by
  refine IsGreatest.csSup_eq ⟨⟨(x₁, x₂), ⟨h1, h12, h12, h23⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, huv, hv⟩, rfl⟩
  have htop : φ v ≤ φ x₂ := by
    rcases le_total v x₂ with h | h
    · exact hm ⟨hv.1, h⟩ (right_mem_Icc.2 h12) h
    · exact hd (left_mem_Icc.2 h23) ⟨h, hv.2⟩ h
  have h0 : φ x₁ ≤ φ x₂ := hm (left_mem_Icc.2 h12) (right_mem_Icc.2 h12) h12
  dsimp only
  rcases le_total u x₁ with h | h
  · have := ha ⟨hu, h⟩ (right_mem_Icc.2 h1) h
    linarith
  rcases le_total u x₂ with h' | h'
  · have := hm (left_mem_Icc.2 h12) ⟨h, h'⟩ h
    linarith
  · have := hd ⟨h', huv.trans hv.2⟩ ⟨h'.trans huv, hv.2⟩ huv
    linarith

/-- If `w₊ ≤ w₋` between `c` and `d`, the quasi-potential rises there, and falls if `w₋ ≤ w₊`. -/
theorem monotoneOn_quasiPotential (h : AdmissibleRates wUp wDown b)
    {c d : ℝ} (hc : 0 ≤ c) (hdb : d ≤ b)
    (hle : ∀ t ∈ Ioo c d, wUp t ≤ wDown t) :
    MonotoneOn (quasiPotential wUp wDown) (Icc c d) := by
  rcases lt_or_ge d c with hcd | hcd
  · rw [Icc_eq_empty hcd.not_ge]
    exact fun _ h => h.elim
  have hb : 0 ≤ b := hc.trans (hcd.trans hdb)
  have hsub : Ioo c d ⊆ Ioo 0 b := Ioo_subset_Ioo hc hdb
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d)
    ((h.continuousOn_quasiPotential hb).mono (Icc_subset_Icc hc hdb))
    (f' := fun t => -log (wUp t / wDown t)) (fun t ht => ?_) fun t ht => ?_
  all_goals rw [interior_Icc] at ht
  · exact (hasDerivAt_quasiPotential h (hsub ht)).hasDerivWithinAt
  · have hu := h.up_pos t (Ioo_subset_Icc_self (hsub ht))
    have hw := h.down_pos (Ioo_subset_Ioc_self (hsub ht))
    exact neg_nonneg.2 (log_nonpos (div_nonneg hu.le hw.le) ((div_le_one hw).2 (hle t ht)))

/-- The same with the inequality reversed: the quasi-potential falls. -/
theorem antitoneOn_quasiPotential (h : AdmissibleRates wUp wDown b)
    {c d : ℝ} (hc : 0 ≤ c) (hdb : d ≤ b)
    (hle : ∀ t ∈ Ioo c d, wDown t ≤ wUp t) :
    AntitoneOn (quasiPotential wUp wDown) (Icc c d) := by
  rcases lt_or_ge d c with hcd | hcd
  · rw [Icc_eq_empty hcd.not_ge]
    exact fun _ h => h.elim
  have hb : 0 ≤ b := hc.trans (hcd.trans hdb)
  have hsub : Ioo c d ⊆ Ioo 0 b := Ioo_subset_Ioo hc hdb
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d)
    ((h.continuousOn_quasiPotential hb).mono (Icc_subset_Icc hc hdb))
    (f' := fun t => -log (wUp t / wDown t)) (fun t ht => ?_) fun t ht => ?_
  all_goals rw [interior_Icc] at ht
  · exact (hasDerivAt_quasiPotential h (hsub ht)).hasDerivWithinAt
  · have hw := h.down_pos (Ioo_subset_Ioc_self (hsub ht))
    exact neg_nonpos.2 (log_nonneg ((one_le_div hw).2 (hle t ht)))

/-- The barrier is positive if the rate down exceeds the rate up between `x₁` and `x₂`. -/
theorem quasiPotential_barrier_pos (h : AdmissibleRates wUp wDown b)
    {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h12 : x₁ < x₂) (h2 : x₂ ≤ b)
    (hlt : ∀ t ∈ Ioo x₁ x₂, wUp t < wDown t) :
    quasiPotential wUp wDown x₁ < quasiPotential wUp wDown x₂ := by
  have hb : 0 ≤ b := h1.trans (h12.le.trans h2)
  have hsub : Ioo x₁ x₂ ⊆ Ioo 0 b := Ioo_subset_Ioo h1 h2
  have hmono : StrictMonoOn (quasiPotential wUp wDown) (Icc x₁ x₂) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x₁ x₂)
      ((h.continuousOn_quasiPotential hb).mono (Icc_subset_Icc h1 h2))
      (f' := fun t => -log (wUp t / wDown t)) (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Icc] at ht
    · exact (hasDerivAt_quasiPotential h (hsub ht)).hasDerivWithinAt
    · have hu := h.up_pos t (Ioo_subset_Icc_self (hsub ht))
      have hw := h.down_pos (Ioo_subset_Ioc_self (hsub ht))
      exact neg_pos.2 (log_neg (div_pos hu hw) ((div_lt_one hw).2 (hlt t ht)))
  exact hmono (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le) h12

end PhysicsMath.StatisticalMechanics.RareSwitches
