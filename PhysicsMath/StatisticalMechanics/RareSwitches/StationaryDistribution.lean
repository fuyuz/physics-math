module

public import PhysicsMath.Mathematics.UniformFloorSums
public import PhysicsMath.StatisticalMechanics.EscapeRates.Chain
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# A chain in a large volume: the stationary distribution

The number `n` of molecules (or individuals) in a volume `V` changes by one: up at the rate
`V w₊(n/V)` and down at the rate `V w₋(n/V)`. The weights `π n = ∏_{k<n} w₊(k/V)/w₋((k+1)/V)` are
in detailed balance, and for a large volume

`-(1/V) log π ⌊xV⌋ → φ x = -∫₀ˣ log (w₊/w₋)`,

uniformly in `x ∈ [0, b]`. So the stationary distribution on the states `0, …, ⌊bV⌋` is
`e^{-V (φ - min φ) + o(V)}`. The **quasi-potential** `φ` never increases along the solutions of
the rate equation `x' = w₊ x - w₋ x` and is stationary exactly at its fixed points.

The rate down may vanish at `x = 0` like a power of `x`, as it does for mass action.

## Physical assumptions
The number is a Markov jump process (`StochasticThermodynamics/Postulates.lean`). The two
functions `w₊`, `w₋` are inputs that describe the system. The chain is cut off at `⌊bV⌋`: no
jumps up from there.

## Main definitions
- `AdmissibleRates wUp wDown b`: what is assumed about the rates
- `volumeWeight`, `volumeDistribution`
- `quasiPotential wUp wDown x = -∫₀ˣ log (wUp/wDown)`

## Main results
- `tendstoUniformlyOn_log_volumeWeight`: **`-(1/V) log π ⌊xV⌋ → φ x`**
- `volumeDistribution_eq_stationaryDistribution`
- `tendstoUniformlyOn_log_volumeDistribution`: **`-(1/V) log p ⌊xV⌋ → φ x - min φ`**
- `hasDerivAt_quasiPotential`, `antitone_quasiPotential_comp`,
  `deriv_quasiPotential_comp_eq_zero_iff`

Not covered: the prefactor, several species, jumps by more than one.

## References
- C. R. Doering, K. V. Sargsyan, L. M. Sander, *Extinction Times for Birth-Death Processes: Exact
  Results, Continuum Asymptotics, and the Failure of the Fokker–Planck Approximation*, Multiscale
  Model. Simul. **3**, 283 (2005), doi 10.1137/030602800
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RareSwitches

open Mathematics StochasticThermodynamics EscapeRates Canonical

/-- **The rates** `wUp`, `wDown` on `[0, b]`: the rate up is continuous and positive, and the rate
down is `x ^ j` times a continuous positive function for some `j`. -/
structure AdmissibleRates (wUp wDown : ℝ → ℝ) (b : ℝ) : Prop where
  /-- The rate up is continuous. -/
  up_continuous : ContinuousOn wUp (Icc 0 b)
  /-- The rate up is positive. -/
  up_pos : ∀ x ∈ Icc (0 : ℝ) b, 0 < wUp x
  /-- The rate down vanishes at `0` like a power of `x`, if at all. -/
  down_factor : ∃ (j : ℕ) (m : ℝ → ℝ), ContinuousOn m (Icc 0 b) ∧ (∀ x ∈ Icc (0 : ℝ) b, 0 < m x)
    ∧ ∀ x ∈ Icc (0 : ℝ) b, wDown x = x ^ j * m x

/-- An example: molecules that are made at a constant rate and decay one by one. -/
theorem admissibleRates_birth_death (b : ℝ) : AdmissibleRates (fun _ => 1) (fun x => x) b :=
  ⟨continuousOn_const, fun _ _ => one_pos, 1, fun _ => 1, continuousOn_const, fun _ _ => one_pos,
    fun x _ => by rw [pow_one, mul_one]⟩

/-- **The weights** `∏_{k<n} w₊(k/V)/w₋((k+1)/V)` of the states of the chain. -/
noncomputable def volumeWeight (wUp wDown : ℝ → ℝ) (V : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, wUp (k / V) / wDown ((k + 1) / V)

/-- **The quasi-potential** `φ x = -∫₀ˣ log (w₊/w₋)`. -/
noncomputable def quasiPotential (wUp wDown : ℝ → ℝ) (x : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..x, log (wUp t / wDown t)

variable {wUp wDown : ℝ → ℝ} {b V x : ℝ}

theorem AdmissibleRates.down_pos (h : AdmissibleRates wUp wDown b) (hx : x ∈ Ioc 0 b) :
    0 < wDown x := by
  obtain ⟨j, m, -, hm, he⟩ := h.down_factor
  have hx' := Ioc_subset_Icc_self hx
  rw [he x hx']
  exact mul_pos (pow_pos hx.1 _) (hm x hx')

/-- The rate down is continuous: it is `x ^ j` times a continuous function. -/
theorem AdmissibleRates.continuousOn_down (h : AdmissibleRates wUp wDown b) :
    ContinuousOn wDown (Icc 0 b) := by
  obtain ⟨j, m, hm, -, he⟩ := h.down_factor
  exact ((continuousOn_id.pow j).mul hm).congr he

private theorem div_mem_Ioc {n k : ℕ} (hV : 0 < V) (hn : (n : ℝ) ≤ b * V) (hk : k < n) :
    ((k : ℝ) + 1) / V ∈ Ioc 0 b := by
  refine ⟨by positivity, (div_le_iff₀ hV).2 (le_trans ?_ hn)⟩
  exact_mod_cast hk

private theorem div_mem_Icc {n k : ℕ} (hV : 0 < V) (hn : (n : ℝ) ≤ b * V) (hk : k ≤ n) :
    (k : ℝ) / V ∈ Icc 0 b := by
  refine ⟨by positivity, (div_le_iff₀ hV).2 (le_trans ?_ hn)⟩
  exact_mod_cast hk

theorem AdmissibleRates.volumeWeight_pos (h : AdmissibleRates wUp wDown b) (hV : 0 < V) {n : ℕ}
    (hn : (n : ℝ) ≤ b * V) : 0 < volumeWeight wUp wDown V n :=
  Finset.prod_pos fun _ hk =>
    div_pos (h.up_pos _ (div_mem_Icc hV hn (Finset.mem_range.1 hk).le))
      (h.down_pos (div_mem_Ioc hV hn (Finset.mem_range.1 hk)))

/-! ### The logarithm of the rates -/

private theorem log_ratio_eq {j : ℕ} {m : ℝ → ℝ} (hu : 0 < wUp x) (hm : 0 < m x) (hx : 0 < x)
    (he : wDown x = x ^ j * m x) :
    log (wUp x / wDown x) = log (wUp x) - log (m x) - j * log x := by
  rw [he, log_div hu.ne' (mul_pos (pow_pos hx _) hm).ne', log_mul (pow_pos hx _).ne' hm.ne',
    log_pow]
  ring

/-- The logarithm of the ratio of the rates is integrable. -/
theorem AdmissibleRates.intervalIntegrable_log (h : AdmissibleRates wUp wDown b) {c d : ℝ}
    (hc : c ∈ Icc (0 : ℝ) b) (hd : d ∈ Icc (0 : ℝ) b) :
    IntervalIntegrable (fun t => log (wUp t / wDown t)) volume c d := by
  obtain ⟨j, m, hmc, hm, he⟩ := h.down_factor
  have hsub : uIcc c d ⊆ Icc 0 b := uIcc_subset_Icc hc hd
  have h1 : IntervalIntegrable (fun t => log (wUp t) - log (m t)) volume c d :=
    (((h.up_continuous.log fun t ht => (h.up_pos t ht).ne').sub
      (hmc.log fun t ht => (hm t ht).ne')).mono hsub).intervalIntegrable
  refine (h1.sub (intervalIntegral.intervalIntegrable_log'.const_mul (j : ℝ))).congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  refine (ae_restrict_iff' measurableSet_uIoc).2 (hne.mono fun t ht0 ht => ?_)
  have htI := hsub (uIoc_subset_uIcc ht)
  exact (log_ratio_eq (h.up_pos t htI) (hm t htI) (lt_of_le_of_ne htI.1 ht0.symm)
    (he t htI)).symm

theorem AdmissibleRates.continuousOn_quasiPotential (h : AdmissibleRates wUp wDown b)
    (hb : 0 ≤ b) : ContinuousOn (quasiPotential wUp wDown) (Icc 0 b) := by
  have h' := intervalIntegral.continuousOn_primitive_interval' (a := 0)
    (h.intervalIntegrable_log (left_mem_Icc.2 hb) (right_mem_Icc.2 hb)) left_mem_uIcc
  rw [uIcc_of_le hb] at h'
  exact h'.neg

/-! ### The weights in a large volume -/

/-- The logarithm of the weight, split into the sums of the logarithms of `w₊`, of the factor
`m` and of `x` in `w₋ = x ^ j m`. -/
private theorem log_volumeWeight (h : AdmissibleRates wUp wDown b) {j : ℕ} {m : ℝ → ℝ}
    (hm : ∀ x ∈ Icc (0 : ℝ) b, 0 < m x) (he : ∀ x ∈ Icc (0 : ℝ) b, wDown x = x ^ j * m x)
    (hV : 0 < V) {n : ℕ} (hnV : (n : ℝ) ≤ b * V) :
    log (volumeWeight wUp wDown V n)
      = ∑ k ∈ Finset.range n, log (wUp (k / V)) - ∑ k ∈ Finset.range n, log (m ((k + 1) / V))
        - j * ∑ k ∈ Finset.range n, log (((k : ℝ) + 1) / V) := by
  have hk : ∀ k ∈ Finset.range n, wUp (k / V) / wDown ((k + 1) / V) ≠ 0
      ∧ log (wUp (k / V) / wDown ((k + 1) / V))
        = log (wUp (k / V)) - log (m ((k + 1) / V)) - j * log (((k : ℝ) + 1) / V) := by
    intro k hk
    have hkn := Finset.mem_range.1 hk
    have hd := div_mem_Ioc hV hnV hkn
    have hd' := Ioc_subset_Icc_self hd
    have hu := h.up_pos _ (div_mem_Icc hV hnV hkn.le)
    refine ⟨(div_pos hu (h.down_pos hd)).ne', ?_⟩
    rw [he _ hd', log_div hu.ne' (mul_pos (pow_pos hd.1 _) (hm _ hd')).ne',
      log_mul (pow_pos hd.1 _).ne' (hm _ hd').ne', log_pow]
    ring
  rw [volumeWeight, log_prod fun k hk' => (hk k hk').1,
    Finset.sum_congr rfl fun k hk' => (hk k hk').2, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- The quasi-potential, split in the same way. -/
private theorem quasiPotential_eq_sub (h : AdmissibleRates wUp wDown b) {j : ℕ} {m : ℝ → ℝ}
    (hmc : ContinuousOn m (Icc 0 b)) (hm : ∀ x ∈ Icc (0 : ℝ) b, 0 < m x)
    (he : ∀ x ∈ Icc (0 : ℝ) b, wDown x = x ^ j * m x) (hx : x ∈ Icc 0 b) :
    quasiPotential wUp wDown x
      = -((∫ t in (0 : ℝ)..x, log (wUp t)) - (∫ t in (0 : ℝ)..x, log (m t))
        - j * (x * log x - x)) := by
  have hsub : uIcc 0 x ⊆ Icc 0 b := uIcc_subset_Icc (left_mem_Icc.2 (hx.1.trans hx.2)) hx
  have i1 : IntervalIntegrable (fun t => log (wUp t)) volume 0 x :=
    ((h.up_continuous.log fun t ht => (h.up_pos t ht).ne').mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => log (m t)) volume 0 x :=
    ((hmc.log fun t ht => (hm t ht).ne').mono hsub).intervalIntegrable
  have i3 : IntervalIntegrable (fun t => (j : ℝ) * log t) volume 0 x :=
    intervalIntegral.intervalIntegrable_log'.const_mul _
  have hae : ∫ t in (0 : ℝ)..x, log (wUp t / wDown t)
      = ∫ t in (0 : ℝ)..x, (log (wUp t) - log (m t) - j * log t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hx.1] at ht
    have htI : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.trans hx.2⟩
    exact log_ratio_eq (h.up_pos t htI) (hm t htI) ht.1 (he t htI)
  have hlog : ∫ t in (0 : ℝ)..x, log t = x * log x - x := by
    rw [integral_log, log_zero]
    ring
  rw [quasiPotential, hae, intervalIntegral.integral_sub (i1.sub i2) i3,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, hlog]

/-- **The stationary weights in a large volume**: `-(1/V) log π ⌊xV⌋ → φ x`, uniformly on
`[0, b]`. -/
theorem tendstoUniformlyOn_log_volumeWeight (h : AdmissibleRates wUp wDown b) :
    TendstoUniformlyOn (fun V x => -log (volumeWeight wUp wDown V ⌊x * V⌋₊) / V)
      (quasiPotential wUp wDown) atTop (Icc 0 b) := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty hb.not_ge]
    exact tendstoUniformlyOn_empty
  obtain ⟨j, m, hmc, hm, he⟩ := h.down_factor
  have hright : ∀ V : ℝ, 0 < V → ∀ k : ℕ, ((k : ℝ) + 1) / V
      ∈ Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V) := fun V hV k =>
    ⟨div_le_div_of_nonneg_right (by linarith) hV.le, le_rfl⟩
  have hleft : ∀ V : ℝ, 0 < V → ∀ k : ℕ, (k : ℝ) / V
      ∈ Icc ((k : ℝ) / V) (((k : ℝ) + 1) / V) := fun V hV k =>
    ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hV.le⟩
  have hUc := h.up_continuous.log fun t ht => (h.up_pos t ht).ne'
  have hmc' := hmc.log fun t ht => (hm t ht).ne'
  have h1 := tendstoUniformlyOn_floorSum hUc hleft
  have h2 := tendstoUniformlyOn_floorSum hmc' hright
  have h3 := tendstoUniformlyOn_floorSum_log b
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2 h3 ⊢
  intro ε hε
  have hε' : 0 < ε / (j + 2) := by positivity
  filter_upwards [h1 _ hε', h2 _ hε', h3 _ hε', eventually_gt_atTop 0] with V e1 e2 e3 hV x hx
  set n := ⌊x * V⌋₊ with hn
  have hnV : (n : ℝ) ≤ b * V :=
    (Nat.floor_le (mul_nonneg hx.1 hV.le)).trans (mul_le_mul_of_nonneg_right hx.2 hV.le)
  have hsum := log_volumeWeight h hm he hV hnV
  have hφ := quasiPotential_eq_sub h hmc hm he hx
  have d1 := e1 x hx
  have d2 := e2 x hx
  have d3 := e3 x hx
  rw [Real.dist_eq] at d1 d2 d3 ⊢
  rw [← hn] at d1 d2 d3
  have e : quasiPotential wUp wDown x - -log (volumeWeight wUp wDown V n) / V
      = -((∫ t in (0 : ℝ)..x, log (wUp t)) - (∑ k ∈ Finset.range n, log (wUp (k / V))) / V)
        + ((∫ t in (0 : ℝ)..x, log (m t))
          - (∑ k ∈ Finset.range n, log (m ((k + 1) / V))) / V)
        + j * ((x * log x - x)
          - (∑ k ∈ Finset.range n, log (((k : ℝ) + 1) / V)) / V) := by
    rw [hφ, hsum]
    ring
  rw [e]
  refine lt_of_le_of_lt (abs_add_three _ _ _) ?_
  rw [abs_neg, abs_mul, Nat.abs_cast]
  have d3' := mul_le_mul_of_nonneg_left d3.le (Nat.cast_nonneg (α := ℝ) j)
  have htot : ε / (j + 2) + ε / (j + 2) + j * (ε / (j + 2)) = ε := by
    field_simp
    ring
  linarith

/-! ### The stationary distribution -/

/-- **The stationary distribution** of the chain on the states `0, …, N`. -/
noncomputable def volumeDistribution (wUp wDown : ℝ → ℝ) (V : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  volumeWeight wUp wDown V i / ∑ k : Fin (N + 1), volumeWeight wUp wDown V k

/-- The rates of the chain in the volume `V` with the states `0, …, N`. -/
noncomputable def volumeRates (wUp wDown : ℝ → ℝ) (V : ℝ) (N : ℕ) : Fin (N + 1) → Fin (N + 1) → ℝ :=
  chainRates N (fun i => V * wUp (i / V)) (fun i => V * wDown (i / V))

private theorem volumeWeight_detailedBalance (h : AdmissibleRates wUp wDown b) (hV : 0 < V) {y : ℕ}
    (hy : (y : ℝ) + 1 ≤ b * V) :
    volumeWeight wUp wDown V y * (V * wUp (y / V))
      = volumeWeight wUp wDown V (y + 1) * (V * wDown (((y + 1 : ℕ) : ℝ) / V)) := by
  have hw := (h.down_pos (div_mem_Ioc (n := y + 1) hV (by exact_mod_cast hy)
    (Nat.lt_succ_self y))).ne'
  rw [volumeWeight, volumeWeight, Finset.prod_range_succ, Nat.cast_add_one]
  field_simp

private theorem isRateMatrix_volumeRates (h : AdmissibleRates wUp wDown b) (hV : 0 < V) {N : ℕ}
    (hN : (N : ℝ) ≤ b * V) : IsRateMatrix (volumeRates wUp wDown V N) := by
  intro i j _
  unfold volumeRates chainRates
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
  split_ifs with h1 h2
  · exact mul_nonneg hV.le (h.up_pos _ (div_mem_Icc hV hN hi)).le
  · have hd := div_mem_Ioc (n := N) (k := j) hV hN (by omega)
    have e : ((j : ℕ) : ℝ) + 1 = ((i : ℕ) : ℝ) := by exact_mod_cast h2
    rw [e] at hd
    exact mul_nonneg hV.le (h.down_pos hd).le
  · exact le_rfl

private theorem isIrreducible_volumeRates (h : AdmissibleRates wUp wDown b) (hV : 0 < V) {N : ℕ}
    (hN : (N : ℝ) ≤ b * V) : IsIrreducible (volumeRates wUp wDown V N) := by
  set R : Fin (N + 1) → Fin (N + 1) → Prop :=
    fun x y => x ≠ y ∧ 0 < volumeRates wUp wDown V N x y with hR
  have up : ∀ k (hk : k < N), R ⟨k, by omega⟩ ⟨k + 1, by omega⟩ := fun k hk => by
    refine ⟨by simp [Fin.ext_iff], ?_⟩
    simp only [volumeRates, chainRates, ite_true]
    exact mul_pos hV (h.up_pos _ (div_mem_Icc hV hN hk.le))
  have down : ∀ k (hk : k < N), R ⟨k + 1, by omega⟩ ⟨k, by omega⟩ := fun k hk => by
    refine ⟨by simp [Fin.ext_iff], ?_⟩
    have h1 : ¬ k = k + 1 + 1 := by omega
    simp only [volumeRates, chainRates, h1, ite_false, ite_true, Nat.cast_add_one]
    exact mul_pos hV (h.down_pos (div_mem_Ioc hV hN hk))
  have zero : ∀ k (hk : k < N + 1), Relation.ReflTransGen R ⟨0, by omega⟩ ⟨k, hk⟩
      ∧ Relation.ReflTransGen R ⟨k, hk⟩ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h1.tail (up k hk'), (Relation.ReflTransGen.single (down k hk')).trans h2⟩
  exact fun i j => (zero i i.isLt).2.trans (zero j j.isLt).1

private theorem cast_fin_le {N : ℕ} (hN : (N : ℝ) ≤ b * V) (i : Fin (N + 1)) :
    ((i : ℕ) : ℝ) ≤ b * V :=
  le_trans (by exact_mod_cast Nat.lt_succ_iff.1 i.isLt) hN

/-- Weights in detailed balance, divided by their sum, are a stationary distribution. -/
theorem isStationaryDistribution_of_detailedBalance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ι → ℝ} {w : ι → ℝ} (h : ∀ i j, w i * r i j = w j * r j i) (Z : ℝ) :
    IsStationaryDistribution r fun i => w i / Z := by
  refine fun i => Finset.sum_eq_zero fun j _ => ?_
  unfold flux
  rcases eq_or_ne j i with rfl | hji
  · simp
  rw [ite_eq_right hji, ite_eq_right hji.symm, div_mul_eq_mul_div, div_mul_eq_mul_div, h,
    sub_self]

/-- **The normalized weights are the stationary distribution** of the chain. -/
theorem volumeDistribution_eq_stationaryDistribution (h : AdmissibleRates wUp wDown b)
    (hV : 0 < V) {N : ℕ} (hN : (N : ℝ) ≤ b * V) :
    volumeDistribution wUp wDown V N = stationaryDistribution (volumeRates wUp wDown V N) := by
  have hw : ∀ i : Fin (N + 1), 0 < volumeWeight wUp wDown V i := fun i =>
    h.volumeWeight_pos hV (cast_fin_le hN i)
  have hZ : 0 < ∑ k : Fin (N + 1), volumeWeight wUp wDown V k :=
    Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  refine eq_stationaryDistribution (isRateMatrix_volumeRates h hV hN)
    (isIrreducible_volumeRates h hV hN)
    ⟨fun i => div_nonneg (hw i).le hZ.le, by
      simp only [volumeDistribution]
      rw [← Finset.sum_div, div_self hZ.ne']⟩ (isStationaryDistribution_of_detailedBalance ?_ _)
  have hdb : ∀ y z : Fin (N + 1), (z : ℕ) = y + 1 →
      volumeWeight wUp wDown V y * (V * wUp ((y : ℕ) / V))
        = volumeWeight wUp wDown V z * (V * wDown ((z : ℕ) / V)) := fun y z hz => by
    have hy : ((y : ℕ) : ℝ) + 1 ≤ b * V := by
      have := cast_fin_le hN z
      rwa [hz, Nat.cast_add_one] at this
    rw [hz]
    exact volumeWeight_detailedBalance h hV hy
  intro y z
  unfold volumeRates chainRates
  split_ifs with h1 h2 h3 h4 h5 h6 <;> first
    | omega
    | exact hdb y z h1
    | exact (hdb z y (by omega)).symm
    | rw [mul_zero, mul_zero]

/-- **The stationary distribution in a large volume**: `-(1/V) log p ⌊xV⌋ → φ x - min φ`,
uniformly on `[0, b]`. -/
theorem tendstoUniformlyOn_log_volumeDistribution (h : AdmissibleRates wUp wDown b) (hb : 0 < b)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 b)
    (hmin : ∀ x ∈ Icc (0 : ℝ) b, quasiPotential wUp wDown x₀ ≤ quasiPotential wUp wDown x) :
    TendstoUniformlyOn
      (fun V x => -log (volumeWeight wUp wDown V ⌊x * V⌋₊
        / ∑ k : Fin (⌊b * V⌋₊ + 1), volumeWeight wUp wDown V k) / V)
      (fun x => quasiPotential wUp wDown x - quasiPotential wUp wDown x₀) atTop (Icc 0 b) := by
  set φ := quasiPotential wUp wDown with hφ
  have hW := tendstoUniformlyOn_log_volumeWeight h
  rw [Metric.tendstoUniformlyOn_iff] at hW ⊢
  intro ε hε
  have hcount : Tendsto (fun V : ℝ => log (b * V + 1) / V) atTop (𝓝 0) := by
    have h1 : Tendsto (fun V : ℝ => log (b * V + 1) / (b * V + 1)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun V : ℝ => b * V + 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hb)
      have h3 : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact h3.comp h2
    have h4 : Tendsto (fun V : ℝ => b + 1 / V) atTop (𝓝 (b + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    have := h1.mul h4
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with V hV
    have : b * V + 1 ≠ 0 := by positivity
    field_simp
  filter_upwards [hW (ε / 3) (by positivity), hcount.eventually_lt_const (show (0 : ℝ) < ε / 3 by
    positivity), eventually_gt_atTop 0] with V e1 e2 hV x hx
  set N := ⌊b * V⌋₊ with hN
  have hNV : (N : ℝ) ≤ b * V := Nat.floor_le (by positivity)
  set Z := ∑ k : Fin (N + 1), volumeWeight wUp wDown V k with hZ
  have hw : ∀ i : Fin (N + 1), 0 < volumeWeight wUp wDown V i := fun i =>
    h.volumeWeight_pos hV (cast_fin_le hNV i)
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hfl : ∀ y ∈ Icc (0 : ℝ) b, ⌊y * V⌋₊ ≤ N := fun y hy =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right hy.2 hV.le)
  have hnV : ∀ y ∈ Icc (0 : ℝ) b, (⌊y * V⌋₊ : ℝ) ≤ b * V := fun y hy =>
    le_trans (by exact_mod_cast hfl y hy) hNV
  -- the sum of the weights
  have hlow : -φ x₀ - ε / 3 ≤ log Z / V := by
    have h1 := e1 x₀ hx₀
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : volumeWeight wUp wDown V ⌊x₀ * V⌋₊ ≤ Z :=
      Finset.single_le_sum (f := fun k : Fin (N + 1) => volumeWeight wUp wDown V k)
        (fun i _ => (hw i).le) (Finset.mem_univ ⟨⌊x₀ * V⌋₊, Nat.lt_succ_of_le (hfl x₀ hx₀)⟩)
    have h3 := div_le_div_of_nonneg_right
      (log_le_log (h.volumeWeight_pos hV (hnV x₀ hx₀)) h2) hV.le
    rw [neg_div] at h1
    linarith [h1.1]
  have hup : log Z / V ≤ -φ x₀ + ε / 3 + log (b * V + 1) / V := by
    have hterm : ∀ i : Fin (N + 1), volumeWeight wUp wDown V i ≤ exp ((-φ x₀ + ε / 3) * V) := by
      intro i
      have hiV := cast_fin_le hNV i
      have hy : ((i : ℕ) : ℝ) / V ∈ Icc (0 : ℝ) b := div_mem_Icc hV hiV le_rfl
      have h1 := e1 _ hy
      rw [div_mul_cancel₀ _ hV.ne', Nat.floor_natCast, Real.dist_eq, abs_lt, neg_div] at h1
      rw [← log_le_iff_le_exp (hw i), ← div_le_iff₀ hV]
      linarith [h1.2, hmin _ hy]
    have h2 : Z ≤ (N + 1) * exp ((-φ x₀ + ε / 3) * V) := by
      refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
    have h3 := log_le_log hZ0 h2
    rw [log_mul (by positivity) (exp_ne_zero _), log_exp] at h3
    have h4 : log ((N : ℝ) + 1) ≤ log (b * V + 1) :=
      log_le_log (by positivity) (by linarith)
    rw [div_le_iff₀ hV, add_mul _ (log _ / V), div_mul_cancel₀ _ hV.ne']
    linarith
  have h1 := e1 x hx
  rw [Real.dist_eq, abs_lt, neg_div] at h1
  have hpos := h.volumeWeight_pos hV (hnV x hx)
  rw [Real.dist_eq, abs_lt, log_div hpos.ne' hZ0.ne', neg_sub, sub_div]
  constructor <;> linarith [h1.1, h1.2]

/-! ### The rate equation -/

/-- `φ' = -log (w₊/w₋)` inside the interval. -/
theorem hasDerivAt_quasiPotential (h : AdmissibleRates wUp wDown b)
    (hx : x ∈ Ioo 0 b) :
    HasDerivAt (quasiPotential wUp wDown) (-log (wUp x / wDown x)) x := by
  have hb : 0 ≤ b := hx.1.le.trans hx.2.le
  have hcont : ContinuousOn (fun t => log (wUp t / wDown t)) (Ioo 0 b) := by
    refine ((h.up_continuous.mono Ioo_subset_Icc_self).div
      (h.continuousOn_down.mono Ioo_subset_Icc_self)
      fun t ht => (h.down_pos (Ioo_subset_Ioc_self ht)).ne').log fun t ht => ?_
    exact (div_pos (h.up_pos t (Ioo_subset_Icc_self ht))
      (h.down_pos (Ioo_subset_Ioc_self ht))).ne'
  exact (intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable_log (left_mem_Icc.2 hb) (Ioo_subset_Icc_self hx))
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hcont.continuousAt (Ioo_mem_nhds hx.1 hx.2))).neg

/-- `log (a/b) (a - b) ≥ 0`, with equality exactly for `a = b`. -/
private theorem log_div_mul_sub_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ log (p / q) * (p - q) ∧ (log (p / q) * (p - q) = 0 ↔ p = q) := by
  rw [log_div hp.ne' hq.ne']
  rcases lt_trichotomy p q with h | h | h
  · have := mul_pos_of_neg_of_neg (sub_neg.2 (log_lt_log hp h)) (sub_neg.2 h)
    exact ⟨this.le, iff_of_false this.ne' h.ne⟩
  · subst h
    simp
  · have := mul_pos (sub_pos.2 (log_lt_log hq h)) (sub_pos.2 h)
    exact ⟨this.le, iff_of_false this.ne' h.ne'⟩

/-- Along a solution of the rate equation `y' = w₊ y - w₋ y` the quasi-potential changes at the
rate `-log (w₊/w₋) (w₊ - w₋)`. -/
theorem hasDerivAt_quasiPotential_comp (h : AdmissibleRates wUp wDown b)
    {y : ℝ → ℝ} {t : ℝ} (hyt : y t ∈ Ioo 0 b)
    (hy : HasDerivAt y (wUp (y t) - wDown (y t)) t) :
    HasDerivAt (fun s => quasiPotential wUp wDown (y s))
      (-(log (wUp (y t) / wDown (y t)) * (wUp (y t) - wDown (y t)))) t := by
  exact ((hasDerivAt_quasiPotential h hyt).comp t hy).congr_deriv (by ring)

/-- The derivative of `φ` along the rate equation vanishes exactly at its fixed points. -/
theorem deriv_quasiPotential_comp_eq_zero_iff (h : AdmissibleRates wUp wDown b)
    {y : ℝ → ℝ} {t : ℝ} (hyt : y t ∈ Ioo 0 b)
    (hy : HasDerivAt y (wUp (y t) - wDown (y t)) t) :
    deriv (fun s => quasiPotential wUp wDown (y s)) t = 0 ↔ wUp (y t) = wDown (y t) := by
  rw [(hasDerivAt_quasiPotential_comp h hyt hy).deriv, neg_eq_zero]
  exact (log_div_mul_sub_nonneg (h.up_pos _ (Ioo_subset_Icc_self hyt))
    (h.down_pos (Ioo_subset_Ioc_self hyt))).2

/-- **The quasi-potential never increases along the solutions of the rate equation.** -/
theorem antitone_quasiPotential_comp (h : AdmissibleRates wUp wDown b)
    {y : ℝ → ℝ} (hyt : ∀ t, y t ∈ Ioo 0 b)
    (hy : ∀ t, HasDerivAt y (wUp (y t) - wDown (y t)) t) :
    Antitone fun s => quasiPotential wUp wDown (y s) :=
  antitone_of_hasDerivAt_nonpos (fun t => hasDerivAt_quasiPotential_comp h (hyt t) (hy t))
    fun t => neg_nonpos.2 (log_div_mul_sub_nonneg (h.up_pos _ (Ioo_subset_Icc_self (hyt t)))
      (h.down_pos (Ioo_subset_Ioc_self (hyt t)))).1

end PhysicsMath.StatisticalMechanics.RareSwitches
