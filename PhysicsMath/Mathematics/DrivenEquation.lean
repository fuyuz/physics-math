module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# Differential equations driven by a continuous path: `Y(t) = y + ∫₀ᵗ b(Y) + n(t)`

The integrated form of an equation with additive noise. It makes sense for a path `n` that has no
derivative, such as a path of Brownian motion, and is solved for each path separately. The vector
field `b` is Lipschitz continuous and the state space is finite-dimensional. Pure analysis; no
physical assumption is used.

## Main definitions
- `IsDrivenSolution b n y Y`: `Y` solves the equation for `t ≥ 0`
- `drivenSolution b n y`: the solution

## Main results
- `isDrivenSolution_drivenSolution`, `IsDrivenSolution.eq_drivenSolution`: existence and uniqueness
- `IsDrivenSolution.norm_sub_le`: continuous dependence on the initial value and on the path
- `exists_measurable_drivenSolution`: the solution at time `t` is a measurable function of the
  initial value and of the path up to time `t`
- `tendsto_of_oneStepScheme`: a one-step scheme that is consistent with the equation converges
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Y` is a solution of `Y(t) = y + ∫₀ᵗ b(Y) + n(t)` for `t ≥ 0`. -/
structure IsDrivenSolution (b : E → E) (n : ℝ → E) (y : E) (Y : ℝ → E) : Prop where
  continuousOn : ContinuousOn Y (Ici 0)
  eq : ∀ t, 0 ≤ t → Y t = y + (∫ s in 0..t, b (Y s)) + n t

open scoped Classical in
/-- The solution of `Y(t) = y + ∫₀ᵗ b(Y) + n(t)`, if there is a continuous one, and `0`
otherwise. -/
noncomputable def drivenSolution (b : E → E) (n : ℝ → E) (y : E) : ℝ → E :=
  if h : ∃ Y, IsDrivenSolution b n y Y ∧ Continuous Y then h.choose else 0

/-- Grönwall's lemma in integral form for a function that is only known on `[0, T]`. -/
theorem le_mul_exp_of_le_add_integral_Icc {f : ℝ → ℝ} {A c T : ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hc : 0 ≤ c) (hf0 : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (h : ∀ t ∈ Icc 0 T, f t ≤ A + ∫ s in (0 : ℝ)..t, c * f s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t ≤ A * Real.exp (c * t) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set p : ℝ → ℝ := fun s => min (max s 0) T with hp
  have hpm : ∀ s, p s ∈ Icc 0 T := fun s => ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hpi : ∀ s ∈ Icc 0 T, p s = s := fun s hs => by
    simp [hp, max_eq_left hs.1, min_eq_left hs.2]
  set g : ℝ → ℝ := fun s => f (p s) with hg
  have hgc : Continuous g :=
    hf.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hpm
  have hgi : ∀ u ∈ Icc 0 T, ∫ s in (0 : ℝ)..u, c * g s = ∫ s in (0 : ℝ)..u, c * f s := by
    intro u hu
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hu.1] at hs
    simp only [hg, hpi s ⟨hs.1, hs.2.trans hu.2⟩]
  have hineq : ∀ s, 0 ≤ s → g s ≤ A + ∫ r in (0 : ℝ)..s, c * g r := by
    intro s hs
    rcases le_total s T with hsT | hsT
    · have hm : s ∈ Icc 0 T := ⟨hs, hsT⟩
      rw [hgi s hm]
      simp only [hg, hpi s hm]
      exact h s hm
    · have hTm : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
      have hgs : g s = f T := by
        simp [hg, hp, max_eq_left hs, min_eq_right hsT]
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun r => c * g r) volume a b := fun a b =>
        (hgc.const_mul c).intervalIntegrable a b
      have hrest : 0 ≤ ∫ r in T..s, c * g r :=
        intervalIntegral.integral_nonneg hsT fun r _ => mul_nonneg hc (hf0 _ (hpm r))
      have hsplit := integral_add_adjacent_intervals (hint 0 T) (hint T s)
      have := h T hTm
      rw [← hgi T hTm] at this
      rw [hgs]
      linarith
  have := le_mul_exp_of_le_add_integral hgc hc hineq ht.1
  simpa only [hg, hpi t ht] using this

variable {b : E → E} {K : ℝ≥0} {n n' : ℝ → E} {y y' : E} {Y Y' : ℝ → E}

theorem IsDrivenSolution.intervalIntegrable_comp (h : IsDrivenSolution b n y Y)
    (hb : LipschitzWith K b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r => b (Y r)) volume s t := by
  have hsub : uIcc s t ⊆ Ici 0 := fun r hr => (le_min hs ht).trans (mem_Icc.1 hr).1
  exact ((hb.continuous.comp_continuousOn h.continuousOn).mono hsub).intervalIntegrable

/-- **Continuous dependence**: two solutions whose paths differ by at most `δ` on `[0, T]` differ
by at most `(‖y - y'‖ + δ) e^{Kt}`. The equation of the second one is only used on `[0, T]`, so its
path need not be continuous. -/
theorem IsDrivenSolution.norm_sub_le [CompleteSpace E] (h : IsDrivenSolution b n y Y)
    (h' : IsDrivenSolution b n' y' Y') (hb : LipschitzWith K b) {T δ : ℝ}
    (hn : ∀ s ∈ Icc 0 T, ‖n s - n' s‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - Y' t‖ ≤ (‖y - y'‖ + δ) * Real.exp (K * t) := by
  have hsub : Icc 0 T ⊆ Ici (0 : ℝ) := fun _ hs => hs.1
  refine le_mul_exp_of_le_add_integral_Icc (f := fun s => ‖Y s - Y' s‖)
    ((h.continuousOn.mono hsub).sub (h'.continuousOn.mono hsub)).norm K.2
    (fun _ _ => norm_nonneg _) (fun u hu => ?_) ht
  have hi := h.intervalIntegrable_comp hb le_rfl hu.1
  have hi' := h'.intervalIntegrable_comp hb le_rfl hu.1
  have heq : Y u - Y' u = (y - y') + (∫ s in 0..u, (b (Y s) - b (Y' s))) + (n u - n' u) := by
    rw [h.eq u hu.1, h'.eq u hu.1, intervalIntegral.integral_sub hi hi']
    abel
  have hcont : IntervalIntegrable (fun s => (K : ℝ) * ‖Y s - Y' s‖) volume 0 u := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ?_)
    rw [uIcc_of_le hu.1]
    have hsub' : Icc 0 u ⊆ Ici (0 : ℝ) := fun _ hs => hs.1
    exact ((h.continuousOn.mono hsub').sub (h'.continuousOn.mono hsub')).norm
  have hle : ‖∫ s in 0..u, (b (Y s) - b (Y' s))‖ ≤ ∫ s in 0..u, (K : ℝ) * ‖Y s - Y' s‖ :=
    norm_integral_le_of_norm_le hu.1 (ae_of_all _ fun s _ => hb.norm_sub_le _ _) hcont
  rw [heq]
  refine (norm_add₃_le).trans ?_
  have := hn u hu
  rw [add_right_comm]
  exact add_le_add (add_le_add le_rfl this) hle

/-- **Uniqueness** of the solution. -/
theorem IsDrivenSolution.eqOn [CompleteSpace E] (h : IsDrivenSolution b n y Y)
    (h' : IsDrivenSolution b n y Y') (hb : LipschitzWith K b) : EqOn Y Y' (Ici 0) := by
  intro t ht
  have := h.norm_sub_le h' hb (T := t) (δ := 0) (fun s _ => by simp) ⟨ht, le_rfl⟩
  simp only [sub_self, norm_zero, add_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-! ### Existence -/

variable [FiniteDimensional ℝ E]

theorem exists_isDrivenSolution (hb : LipschitzWith K b) (hn : Continuous n) (y : E) :
    ∃ Y, IsDrivenSolution b n y Y ∧ Continuous Y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : Continuous fun p : ℝ × E => b (p.2 + n p.1) :=
    hb.continuous.comp (continuous_snd.add (hn.comp continuous_fst))
  have hL : ∀ t, LipschitzWith K fun z => b (z + n t) := fun t =>
    LipschitzWith.of_dist_le_mul fun z z' => by
      simpa only [dist_add_right] using hb.dist_le_mul (z + n t) (z' + n t)
  obtain ⟨Z, hZ, hZ0, hZd⟩ := exists_isTame_flow hc hL
  have hYc : Continuous fun t => Z t y + n t := (hZ.continuous_time y).add hn
  refine ⟨_, ⟨hYc.continuousOn, fun t _ => ?_⟩, hYc⟩
  have hint : ∫ s in 0..t, b (Z s y + n s) = Z t y - Z 0 y :=
    integral_eq_sub_of_hasDerivAt (fun s _ => hZd y s)
      ((hb.continuous.comp hYc).intervalIntegrable _ _)
  rw [hint, hZ0, add_sub_cancel]

/-- **Existence**: `drivenSolution` solves the equation, for every continuous path. -/
theorem isDrivenSolution_drivenSolution (hb : LipschitzWith K b) (hn : Continuous n) (y : E) :
    IsDrivenSolution b n y (drivenSolution b n y) := by
  have h := exists_isDrivenSolution hb hn y
  rw [drivenSolution, dite_eq_left h]
  exact h.choose_spec.1

theorem continuous_drivenSolution (hb : LipschitzWith K b) (hn : Continuous n) (y : E) :
    Continuous (drivenSolution b n y) := by
  have h := exists_isDrivenSolution hb hn y
  rw [drivenSolution, dite_eq_left h]
  exact h.choose_spec.2

/-- **Uniqueness**: every solution is `drivenSolution`. -/
theorem IsDrivenSolution.eq_drivenSolution (h : IsDrivenSolution b n y Y) (hb : LipschitzWith K b)
    (hn : Continuous n) {t : ℝ} (ht : 0 ≤ t) : Y t = drivenSolution b n y t :=
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  h.eqOn (isDrivenSolution_drivenSolution hb hn y) hb ht

/-! ### Measurability -/

/-- The hat function `max(0, 1 - |u|)`. -/
noncomputable def hat (u : ℝ) : ℝ :=
  max 0 (1 - |u|)

theorem continuous_hat : Continuous hat :=
  continuous_const.max (continuous_const.sub continuous_abs)

/-- The hat functions at the integers `0, …, N` add up to `1` on `[0, N]`. -/
theorem sum_hat_eq_one {N : ℕ} {u : ℝ} (h0 : 0 ≤ u) (hN : u ≤ N) :
    ∑ k ∈ Finset.range (N + 1), hat (u - k) = 1 := by
  have hz : ∀ v : ℝ, 1 ≤ |v| → hat v = 0 := fun v hv => max_eq_left (by linarith)
  set j := ⌊u⌋₊ with hj
  have hj1 : (j : ℝ) ≤ u := Nat.floor_le h0
  have hj2 : u < j + 1 := Nat.lt_floor_add_one u
  have hjN : j ≤ N := Nat.floor_le_of_le hN
  have hfar : ∀ k : ℕ, k ≠ j → k ≠ j + 1 → hat (u - k) = 0 := by
    intro k h1 h2
    refine hz _ (le_abs.2 ?_)
    rcases lt_or_gt_of_ne h1 with h | h
    · left
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · right
      have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : j + 2 ≤ k)
      linarith
  have hj0 : hat (u - j) = 1 - (u - j) := by
    rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  rcases eq_or_lt_of_le hjN with h | h
  · have huj : u = j := le_antisymm (h ▸ hN) hj1
    rw [Finset.sum_eq_single j]
    · rw [hj0, huj]
      ring
    · intro k hk hkj
      rw [Finset.mem_range] at hk
      exact hfar k hkj (by omega)
    · intro hjm
      exact absurd (Finset.mem_range.2 (by omega)) hjm
  · have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_subset hsub fun k _ hk => ?_, Finset.sum_pair (by omega), hj0]
    · have : hat (u - (j + 1 : ℕ)) = u - j := by
        push_cast
        rw [hat, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      rw [this]
      ring
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hfar k hk.1 hk.2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The piecewise linear path on `[0, t]` through the values `g k` at the times `k t / N`. -/
noncomputable def hatInterpolation (N : ℕ) (t : ℝ) (g : Fin (N + 1) → V) (s : ℝ) : V :=
  ∑ k : Fin (N + 1), hat (s * N / t - (k : ℕ)) • g k

theorem continuous_hatInterpolation (N : ℕ) (t : ℝ) (g : Fin (N + 1) → V) :
    Continuous (hatInterpolation N t g) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_hat.comp (by fun_prop)).smul continuous_const

/-- The error of the piecewise linear interpolation of a path is at most its oscillation over time
intervals of one step. -/
theorem norm_hatInterpolation_sub_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) {w : ℝ → V}
    {ε : ℝ} (hw : ∀ a ∈ Icc 0 t, ∀ c ∈ Icc 0 t, |a - c| ≤ t / N → ‖w a - w c‖ ≤ ε) {s : ℝ}
    (hs : s ∈ Icc 0 t) : ‖hatInterpolation N t (fun k => w ((k : ℕ) * t / N)) s - w s‖ ≤ ε := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 ≤ ε := by
    have := hw s hs s hs (by rw [sub_self, abs_zero]; positivity)
    simpa using this
  rcases eq_or_lt_of_le ht with rfl | htpos
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h : hatInterpolation N 0 (fun k => w ((k : ℕ) * 0 / N)) 0 = w 0 := by
      simp only [hatInterpolation, zero_mul, zero_div, mul_zero, zero_sub]
      rw [Finset.sum_eq_single 0]
      · simp [hat]
      · intro k _ hk
        have h1 : (1 : ℝ) ≤ (k : ℕ) := by
          exact_mod_cast Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have : hat (-(k : ℕ) : ℝ) = 0 := by
          rw [hat, abs_neg, Nat.abs_cast]
          exact max_eq_left (by linarith)
        rw [this, zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h, sub_self, norm_zero]
    exact hε
  set u := s * N / t with hu
  have hu0 : 0 ≤ u := by
    have := hs.1
    positivity
  have huN : u ≤ N := by
    rw [hu, div_le_iff₀ htpos, mul_comm (N : ℝ)]
    exact mul_le_mul_of_nonneg_right hs.2 hNr.le
  have hsum : ∑ k : Fin (N + 1), hat (u - (k : ℕ)) = 1 := by
    rw [Fin.sum_univ_eq_sum_range fun k => hat (u - k)]
    exact sum_hat_eq_one hu0 huN
  have heq : hatInterpolation N t (fun k => w ((k : ℕ) * t / N)) s - w s
      = ∑ k : Fin (N + 1), hat (u - (k : ℕ)) • (w ((k : ℕ) * t / N) - w s) := by
    simp only [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rfl
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k : Fin (N + 1), ‖hat (u - (k : ℕ)) • (w ((k : ℕ) * t / N) - w s)‖
      ≤ ∑ k : Fin (N + 1), hat (u - (k : ℕ)) * ε := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hh : 0 ≤ hat (u - (k : ℕ)) := le_max_left _ _
        rw [norm_smul, Real.norm_of_nonneg hh]
        rcases eq_or_lt_of_le hh with h0 | h0
        · rw [← h0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left (hw _ ⟨by positivity, ?_⟩ s hs ?_) hh
        · rw [div_le_iff₀ hNr, mul_comm t]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.lt_succ_iff.1 k.isLt) htpos.le
        · have h1 : |u - (k : ℕ)| < 1 := by
            have := (lt_max_iff.1 h0).resolve_left (lt_irrefl _)
            linarith
          have h2 : ((k : ℕ) : ℝ) * t / N - s = -(u - (k : ℕ)) * (t / N) := by
            rw [hu]
            field_simp
            ring
          rw [h2, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t / N)]
          exact mul_le_of_le_one_left (by positivity) h1.le
    _ = ε := by rw [← Finset.sum_mul, hsum, one_mul]

/-- A sequence of measurable functions has a measurable function that is its limit wherever it
converges. -/
theorem exists_measurable_limit {α : Type*} [MeasurableSpace α] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : ℕ → α → E} (hf : ∀ k, Measurable (f k)) :
    ∃ g : α → E, Measurable g ∧ ∀ x l, Tendsto (fun k => f k x) atTop (𝓝 l) → g x = l := by
  have : SecondCountableTopology E := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    infer_instance
  set C := {x | ∃ l, Tendsto (fun k => f k x) atTop (𝓝 l)} with hC
  have hCm : MeasurableSet C := measurableSet_exists_tendsto hf
  classical
  set g : α → E := fun x => if h : x ∈ C then h.choose else 0 with hg
  set f' : ℕ → α → E := fun k => C.indicator (f k) with hf'
  refine ⟨g, measurable_of_tendsto_metrizable (f := f') (fun k => (hf k).indicator hCm)
    (tendsto_pi_nhds.2 fun x => ?_), fun x l hl => ?_⟩
  · by_cases h : x ∈ C
    · simp only [hf', hg, indicator_of_mem h, dite_eq_left h]
      exact h.choose_spec
    · simp only [hf', hg, indicator_of_notMem h, dite_eq_right h]
      exact tendsto_const_nhds
  · have h : x ∈ C := ⟨l, hl⟩
    simp only [hg, dite_eq_left h]
    exact tendsto_nhds_unique h.choose_spec hl

/-- **The solution depends measurably on the past of the path**: the value at time `t` is a
measurable function of the initial value and of the path on `[0, t]`. -/
theorem exists_measurable_drivenSolution [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] [MeasurableSpace E] [BorelSpace E] (hb : LipschitzWith K b) (L : V →L[ℝ] E)
    (t : ℝ≥0) :
    ∃ Φ : E × (Iic t → V) → E, Measurable Φ ∧ ∀ (y : E) (w : ℝ → V), Continuous w →
      drivenSolution b (fun s => L (w s)) y t = Φ (y, fun s => w (s.1 : ℝ)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have : SecondCountableTopology E := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    infer_instance
  have hmem : ∀ (N : ℕ) (k : Fin (N + 2)), (k : ℕ) * t / (N + 1 : ℕ) ∈ Iic t := by
    intro N k
    have hk : ((k : ℕ) : ℝ≥0) ≤ (N + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    refine NNReal.div_le_of_le_mul ?_
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right hk zero_le
  have hLc : ∀ (N : ℕ) (g : Fin (N + 2) → V),
      Continuous fun s => L (hatInterpolation (N + 1) t g s) := fun N g =>
    L.continuous.comp (continuous_hatInterpolation _ _ _)
  -- The solution for the interpolated path is continuous in the initial value and in the values.
  set Ψ : (N : ℕ) → E × (Fin (N + 2) → V) → E := fun N q =>
    drivenSolution b (fun s => L (hatInterpolation (N + 1) t q.2 s)) q.1 t with hΨ
  have hΨc : ∀ N, Continuous (Ψ N) := by
    intro N
    refine continuous_iff_continuousAt.2 fun q => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    set B : E × (Fin (N + 2) → V) → ℝ := fun q' =>
      (‖q'.1 - q.1‖ + ‖L‖ * ∑ k, ‖q'.2 k - q.2 k‖) * Real.exp (K * t) with hB
    have hBc : Continuous B := by
      simp only [hB]
      fun_prop
    have hB0 : Tendsto B (𝓝 q) (𝓝 0) := by
      have := hBc.tendsto q
      simpa [hB] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q' => ?_) hB0
    refine (isDrivenSolution_drivenSolution hb (hLc N q'.2) q'.1).norm_sub_le
      (isDrivenSolution_drivenSolution hb (hLc N q.2) q.1) hb (T := t)
      (fun s _ => ?_) ⟨t.2, le_rfl⟩
    rw [← map_sub]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [hatInterpolation, hatInterpolation, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hh : 0 ≤ hat (s * (N + 1 : ℕ) / t - (k : ℕ)) := le_max_left _ _
    have h1 : hat (s * (N + 1 : ℕ) / t - (k : ℕ)) ≤ 1 :=
      max_le zero_le_one (by linarith [abs_nonneg (s * (N + 1 : ℕ) / t - (k : ℕ))])
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hh]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hf : ∀ N, Measurable fun q : E × (Iic t → V) =>
      Ψ N (q.1, fun k => q.2 ⟨(k : ℕ) * t / (N + 1 : ℕ), hmem N k⟩) := by
    intro N
    have h1 : Measurable fun q : E × (Iic t → V) =>
        (q.1, fun k : Fin (N + 2) => q.2 ⟨(k : ℕ) * t / (N + 1 : ℕ), hmem N k⟩) :=
      measurable_fst.prodMk (Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp measurable_snd)
    exact (hΨc N).measurable.comp h1
  obtain ⟨Φ, hΦ, hlim⟩ := exists_measurable_limit hf
  refine ⟨Φ, hΦ, fun y w hw => (hlim _ _ ?_).symm⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := (‖L‖ + 1) * Real.exp (K * t) with hC
  have hC0 : 0 < C := by positivity
  set η := ε / (2 * C) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous hw.continuousOn)
    η hη0
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((t : ℝ) / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hmesh : (t : ℝ) / (N + 1 : ℕ) ≤ δ := by
    have h1 : (t : ℝ) / δ ≤ (N + 1 : ℕ) := hN₀.trans (by exact_mod_cast (by omega : N₀ ≤ N + 1))
    rw [div_le_iff₀ hNpos, mul_comm]
    exact (div_le_iff₀ hδ).1 h1
  have hg : (fun k : Fin (N + 2) => w (((k : ℕ) * t / (N + 1 : ℕ) : ℝ≥0) : ℝ))
      = fun k : Fin (N + 2) => w ((k : ℕ) * (t : ℝ) / (N + 1 : ℕ)) := by
    funext k
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast]
  have hdist : ∀ s ∈ Icc (0 : ℝ) t, ‖L (hatInterpolation (N + 1) t
      (fun k => w ((k : ℕ) * (t : ℝ) / (N + 1 : ℕ))) s) - L (w s)‖ ≤ ‖L‖ * η := by
    intro s hs
    rw [← map_sub]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    refine norm_hatInterpolation_sub_le (Nat.succ_pos N) t.2 (fun a ha c hc hac => ?_) hs
    have := huc a ha c hc (by rw [Real.dist_eq]; exact hac.trans hmesh)
    rwa [dist_eq_norm] at this
  have hLw : Continuous fun s => L (w s) := L.continuous.comp hw
  have := (isDrivenSolution_drivenSolution hb (hLc N _) y).norm_sub_le
    (isDrivenSolution_drivenSolution hb hLw y) hb (T := t) hdist ⟨t.2, le_rfl⟩
  rw [sub_self, norm_zero, zero_add] at this
  rw [dist_eq_norm, hΨ]
  simp only [hg]
  refine this.trans_lt ?_
  have h2 : ‖L‖ * η * Real.exp (K * t) ≤ C * η := by
    rw [hC]
    nlinarith [mul_pos hη0 (Real.exp_pos (K * t))]
  have h3 : C * η = ε / 2 := by
    rw [hη]
    field_simp
  exact h2.trans_lt (h3 ▸ half_lt_self hε)

/-! ### Convergence of one-step schemes -/

/-- A discrete form of Grönwall's lemma. -/
theorem le_mul_exp_of_le_one_add_mul_add {a : ℕ → ℝ} {A β : ℝ} {N : ℕ} (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (h0 : a 0 ≤ 0) (h : ∀ i < N, a (i + 1) ≤ (1 + A) * a i + β) :
    a N ≤ N * β * Real.exp (N * A) := by
  have key : ∀ i ≤ N, a i ≤ i * β * (1 + A) ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0
    | succ i ih =>
      intro hi
      have h1 := (h i (by omega)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)) β)
      have h2 : (1 : ℝ) ≤ (1 + A) ^ (i + 1) := one_le_pow₀ (by linarith)
      have h3 := le_mul_of_one_le_right hβ h2
      refine h1.trans ?_
      push_cast
      rw [pow_succ] at h3 ⊢
      linear_combination h3
  refine (key N le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.exp_natCast_mul]
  refine pow_le_pow_left₀ (by linarith) ?_ N
  linarith [Real.add_one_le_exp A]

omit [FiniteDimensional ℝ E] in
/-- **Convergence of one-step schemes.** Let `z (i+1) = G (z i) + η i` with `N` steps of the length
`t / N`, where `G` agrees with `y ↦ y + (t/N) b(y)` up to an error of the order `(t/N)²` and `η i`
agrees with the increment of the path up to an error `o(t/N)`. Then `z N` converges to the solution
at time `t`. -/
theorem tendsto_of_oneStepScheme [CompleteSpace E] (h : IsDrivenSolution b n y Y)
    (hb : LipschitzWith K b) {t : ℝ} (ht : 0 ≤ t) (hn0 : n 0 = 0)
    {G : ℕ → E → E} {η z : ℕ → ℕ → E} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ᶠ N : ℕ in atTop, ∀ x, ‖G N x - x - (t / N) • b x‖ ≤ C * (t / N) ^ 2 * (1 + ‖x‖))
    (hη : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ i < N,
      ‖η N i - (n ((i + 1 : ℕ) * (t / N)) - n (i * (t / N)))‖ ≤ ε * (t / N))
    (hz0 : ∀ N, z N 0 = y) (hz : ∀ N, ∀ i < N, z N (i + 1) = G N (z N i) + η N i) :
    Tendsto (fun N => z N N) atTop (𝓝 (Y t)) := by
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hs => hs.1
  have hYc : ContinuousOn Y (Icc 0 t) := h.continuousOn.mono hsub
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, ht⟩)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hYc
  rw [Metric.tendsto_nhds]
  intro ε hε
  set A := (K : ℝ) + C with hA
  have hA0 : 0 ≤ A := add_nonneg K.2 hC
  set D := t * Real.exp (t * A) + 1 with hD
  have hD0 : 0 < D := by positivity
  set θ := ε / (D * 4) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff_le.1 huc (θ / (K + 1)) (by positivity)
  have hstep : Tendsto (fun N : ℕ => t / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ N : ℕ in atTop, t / N ≤ min δ (min 1 (θ / (C * (1 + M) + 1))) :=
    (hstep.eventually_lt_const (lt_min hδ (lt_min one_pos (by positivity)))).mono
      fun _ hN => hN.le
  filter_upwards [hG, hη θ hθ0, hsmall, eventually_gt_atTop 0] with N hGN hηN hN hNpos
  set τ := t / N with hτ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hτ0 : 0 ≤ τ := div_nonneg ht hNr.le
  have hNτ : (N : ℝ) * τ = t := by
    rw [hτ]
    field_simp
  obtain ⟨hτδ, hτ1, hτC⟩ : τ ≤ δ ∧ τ ≤ 1 ∧ τ ≤ θ / (C * (1 + M) + 1) :=
    ⟨hN.trans (min_le_left _ _), hN.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hN.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hmem : ∀ i ≤ N, (i : ℝ) * τ ∈ Icc 0 t := fun i hi =>
    ⟨by positivity, hNτ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hτ0⟩
  set e : ℕ → ℝ := fun i => ‖z N i - Y (i * τ)‖ with he
  set β := τ * (θ + θ + θ) with hβ
  have he0 : e 0 ≤ 0 := by
    have : Y 0 = y := by
      rw [h.eq 0 le_rfl, hn0]
      simp
    simp [he, hz0, this]
  have hrec : ∀ i < N, e (i + 1) ≤ (1 + τ * A) * e i + β := by
    intro i hi
    set a := (i : ℝ) * τ with ha
    set c := ((i + 1 : ℕ) : ℝ) * τ with hc
    have ham := hmem i hi.le
    have hcm := hmem (i + 1) hi
    have hca : c - a = τ := by
      rw [ha, hc]
      push_cast
      ring
    have hac : a ≤ c := by linarith
    have hint : IntervalIntegrable (fun s => b (Y s)) volume a c :=
      h.intervalIntegrable_comp hb ham.1 hcm.1
    have hYstep : Y c = Y a + (∫ s in a..c, b (Y s)) + (n c - n a) := by
      rw [h.eq c hcm.1, h.eq a ham.1,
        ← integral_add_adjacent_intervals (h.intervalIntegrable_comp hb le_rfl ham.1) hint]
      abel
    have hdrift : ‖τ • b (Y a) - ∫ s in a..c, b (Y s)‖ ≤ τ * θ := by
      have h1 : τ • b (Y a) - ∫ s in a..c, b (Y s) = ∫ s in a..c, (b (Y a) - b (Y s)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
          intervalIntegral.integral_const, hca]
      rw [h1]
      refine (norm_integral_le_of_norm_le_const (C := θ) fun s hs => ?_).trans_eq ?_
      · rw [uIoc_of_le hac] at hs
        have hsm : s ∈ Icc 0 t := ⟨ham.1.trans hs.1.le, hs.2.trans hcm.2⟩
        have hd : dist a s ≤ δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have := hucδ a ham s hsm hd
        rw [dist_eq_norm] at this
        refine (hb.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left this K.2).trans ?_)
        rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_add, mul_one, mul_comm θ]
        exact le_add_of_nonneg_right hθ0.le
      · rw [hca, abs_of_nonneg hτ0, mul_comm]
    have hsplit : z N (i + 1) - Y c = (z N i - Y a) + (G N (z N i) - z N i - τ • b (z N i))
        + τ • (b (z N i) - b (Y a)) + (τ • b (Y a) - ∫ s in a..c, b (Y s))
        + (η N i - (n c - n a)) := by
      rw [hz N i hi, hYstep, smul_sub]
      abel
    have hzn : ‖z N i‖ ≤ e i + M := by
      have h1 := norm_le_norm_add_norm_sub' (z N i) (Y a)
      have h2 := hM a ham
      simp only [he, ← ha]
      linarith
    have hGb : ‖G N (z N i) - z N i - τ • b (z N i)‖ ≤ τ * (C * e i) + τ * θ := by
      refine (hGN (z N i)).trans ?_
      have h1 : τ * (C * (1 + M)) ≤ θ := by
        have := (le_div_iff₀ (by positivity : 0 < C * (1 + M) + 1)).1 hτC
        nlinarith
      have h2 : C * τ ^ 2 * (1 + ‖z N i‖) ≤ C * τ ^ 2 * (1 + M) + C * τ ^ 2 * e i := by
        have := mul_le_mul_of_nonneg_left hzn (by positivity : 0 ≤ C * τ ^ 2)
        nlinarith
      have h3 : C * τ ^ 2 * e i ≤ τ * (C * e i) := by
        have h4 : 0 ≤ C * e i := mul_nonneg hC (norm_nonneg _)
        have h5 : τ ^ 2 ≤ τ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 h4]
      have h6 : C * τ ^ 2 * (1 + M) ≤ τ * θ := by
        have := mul_le_mul_of_nonneg_left h1 hτ0
        nlinarith
      linarith
    have hbb : ‖τ • (b (z N i) - b (Y a))‖ ≤ τ * (K * e i) := by
      rw [norm_smul, Real.norm_of_nonneg hτ0]
      exact mul_le_mul_of_nonneg_left (hb.norm_sub_le _ _) hτ0
    have hηb := hηN i hi
    rw [← ha, ← hc] at hηb
    change ‖z N (i + 1) - Y c‖ ≤ _
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_add_le (z N i - Y a + (G N (z N i) - z N i - τ • b (z N i))
      + τ • (b (z N i) - b (Y a))) (τ • b (Y a) - ∫ s in a..c, b (Y s))
    have h2 := norm_add₃_le (a := z N i - Y a) (b := G N (z N i) - z N i - τ • b (z N i))
      (c := τ • (b (z N i) - b (Y a)))
    have h3 : ‖z N i - Y a‖ = e i := rfl
    simp only [hβ, hA]
    linarith
  have := le_mul_exp_of_le_one_add_mul_add (mul_nonneg hτ0 hA0) (by positivity) he0 hrec
  have hfin : (N : ℝ) * β * Real.exp (N * (τ * A)) = t * Real.exp (t * A) * (3 * θ) := by
    rw [hβ, ← mul_assoc (N : ℝ), ← mul_assoc (N : ℝ), hNτ]
    ring
  have heN : e N = ‖z N N - Y t‖ := by simp only [he, hNτ]
  rw [hfin, heN] at this
  rw [dist_eq_norm]
  refine this.trans_lt ?_
  have h1 : t * Real.exp (t * A) ≤ D := by simp [hD]
  have h2 : D * θ = ε / 4 := by
    rw [hθ]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * θ)]

end PhysicsMath.Mathematics
