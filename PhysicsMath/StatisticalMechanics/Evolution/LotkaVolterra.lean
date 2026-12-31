module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.HalfLineODE
public import PhysicsMath.Mathematics.SublevelLog

/-!
# Predators and prey (Lotka and Volterra)

Prey `x` and predators `y`: `x' = x (a - b y)`, `y' = y (c x - d)`. Positive solutions stay
positive, `c x - d log x + b y - a log y` is constant, hence they are bounded and bounded away from
zero, and **their averages over long times are `d/c` and `a/b`**, whatever the start: no
periodicity is needed for this. **Volterra's law**: if both kinds are removed at the same small
rate `h`, the average number of prey rises to `(d + h)/c` and that of predators falls to
`(a - h)/b`.

## Physical assumptions
The growth rates are inputs that describe the two populations, which are large.

## Main definitions
- `SolvesLotkaVolterra a b c d x y`, `lotkaVolterraInvariant`

## Main results
- `SolvesLotkaVolterra.invariant_eq`: **the conserved quantity**
- `exists_bounds`: the populations are bounded and bounded away from zero
- `exists_solvesLotkaVolterra`: solutions exist for all times
- `tendsto_average_prey`, `tendsto_average_predator`: **the averages**
- `volterra_law`

Not covered: that the orbits are closed, the period, self-limitation of the prey.

## References
- A. J. Lotka, *Analytical Note on Certain Rhythmic Relations in Organic Systems*, Proc. Natl.
  Acad. Sci. **6**, 410 (1920), doi 10.1073/pnas.6.7.410
- V. Volterra, *Fluctuations in the Abundance of a Species considered Mathematically*, Nature
  **118**, 558 (1926), doi 10.1038/118558a0
-/

@[expose] public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open Mathematics

variable {a b c d : ℝ} {x y : ℝ → ℝ}

/-- **The equations of Lotka and Volterra** for all times `t ≥ 0`, with positive initial
populations. -/
structure SolvesLotkaVolterra (a b c d : ℝ) (x y : ℝ → ℝ) : Prop where
  /-- The prey grows and is eaten. -/
  prey : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (x t * (a - b * y t)) (Ici 0) t
  /-- The predators feed on the prey and die. -/
  predator : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y t * (c * x t - d)) (Ici 0) t
  /-- There is prey at the start. -/
  prey_pos : 0 < x 0
  /-- There are predators at the start. -/
  predator_pos : 0 < y 0

/-- The conserved quantity `c x - d log x + b y - a log y`. -/
noncomputable def lotkaVolterraInvariant (a b c d x y : ℝ) : ℝ :=
  c * x - d * log x + (b * y - a * log y)

namespace SolvesLotkaVolterra

variable (h : SolvesLotkaVolterra a b c d x y)
include h

theorem continuousOn_prey : ContinuousOn x (Ici 0) := fun t ht => (h.prey t ht).continuousWithinAt

theorem continuousOn_predator : ContinuousOn y (Ici 0) := fun t ht =>
  (h.predator t ht).continuousWithinAt

/-- The prey stays positive. -/
theorem pos_prey {t : ℝ} (ht : 0 ≤ t) : 0 < x t := by
  rw [eq_mul_exp_of_hasDerivWithinAt (c := fun s => a - b * y s) (w := x)
    (continuousOn_const.sub (continuousOn_const.mul h.continuousOn_predator))
    (fun s hs => (h.prey s hs).congr_deriv (mul_comm _ _)) ht]
  exact mul_pos h.prey_pos (exp_pos _)

/-- The predators stay positive. -/
theorem pos_predator {t : ℝ} (ht : 0 ≤ t) : 0 < y t := by
  rw [eq_mul_exp_of_hasDerivWithinAt (c := fun s => c * x s - d) (w := y)
    ((continuousOn_const.mul h.continuousOn_prey).sub continuousOn_const)
    (fun s hs => (h.predator s hs).congr_deriv (mul_comm _ _)) ht]
  exact mul_pos h.predator_pos (exp_pos _)

theorem hasDerivWithinAt_log_prey {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => log (x s)) (a - b * y t) (Ici 0) t :=
  ((h.prey t ht).log (h.pos_prey ht).ne').congr_deriv
    (mul_div_cancel_left₀ _ (h.pos_prey ht).ne')

theorem hasDerivWithinAt_log_predator {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => log (y s)) (c * x t - d) (Ici 0) t :=
  ((h.predator t ht).log (h.pos_predator ht).ne').congr_deriv
    (mul_div_cancel_left₀ _ (h.pos_predator ht).ne')

/-- **The quantity `c x - d log x + b y - a log y` is constant.** -/
theorem invariant_eq {t : ℝ} (ht : 0 ≤ t) :
    lotkaVolterraInvariant a b c d (x t) (y t) = lotkaVolterraInvariant a b c d (x 0) (y 0) := by
  refine eq_of_hasDerivWithinAt_eq_zero
    (f := fun s => lotkaVolterraInvariant a b c d (x s) (y s)) (convex_Ici 0) (fun s hs => ?_) ht
    self_mem_Ici
  refine ((((h.prey s hs).const_mul c).sub ((h.hasDerivWithinAt_log_prey hs).const_mul d)).add
    (((h.predator s hs).const_mul b).sub
      ((h.hasDerivWithinAt_log_predator hs).const_mul a))).congr_deriv ?_
  ring

/-- **Both populations are bounded and bounded away from zero.** -/
theorem exists_bounds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t, 0 ≤ t → x t ∈ Icc m M ∧ y t ∈ Icc m M := by
  set H := lotkaVolterraInvariant a b c d (x 0) (y 0) with hH
  set Kx := H - (b * y 0 - a * log (y 0)) with hKx
  -- the smallest value of each of the two parts
  have hmin : ∀ {p q z : ℝ}, 0 < p → 0 < q → 0 < z → q - q * log (q / p) ≤ p * z - q * log z := by
    intro p q z hp hq hz
    have h1 := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < p * z / q by positivity)) hq.le
    have e : p * z / q = z / (q / p) := by field_simp
    have e' : q * (z / (q / p) - 1) = p * z - q := by field_simp
    rw [e, e', log_div hz.ne' (div_pos hq hp).ne', mul_sub] at h1
    linarith
  set X := H - (a - a * log (a / b)) with hX
  set Y := H - (d - d * log (d / c)) with hY
  set m := min (exp (-X / d)) (exp (-Y / a)) with hm
  set M := max (2 * (X + d * log (2 * d / c) - d) / c) (2 * (Y + a * log (2 * a / b) - a) / b)
    with hM
  refine ⟨m, M, lt_min (exp_pos _) (exp_pos _), fun t ht => ?_⟩
  have hx := h.pos_prey ht
  have hy := h.pos_predator ht
  have hinv := h.invariant_eq ht
  rw [lotkaVolterraInvariant, ← hH] at hinv
  have h1 : c * x t - d * log (x t) ≤ X := by
    have := hmin hb ha hy
    linarith
  have h2 : b * y t - a * log (y t) ≤ Y := by
    have := hmin hc hd hx
    linarith
  have i1 := mem_Icc_of_mul_sub_mul_log_le hc hd hx h1
  have i2 := mem_Icc_of_mul_sub_mul_log_le hb ha hy h2
  exact ⟨⟨(min_le_left _ _).trans i1.1, i1.2.trans (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans i2.1, i2.2.trans (le_max_right _ _)⟩⟩

/-! ### The averages -/

omit h in
/-- The logarithm of a bounded population, divided by the time, tends to zero. -/
private theorem tendsto_div_zero {f : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf : ∀ t, 0 ≤ t → f t ∈ Icc m M) :
    Tendsto (fun T => (log (f T) - log (f 0)) / T) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun T => (log M - log m) / T) ?_ (tendsto_id.const_div_atTop _)
  filter_upwards [eventually_gt_atTop 0] with T hT
  have h : ∀ t, 0 ≤ t → log (f t) ∈ Icc (log m) (log M) := fun t ht =>
    ⟨log_le_log hm (hf t ht).1, log_le_log (hm.trans_le (hf t ht).1) (hf t ht).2⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right
    (abs_sub_le_of_le_of_le (h T hT.le).1 (h T hT.le).2 (h 0 le_rfl).1 (h 0 le_rfl).2) hT.le

omit h in
/-- If `(log f)' = α + β g`, the average of `g` over `[0, T]` follows from the values of `log f`. -/
private theorem average_eq {f g : ℝ → ℝ} {α β T : ℝ} (hT : 0 < T) (hβ : β ≠ 0)
    (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => log (f s)) (α + β * g t) (Ici 0) t) :
    (∫ t in (0 : ℝ)..T, g t) / T = ((log (f T) - log (f 0)) / T - α) / β := by
  have hsub : uIcc 0 T ⊆ Ici 0 := by
    rw [uIcc_of_le hT.le]
    exact Icc_subset_Ici_self
  have hgi : IntervalIntegrable g volume 0 T := (hg.mono hsub).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (f := fun s => log (f s)) (f' := fun t => α + β * g t)
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun t ht => (hd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
    (intervalIntegrable_const.add (hgi.const_mul β))
  rw [intervalIntegral.integral_add intervalIntegrable_const (hgi.const_mul β),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sub_zero,
    smul_eq_mul] at h
  rw [← h]
  have := hT.ne'
  field_simp
  ring

/-- **The average of the prey is `d/c`**, whatever the start. -/
theorem tendsto_average_prey (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, x t) / T) atTop (𝓝 (d / c)) := by
  obtain ⟨m, M, hm, hbd⟩ := h.exists_bounds ha hb hc hd
  have h0 := ((tendsto_div_zero hm fun t ht => (hbd t ht).2).sub_const (-d)).div_const c
  rw [zero_sub, neg_neg] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine (average_eq (f := y) (α := -d) (β := c) hT hc.ne' h.continuousOn_prey
    fun t ht => (h.hasDerivWithinAt_log_predator ht).congr_deriv ?_).symm
  ring

/-- **The average of the predators is `a/b`**, whatever the start. -/
theorem tendsto_average_predator (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, y t) / T) atTop (𝓝 (a / b)) := by
  obtain ⟨m, M, hm, hbd⟩ := h.exists_bounds ha hb hc hd
  have h0 := ((tendsto_div_zero hm fun t ht => (hbd t ht).1).sub_const a).div_const (-b)
  rw [zero_sub, neg_div_neg_eq] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine (average_eq (f := x) (α := a) (β := -b) hT (neg_ne_zero.2 hb.ne') h.continuousOn_predator
    fun t ht => (h.hasDerivWithinAt_log_prey ht).congr_deriv ?_).symm
  ring

end SolvesLotkaVolterra

/-- **Volterra's law**: with both kinds removed at the same rate `r < a`, the average of the prey
is `(d + r)/c`, more than without removal, and that of the predators `(a - r)/b`, less. -/
theorem volterra_law {r : ℝ} (hr : 0 < r) (hra : r < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : SolvesLotkaVolterra (a - r) b c (d + r) x y) :
    Tendsto (fun T => (∫ t in (0 : ℝ)..T, x t) / T) atTop (𝓝 ((d + r) / c)) ∧
      Tendsto (fun T => (∫ t in (0 : ℝ)..T, y t) / T) atTop (𝓝 ((a - r) / b)) ∧
      d / c < (d + r) / c ∧ (a - r) / b < a / b :=
  ⟨h.tendsto_average_prey (sub_pos.2 hra) hb hc (add_pos hd hr),
    h.tendsto_average_predator (sub_pos.2 hra) hb hc (add_pos hd hr),
    div_lt_div_of_pos_right (lt_add_of_pos_right d hr) hc,
    div_lt_div_of_pos_right (sub_lt_self a hr) hb⟩

/-! ### Existence -/

/-- `min (e^u) M` is Lipschitz. -/
private theorem lipschitzWith_min_exp {M : ℝ} (hM : 0 < M) :
    LipschitzWith M.toNNReal fun u => min (exp u) M := by
  have key : ∀ u v : ℝ, u ≤ v → |min (exp v) M - min (exp u) M| ≤ M * |v - u| := by
    intro u v huv
    have hmono : min (exp u) M ≤ min (exp v) M := min_le_min (exp_le_exp.2 huv) le_rfl
    rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 huv)]
    rcases le_or_gt M (exp u) with h | h
    · rw [min_eq_right h, min_eq_right (h.trans (exp_le_exp.2 huv)), sub_self]
      exact mul_nonneg hM.le (sub_nonneg.2 huv)
    rw [min_eq_left h.le]
    have h1 : min (exp v) M ≤ M := min_le_right _ _
    have h2 : min (exp v) M ≤ exp v := min_le_left _ _
    -- `min (e^v) M ≤ min (e^u) M (1 + v - u)` below the level `M`
    have h3 := add_one_le_exp (u - v)
    rw [exp_sub, le_div_iff₀ (exp_pos v)] at h3
    have h4 : 0 ≤ min (exp v) M := le_min (exp_pos _).le hM.le
    rcases le_total (v - u) 1 with h5 | h5
    · have h6 : min (exp v) M * (1 - (v - u)) ≤ exp u := by
        refine le_trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h5)) (le_of_eq_of_le ?_ h3)
        ring
      have h7 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 huv)
      linear_combination h6 + h7
    · have h6 := le_mul_of_one_le_right hM.le h5
      linear_combination h1 + h6 + (exp_pos u).le
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.coe_toNNReal _ hM.le, Real.dist_eq, Real.dist_eq]
  rcases le_total u v with h | h
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact key u v h
  · exact key v u h

/-- A level above `x₀` and `y₀` at which each of the two parts of the conserved quantity exceeds a
given value. -/
private theorem exists_level (X Y : ℝ) (hb : 0 < b) (hc : 0 < c) (x₀ y₀ : ℝ) :
    ∃ M : ℝ, 1 < M ∧ x₀ < M ∧ y₀ < M ∧ X < c * M - d * log M ∧ Y < b * M - a * log M := by
  have hlim : ∀ p q : ℝ, 0 < p → Tendsto (fun M => p * M - q * log M) atTop atTop := by
    intro p q hp
    have h1 : Tendsto (fun M : ℝ => p - q * (log M / M)) atTop (𝓝 (p - q * 0)) := by
      have h2 : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) := by
        simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact tendsto_const_nhds.sub (h2.const_mul q)
    rw [mul_zero, sub_zero] at h1
    refine (tendsto_id.atTop_mul_pos hp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have := hM.ne'
    simp only [id_eq]
    field_simp
  exact ((eventually_gt_atTop 1).and ((eventually_gt_atTop x₀).and ((eventually_gt_atTop y₀).and
    (((hlim c d hc).eventually_gt_atTop X).and
      ((hlim b a hb).eventually_gt_atTop Y))))).exists

/-- Continuous `u`, `v` that start below `log M` stay there, if the conserved quantity is larger
whenever one of them reaches it. -/
private theorem max_lt_of_conserved (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u v : ℝ → ℝ}
    (huc : Continuous u) (hvc : Continuous v) {M H : ℝ} (hM : 0 < M) (hu0 : u 0 < log M)
    (hv0 : v 0 < log M) (hM1 : H - (a - a * log (a / b)) < c * M - d * log M)
    (hM2 : H - (d - d * log (d / c)) < b * M - a * log M)
    (hcons : ∀ t, u t ≤ log M → v t ≤ log M →
      c * exp (u t) - d * u t + (b * exp (v t) - a * v t) = H) {t : ℝ} (ht : 0 ≤ t) :
    max (u t) (v t) < log M := by
  by_contra hcon
  have h00 : max (u 0) (v 0) < log M := max_lt hu0 hv0
  obtain ⟨T, -, hT⟩ := intermediate_value_Icc ht (huc.max hvc).continuousOn
    ⟨h00.le, not_lt.1 hcon⟩
  have hKT := hcons T ((le_max_left _ _).trans_eq hT) ((le_max_right _ _).trans_eq hT)
  -- the smallest value of each of the two parts
  have hmin : ∀ {p q w : ℝ}, 0 < p → 0 < q → q - q * log (q / p) ≤ p * exp w - q * w := by
    intro p q w hp hq
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (w - log (q / p))) hq.le
    have e : q * exp (w - log (q / p)) = p * exp w := by
      rw [exp_sub, exp_log (div_pos hq hp)]
      field_simp
    rw [e, mul_add, mul_sub, mul_one] at h1
    linarith
  rcases max_choice (u T) (v T) with h | h
  · have hu' : u T = log M := h.symm.trans hT
    have := hmin (w := v T) hb ha
    rw [hu', exp_log hM] at hKT
    linarith
  · have hv' : v T = log M := h.symm.trans hT
    have := hmin (w := u T) hc hd
    rw [hv', exp_log hM] at hKT
    linarith

/-- **Solutions exist for all times** from every positive start. -/
theorem exists_solvesLotkaVolterra (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {x₀ y₀ : ℝ}
    (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ∃ x y : ℝ → ℝ, x 0 = x₀ ∧ y 0 = y₀ ∧ SolvesLotkaVolterra a b c d x y := by
  -- a level `M` that neither population reaches
  set H := lotkaVolterraInvariant a b c d x₀ y₀ with hH
  obtain ⟨M, h1M, hMx, hMy, hM1, hM2⟩ := exists_level (a := a) (d := d)
    (H - (a - a * log (a / b))) (H - (d - d * log (d / c))) hb hc x₀ y₀
  have hM : 0 < M := hx₀.trans hMx
  set P : ℝ → ℝ := fun u => min (exp u) M with hP
  have hPl := lipschitzWith_min_exp hM
  have hPc : Continuous P := hPl.continuous
  -- the equations for the logarithms, cut off at `M`
  set F : ℝ × ℝ → ℝ × ℝ := fun z => (a - b * P z.2, c * P z.1 - d) with hF
  have hFl : LipschitzWith (max (‖b‖₊ * (M.toNNReal * 1)) (‖c‖₊ * (M.toNNReal * 1))) F := by
    have h1 : LipschitzWith (‖b‖₊ * (M.toNNReal * 1)) fun z : ℝ × ℝ => a - b * P z.2 :=
      LipschitzWith.of_dist_le_mul fun z w => by
        rw [Real.dist_eq, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, NNReal.coe_mul,
          coe_nnNorm, Real.norm_eq_abs, mul_assoc, abs_sub_comm, dist_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.dist_eq, dist_comm]
        exact (hPl.comp LipschitzWith.prod_snd).dist_le_mul w z
    have h2 : LipschitzWith (‖c‖₊ * (M.toNNReal * 1)) fun z : ℝ × ℝ => c * P z.1 - d :=
      LipschitzWith.of_dist_le_mul fun z w => by
        rw [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, NNReal.coe_mul,
          coe_nnNorm, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.dist_eq]
        exact (hPl.comp LipschitzWith.prod_fst).dist_le_mul z w
    exact h1.prodMk h2
  obtain ⟨z, hz0, hz⟩ := exists_hasDerivAt_of_lipschitzWith hFl (log x₀, log y₀)
  set u := fun t => (z t).1 with hu
  set v := fun t => (z t).2 with hv
  have hud : ∀ t, HasDerivAt u (a - b * P (v t)) t := fun t => (hz t).fst
  have hvd : ∀ t, HasDerivAt v (c * P (u t) - d) t := fun t => (hz t).snd
  have hu0 : u 0 = log x₀ := by simp [hu, hz0]
  have hv0 : v 0 = log y₀ := by simp [hv, hz0]
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hud t).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hvd t).continuousAt
  -- a conserved quantity of the cut off equations
  set E : ℝ → ℝ := fun w => 1 + ∫ s in (0 : ℝ)..w, P s with hE
  have hEd : ∀ w, HasDerivAt E (P w) w := fun w =>
    (hPc.integral_hasStrictDerivAt 0 w).hasDerivAt.const_add 1
  have hEexp : ∀ w, exp w ≤ M → E w = exp w := by
    intro w hw
    have hPe : ∫ s in (0 : ℝ)..w, P s = ∫ s in (0 : ℝ)..w, exp s := by
      refine intervalIntegral.integral_congr fun s hs => min_eq_left ?_
      rcases mem_uIcc.1 hs with ⟨-, h⟩ | ⟨-, h⟩
      · exact (exp_le_exp.2 h).trans hw
      · exact (exp_le_exp.2 h).trans (exp_zero.trans_le h1M.le)
    simp only [hE, hPe, integral_exp, exp_zero, add_sub_cancel]
  set K : ℝ → ℝ := fun t => c * E (u t) - d * u t + (b * E (v t) - a * v t) with hK
  have hKd : ∀ t, HasDerivAt K 0 t := fun t => by
    refine (((((hEd _).comp t (hud t)).const_mul c).sub ((hud t).const_mul d)).add
      ((((hEd _).comp t (hvd t)).const_mul b).sub ((hvd t).const_mul a))).congr_deriv ?_
    ring
  have hKc : ∀ t, K t = K 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hKd s).differentiableAt) (fun s => (hKd s).deriv) t 0
  have hlog : ∀ {w}, w ≤ log M → exp w ≤ M := fun hw =>
    (exp_le_exp.2 hw).trans_eq (exp_log hM)
  have hK0 : K 0 = H := by
    have h1 : E (log x₀) = x₀ := by
      rw [hEexp _ (by rw [exp_log hx₀]; exact hMx.le), exp_log hx₀]
    have h2 : E (log y₀) = y₀ := by
      rw [hEexp _ (by rw [exp_log hy₀]; exact hMy.le), exp_log hy₀]
    simp only [hK, hu0, hv0, h1, h2, hH, lotkaVolterraInvariant]
  -- neither logarithm reaches `log M`
  have hbelow : ∀ t, 0 ≤ t → max (u t) (v t) < log M := fun _ ht =>
    max_lt_of_conserved ha hb hc hd huc hvc hM (hu0 ▸ log_lt_log hx₀ hMx)
      (hv0 ▸ log_lt_log hy₀ hMy) hM1 hM2 (fun t huT hvT => by
        have h := (hKc t).trans hK0
        simpa only [hK, hEexp _ (hlog huT), hEexp _ (hlog hvT)] using h) ht
  have hPu : ∀ t, 0 ≤ t → P (u t) = exp (u t) ∧ P (v t) = exp (v t) := fun t ht =>
    ⟨min_eq_left (hlog ((le_max_left _ _).trans (hbelow t ht).le)),
      min_eq_left (hlog ((le_max_right _ _).trans (hbelow t ht).le))⟩
  refine ⟨fun t => exp (u t), fun t => exp (v t), by simp only [hu0, exp_log hx₀],
    by simp only [hv0, exp_log hy₀], ⟨fun t ht => ?_, fun t ht => ?_,
    exp_pos _, exp_pos _⟩⟩
  · rw [← (hPu t ht).2]
    exact (hud t).exp.hasDerivWithinAt
  · rw [← (hPu t ht).1]
    exact (hvd t).exp.hasDerivWithinAt

end PhysicsMath.StatisticalMechanics.Evolution
