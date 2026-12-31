module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import PhysicsMath.Mathematics.FlowDerivative

/-!
# Flows of the form `x' = v`, `v' = F(t, x)` preserve volume

Such a flow preserves the product of two translation invariant measures. No derivative of `F` is
needed: the flow is the limit of the **symplectic Euler method**, whose steps are shears
`(x, v) → (x + h v, v)` and `(x, v) → (x, v + h F(x))`, and every shear preserves volume by
Fubini's theorem. For smooth `F` this is Liouville's theorem for a field without divergence. Pure
analysis; no physical assumption is used.

## Main results
- `measurePreserving_shear_snd`, `measurePreserving_shear_fst`
- `measurePreserving_of_separable_flow`

## References
- E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed. (2006), Ch. VI
  (the symplectic Euler method)
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ ν : Measure E}

/-- The shear `(x, v) → (x, v + F x)` preserves volume. -/
theorem measurePreserving_shear_snd [SFinite μ] [SFinite ν] [ν.IsAddLeftInvariant] {F : E → E}
    (hF : Measurable F) :
    MeasurePreserving (fun z : E × E => (z.1, z.2 + F z.1)) (μ.prod ν) (μ.prod ν) := by
  refine (MeasurePreserving.id μ).skew_product (g := fun x v => v + F x)
    (measurable_snd.add (hF.comp measurable_fst)) (ae_of_all _ fun x => ?_)
  simp only [add_comm _ (F x)]
  exact map_add_left_eq_self ν (F x)

/-- The shear `(x, v) → (x + F v, v)` preserves volume. -/
theorem measurePreserving_shear_fst [SFinite μ] [SFinite ν] [μ.IsAddLeftInvariant] {F : E → E}
    (hF : Measurable F) :
    MeasurePreserving (fun z : E × E => (z.1 + F z.2, z.2)) (μ.prod ν) (μ.prod ν) := by
  have h := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp
    ((measurePreserving_shear_snd (μ := ν) (ν := μ) hF).comp
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)))
  exact h

variable [NormedSpace ℝ E]

/-- One step of the symplectic Euler method with the step `h` at the time `s`. -/
def eulerStep (F : ℝ → E → E) (h s : ℝ) (z : E × E) : E × E :=
  (z.1 + h • z.2, z.2 + h • F s (z.1 + h • z.2))

/-- `k` steps of the symplectic Euler method from the time `0`. -/
def eulerSteps (F : ℝ → E → E) (h : ℝ) : ℕ → E × E → E × E
  | 0 => id
  | k + 1 => eulerStep F h (k * h) ∘ eulerSteps F h k

theorem measurePreserving_eulerSteps [SFinite μ] [SFinite ν] [μ.IsAddLeftInvariant]
    [ν.IsAddLeftInvariant] {F : ℝ → E → E} (hF : ∀ t, Measurable (F t)) (h : ℝ) (k : ℕ) :
    MeasurePreserving (eulerSteps F h k) (μ.prod ν) (μ.prod ν) := by
  induction k with
  | zero => exact .id _
  | succ k ih =>
    refine MeasurePreserving.comp ?_ ih
    exact (measurePreserving_shear_snd (F := fun x => h • F (k * h) x)
      ((hF _).const_smul h)).comp
      (measurePreserving_shear_fst (F := fun v => h • v) (measurable_id.const_smul h))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A step can be undone without losing more than a factor `1 + O(h)` in size. -/
theorem norm_le_eulerStep {F : ℝ → E → E} {a b h s H : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : |h| ≤ H) (hF : ∀ x, ‖F s x‖ ≤ a * ‖x‖ + b) (z : E × E) :
    ‖z‖ ≤ (1 + |h| * (a + 1 + H * a)) * ‖eulerStep F h s z‖ + |h| * ((1 + H) * b) := by
  set w := eulerStep F h s z with hw
  have hH0 : 0 ≤ H := (abs_nonneg h).trans hH
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have hv : z.2 = w.2 - h • F s w.1 := by
    simp [hw, eulerStep]
  have hx : z.1 = w.1 - h • z.2 := by
    simp [hw, eulerStep]
  have hv' : ‖z.2‖ ≤ ‖w‖ + |h| * (a * ‖w‖ + b) := by
    rw [hv]
    refine (norm_sub_le _ _).trans (add_le_add h2 ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hF _).trans (by gcongr)) (abs_nonneg _)
  have hx' : ‖z.1‖ ≤ ‖w‖ + |h| * ‖z.2‖ := by
    rw [hx]
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hh := abs_nonneg h
  have hw0 := norm_nonneg w
  have hC : 0 ≤ a * ‖w‖ + b := add_nonneg (mul_nonneg ha hw0) hb
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have h3 : |h| * ‖z.2‖ ≤ |h| * (‖w‖ + H * (a * ‖w‖ + b)) :=
      mul_le_mul_of_nonneg_left (hv'.trans (by gcongr)) hh
    nlinarith [mul_nonneg hh (mul_nonneg ha hw0), mul_nonneg hh hb]
  · nlinarith [mul_nonneg hh hw0, mul_nonneg (mul_nonneg hh hH0) (mul_nonneg ha hw0),
      mul_nonneg (mul_nonneg hh hH0) hb]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem norm_le_eulerSteps {F : ℝ → E → E} {a b T h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : ∀ s, |s| ≤ T → ∀ x, ‖F s x‖ ≤ a * ‖x‖ + b) {n : ℕ} (hnh : n * |h| ≤ T)
    (z : E × E) :
    ‖z‖ ≤ Real.exp (T * (a + 1 + T * a)) * (‖eulerSteps F h n z‖ + T * ((1 + T) * b)) := by
  have hT : 0 ≤ T := le_trans (by positivity) hnh
  set c := a + 1 + T * a with hc
  set d := (1 + T) * b with hd
  have hc0 : 0 ≤ c := by positivity
  have hd0 : 0 ≤ d := by positivity
  have key : ∀ k ≤ n, ‖z‖ ≤ (1 + |h| * c) ^ k * (‖eulerSteps F h k z‖ + k * (|h| * d)) := by
    intro k
    induction k with
    | zero => simp [eulerSteps]
    | succ k ih =>
      intro hk
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have hhT : |h| ≤ T := by
        refine le_trans ?_ hnh
        exact le_mul_of_one_le_left (abs_nonneg _) (le_trans (by simp) hkn)
      have hs : |(k : ℝ) * h| ≤ T := by
        rw [abs_mul, Nat.abs_cast]
        exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hnh
      have h1 := norm_le_eulerStep (z := eulerSteps F h k z) ha hb hhT (hF _ hs)
      have h2 : (1 : ℝ) ≤ 1 + |h| * c := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hc0)
      refine (ih (Nat.le_of_succ_le hk)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans h2) _)
      have h3 : (k : ℝ) * (|h| * d) + |h| * d
          ≤ (1 + |h| * c) * ((k + 1 : ℕ) * (|h| * d)) := by
        push_cast
        rw [← add_one_mul]
        exact le_mul_of_one_le_left (by positivity) h2
      change _ ≤ (1 + |h| * c) * (‖eulerStep F h (k * h) (eulerSteps F h k z)‖ + _)
      rw [mul_add (1 + |h| * c)]
      linarith
  have hnd : (n : ℝ) * (|h| * d) ≤ T * d := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnh hd0
  have hpow : (1 + |h| * c) ^ n ≤ Real.exp (T * c) := by
    have h1 : 1 + |h| * c ≤ Real.exp (|h| * c) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hnh hc0
  refine (key n le_rfl).trans (mul_le_mul hpow (add_le_add le_rfl hnd) ?_ (Real.exp_pos _).le)
  positivity

/-- A discrete Grönwall lemma. -/
theorem le_of_le_one_add_mul_add {e : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : e 0 = 0)
    {n : ℕ} (h : ∀ k < n, e (k + 1) ≤ (1 + a) * e k + b) :
    e n ≤ n * b * (1 + a) ^ n := by
  have key : ∀ k ≤ n, e k ≤ k * b * (1 + a) ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      intro hk
      have h1 : (1 : ℝ) ≤ (1 + a) ^ (k + 1) := one_le_pow₀ (le_add_of_nonneg_right ha)
      refine (h k hk).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
        (add_nonneg zero_le_one ha)
      have h3 : b ≤ b * (1 + a) ^ (k + 1) := le_mul_of_one_le_right hb h1
      push_cast
      rw [pow_succ] at h3 ⊢
      linarith
  exact key n le_rfl

/-- The points `k t/n`, `k ≤ n`, lie between `0` and `t`. -/
private theorem natCast_mul_mem_uIcc {n k : ℕ} {h t : ℝ} (hnh : n * h = t) (hk : k ≤ n) :
    (k : ℝ) * h ∈ uIcc 0 t := by
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [← hnh]
  rcases le_total 0 h with h0 | h0
  · exact Icc_subset_uIcc ⟨mul_nonneg (Nat.cast_nonneg _) h0,
      mul_le_mul_of_nonneg_right hkn h0⟩
  · exact Icc_subset_uIcc' ⟨mul_le_mul_of_nonpos_right hkn h0,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0⟩

/-- A function whose derivative stays within `δ` of its value at `s` differs from its linear
approximation by at most `δ |s' - s|`. -/
private theorem norm_sub_sub_smul_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {y g : ℝ → G} {s s' δ : ℝ} (hy : ∀ r, HasDerivAt y (g r) r)
    (h : ∀ r ∈ uIcc s s', ‖g r - g s‖ ≤ δ) :
    ‖y s' - y s - (s' - s) • g s‖ ≤ δ * |s' - s| := by
  have hmv : ‖(y s' - s' • g s) - (y s - s • g s)‖ ≤ δ * ‖s' - s‖ := by
    refine (convex_uIcc s s').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => y r - r • g s) (f' := fun r => g r - g s)
      (fun r _ => ?_) h left_mem_uIcc right_mem_uIcc
    have h2 := (hasDerivAt_id r).smul_const (g s)
    rw [one_smul] at h2
    exact ((hy r).sub h2).hasDerivWithinAt
  rw [Real.norm_eq_abs] at hmv
  refine le_of_eq_of_le (congrArg _ ?_) hmv
  rw [sub_smul]
  abel

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **Stability of a step**: it depends on the state like the field does. -/
private theorem norm_eulerStep_sub_le {F : ℝ → E → E} {L : ℝ≥0} {s h T M : ℝ}
    (hF : LipschitzWith L (F s)) (hhT : |h| ≤ T) (w y : E × E) (hy : ‖y.2‖ ≤ M) :
    ‖eulerStep F h s w - y - h • (y.2, F s y.1)‖
      ≤ (1 + |h| * (1 + L + L * T)) * ‖w - y‖ + |h| * (L * |h| * M) := by
  have heq : eulerStep F h s w - y - h • (y.2, F s y.1)
      = (w - y) + h • (w.2 - y.2, F s (w.1 + h • w.2) - F s y.1) := by
    refine Prod.ext ?_ ?_
    · simp only [eulerStep, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_sub]
      abel
    · simp only [eulerStep, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_sub]
      abel
  have h3 : ‖w.1 - y.1‖ ≤ ‖w - y‖ := norm_fst_le (w - y)
  have h4 : ‖w.2 - y.2‖ ≤ ‖w - y‖ := norm_snd_le (w - y)
  have h5 : ‖w.2‖ ≤ ‖w - y‖ + M := by
    have := norm_le_norm_add_norm_sub' w.2 y.2
    linarith
  have hT : 0 ≤ T := (abs_nonneg h).trans hhT
  have hM : 0 ≤ M := (norm_nonneg _).trans hy
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have h6 : ‖(w.2 - y.2, F s (w.1 + h • w.2) - F s y.1)‖
      ≤ (1 + L + L * T) * ‖w - y‖ + L * |h| * M := by
    have h7 : (L : ℝ) * |h| * ‖w - y‖ ≤ L * T * ‖w - y‖ := by gcongr
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have : 0 ≤ (L + L * T) * ‖w - y‖ + L * |h| * M := by positivity
      dsimp only
      nlinarith
    · refine (hF.norm_sub_le _ _).trans ?_
      have h8 : ‖w.1 + h • w.2 - y.1‖ ≤ ‖w - y‖ + |h| * (‖w - y‖ + M) := by
        rw [add_sub_right_comm]
        refine (norm_add_le _ _).trans (add_le_add h3 ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left h8 hL).trans ?_
      nlinarith [norm_nonneg (w - y)]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left h6 (abs_nonneg h)
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- **The symplectic Euler method converges** to the flow. -/
theorem tendsto_eulerSteps {F : ℝ → E → E} {L : ℝ≥0}
    (hFc : Continuous fun p : ℝ × E => F p.1 p.2) (hF : ∀ t, LipschitzWith L (F t))
    {Z : ℝ → E × E → E × E} (hZ : IsFlow (fun t z => (z.2, F t z.1)) Z) (t : ℝ) (z : E × E) :
    Tendsto (fun n : ℕ => eulerSteps F (t / n) n z) atTop (𝓝 (Z t z)) := by
  set b : ℝ → E × E → E × E := fun t z => (z.2, F t z.1) with hb
  set y : ℝ → E × E := fun s => Z s z with hy
  have hyc : Continuous y := hZ.continuous_time z
  set g : ℝ → E × E := fun s => b s (y s) with hg
  have hgc : Continuous g :=
    hyc.snd.prodMk (hFc.comp (continuous_id.prodMk hyc.fst))
  have hIc : IsCompact (uIcc 0 t) := isCompact_uIcc
  obtain ⟨M, hM⟩ := hIc.exists_bound_of_continuousOn hyc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 left_mem_uIcc)
  have hu := hIc.uniformContinuousOn_of_continuous hgc.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := |t| * (1 + L + L * |t|) with hC
  have hC0 : 0 ≤ C := by positivity
  set δ := ε / (2 * (|t| + 1) * Real.exp C) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff_le.1 hu δ hδ0
  have hlim : Tendsto (fun n : ℕ => |t / n|) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat t).abs
  have hlim2 : Tendsto (fun n : ℕ => |t| * (L * |t / n| * M) * Real.exp C) atTop (𝓝 0) := by
    simpa using (((hlim.const_mul (L : ℝ)).mul_const M).const_mul |t|).mul_const (Real.exp C)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim.eventually_lt_const hη).and
    ((hlim2.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop 0)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hsη, hsmall, hn0⟩ := hN n hn
  set h := t / n with hh
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnh : n * h = t := by
    rw [hh]
    field_simp
  have hnh' : n * |h| = |t| := by
    rw [← hnh, abs_mul, Nat.abs_cast]
  set e : ℕ → ℝ := fun k => ‖eulerSteps F h k z - y (k * h)‖ with he
  have he0 : e 0 = 0 := by simp [he, eulerSteps, hy, hZ.zero]
  have hrec : ∀ k < n, e (k + 1)
      ≤ (1 + |h| * (1 + L + L * |t|)) * e k + |h| * (δ + L * |h| * M) := by
    intro k hk
    set s : ℝ := k * h with hs
    set s' : ℝ := (k + 1 : ℕ) * h with hs'
    have hsmem : s ∈ uIcc 0 t := natCast_mul_mem_uIcc hnh hk.le
    have hs'mem : s' ∈ uIcc 0 t := natCast_mul_mem_uIcc hnh hk
    have hss : s' - s = h := by
      simp only [hs, hs']
      push_cast
      ring
    set w := eulerSteps F h k z with hw
    have hek : e k = ‖w - y s‖ := rfl
    -- consistency of the flow with a step
    have h1 : ‖y s' - y s - h • b s (y s)‖ ≤ δ * |h| := by
      rw [← hss]
      refine norm_sub_sub_smul_le (g := g) (hZ.hasDerivAt z) fun r hr => ?_
      have hrs : dist r s ≤ η := by
        rw [Real.dist_eq]
        refine (abs_sub_left_of_mem_uIcc hr).trans ?_
        rw [hss]
        exact hsη.le
      rw [← dist_eq_norm]
      exact huc r (uIcc_subset_uIcc hsmem hs'mem hr) s hsmem hrs
    have hht : |h| ≤ |t| := by
      rw [← hnh']
      exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn0)
    have h2 : ‖eulerStep F h s w - y s - h • b s (y s)‖
        ≤ (1 + |h| * (1 + L + L * |t|)) * ‖w - y s‖ + |h| * (L * |h| * M) :=
      norm_eulerStep_sub_le (hF s) hht w (y s) ((norm_snd_le (y s)).trans (hM s hsmem))
    have h9 : eulerSteps F h (k + 1) z - y s'
        = (eulerStep F h s w - y s - h • b s (y s)) - (y s' - y s - h • b s (y s)) := by
      change eulerStep F h s w - y s' = _
      abel
    change ‖eulerSteps F h (k + 1) z - y s'‖ ≤ _
    rw [h9, hek]
    refine (norm_sub_le _ _).trans ((add_le_add h2 h1).trans_eq ?_)
    ring
  have hbound := le_of_le_one_add_mul_add (e := e) (by positivity)
    (mul_nonneg (abs_nonneg h) (by positivity)) he0 hrec
  have hpow : (1 + |h| * (1 + L + L * |t|)) ^ n ≤ Real.exp C := by
    have h1 : 1 + |h| * (1 + L + L * |t|) ≤ Real.exp (|h| * (1 + L + L * |t|)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, ← mul_assoc, hnh']
  have htot : e n ≤ |t| * (δ + L * |h| * M) * Real.exp C := by
    refine hbound.trans ?_
    rw [← mul_assoc (n : ℝ), hnh']
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hδ' : |t| * δ * Real.exp C ≤ ε / 2 := by
    have h1 : |t| * δ * Real.exp C = ε / 2 * (|t| / (|t| + 1)) := by
      rw [hδ]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (half_pos hε).le
      ((div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one))
  have hen : e n = dist (eulerSteps F h n z) (Z t z) := by
    rw [dist_eq_norm, he]
    simp only [hnh, hy]
  rw [← hen]
  refine htot.trans_lt ?_
  rw [mul_add, add_mul]
  linarith

/-- **Flows of the form `x' = v`, `v' = F(t, x)` preserve volume.** -/
theorem measurePreserving_of_separable_flow [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] {F : ℝ → E → E} {L : ℝ≥0}
    (hFc : Continuous fun p : ℝ × E => F p.1 p.2) (hF : ∀ t, LipschitzWith L (F t))
    {Z : ℝ → E × E → E × E} (hZ : IsFlow (fun t z => (z.2, F t z.1)) Z) (t : ℝ) :
    MeasurePreserving (Z t) (μ.prod ν) (μ.prod ν) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set b : ℝ → E × E → E × E := fun t z => (z.2, F t z.1) with hb
  have hbl : ∀ t, LipschitzWith (max 1 L) (b t) := fun t =>
    (LipschitzWith.prod_snd.prodMk ((hF t).comp LipschitzWith.prod_fst)).weaken (by simp)
  have hZc : Continuous (Z t) := (hZ.lipschitzWith hbl t).continuous
  -- the force grows at most linearly on the time interval
  have h0c : Continuous fun s => F s 0 := hFc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn
    h0c.continuousOn
  have hgrow : ∀ s, |s| ≤ |t| → ∀ x, ‖F s x‖ ≤ L * ‖x‖ + max M 0 := by
    intro s hs x
    have h1 := (hF s).norm_sub_le x 0
    rw [sub_zero] at h1
    have h2 := norm_le_norm_add_norm_sub' (F s x) (F s 0)
    linarith [(hM s (abs_le.1 hs)).trans (le_max_left M 0)]
  set c := Real.exp (|t| * (L + 1 + |t| * L)) with hc
  set d := |t| * ((1 + |t|) * max M 0) with hd
  have hnh : ∀ n : ℕ, (n : ℝ) * |t / n| ≤ |t| := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [abs_div, Nat.abs_cast, mul_div_cancel₀]
      exact_mod_cast hn
  have hinv : ∀ (n : ℕ) z, ‖z‖ ≤ c * (‖eulerSteps F (t / n) n z‖ + d) := fun n z =>
    norm_le_eulerSteps L.coe_nonneg (le_max_right _ _) hgrow (hnh n) z
  have hcoer : ∀ z, ‖z‖ ≤ c * (‖Z t z‖ + d) := by
    intro z
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (((tendsto_eulerSteps hFc hF hZ t z).norm.add_const d).const_mul c) fun n => hinv n z
  have hfin : IsFiniteMeasureOnCompacts ((μ.prod ν).map (Z t)) := by
    refine ⟨fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    rw [Measure.map_apply hZc.measurable hK.measurableSet]
    refine lt_of_le_of_lt (measure_mono (t := closedBall 0 (c * (R + d))) fun z hz => ?_)
      measure_closedBall_lt_top
    rw [mem_closedBall_zero_iff]
    exact (hcoer z).trans (mul_le_mul_of_nonneg_left (add_le_add (hR _ hz) le_rfl)
      (Real.exp_pos _).le)
  refine ⟨hZc.measurable, ?_⟩
  refine Measure.ext_of_integral_eq_on_compactlySupported fun φ => ?_
  refine (integral_map hZc.measurable.aemeasurable φ.continuous.aestronglyMeasurable).trans ?_
  have hsupp : HasCompactSupport φ := φ.hasCompactSupport
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous φ.continuous
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm := fun n : ℕ => measurePreserving_eulerSteps (μ := μ) (ν := ν)
    (fun s => (hF s).continuous.measurable) (t / n) n
  have hconst : ∀ n : ℕ, ∫ z, φ (eulerSteps F (t / n) n z) ∂μ.prod ν = ∫ z, φ z ∂μ.prod ν := by
    intro n
    conv_rhs => rw [← (hm n).map_eq]
    exact (integral_map (hm n).measurable.aemeasurable φ.continuous.aestronglyMeasurable).symm
  have hlim : Tendsto (fun n : ℕ => ∫ z, φ (eulerSteps F (t / n) n z) ∂μ.prod ν) atTop
      (𝓝 (∫ z, φ (Z t z) ∂μ.prod ν)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closedBall 0 (c * (R + d))).indicator fun _ => B) (fun n =>
        φ.continuous.aestronglyMeasurable.comp_measurable (hm n).measurable) ?_ (fun n => ?_)
      (ae_of_all _ fun z => (φ.continuous.tendsto _).comp (tendsto_eulerSteps hFc hF hZ t z))
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    · refine ae_of_all _ fun z => ?_
      by_cases hz : eulerSteps F (t / n) n z ∈ tsupport φ
      · have hmem : z ∈ closedBall (0 : E × E) (c * (R + d)) := by
          rw [mem_closedBall_zero_iff]
          exact (hinv n z).trans (mul_le_mul_of_nonneg_left (add_le_add (hR _ hz) le_rfl)
            (Real.exp_pos _).le)
        rw [indicator_of_mem hmem]
        exact hB _
      · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
        exact indicator_nonneg (fun _ _ => hB0) _
  simp only [hconst] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end PhysicsMath.Mathematics
