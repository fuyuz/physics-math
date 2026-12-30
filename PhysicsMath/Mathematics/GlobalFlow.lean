module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global solutions of differential equations with a Lipschitz right-hand side

Picard's iteration for all initial points and all times at once. The right-hand side may depend on
the whole map `z ↦ Z_t z` from initial points to states, as it does for a mean field. Also
Grönwall's lemma in integral form. Pure analysis; no physical assumption is used.

## Main definitions
- `IsTame Z`: `Z t z` is continuous and grows at most linearly in `z`, locally uniformly in `t`
- `IsLipschitzField B`: the right-hand side depends on the map in a Lipschitz way

## Main results
- `le_mul_exp_of_le_add_integral`: Grönwall's lemma
- `norm_le_gronwallBound_abs`: Grönwall's bound in both directions of time
- `exists_isTame_solution`: global existence
- `exists_isTame_flow`: the flow of a time-dependent Lipschitz vector field
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology Nat NNReal

namespace PhysicsMath.Mathematics

/-- **Grönwall's lemma** in integral form. -/
theorem le_mul_exp_of_le_add_integral {f : ℝ → ℝ} (hf : Continuous f) {A c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t, 0 ≤ t → f t ≤ A + ∫ s in (0 : ℝ)..t, c * f s) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ A * Real.exp (c * t) := by
  set G : ℝ → ℝ := fun t => A + ∫ s in (0 : ℝ)..t, c * f s with hG
  have hGd : ∀ t, HasDerivAt G (c * f t) t := fun t =>
    ((hf.const_mul c).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add A
  have hd : ∀ t, HasDerivAt (fun s => G s * Real.exp (-(c * s)))
      (c * (f t - G t) * Real.exp (-(c * t))) t := by
    intro t
    have he := (((hasDerivAt_id t).const_mul c).neg).exp
    refine ((hGd t).mul he).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, mul_one]
    ring
  have hanti : AntitoneOn (fun s => G s * Real.exp (-(c * s))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc ?_)
      (Real.exp_pos _).le
    exact sub_nonpos.2 (h s (le_of_lt hs))
  have h0 := hanti self_mem_Ici ht ht
  simp only [hG, integral_same, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  calc f t ≤ G t := h t ht
    _ = G t * Real.exp (-(c * t)) * Real.exp (c * t) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ A * Real.exp (c * t) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

/-- `|∫₀ᵗ |s|ⁿ ds| = |t|ⁿ⁺¹ / (n + 1)`. -/
theorem abs_integral_abs_pow (n : ℕ) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1) := by
  have key : ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, |s| ^ n = t ^ (n + 1) / (n + 1) := by
    intro t ht
    rw [integral_congr (g := fun s => s ^ n), integral_pow]
    · simp
    · intro s hs
      rw [uIcc_of_le ht] at hs
      simp only [abs_of_nonneg hs.1]
  rcases le_total 0 t with ht | ht
  · rw [key t ht, abs_of_nonneg ht, abs_of_nonneg (by positivity)]
  · have h : ∫ s in (0 : ℝ)..t, |s| ^ n = -∫ s in (0 : ℝ)..(-t), |s| ^ n := by
      have := integral_comp_neg (a := 0) (b := -t) fun s : ℝ => |s| ^ n
      simp only [abs_neg, neg_neg, neg_zero] at this
      rw [this, integral_symm]
    rw [h, abs_neg, key (-t) (by linarith), abs_of_nonpos ht,
      abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]

/-- Grönwall's bound for a curve with a derivative of at most linear growth, in both directions of
time. -/
theorem norm_le_gronwallBound_abs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {a b T : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |t| ≤ T → ‖f' t‖ ≤ a * ‖f t‖ + b) {t : ℝ} (ht : |t| ≤ T) :
    ‖f t‖ ≤ gronwallBound ‖f 0‖ a b |t| := by
  have key : ∀ g g' : ℝ → F, (∀ t, HasDerivAt g (g' t) t) →
      (∀ t, |t| ≤ T → ‖g' t‖ ≤ a * ‖g t‖ + b) → ∀ t, 0 ≤ t → t ≤ T →
      ‖g t‖ ≤ gronwallBound ‖g 0‖ a b t := by
    intro g g' hg hgb t ht0 htT
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := g') (δ := ‖g 0‖)
      (K := a) (ε := b) (a := 0) (b := T)
      (continuous_iff_continuousAt.2 fun t => (hg t).continuousAt).continuousOn
      (fun x _ => (hg x).hasDerivWithinAt) le_rfl
      (fun x hx => hgb x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) t ⟨ht0, htT⟩
    rwa [sub_zero] at h
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact key f f' hf hb t h0 ht
  · rw [abs_of_nonpos h0] at ht ⊢
    have h := key (fun s => f (-s)) (fun s => -f' (-s))
      (fun s => by
        have := (hf (-s)).scomp s (hasDerivAt_neg s)
        rwa [neg_one_smul] at this)
      (fun s hs => by
        rw [norm_neg]
        exact hb (-s) (by rwa [abs_neg])) (-t) (neg_nonneg.2 h0) ht
    simpa using h

variable {P : Type*} [NormedAddCommGroup P]

/-- A family of maps of initial points to states is **tame** if it is jointly continuous and grows
at most linearly in the initial point, uniformly on bounded time intervals. -/
structure IsTame (Z : ℝ → P → P) : Prop where
  continuous : Continuous fun p : ℝ × P => Z p.1 p.2
  growth : ∀ T, ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ z, ‖Z t z‖ ≤ C * (1 + ‖z‖)

theorem IsTame.continuous_apply {Z : ℝ → P → P} (h : IsTame Z) (t : ℝ) : Continuous (Z t) :=
  h.continuous.comp (continuous_const.prodMk continuous_id)

theorem IsTame.continuous_time {Z : ℝ → P → P} (h : IsTame Z) (z : P) :
    Continuous fun t => Z t z :=
  h.continuous.comp (continuous_id.prodMk continuous_const)

/-- The identity map at all times. -/
theorem isTame_const_id : IsTame fun _ : ℝ => (id : P → P) :=
  ⟨continuous_snd, fun _ => ⟨1, zero_le_one, fun _ _ z => by
    simp only [id_eq, one_mul, le_add_iff_nonneg_left, zero_le_one]⟩⟩

/-- A continuous map of at most linear growth. -/
def IsLinearGrowthMap (Y : P → P) : Prop :=
  Continuous Y ∧ ∃ C, ∀ z, ‖Y z‖ ≤ C * (1 + ‖z‖)

theorem IsTame.isLinearGrowthMap {Z : ℝ → P → P} (h : IsTame Z) (t : ℝ) :
    IsLinearGrowthMap (Z t) := by
  obtain ⟨C, _, hC⟩ := h.growth |t|
  exact ⟨h.continuous_apply t, C, hC t le_rfl⟩

/-- A right-hand side `B t Y z` of a differential equation `Z' = B t Z_t z` that depends on the
whole map `Y = Z_t`, in a Lipschitz way measured relative to `1 + ‖z‖`. -/
structure IsLipschitzField (B : ℝ → (P → P) → P → P) (Λ : ℝ) : Prop where
  nonneg : 0 ≤ Λ
  lipschitz : ∀ t Y Y', IsLinearGrowthMap Y → IsLinearGrowthMap Y' → ∀ c,
    (∀ w, ‖Y w - Y' w‖ ≤ c * (1 + ‖w‖)) → ∀ z, ‖B t Y z - B t Y' z‖ ≤ Λ * c * (1 + ‖z‖)
  growth_id : ∀ T, ∃ α, 0 ≤ α ∧ ∀ t, |t| ≤ T → ∀ z, ‖B t id z‖ ≤ α * (1 + ‖z‖)
  continuous : ∀ Z : ℝ → P → P, IsTame Z → Continuous fun p : ℝ × P => B p.1 (Z p.1) p.2

section Existence

variable [NormedSpace ℝ P] [CompleteSpace P] {B : ℝ → (P → P) → P → P} {Λ : ℝ}

/-- One step of Picard's iteration. -/
noncomputable def picardStep (B : ℝ → (P → P) → P → P) (Z : ℝ → P → P) : ℝ → P → P :=
  fun t z => z + ∫ s in (0 : ℝ)..t, B s (Z s) z

omit [CompleteSpace P] [NormedSpace ℝ P] in
theorem IsLipschitzField.continuous_integrand (hB : IsLipschitzField B Λ) {Z : ℝ → P → P}
    (hZ : IsTame Z) (z : P) : Continuous fun s => B s (Z s) z :=
  (hB.continuous Z hZ).comp (continuous_id.prodMk continuous_const)

omit [CompleteSpace P] [NormedSpace ℝ P] in
/-- The right-hand side along a tame family grows at most linearly. -/
theorem IsLipschitzField.growth (hB : IsLipschitzField B Λ) {Z : ℝ → P → P} (hZ : IsTame Z)
    (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ z, ‖B t (Z t) z‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨α, hα, h₁⟩ := hB.growth_id T
  obtain ⟨C, hC, h₂⟩ := hZ.growth T
  refine ⟨α + Λ * (C + 1), by have := hB.nonneg; positivity, fun t ht z => ?_⟩
  have h := hB.lipschitz t (Z t) id (hZ.isLinearGrowthMap t)
    (isTame_const_id.isLinearGrowthMap t) (C + 1) (fun w => ?_) z
  · have := norm_le_norm_add_norm_sub' (B t (Z t) z) (B t id z)
    linarith [h₁ t ht z]
  · refine (norm_sub_le _ _).trans ?_
    have := h₂ t ht w
    simp only [id_eq]
    linarith [norm_nonneg w]

omit [CompleteSpace P] in
theorem IsLipschitzField.isTame_picardStep (hB : IsLipschitzField B Λ)
    {Z : ℝ → P → P} (hZ : IsTame Z) : IsTame (picardStep B Z) := by
  constructor
  · refine continuous_snd.add ?_
    exact continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × P) s => B s (Z s) p.2)
      ((hB.continuous Z hZ).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      continuous_fst
  · intro T
    obtain ⟨C, hC, h⟩ := hB.growth hZ T
    refine ⟨1 + C * |T|, by positivity, fun t ht z => ?_⟩
    have hb : ‖∫ s in (0 : ℝ)..t, B s (Z s) z‖ ≤ C * (1 + ‖z‖) * |t - 0| :=
      norm_integral_le_of_norm_le_const fun s hs => by
        refine h s (le_trans ?_ ht) z
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        simpa using this
    rw [sub_zero] at hb
    refine (norm_add_le _ _).trans ?_
    have htT : |t| ≤ |T| := ht.trans (le_abs_self T)
    have : C * (1 + ‖z‖) * |t| ≤ C * (1 + ‖z‖) * |T| :=
      mul_le_mul_of_nonneg_left htT (by positivity)
    nlinarith [norm_nonneg z, mul_nonneg hC (abs_nonneg T)]

omit [CompleteSpace P] in
/-- The differences of Picard's iterates decay like the terms of the exponential series. -/
private theorem norm_picard_iterate_sub_le (hB : IsLipschitzField B Λ) {W : ℕ → ℝ → P → P}
    (hW0 : W 0 = fun _ => id) (hWs : ∀ n, W (n + 1) = picardStep B (W n))
    (htame : ∀ n, IsTame (W n)) (T : ℝ) : ∃ α, 0 ≤ α ∧ ∀ n t, |t| ≤ T → ∀ z,
      ‖W (n + 1) t z - W n t z‖ ≤ α * Λ ^ n * |t| ^ (n + 1) / (n + 1)! * (1 + ‖z‖) := by
  obtain ⟨α, hα, h₁⟩ := hB.growth_id T
  refine ⟨α, hα, fun n => ?_⟩
  induction n with
  | zero =>
    intro t ht z
    have h : W 1 t z - W 0 t z = ∫ s in (0 : ℝ)..t, B s id z := by
      rw [hWs, picardStep, hW0]
      exact add_sub_cancel_left _ _
    have hb : ‖∫ s in (0 : ℝ)..t, B s id z‖ ≤ α * (1 + ‖z‖) * |t - 0| :=
      norm_integral_le_of_norm_le_const fun s hs => by
        refine h₁ s (le_trans ?_ ht) z
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        simpa using this
    rw [h]
    refine hb.trans_eq ?_
    simp
    ring
  | succ n ih =>
    intro t ht z
    have hi : ∀ m, IntervalIntegrable (fun s => B s (W m s) z) volume 0 t := fun m =>
      (hB.continuous_integrand (htame m) z).intervalIntegrable 0 t
    have h : W (n + 1 + 1) t z - W (n + 1) t z
        = ∫ s in (0 : ℝ)..t, (B s (W (n + 1) s) z - B s (W n s) z) := by
      rw [integral_sub (hi _) (hi _), hWs (n + 1), picardStep]
      conv_lhs => arg 2; rw [hWs n]
      exact add_sub_add_left_eq_sub _ _ _
    set K : ℝ := Λ * (α * Λ ^ n / (n + 1)!) * (1 + ‖z‖) with hK
    have hK0 : 0 ≤ K := by
      have := hB.nonneg
      positivity
    have hle : ‖∫ s in (0 : ℝ)..t, (B s (W (n + 1) s) z - B s (W n s) z)‖
        ≤ |∫ s in (0 : ℝ)..t, K * |s| ^ (n + 1)| := by
      refine norm_integral_le_abs_of_norm_le (ae_restrict_of_forall_mem measurableSet_uIoc
        fun s hs => ?_) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      have hsT : |s| ≤ T := by
        refine le_trans ?_ ht
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        simpa using this
      refine (hB.lipschitz s _ _ ((htame (n + 1)).isLinearGrowthMap s)
        ((htame n).isLinearGrowthMap s) _ (fun w => ih s hsT w) z).trans_eq ?_
      rw [hK]
      ring
    rw [h]
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hK0, abs_integral_abs_pow, hK,
      Nat.factorial_succ (n + 1)]
    have : ((n + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

omit [NormedSpace ℝ P] in
/-- A sequence of tame families with summable differences, relative to `1 + ‖z‖`, converges to a
tame family, uniformly relative to `1 + ‖z‖` on bounded time intervals. -/
private theorem exists_isTame_limit {W : ℕ → ℝ → P → P} (htame : ∀ n, IsTame (W n))
    (hcauchy : ∀ T, ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧ ∀ n t, |t| ≤ T → ∀ z,
      ‖W (n + 1) t z - W n t z‖ ≤ u n * (1 + ‖z‖)) :
    ∃ Z : ℝ → P → P, IsTame Z ∧ (∀ t z, Tendsto (fun n => W n t z) atTop (𝓝 (Z t z))) ∧
      ∀ T, ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ n t, |t| ≤ T → ∀ z,
        ‖Z t z - W n t z‖ ≤ v n * (1 + ‖z‖) := by
  set Z : ℝ → P → P := fun t z => W 0 t z + ∑' n, (W (n + 1) t z - W n t z) with hZ
  have htel : ∀ n t z, W 0 t z + ∑ m ∈ Finset.range n, (W (m + 1) t z - W m t z) = W n t z := by
    intro n t z
    rw [Finset.sum_range_sub fun m => W m t z]
    exact add_sub_cancel (W 0 t z) (W n t z)
  have hsum : ∀ t z, Summable fun n => W (n + 1) t z - W n t z := by
    intro t z
    obtain ⟨u, hu, _, h⟩ := hcauchy |t|
    exact .of_norm_bounded (hu.mul_right (1 + ‖z‖)) fun n => h n t le_rfl z
  have hlim : ∀ t z, Tendsto (fun n => W n t z) atTop (𝓝 (Z t z)) := by
    intro t z
    have := ((hsum t z).hasSum.tendsto_sum_nat).const_add (W 0 t z)
    simpa only [htel] using this
  have htail : ∀ T, ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ (∀ n, 0 ≤ v n) ∧ ∀ n t, |t| ≤ T → ∀ z,
      ‖Z t z - W n t z‖ ≤ v n * (1 + ‖z‖) := by
    intro T
    obtain ⟨u, hu, hu0, h⟩ := hcauchy T
    refine ⟨fun n => ∑' m, u (m + n), tendsto_sum_nat_add u,
      fun n => tsum_nonneg fun m => hu0 _, fun n t ht z => ?_⟩
    have heq : Z t z - W n t z = ∑' m, (W (m + n + 1) t z - W (m + n) t z) := by
      rw [← htel n t z, hZ]
      simp only
      rw [← (hsum t z).sum_add_tsum_nat_add n]
      abel
    rw [heq, ← tsum_mul_right]
    exact tsum_of_norm_bounded (((summable_nat_add_iff n).2 hu).mul_right _).hasSum
      fun m => h (m + n) t ht z
  have htameZ : IsTame Z := by
    constructor
    · rw [continuous_iff_continuousAt]
      intro p
      obtain ⟨v, hv, hv0, h⟩ := htail (|p.1| + 1)
      set s : Set (ℝ × P) := Ioo (-(|p.1| + 1)) (|p.1| + 1) ×ˢ Metric.ball 0 (‖p.2‖ + 1) with hs
      have hsn : s ∈ 𝓝 p := by
        refine (isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨abs_lt.1 (lt_add_one _), ?_⟩
        simp
      have hunif : TendstoUniformlyOn (fun n (q : ℝ × P) => W n q.1 q.2)
          (fun q => Z q.1 q.2) atTop s := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        have h0 := (hv.mul_const (1 + (‖p.2‖ + 1))).eventually_lt_const
          (u := ε) (by rwa [zero_mul])
        filter_upwards [h0] with n hn q hq
        have hq1 : |q.1| ≤ |p.1| + 1 := (abs_lt.2 hq.1).le
        have hq2 : ‖q.2‖ ≤ ‖p.2‖ + 1 := (mem_ball_zero_iff.1 hq.2).le
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((h n q.1 hq1 q.2).trans ?_) hn
        exact mul_le_mul_of_nonneg_left (by linarith) (hv0 n)
      exact (hunif.continuousOn (Frequently.of_forall fun n =>
        (htame n).continuous.continuousOn)).continuousAt hsn
    · intro T
      obtain ⟨v, _, hv0, h⟩ := htail T
      obtain ⟨C, hC, h0⟩ := (htame 0).growth T
      refine ⟨C + v 0, add_nonneg hC (hv0 0), fun t ht z => ?_⟩
      have := norm_le_norm_add_norm_sub' (Z t z) (W 0 t z)
      linarith [h 0 t ht z, h0 t ht z]
  exact ⟨Z, htameZ, hlim, fun T => let ⟨v, hv, _, h⟩ := htail T; ⟨v, hv, h⟩⟩

/-- **Global existence**: there is a tame solution of `Z' = B t Z_t z`, `Z_0 z = z`, for all
initial points and all times. -/
theorem exists_isTame_solution (hB : IsLipschitzField B Λ) :
    ∃ Z : ℝ → P → P, IsTame Z ∧ (∀ z, Z 0 z = z) ∧
      ∀ z t, HasDerivAt (fun s => Z s z) (B t (Z t) z) t := by
  set W : ℕ → ℝ → P → P := fun n => (picardStep B)^[n] fun _ => id with hW
  have hWs : ∀ n, W (n + 1) = picardStep B (W n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have htame : ∀ n, IsTame (W n) := by
    intro n
    induction n with
    | zero => exact isTame_const_id
    | succ n ih => rw [hWs]; exact hB.isTame_picardStep ih
  have hcauchy : ∀ T, ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧ ∀ n t, |t| ≤ T → ∀ z,
      ‖W (n + 1) t z - W n t z‖ ≤ u n * (1 + ‖z‖) := by
    intro T
    obtain ⟨α, hα, h⟩ := norm_picard_iterate_sub_le hB rfl hWs htame T
    refine ⟨fun n => α * |T| * ((Λ * |T|) ^ n / n !), ?_, fun n => ?_, fun n t ht z => ?_⟩
    · exact (Real.summable_pow_div_factorial _).mul_left _
    · have := hB.nonneg
      positivity
    · refine (h n t ht z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hΛ := hB.nonneg
      have htT : |t| ≤ |T| := ht.trans (le_abs_self T)
      have h1 : α * Λ ^ n * |t| ^ (n + 1) ≤ α * Λ ^ n * |T| ^ (n + 1) := by gcongr
      have h2 : (n ! : ℝ) ≤ (n + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      refine (div_le_div₀ (by positivity) h1 (by positivity) h2).trans_eq ?_
      change _ = α * |T| * ((Λ * |T|) ^ n / (n ! : ℝ))
      rw [mul_pow, pow_succ]
      ring
  obtain ⟨Z, htameZ, hlim, htail⟩ := exists_isTame_limit htame hcauchy
  refine ⟨Z, htameZ, fun z => ?_, fun z t => ?_⟩
  · have h : ∀ n, W n 0 z = z := by
      intro n
      cases n with
      | zero => rfl
      | succ n => simp [hWs, picardStep]
    exact tendsto_nhds_unique (hlim 0 z) (by simp only [h]; exact tendsto_const_nhds)
  -- the limit solves the integral equation
  have hint : ∀ t, Z t z = z + ∫ s in (0 : ℝ)..t, B s (Z s) z := by
    intro t
    obtain ⟨v, hv, h⟩ := htail |t|
    refine tendsto_nhds_unique ((hlim t z).comp (tendsto_add_atTop_nat 1)) ?_
    have : Tendsto (fun n => ∫ s in (0 : ℝ)..t, B s (W n s) z) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, B s (Z s) z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n => Λ * v n * (1 + ‖z‖) * |t - 0|) atTop (𝓝 0) := by
        simpa using ((hv.const_mul Λ).mul_const (1 + ‖z‖)).mul_const |t - 0|
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
      rw [← integral_sub ((hB.continuous_integrand (htame n) z).intervalIntegrable _ _)
        ((hB.continuous_integrand htameZ z).intervalIntegrable _ _)]
      refine norm_integral_le_of_norm_le_const fun s hs => ?_
      have hst : |s| ≤ |t| := by
        have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
        simpa using this
      refine hB.lipschitz s _ _ ((htame n).isLinearGrowthMap s) (htameZ.isLinearGrowthMap s) _
        (fun w => ?_) z
      rw [norm_sub_rev]
      exact h n s hst w
    refine (this.const_add z).congr fun n => ?_
    rw [Function.comp_apply, hWs]
    rfl
  have h :=
    ((hB.continuous_integrand htameZ z).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z
  exact h.congr_of_eventuallyEq (Eventually.of_forall hint)

end Existence

/-- The **flow of a time-dependent Lipschitz vector field** exists for all times. -/
theorem exists_isTame_flow [NormedSpace ℝ P] [CompleteSpace P] {b : ℝ → P → P}
    {K : ℝ≥0} (hb : Continuous fun p : ℝ × P => b p.1 p.2) (hK : ∀ t, LipschitzWith K (b t)) :
    ∃ Z : ℝ → P → P, IsTame Z ∧ (∀ z, Z 0 z = z) ∧
      ∀ z t, HasDerivAt (fun s => Z s z) (b t (Z t z)) t := by
  refine exists_isTame_solution (B := fun t Y z => b t (Y z)) (Λ := K)
    ⟨K.2, fun t Y Y' _ _ c h z => ?_, fun T => ?_, fun Z hZ => ?_⟩
  · refine ((hK t).norm_sub_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z) K.2
  · have h0 : Continuous fun t => b t 0 := hb.comp (continuous_id.prodMk continuous_const)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
      h0.continuousOn
    refine ⟨max M 0 + K, add_nonneg (le_max_right _ _) K.2, fun t ht z => ?_⟩
    have h1 : ‖b t 0‖ ≤ max M 0 := (hM t (abs_le.1 ht)).trans (le_max_left _ _)
    have h2 := (hK t).norm_sub_le z 0
    rw [sub_zero] at h2
    have h3 := norm_le_norm_add_norm_sub' (b t z) (b t 0)
    simp only [id_eq]
    nlinarith [mul_nonneg (le_max_right M 0) (norm_nonneg z), NNReal.coe_nonneg K]
  · exact hb.comp (continuous_fst.prodMk (hZ.continuous.comp continuous_id))

/-- An autonomous Lipschitz equation has a solution at all times from every initial value. -/
theorem exists_hasDerivAt_of_lipschitzWith [NormedSpace ℝ P] [CompleteSpace P] {b : P → P}
    {K : ℝ≥0} (hb : LipschitzWith K b) (y₀ : P) :
    ∃ y : ℝ → P, y 0 = y₀ ∧ ∀ t, HasDerivAt y (b (y t)) t := by
  obtain ⟨Z, _, h0, h⟩ := exists_isTame_flow (b := fun _ => b)
    (hb.continuous.comp continuous_snd) fun _ => hb
  exact ⟨fun t => Z t y₀, h0 y₀, h y₀⟩

end PhysicsMath.Mathematics
