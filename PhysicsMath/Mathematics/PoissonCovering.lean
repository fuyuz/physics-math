module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PhysicsMath.Mathematics.PoissonConfigurations

/-!
# Sets covered by the points of a Poisson process

Every point `a` of a Poisson process of finite intensity `ν` covers the set `{x | (a, x) ∈ C}`. The
probability that no point covers `x` is `e^{−ν {a | (a, x) ∈ C}}`; if this measure is the same `m`
for all `x` of a region, the mean covered fraction of the region is `1 − e^{−m}` (the Boolean model
of stochastic geometry). Pure mathematics; no physical assumption is used.

## Main results
- `poissonProcess_avoid`: the probability that no point lies in a set
- `integral_covered_fraction`: the mean covered fraction
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace PhysicsMath.Mathematics

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The probability that the Poisson process has no point in `B` is `e^{−ν B}`. -/
theorem poissonProcess_avoid (ν : Measure α) [IsFiniteMeasure ν] {B : Set α}
    (hB : MeasurableSet B) :
    poissonProcess ν {c | ∀ i, c.2 i ∉ B} = ENNReal.ofReal (Real.exp (-(ν B).toReal)) := by
  have hm : MeasurableSet {c : Configuration α | ∀ i, c.2 i ∉ B} := by
    refine MeasurableSpace.measurableSet_iInf.2 fun N => ?_
    change MeasurableSet {c : Fin N → α | ∀ i, c i ∉ B}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (hB.preimage (measurable_pi_apply i)).compl
  have h := lintegral_sum_embedding ν (k := 0) (G := fun _ => 1) measurable_const
    (T := fun _ => B) (hB.preimage measurable_snd)
  rw [← lintegral_indicator_one hm]
  simp only [one_mul, lintegral_const, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one] at h
  rw [← h]
  refine lintegral_congr fun c => ?_
  have hr : ∀ e : Fin 0 ↪ Fin c.1, ∀ i, i ∉ range e := fun e i ⟨j, _⟩ => j.elim0
  rw [Fintype.sum_unique]
  classical
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  exact ite_cond_congr (propext ⟨fun h i _ => h i, fun h i => h i (hr _ i)⟩)

variable {C : Set (α × β)}

/-- The points `x` covered by the configuration `c`. -/
def coveredSet (C : Set (α × β)) (c : Configuration α) : Set β := {x | ∃ i, (c.2 i, x) ∈ C}

theorem measurableSet_covered (hC : MeasurableSet C) (N : ℕ) :
    MeasurableSet {p : (Fin N → α) × β | ∃ i, (p.1 i, p.2) ∈ C} := by
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun i => hC.preimage
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

theorem measurableSet_coveredSet (hC : MeasurableSet C) (c : Configuration α) :
    MeasurableSet (coveredSet C c) :=
  (measurableSet_covered hC c.1).preimage (measurable_prodMk_left (x := c.2))

theorem measurableSet_covers (hC : MeasurableSet C) (x : β) :
    MeasurableSet {c : Configuration α | x ∈ coveredSet C c} :=
  MeasurableSpace.measurableSet_iInf.2 fun N =>
    (measurableSet_covered hC N).preimage (measurable_prodMk_right (y := x))

/-- The probability that the point `x` is covered. -/
theorem poissonProcess_covers (ν : Measure α) [IsFiniteMeasure ν] (hC : MeasurableSet C) (x : β) :
    poissonProcess ν {c | x ∈ coveredSet C c}
      = ENNReal.ofReal (1 - Real.exp (-(ν {a | (a, x) ∈ C}).toReal)) := by
  have hB : MeasurableSet {a : α | (a, x) ∈ C} := hC.preimage measurable_prodMk_right
  have h : {c : Configuration α | x ∈ coveredSet C c}
      = {c | ∀ i, c.2 i ∉ {a : α | (a, x) ∈ C}}ᶜ := by
    ext c
    simp [coveredSet]
  have hm : MeasurableSet {c : Configuration α | ∀ i, c.2 i ∉ {a : α | (a, x) ∈ C}} := by
    rw [← compl_compl {c : Configuration α | ∀ i, c.2 i ∉ {a : α | (a, x) ∈ C}}, ← h]
    exact (measurableSet_covers hC x).compl
  rw [h, prob_compl_eq_one_sub hm, poissonProcess_avoid ν hB,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]

/-- The mean of the covered volume of a region, if every point of the region is covered by the same
measure `m` of points. -/
theorem lintegral_measure_covered (ν : Measure α) [IsFiniteMeasure ν] (μ : Measure β)
    [SFinite μ] (hC : MeasurableSet C) {Λ : Set β} (hΛ : MeasurableSet Λ) {m : ℝ}
    (hm : ∀ x ∈ Λ, (ν {a | (a, x) ∈ C}).toReal = m) :
    ∫⁻ c, μ (Λ ∩ coveredSet C c) ∂poissonProcess ν
      = ENNReal.ofReal (1 - Real.exp (-m)) * μ Λ := by
  have hM : ∀ N, MeasurableSet {p : (Fin N → α) × β | p.2 ∈ Λ ∧ ∃ i, (p.1 i, p.2) ∈ C} :=
    fun N => (hΛ.preimage measurable_snd).inter (measurableSet_covered hC N)
  have hF : Measurable fun c : Configuration α => μ (Λ ∩ coveredSet C c) :=
    measurable_of_sigma fun N => measurable_measure_prodMk_left (ν := μ) (hM N)
  have hpoint : ∀ x, ∫⁻ c, {c | x ∈ coveredSet C c}.indicator 1 c ∂poissonProcess ν
      = poissonProcess ν {c | x ∈ coveredSet C c} := fun x =>
    lintegral_indicator_one (measurableSet_covers hC x)
  set w : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (N ! : ℝ≥0∞)⁻¹
    with hw
  set g : (N : ℕ) → β → ℝ≥0∞ := fun N x =>
    ∫⁻ c, {c : Fin N → α | ∃ i, (c i, x) ∈ C}.indicator 1 c ∂Measure.pi fun _ : Fin N => ν
    with hg
  have hind : ∀ N, Measurable fun p : (Fin N → α) × β =>
      {p : (Fin N → α) × β | ∃ i, (p.1 i, p.2) ∈ C}.indicator (1 : (Fin N → α) × β → ℝ≥0∞) p :=
    fun N => measurable_one.indicator (measurableSet_covered hC N)
  have hgm : ∀ N, Measurable (g N) := fun N => (hind N).lintegral_prod_left'
  have hswap : ∀ N, ∫⁻ c, μ (Λ ∩ coveredSet C ⟨N, c⟩) ∂(Measure.pi fun _ : Fin N => ν)
      = ∫⁻ x in Λ, g N x ∂μ := by
    intro N
    have h1 : ∀ c : Fin N → α, μ (Λ ∩ coveredSet C ⟨N, c⟩) = ∫⁻ x in Λ,
        {p : (Fin N → α) × β | ∃ i, (p.1 i, p.2) ∈ C}.indicator 1 (c, x) ∂μ := by
      intro c
      have hs := measurableSet_coveredSet hC ⟨N, c⟩
      rw [inter_comm, ← Measure.restrict_apply hs, ← lintegral_indicator_one hs]
      rfl
    simp_rw [h1]
    rw [lintegral_lintegral_swap (hind N).aemeasurable]
    rfl
  have hsum : ∀ x, poissonProcess ν {c | x ∈ coveredSet C c} = ∑' N, w N * g N x := by
    intro x
    rw [← hpoint x, lintegral_poissonProcess ν
      (measurable_one.indicator (measurableSet_covers hC x))]
    rfl
  rw [lintegral_poissonProcess ν hF]
  calc ∑' N, w N * ∫⁻ c, μ (Λ ∩ coveredSet C ⟨N, c⟩) ∂(Measure.pi fun _ : Fin N => ν)
      = ∑' N, ∫⁻ x in Λ, w N * g N x ∂μ := by
        refine tsum_congr fun N => ?_
        rw [hswap, lintegral_const_mul _ (hgm N)]
    _ = ∫⁻ x in Λ, ∑' N, w N * g N x ∂μ :=
        (lintegral_tsum fun N => ((hgm N).const_mul _).aemeasurable).symm
    _ = ∫⁻ _ in Λ, ENNReal.ofReal (1 - Real.exp (-m)) ∂μ := by
        refine setLIntegral_congr_fun hΛ fun x hx => ?_
        rw [← hsum, poissonProcess_covers ν hC, hm x hx]
    _ = ENNReal.ofReal (1 - Real.exp (-m)) * μ Λ := setLIntegral_const _ _

/-- **The mean covered fraction** of a region of positive finite measure is `1 − e^{−m}`. -/
theorem integral_covered_fraction (ν : Measure α) [IsFiniteMeasure ν] (μ : Measure β)
    [SFinite μ] (hC : MeasurableSet C) {Λ : Set β} (hΛ : MeasurableSet Λ) (h0 : μ Λ ≠ 0)
    (htop : μ Λ ≠ ∞) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ x ∈ Λ, (ν {a | (a, x) ∈ C}).toReal = m) :
    ∫ c, μ.real (Λ ∩ coveredSet C c) / μ.real Λ ∂poissonProcess ν = 1 - Real.exp (-m) := by
  have hF : Measurable fun c : Configuration α => μ (Λ ∩ coveredSet C c) :=
    measurable_of_sigma fun N => measurable_measure_prodMk_left (ν := μ)
      (s := {p : (Fin N → α) × β | p.2 ∈ Λ ∧ ∃ i, (p.1 i, p.2) ∈ C})
      ((hΛ.preimage measurable_snd).inter (measurableSet_covered hC N))
  have hexp : 0 ≤ 1 - Real.exp (-m) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hm0))
  unfold Measure.real
  rw [integral_div, integral_toReal hF.aemeasurable (.of_forall fun c =>
      (measure_mono inter_subset_left).trans_lt htop.lt_top),
    lintegral_measure_covered ν μ hC hΛ hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hexp,
    mul_div_cancel_right₀ _ (ENNReal.toReal_ne_zero.2 ⟨h0, htop⟩)]

end PhysicsMath.Mathematics
