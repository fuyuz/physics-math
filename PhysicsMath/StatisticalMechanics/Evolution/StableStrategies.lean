module

public import PhysicsMath.Mathematics.StrictMaximumStability
public import PhysicsMath.StatisticalMechanics.Evolution.Replicator

/-!
# Evolutionarily stable states

A state `p` of the population is **evolutionarily stable** if it does better against every state
`x ≠ p` near it than `x` does against itself: `∑ p i f i x > ∑ x i f i x`. Then `p` is
asymptotically stable for the replicator equation (Taylor and Jonker): the relative entropy
`∑ p i log (p i/x i)` decreases.

**Hawks and doves**: a resource of value `V` and fights that cost `C > V`. The stable fraction of
hawks is `V/C`. **Rock, paper, scissors** with zero sum: `x₀ x₁ x₂` is constant, so no strategy
wins.

## Physical assumptions
Those of `Replicator.lean`. The payoffs of the two games are inputs.

## Main definitions
- `IsEvolutionarilyStable f p`
- `hawkDovePayoff V C`, `rockPaperScissorsPayoff`

## Main results
- `hasDerivWithinAt_relativeEntropy`
- `IsEvolutionarilyStable.asymptotically_stable`: **Taylor and Jonker**
- `isEvolutionarilyStable_hawkDove`
- `rockPaperScissors_product_constant`, `rockPaperScissors_bounded_away`

## References
- P. D. Taylor, L. B. Jonker, *Evolutionary stable strategies and game dynamics*, Math. Biosci.
  **40**, 145 (1978), doi 10.1016/0025-5564(78)90077-9
-/

@[expose] public section

open Set Real Filter Metric
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.Evolution

open Canonical Mathematics

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ι → ℝ} {x : ℝ → ι → ℝ} {p : ι → ℝ}

/-- **An evolutionarily stable state**: a distribution that does better against every other state
near it than that state does against itself. -/
structure IsEvolutionarilyStable (f : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) : Prop where
  /-- It is a state of the population. -/
  isDistribution : IsDistribution p
  /-- No state near it does as well against itself. -/
  stable : ∀ᶠ y in 𝓝[{y | IsDistribution y}] p, y ≠ p → meanFitness f y < ∑ i, p i * f y i

/-- The distributions on finitely many types form a compact set. -/
private theorem isCompact_setOf_isDistribution : IsCompact {y : ι → ℝ | IsDistribution y} := by
  have h : {y : ι → ℝ | IsDistribution y} = (⋂ i, {y | 0 ≤ y i}) ∩ {y | ∑ i, y i = 1} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => ⟨h.1, h.2⟩⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun y hy i _ => ⟨hy.nonneg i, ?_⟩
  · rw [h]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · rw [← hy.sum_eq_one]
    exact Finset.single_le_sum (fun j _ => hy.nonneg j) (Finset.mem_univ i)

/-- **The relative entropy** `∑ p i log (p i/x i)` changes at the rate `⟨f⟩ - p·f`. -/
theorem hasDerivWithinAt_relativeEntropy (h : SolvesReplicator f x) (hp : IsDistribution p)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, p i ≠ 0 → x t i ≠ 0) :
    HasDerivWithinAt (fun u => ∑ i, p i * log (p i / x u i))
      (meanFitness f (x t) - ∑ i, p i * f (x t) i) (Ici 0) t := by
  classical
  have e : meanFitness f (x t) - ∑ i, p i * f (x t) i
      = ∑ i, -(p i * (f (x t) i - meanFitness f (x t))) := by
    rw [Finset.sum_neg_distrib]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul, neg_sub]
  rw [e]
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  by_cases hpi : p i = 0
  · simp only [hpi, zero_mul, neg_zero]
    exact hasDerivWithinAt_const _ _ _
  have hxi := hx i hpi
  have hd := (((hasDerivWithinAt_const t (Ici 0) (p i)).fun_div (h.component ht i) hxi).log
    (div_ne_zero hpi hxi)).const_mul (p i)
  refine hd.congr_deriv ?_
  field_simp
  ring

/-- `∏ y i ^ p i ≤ ∏ p i ^ p i` in the form of logarithms: `∑ p i log y i < ∑ p i log p i` for
two different distributions, if `y` is positive where `p` is. -/
private theorem sum_mul_log_lt (hp : IsDistribution p) {y : ι → ℝ} (hy : IsDistribution y)
    (hsupp : ∀ i, p i ≠ 0 → 0 < y i) (hne : y ≠ p) :
    ∑ i, p i * log (y i) < ∑ i, p i * log (p i) := by
  classical
  have hterm : ∀ i, p i * log (y i) - p i * log (p i) ≤ (if p i = 0 then 0 else y i) - p i := by
    intro i
    split_ifs with h
    · simp [h]
    have hpi := lt_of_le_of_ne (hp.nonneg i) (Ne.symm h)
    have h1 := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (hsupp i h) hpi)) hpi.le
    rw [log_div (hsupp i h).ne' h, mul_sub, mul_sub, mul_div_cancel₀ _ h, mul_one] at h1
    exact h1
  have hsum : ∑ i, ((if p i = 0 then 0 else y i) - p i) ≤ 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, sub_nonpos, ← hy.sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    exacts [hy.nonneg i, le_rfl]
  rw [← sub_neg, ← Finset.sum_sub_distrib]
  by_cases hall : ∀ i, p i ≠ 0 → y i = p i
  · -- then `y` has mass outside the support of `p`
    refine absurd (funext fun i => ?_) hne
    by_cases hpi : p i = 0
    swap
    · exact hall i hpi
    have h1 : ∑ i, (y i - p i) = 0 := by
      rw [Finset.sum_sub_distrib, hy.sum_eq_one, hp.sum_eq_one, sub_self]
    have h2 : ∀ j ∈ Finset.univ, 0 ≤ y j - p j := fun j _ => by
      by_cases hpj : p j = 0
      · rw [hpj, sub_zero]
        exact hy.nonneg j
      · rw [hall j hpj, sub_self]
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h1 i (Finset.mem_univ i)
    linarith
  push Not at hall
  obtain ⟨j, hj, hyj⟩ := hall
  refine (Finset.sum_lt_sum (fun i _ => hterm i) ⟨j, Finset.mem_univ j, ?_⟩).trans_le hsum
  have hpj := lt_of_le_of_ne (hp.nonneg j) (Ne.symm hj)
  have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hsupp j hj) hpj)
    (by rw [Ne, div_eq_one_iff_eq hj]; exact hyj)) hpj
  rw [log_div (hsupp j hj).ne' hj, mul_sub, mul_sub, mul_div_cancel₀ _ hj, mul_one] at h1
  rw [ite_eq_right hj]
  exact h1

/-- **Taylor and Jonker**: an evolutionarily stable state is asymptotically stable. Every solution
of the replicator equation that starts close to it stays close and tends to it. -/
theorem IsEvolutionarilyStable.asymptotically_stable (hf : Continuous f)
    (h : IsEvolutionarilyStable f p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ → ι → ℝ, SolvesReplicator f x → IsDistribution (x 0) → dist (x 0) p < δ →
      (∀ t, 0 ≤ t → dist (x t) p < ε) ∧ Tendsto x atTop (𝓝 p) := by
  have hp := h.isDistribution
  set S : Set (ι → ℝ) := {y | IsDistribution y} with hS
  -- a ball in which `p` is better and the types of `p` are present
  obtain ⟨η, hη, hball⟩ : ∃ η > 0, ∀ y ∈ S, dist y p ≤ η →
      (y ≠ p → meanFitness f y < ∑ i, p i * f y i) ∧ ∀ i, p i ≠ 0 → 0 < y i := by
    have h1 : ∀ᶠ y in 𝓝 p, ∀ i, p i ≠ 0 → 0 < y i := by
      refine eventually_all.2 fun i => ?_
      by_cases hpi : p i = 0
      · exact Eventually.of_forall fun _ h => absurd hpi h
      exact (((continuous_apply i).tendsto p).eventually_const_lt
        (lt_of_le_of_ne (hp.nonneg i) (Ne.symm hpi))).mono fun _ hy _ => hy
    have h2 := (eventually_nhdsWithin_iff.1 h.stable).and h1
    obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨η / 2, half_pos hη, fun y hy hd => ?_⟩
    have h3 := hsub (lt_of_le_of_lt hd (half_lt_self hη))
    exact ⟨h3.1 hy, h3.2⟩
  set G : (ι → ℝ) → ℝ := fun y => ∏ i, y i ^ p i with hG
  set D : (ι → ℝ) → ℝ := fun y => G y * (∑ i, p i * f y i - meanFitness f y) with hD
  have hGc : Continuous G := continuous_finsetProd _ fun i _ =>
    (continuous_apply i).rpow_const fun _ => Or.inr (hp.nonneg i)
  have hfi : ∀ i, Continuous fun y => f y i := fun i => (continuous_apply i).comp hf
  have hDc : Continuous D := hGc.mul
    ((continuous_finsetSum _ fun i _ => continuous_const.mul (hfi i)).sub
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (hfi i)))
  -- where the types of `p` are present, `G` is the exponential of the weighted logarithms
  have hGexp : ∀ y : ι → ℝ, (∀ i, p i ≠ 0 → 0 < y i) → G y = exp (∑ i, p i * log (y i)) := by
    intro y hy
    rw [exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    rw [rpow_def_of_pos (hy i hpi), mul_comm]
  have hGpos : ∀ y : ι → ℝ, (∀ i, p i ≠ 0 → 0 < y i) → 0 < G y := fun y hy => by
    rw [hGexp y hy]
    exact exp_pos _
  have hsuppp : ∀ i, p i ≠ 0 → 0 < p i := fun i hi => lt_of_le_of_ne (hp.nonneg i) (Ne.symm hi)
  have hmax : ∀ y ∈ S, dist y p ≤ min η ε → y ≠ p → G y < G p := by
    intro y hy hd hne
    have hs := (hball y hy (hd.trans (min_le_left _ _))).2
    rw [hGexp y hs, hGexp p hsuppp, exp_lt_exp]
    exact sum_mul_log_lt hp hy hs hne
  have hD0 : ∀ y ∈ S, dist y p ≤ min η ε → 0 ≤ D y := by
    intro y hy hd
    have hb := hball y hy (hd.trans (min_le_left _ _))
    refine mul_nonneg (hGpos y hb.2).le (sub_nonneg.2 ?_)
    rcases eq_or_ne y p with rfl | hne
    · exact le_rfl
    · exact (hb.1 hne).le
  have hDpos : ∀ y ∈ S, dist y p ≤ min η ε → y ≠ p → 0 < D y := by
    intro y hy hd hne
    have hb := hball y hy (hd.trans (min_le_left _ _))
    exact mul_pos (hGpos y hb.2) (sub_pos.2 (hb.1 hne))
  obtain ⟨δ, hδ, hstab⟩ := exists_forall_tendsto_of_strict_maximum isCompact_setOf_isDistribution
    hp hGc.continuousOn hDc.continuousOn (lt_min hη hε) hmax hD0 hDpos
  refine ⟨min δ (min η ε), lt_min hδ (lt_min hη hε), fun x hx h0 hd => ?_⟩
  have hxS : ∀ t, 0 ≤ t → x t ∈ S := fun t ht => by
    classical
    exact hx.isDistribution hf h0 ht
  -- the types of `p` are present at all times
  have hsupp : ∀ t, 0 ≤ t → ∀ i, p i ≠ 0 → 0 < x t i := fun t ht i hi => by
    classical
    refine (hx.pos_iff hf i ht).2 ((hball _ (hxS 0 le_rfl) ?_).2 i hi)
    exact (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => G (x u)) (D (x t)) (Ici 0) t := by
    intro t ht
    have hent := hasDerivWithinAt_relativeEntropy hx hp ht fun i hi => (hsupp t ht i hi).ne'
    have hval : ∀ u, 0 ≤ u → G (x u)
        = exp (∑ i, p i * log (p i) - ∑ i, p i * log (p i / x u i)) := fun u hu => by
      rw [hGexp _ (hsupp u hu), ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      rw [log_div hpi (hsupp u hu i hpi).ne']
      ring
    refine ((hent.const_sub (∑ i, p i * log (p i))).exp.congr (fun u hu => hval u hu)
      (hval t ht)).congr_deriv ?_
    rw [← hval t ht, neg_sub]
  obtain ⟨hstay, hlim⟩ := hstab x hx.continuousOn hxS hderiv (hd.trans_le (min_le_left _ _))
  exact ⟨fun t ht => (hstay t ht).trans_le (min_le_right _ _), hlim⟩

/-! ### Hawks and doves -/

/-- The payoffs of hawks (`0`) and doves (`1`): a resource of value `V`, a fight costs `C`. -/
noncomputable def hawkDovePayoff (V C : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![(V - C) / 2, V], ![0, V / 2]]

/-- **The fraction `V/C` of hawks is evolutionarily stable** if a fight costs more than the
resource is worth. -/
theorem isEvolutionarilyStable_hawkDove {V C : ℝ} (hV : 0 ≤ V) (hC : V ≤ C) (hC0 : 0 < C) :
    IsEvolutionarilyStable (linearFitness (hawkDovePayoff V C)) ![V / C, 1 - V / C] := by
  have h1 : V / C ≤ 1 := (div_le_one hC0).2 hC
  refine ⟨⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩, ?_⟩
  · fin_cases i
    exacts [div_nonneg hV hC0.le, sub_nonneg.2 h1]
  refine eventually_nhdsWithin_of_forall fun y hy hne => ?_
  have hs : y 1 = 1 - y 0 := by
    have := hy.sum_eq_one
    rw [Fin.sum_univ_two] at this
    linarith
  have h0 : y 0 ≠ V / C := fun h => hne <| by
    funext i
    fin_cases i
    · simpa using h
    · simp [hs, h]
  have e : ∑ i, ![V / C, 1 - V / C] i * linearFitness (hawkDovePayoff V C) y i
      - meanFitness (linearFitness (hawkDovePayoff V C)) y = C / 2 * (y 0 - V / C) ^ 2 := by
    simp only [meanFitness, linearFitness, hawkDovePayoff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hs]
    field_simp
    ring
  rw [← sub_pos, e]
  exact mul_pos (half_pos hC0) (sq_pos_of_ne_zero (sub_ne_zero.2 h0))

/-! ### Rock, paper, scissors -/

/-- The payoffs of rock, paper and scissors: `1` for a win, `-1` for a loss. -/
def rockPaperScissorsPayoff : Fin 3 → Fin 3 → ℝ := ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]

/-- **No strategy wins**: the product `x₀ x₁ x₂` is constant. -/
theorem rockPaperScissors_product_constant {x : ℝ → Fin 3 → ℝ}
    (h : SolvesReplicator (linearFitness rockPaperScissorsPayoff) x) {t : ℝ} (ht : 0 ≤ t) :
    x t 0 * x t 1 * x t 2 = x 0 0 * x 0 1 * x 0 2 := by
  have hd : ∀ u ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u => x u 0 * x u 1 * x u 2) 0 (Ici 0) u := fun u hu => by
    refine (((h.component hu 0).mul (h.component hu 1)).mul (h.component hu 2)).congr_deriv ?_
    simp [meanFitness, linearFitness, rockPaperScissorsPayoff, Fin.sum_univ_three]
    ring
  exact eq_of_hasDerivWithinAt_eq_zero (convex_Ici 0) hd ht self_mem_Ici

/-- If all three strategies are present at the start, each keeps at least the fraction
`x₀ x₁ x₂` of the start: none dies out. -/
theorem rockPaperScissors_bounded_away {x : ℝ → Fin 3 → ℝ}
    (h : SolvesReplicator (linearFitness rockPaperScissorsPayoff) x) (h0 : IsDistribution (x 0))
    {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) : x 0 0 * x 0 1 * x 0 2 ≤ x t i := by
  have hd := h.isDistribution (contDiff_linearFitness _).continuous h0 ht
  have hle : ∀ j, x t j ≤ 1 := fun j => by
    rw [← hd.sum_eq_one]
    exact Finset.single_le_sum (fun k _ => hd.nonneg k) (Finset.mem_univ j)
  have hn := hd.nonneg
  have h2 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → b ≤ 1 → c ≤ 1 → a * b * c ≤ a :=
    fun a b c ha hb hc hb1 hc1 =>
      (mul_le_of_le_one_right (mul_nonneg ha hb) hc1).trans (mul_le_of_le_one_right ha hb1)
  rw [← rockPaperScissors_product_constant h ht]
  fin_cases i
  · exact h2 _ _ _ (hn 0) (hn 1) (hn 2) (hle 1) (hle 2)
  · have := h2 _ _ _ (hn 1) (hn 0) (hn 2) (hle 0) (hle 2)
    rwa [mul_comm (x t 1)] at this
  · have := h2 _ _ _ (hn 2) (hn 0) (hn 1) (hle 0) (hle 1)
    rwa [mul_rotate] at this

end PhysicsMath.StatisticalMechanics.Evolution
