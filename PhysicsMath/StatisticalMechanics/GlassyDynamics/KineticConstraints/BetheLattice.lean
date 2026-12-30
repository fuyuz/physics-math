module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.BernoulliSets

/-!
# Facilitated spins on a tree: the frozen fraction jumps

Every site of a rooted tree has `k` children; the sites are the words in `Fin k`, the children of
`w` are `w ++ [a]`. Sites are filled independently with the probability `p`. With a filled boundary
at the depth `n`, the root is **frozen in relation to its subtree** if it is filled and fewer than
`f` of its children are not frozen in this sense (`frozenEvent`; that this is the frozen core of the
finite tree is proved in `TreeFreezing.lean`). Its probability obeys

  `B_{n+1} = p ∑_{i<f} C(k,i) B_n^{k-i} (1 - B_n)^i`, `B_0 = 1`,

and decreases to the largest solution `B` of `B = p h(B)` in `[0, 1]`.

For `k = 3`, `f = 2`: `B = 0` for `p < 8/9` and `B = (3 + √(9 - 8/p))/4` for `p ≥ 8/9`. **The frozen
fraction jumps from `0` to `3/4`**, with a square root singularity above the jump, although the
equilibrium measure is a product measure and has no transition. For every `2 ≤ f ≤ k - 1` there is
`p_c ∈ (0, 1)` with a jump.

This is a model on a tree; on finite-dimensional lattices such jumps need not survive.

## Physical assumptions (inputs that describe the system)
Independent sites, filled with the probability `p` (the equilibrium of the spins), and the
constraint of `FrozenCore.lean`.

## Main definitions
- `frozenEvent`, `frozenProbability`, `frozenFraction`

## Main results
- `frozenProbability_succ`: the recursion
- `tendsto_frozenProbability`, `isGreatest_frozenFraction`
- `frozenFraction_three_two`, `tendsto_frozenFraction_sqrt`
- `exists_jump_frozenFraction`

## References
- J. Chalupa, P. L. Leath, G. R. Reich, *Bootstrap percolation on a Bethe lattice*,
  J. Phys. C **12**, L31 (1979)
- M. Sellitto, G. Biroli, C. Toninelli, *Facilitated spin models on Bethe lattice: Bootstrap
  percolation, mode-coupling transition and glassy dynamics*, Europhys. Lett. **69**, 496 (2005)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter unitInterval
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {k f n : ℕ} {p : I}

/-- The event that the root is frozen in relation to its subtree of depth `n` with a filled
boundary; `s` is the set of filled sites. -/
def frozenEvent (k f : ℕ) : ℕ → Set (Set (List (Fin k)))
  | 0 => univ
  | n + 1 => {s | [] ∈ s ∧ {a : Fin k | (List.cons a) ⁻¹' s ∉ frozenEvent k f n}.ncard < f}

/-- The probability `B_n` of this event. -/
noncomputable def frozenProbability (k f n : ℕ) (p : I) : ℝ :=
  setBer((univ : Set (List (Fin k))), p).real (frozenEvent k f n)

/-- `h(x) = ∑_{i<f} C(k,i) x^{k-i} (1-x)^i`: the probability that fewer than `f` of `k`
independent children, each frozen with the probability `x`, are not frozen. -/
def freezingPolynomial (k f : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range f, k.choose i * x ^ (k - i) * (1 - x) ^ i

theorem measurableSet_frozenEvent (k f n : ℕ) : MeasurableSet (frozenEvent k f n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have hm : Measurable fun s : Set (List (Fin k)) =>
        {a : Fin k | (List.cons a) ⁻¹' s ∉ frozenEvent k f n} := by
      refine measurable_set_iff.2 fun a => ?_
      have h : Measurable fun s : Set (List (Fin k)) => (List.cons a) ⁻¹' s :=
        measurable_set_iff.2 fun u => measurable_set_mem (a :: u)
      exact measurableSet_setOfPred.1 (h ih.compl)
    exact (measurableSet_setOf_mem []).inter
      (hm (MeasurableSet.of_discrete (s := {t : Set (Fin k) | t.ncard < f})))

/-- The probability that fewer than `f` of `k` independent sites are empty. -/
theorem setBernoulli_real_ncard_compl_lt (hf : f ≤ k + 1) (x : I) :
    setBer((univ : Set (Fin k)), x).real {t | tᶜ.ncard < f} = freezingPolynomial k f x := by
  have hcompl : ∀ t : Set (Fin k), tᶜ.ncard + t.ncard = k := fun t => by
    rw [add_comm, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have e : {t : Set (Fin k) | tᶜ.ncard < f}
      = ncard ⁻¹' ((Finset.range f).image (k - ·) : Set ℕ) := by
    ext t
    have := hcompl t
    simp only [mem_ofPred_eq, mem_preimage, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio]
    exact ⟨fun h => ⟨_, h, by omega⟩, fun ⟨i, hi, h⟩ => by omega⟩
  rw [e, ← map_measureReal_apply (by fun_prop) (Finset.measurableSet _),
    ← sum_measureReal_singleton, Finset.sum_image fun a ha b hb h => by
      simp only [Finset.coe_range, mem_Iio] at ha hb h
      omega]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by
    rw [Finset.mem_range] at hi
    omega
  rw [map_ncard_setBernoulli_real_singleton finite_univ, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.choose_symm hik, Nat.sub_sub_self hik]

/-- `h` does not decrease on `[0, 1]`. -/
theorem monotoneOn_freezingPolynomial (hf : f ≤ k + 1) :
    MonotoneOn (freezingPolynomial k f) (Icc 0 1) := by
  intro x hx y hy hxy
  have hup : IsUpperSet {t : Set (Fin k) | tᶜ.ncard < f} := fun s t hst h =>
    (ncard_le_ncard (compl_subset_compl.2 hst)).trans_lt h
  have h := setBernoulli_mono (u := (univ : Set (Fin k))) (p := ⟨x, hx⟩) (q := ⟨y, hy⟩)
    MeasurableSet.of_discrete hup Subset.rfl hxy
  rwa [setBernoulli_real_ncard_compl_lt hf, setBernoulli_real_ncard_compl_lt hf] at h

theorem freezingPolynomial_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ freezingPolynomial k f x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.2 hx.2) _)

@[fun_prop]
theorem continuous_freezingPolynomial : Continuous (freezingPolynomial k f) := by
  unfold freezingPolynomial
  fun_prop

/-- The sites filled at the root and the statuses of the children are independent, and the
statuses of the children are again independent. -/
theorem setBernoulli_real_root_and_children (n : ℕ) (p : I) (Q : Set (Set (Fin k))) :
    setBer((univ : Set (List (Fin k))), p).real
        {s | [] ∈ s ∧ {a : Fin k | (List.cons a) ⁻¹' s ∈ frozenEvent k f n} ∈ Q}
      = p * setBer((univ : Set (Fin k)),
          ⟨frozenProbability k f n p, measureReal_nonneg, measureReal_le_one⟩).real Q := by
  set μ := setBer((univ : Set (List (Fin k))), p) with hμ
  set X := frozenEvent k f n with hX
  have hXm : MeasurableSet X := measurableSet_frozenEvent k f n
  set child : Set (List (Fin k)) → Set (Fin k) := fun s => {a | (List.cons a) ⁻¹' s ∈ X}
    with hchild
  have hsub : ∀ a : Fin k, Measurable fun s : Set (List (Fin k)) => (List.cons a) ⁻¹' s :=
    fun a => measurable_set_iff.2 fun u => measurable_set_mem (a :: u)
  have hm : Measurable child := measurable_set_iff.2 fun a =>
    measurableSet_setOfPred.1 (hsub a hXm)
  have hlaw : μ.map child = setBer((univ : Set (Fin k)),
      ⟨frozenProbability k f n p, measureReal_nonneg, measureReal_le_one⟩) := by
    have : IsProbabilityMeasure (μ.map child) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_singleton fun t => ?_
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ← measureReal_def, ← measureReal_def, map_measureReal_apply hm (measurableSet_singleton t),
      setBernoulli_real_singleton _ (subset_univ t) finite_univ]
    classical
    set A : Fin k → Set (Set (List (Fin k))) :=
      fun a => (fun s => (List.cons a) ⁻¹' s) ⁻¹' (if a ∈ t then X else Xᶜ) with hA
    have e : child ⁻¹' {t} = ⋂ a ∈ (Finset.univ : Finset (Fin k)), A a := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, Finset.mem_univ, iInter_true, mem_iInter, hA,
        Set.ext_iff, hchild, mem_ofPred_eq]
      refine forall_congr' fun a => ?_
      split_ifs with h
      · exact iff_true_right h
      · exact iff_false_right h
    have hprob : ∀ a, μ.real (A a)
        = if a ∈ t then frozenProbability k f n p else 1 - frozenProbability k f n p := by
      intro a
      have hmap : ∀ Y, MeasurableSet Y → μ.real ((fun s => (List.cons a) ⁻¹' s) ⁻¹' Y)
          = μ.real Y := fun Y hY => by
        rw [← map_measureReal_apply (hsub a) hY, hμ,
          setBernoulli_map_preimage List.cons_injective, preimage_univ]
      simp only [hA]
      split_ifs
      · exact hmap X hXm
      · rw [hmap _ hXm.compl, probReal_compl_eq_one_sub hXm]
        rfl
    rw [e]
    refine (setBernoulli_real_biInter (u := univ) (p := p) (E := fun a => range (List.cons a))
      (A := A) Finset.univ (fun a _ => hsub a (by split_ifs <;> [exact hXm; exact hXm.compl]))
      (fun a _ => determinedBy_preimage_preimage _ _) (fun a _ b _ hab => ?_)).trans ?_
    · refine disjoint_left.2 fun u ⟨v, hv⟩ ⟨w, hw⟩ => hab ?_
      exact (List.cons_eq_cons.1 (hv.trans hw.symm)).1
    · refine (Finset.prod_congr rfl fun a _ => hprob a).trans ?_
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      · rw [ncard_eq_toFinset_card']
        congr 1
        ext a
        simp
      · rw [ncard_eq_toFinset_card']
        congr 1
        ext a
        simp
  have hind : μ.real ({s | [] ∈ s} ∩ child ⁻¹' Q) = μ.real {s | [] ∈ s} * μ.real (child ⁻¹' Q) := by
    refine setBernoulli_real_inter_of_disjoint (E := {[]})
      (F := ⋃ a : Fin k, range (List.cons a)) (measurableSet_setOf_mem _)
      (hm MeasurableSet.of_discrete) (determinedBy_setOf_mem _) (fun s t h => ?_)
      (disjoint_singleton_left.2 fun h => ?_)
    · have : child s = child t := by
        ext a
        have e : (List.cons a) ⁻¹' s = (List.cons a) ⁻¹' t := by
          ext u
          have hu : a :: u ∈ ⋃ a : Fin k, range (List.cons a) := mem_iUnion.2 ⟨a, u, rfl⟩
          simpa only [mem_preimage, mem_inter_iff, hu, and_true] using Set.ext_iff.1 h (a :: u)
        simp only [hchild, mem_ofPred_eq, e]
      simp only [mem_preimage, this]
    · obtain ⟨a, u, hu⟩ := mem_iUnion.1 h
      exact List.cons_ne_nil a u hu
  have h1 : μ.real {s | [] ∈ s} = p := setBernoulli_real_setOf_mem (mem_univ _) p
  rw [← hlaw, map_measureReal_apply hm MeasurableSet.of_discrete, ← h1]
  exact hind

theorem frozenProbability_zero : frozenProbability k f 0 p = 1 := by
  simp [frozenProbability, frozenEvent]

/-- **The recursion** `B_{n+1} = p h(B_n)`. -/
theorem frozenProbability_succ (hf : f ≤ k + 1) (n : ℕ) (p : I) :
    frozenProbability k f (n + 1) p = p * freezingPolynomial k f (frozenProbability k f n p) := by
  have e : frozenEvent k f (n + 1) = {s | [] ∈ s ∧
      {a : Fin k | (List.cons a) ⁻¹' s ∈ frozenEvent k f n} ∈ {t | tᶜ.ncard < f}} := rfl
  rw [frozenProbability, e, setBernoulli_real_root_and_children,
    setBernoulli_real_ncard_compl_lt hf]

theorem frozenProbability_mem_Icc : frozenProbability k f n p ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem frozenEvent_succ_subset (k f n : ℕ) : frozenEvent k f (n + 1) ⊆ frozenEvent k f n := by
  induction n with
  | zero => exact subset_univ _
  | succ n ih =>
    refine fun s hs => ⟨hs.1, lt_of_le_of_lt (ncard_le_ncard
      (t := {a : Fin k | (List.cons a) ⁻¹' s ∉ frozenEvent k f (n + 1)}) ?_ (toFinite _)) hs.2⟩
    exact fun a ha h => ha (ih h)

theorem antitone_frozenEvent (k f : ℕ) : Antitone (frozenEvent k f) :=
  antitone_nat_of_succ_le (frozenEvent_succ_subset k f)

theorem antitone_frozenProbability (k f : ℕ) (p : I) :
    Antitone fun n => frozenProbability k f n p :=
  fun _ _ h => measureReal_mono (antitone_frozenEvent k f h)

/-- **The frozen fraction**: the probability that the root is frozen whatever the depth of the
boundary. -/
noncomputable def frozenFraction (k f : ℕ) (p : I) : ℝ := ⨅ n, frozenProbability k f n p

private theorem bddBelow_frozenProbability :
    BddBelow (range fun n => frozenProbability k f n p) :=
  ⟨0, forall_mem_range.2 fun _ => measureReal_nonneg⟩

theorem tendsto_frozenProbability (k f : ℕ) (p : I) :
    Tendsto (fun n => frozenProbability k f n p) atTop (𝓝 (frozenFraction k f p)) :=
  tendsto_atTop_ciInf (antitone_frozenProbability k f p) bddBelow_frozenProbability

theorem frozenFraction_le (n : ℕ) : frozenFraction k f p ≤ frozenProbability k f n p :=
  ciInf_le bddBelow_frozenProbability n

theorem frozenFraction_mem_Icc : frozenFraction k f p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_ciInf fun _ => measureReal_nonneg,
    (frozenFraction_le 0).trans frozenProbability_zero.le⟩

/-- A value with `x ≤ p h(x)` stays below all `B_n`. -/
private theorem le_frozenFraction (hf : f ≤ k + 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : x ≤ p * freezingPolynomial k f x) : x ≤ frozenFraction k f p := by
  refine le_ciInf fun n => ?_
  induction n with
  | zero => exact hx.2.trans frozenProbability_zero.ge
  | succ n ih =>
    rw [frozenProbability_succ hf]
    exact h.trans (mul_le_mul_of_nonneg_left
      (monotoneOn_freezingPolynomial hf hx frozenProbability_mem_Icc ih) p.2.1)

/-- **The frozen fraction is the largest solution** of `B = p h(B)` in `[0, 1]`. -/
theorem isGreatest_frozenFraction (hf : f ≤ k + 1) (p : I) :
    IsGreatest {x | x ∈ Icc (0 : ℝ) 1 ∧ x = p * freezingPolynomial k f x}
      (frozenFraction k f p) := by
  refine ⟨⟨frozenFraction_mem_Icc, ?_⟩, fun x hx => le_frozenFraction hf hx.1 hx.2.le⟩
  refine tendsto_nhds_unique
    ((tendsto_frozenProbability k f p).comp (tendsto_add_atTop_nat 1)) ?_
  refine (((continuous_freezingPolynomial.tendsto _).comp
    (tendsto_frozenProbability k f p)).const_mul (p : ℝ)).congr fun n => ?_
  exact (frozenProbability_succ hf n p).symm

/-- The frozen fraction is the probability that the root is frozen for every depth. -/
theorem measureReal_iInter_frozenEvent (k f : ℕ) (p : I) :
    setBer((univ : Set (List (Fin k))), p).real (⋂ n, frozenEvent k f n)
      = frozenFraction k f p := by
  have h := tendsto_measure_iInter_atTop (μ := setBer((univ : Set (List (Fin k))), p))
    (fun n => (measurableSet_frozenEvent k f n).nullMeasurableSet)
    (antitone_frozenEvent k f) ⟨0, measure_ne_top _ _⟩
  exact tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h)
    (tendsto_frozenProbability k f p)

/-! ### Three children, two empty neighbours needed -/

theorem freezingPolynomial_three_two (x : ℝ) :
    freezingPolynomial 3 2 x = 3 * x ^ 2 - 2 * x ^ 3 := by
  simp [freezingPolynomial, Finset.sum_range_succ]
  ring

/-- **The frozen fraction jumps at `p = 8/9` from `0` to `3/4`.** -/
theorem frozenFraction_three_two (p : I) :
    frozenFraction 3 2 p = if (p : ℝ) < 8 / 9 then 0 else (3 + √(9 - 8 / p)) / 4 := by
  refine (isGreatest_frozenFraction (by omega) p).unique ?_
  simp only [freezingPolynomial_three_two]
  have hroot : ∀ x : ℝ, 0 < x → x = p * (3 * x ^ 2 - 2 * x ^ 3) →
      0 < (p : ℝ) ∧ (4 * x - 3) ^ 2 = 9 - 8 / p := by
    intro x hx0 h
    have hp0 : 0 < (p : ℝ) := p.2.1.lt_of_ne fun h0 => by
      rw [← h0, zero_mul] at h
      exact hx0.ne' h
    refine ⟨hp0, ?_⟩
    have h1 : p * (3 * x - 2 * x ^ 2) = 1 := by
      refine mul_right_cancel₀ hx0.ne' ?_
      linear_combination -1 * h
    field_simp
    linear_combination (-8 : ℝ) * h1
  split_ifs with h
  · refine ⟨⟨left_mem_Icc.2 zero_le_one, by ring⟩, fun x ⟨hx, hfix⟩ => ?_⟩
    by_contra hx0
    obtain ⟨hp0, hsq⟩ := hroot x (not_le.1 hx0) hfix
    have : 9 - 8 / (p : ℝ) < 0 := by
      rw [sub_neg, lt_div_iff₀ hp0]
      linarith
    linarith [sq_nonneg (4 * x - 3)]
  · rw [not_lt] at h
    have hp0 : 0 < (p : ℝ) := by linarith
    have hd : 0 ≤ 9 - 8 / (p : ℝ) := by
      rw [sub_nonneg, div_le_iff₀ hp0]
      linarith
    have hs := Real.sq_sqrt hd
    set w := √(9 - 8 / (p : ℝ)) with hw
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw1 : w ≤ 1 := by
      have h1 : 8 ≤ 8 / (p : ℝ) := by
        rw [le_div_iff₀ hp0]
        linarith [p.2.2]
      exact Real.sqrt_le_one.2 (by linarith)
    refine ⟨⟨⟨by linarith, by linarith⟩, ?_⟩, fun x ⟨hx, hfix⟩ => ?_⟩
    · have h1 : (p : ℝ) * (9 - w ^ 2) = 8 := by
        rw [hs]
        field_simp
        ring
      linear_combination (-(3 + w) / 32) * h1
    rcases hx.1.eq_or_lt with h0 | h0
    · linarith
    have hsq := (hroot x h0 hfix).2
    rw [← hs] at hsq
    have := (abs_le_of_sq_le_sq' hsq.le hw0).2
    linarith

/-- **The square root singularity** above the jump: `B - 3/4 ≈ (9/(8√2)) √(p - 8/9)`. -/
theorem tendsto_frozenFraction_sqrt :
    Tendsto (fun p : I => (frozenFraction 3 2 p - 3 / 4) / √((p : ℝ) - 8 / 9))
      (𝓝[{p : I | 8 / 9 < (p : ℝ)}] ⟨8 / 9, by norm_num, by norm_num⟩)
      (𝓝 (9 / (8 * √2))) := by
  set p₀ : I := ⟨8 / 9, by norm_num, by norm_num⟩ with hp₀
  have h : Tendsto (fun p : I => 3 / (4 * √(p : ℝ)))
      (𝓝[{p : I | 8 / 9 < (p : ℝ)}] p₀) (𝓝 (9 / (8 * √2))) := by
    have h8 : √(8 / 9 : ℝ) = 2 * √2 / 3 := by
      rw [show (8 / 9 : ℝ) = (2 * √2 / 3) ^ 2 by
          rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
          norm_num,
        Real.sqrt_sq (by positivity)]
    have hc : ContinuousAt (fun p : I => 3 / (4 * √(p : ℝ))) p₀ := by
      refine continuousAt_const.div (by fun_prop) ?_
      simp only [hp₀, h8]
      positivity
    have e : 3 / (4 * √((p₀ : I) : ℝ)) = 9 / (8 * √2) := by
      simp only [hp₀, h8]
      field_simp
      ring
    exact e ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp' : 8 / 9 < (p : ℝ) := hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : √((p : ℝ) - 8 / 9) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hp')).ne'
  have h2 : √(9 - 8 / (p : ℝ)) = 3 * √((p : ℝ) - 8 / 9) / √(p : ℝ) := by
    have h3 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_div
      (mul_nonneg (by norm_num) (sub_nonneg.2 hp'.le))]
    congr 1
    field_simp
  rw [frozenFraction_three_two, ite_eq_right (not_lt.2 hp'.le), h2]
  have h4 : √(p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have e : (3 + 3 * √((p : ℝ) - 8 / 9) / √(p : ℝ)) / 4 - 3 / 4
      = 3 * √((p : ℝ) - 8 / 9) / (4 * √(p : ℝ)) := by ring
  rw [e]
  generalize √((p : ℝ) - 8 / 9) = w at h1 ⊢
  generalize √(p : ℝ) = v at h4 ⊢
  field_simp

/-! ### The general case -/

/-- **For every `2 ≤ f ≤ k - 1` the frozen fraction jumps**: there is a `p_c` in `(0, 1)` below
which it vanishes and from which on it is at least a positive number `b`. -/
theorem exists_jump_frozenFraction (hf : 2 ≤ f) (hfk : f + 1 ≤ k) :
    ∃ pc ∈ Ioo (0 : ℝ) 1, ∃ b > 0,
      (∀ p : I, (p : ℝ) < pc → frozenFraction k f p = 0)
        ∧ ∀ p : I, pc ≤ (p : ℝ) → b ≤ frozenFraction k f p := by
  -- `h(x) = x ψ(x)`
  set ψ : ℝ → ℝ := fun x =>
    ∑ i ∈ Finset.range f, k.choose i * x ^ (k - i - 1) * (1 - x) ^ i with hψ
  have hhψ : ∀ x, freezingPolynomial k f x = x * ψ x := fun x => by
    rw [freezingPolynomial, hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show k - i = k - i - 1 + 1 by omega, pow_succ, Nat.add_sub_cancel]
    ring
  have hψc : Continuous ψ := by fun_prop
  have hψ0 : ψ 0 = 0 := Finset.sum_eq_zero fun i hi => by
    rw [Finset.mem_range] at hi
    rw [zero_pow (by omega), mul_zero, zero_mul]
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hψc.continuousOn
  set m := ψ x0 with hm
  -- close to `1` one has `h(x) > x`
  have hm1 : 1 < m := by
    have hk : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    set ε : ℝ := ((k : ℝ) ^ 2)⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    have hkε : (k : ℝ) * ε ≤ 1 := by
      have e : (k : ℝ) * ε = (k : ℝ)⁻¹ := by
        rw [hε]
        field_simp
      rw [e]
      exact inv_le_one_of_one_le₀ (by linarith)
    have hε1 : ε ≤ 1 := le_trans (le_mul_of_one_le_left hε0.le (by linarith)) hkε
    set x := 1 - ε with hx
    have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h2 : x ^ k + k * x ^ (k - 1) * (1 - x) ≤ freezingPolynomial k f x := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hf)
        (f := fun i => (k.choose i : ℝ) * x ^ (k - i) * (1 - x) ^ i) fun i _ _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hxm.1 _))
          (pow_nonneg (sub_nonneg.2 hxm.2) _)
      simpa [freezingPolynomial, Finset.sum_range_succ] using h
    have hb : 1 - ((k : ℝ) - 1) * ε ≤ x ^ (k - 1) := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) (k - 1)
      rw [Nat.cast_sub (by omega), Nat.cast_one, ← sub_eq_add_neg, ← hx] at h
      linarith
    have h3 : x < freezingPolynomial k f x := by
      refine lt_of_lt_of_le ?_ h2
      have e : x ^ k + k * x ^ (k - 1) * (1 - x) = x ^ (k - 1) * (1 + ((k : ℝ) - 1) * ε) := by
        have : x ^ k = x ^ (k - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this, hx]
        ring
      rw [e]
      refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hb (by nlinarith))
      have h4 : ((k : ℝ) - 1) ^ 2 * ε < 1 := by
        rw [hε, ← div_eq_mul_inv, div_lt_one (by positivity)]
        nlinarith
      nlinarith [mul_lt_mul_of_pos_right h4 hε0]
    have h5 : 1 < ψ x := by
      have hx0' : 0 < x := by
        refine sub_pos.2 (lt_of_le_of_ne hε1 fun h => ?_)
        rw [h, mul_one] at hkε
        linarith
      rw [hhψ] at h3
      exact (lt_mul_iff_one_lt_right hx0').1 h3
    exact h5.trans_le (hmax hxm)
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hx00 : 0 < x0 := hx0.1.lt_of_ne fun h => by
    rw [hm, ← h, hψ0] at hm0
    exact lt_irrefl 0 hm0
  refine ⟨m⁻¹, ⟨inv_pos.2 hm0, inv_lt_one_of_one_lt₀ hm1⟩, x0, hx00, fun p hp => ?_, fun p hp => ?_⟩
  · have h := (isGreatest_frozenFraction (by omega : f ≤ k + 1) p).1
    refine le_antisymm (not_lt.1 fun hpos => ?_) h.1.1
    set B := frozenFraction k f p with hB
    have h1 : (p : ℝ) * ψ B = 1 := by
      refine mul_left_cancel₀ hpos.ne' ?_
      have := h.2
      rw [hhψ] at this
      linear_combination -1 * this
    have h2 : (p : ℝ) * ψ B ≤ p * m := mul_le_mul_of_nonneg_left (hmax h.1) p.2.1
    have h3 : (p : ℝ) * m < 1 := by
      have := mul_lt_mul_of_pos_right hp hm0
      rwa [inv_mul_cancel₀ hm0.ne'] at this
    linarith
  · refine le_frozenFraction (by omega) hx0 ?_
    have h1 : 1 ≤ (p : ℝ) * m := by
      have := mul_le_mul_of_nonneg_right hp hm0.le
      rwa [inv_mul_cancel₀ hm0.ne'] at this
    rw [hhψ, ← hm]
    calc x0 = x0 * 1 := (mul_one _).symm
      _ ≤ x0 * (p * m) := mul_le_mul_of_nonneg_left h1 hx00.le
      _ = p * (x0 * m) := by ring

end PhysicsMath.StatisticalMechanics.GlassyDynamics
