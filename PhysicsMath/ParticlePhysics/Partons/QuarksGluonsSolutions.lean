module

public import PhysicsMath.Mathematics.FragmentationExistence
public import PhysicsMath.ParticlePhysics.Partons.QuarksGluons

/-!
# The equations of quarks and gluons have exactly one solution

The equations of `QuarksGluons.lean` are those of a fragmentation in two parts
(`Mathematics/Fragmentation.lean`, solved in `FragmentationExistence.lean`), with the species
"gluon" and one species for each kind of quark, and the branchings `q → q g`, `g → g g` and
`g → q q̄`. Hence for all initial momentum distributions there is a solution, and only one.

## Physical assumptions
Those of `QuarksGluons.lean`; this file only shows that they are consistent and complete.

## Main results
- `exists_isPartonEvolution`, `exists_isPairEvolution`: **existence**
- `IsPartonEvolution.unique`, `IsPairEvolution.unique`: **uniqueness**

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology NNReal

variable {κ : Type*} [DecidableEq κ] {nf : ℕ} {species : Fin nf → Bool → κ}

private theorem abs_le_two_mul {F : ℝ → ℝ} {M : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F x - F y| ≤ M * |x - y|)
    (h0 : |F 0| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |F x| ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  have h1 := hL x hx 0 (left_mem_Icc.2 zero_le_one)
  rw [sub_zero, abs_of_nonneg hx.1] at h1
  have h2 := h1.trans (mul_le_of_le_one_right hM hx.2)
  have h3 := abs_sub_abs_le_abs_sub (F x) (F 0)
  linarith

/-! ### The change of the test functions in the three branchings -/

private theorem mul_mem_unit_fraction {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : z * y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hz.1 hy.1, (mul_le_mul hz.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

private theorem abs_convex_combination_le {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    |z * a + (1 - z) * b| ≤ z * |a| + (1 - z) * |b| := by
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos hz.1, abs_of_pos (sub_pos.2 hz.2)]

/-- A Lipschitz function changes by at most `M (1 - z)` from `y` to `z y`. -/
private theorem abs_sub_fraction_le {F : ℝ → ℝ} {M : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F x - F y| ≤ M * |x - y|)
    {z y : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |F (z * y) - F y| ≤ M * (1 - z) := by
  have h1 : 0 ≤ 1 - z := sub_nonneg.2 hz.2
  have hM : 0 ≤ M := by
    have h := hL 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
    rw [sub_zero, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  refine (hL _ (mul_mem_unit_fraction hz hy) _ hy).trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [show z * y - y = -((1 - z) * y) by ring, abs_neg, abs_of_nonneg (mul_nonneg h1 hy.1)]
  exact mul_le_of_le_one_right h1 hy.2

/-- `q → q g`: the change is at most `5 M (1 - z)`. -/
private theorem abs_quarkGluon_le {A B : ℝ → ℝ} {M : ℝ}
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |A x - A y| ≤ M * |x - y|)
    (hA0 : |A 0| ≤ M)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |B x - B y| ≤ M * |x - y|)
    (hB0 : |B 0| ≤ M) {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |z * A (z * y) + (1 - z) * B ((1 - z) * y) - A y| ≤ M * (5 * (1 - z)) := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hzy' : (1 - z) * y ∈ Icc (0 : ℝ) 1 :=
    mul_mem_unit_fraction ⟨h1.le, sub_le_self _ hz.1.le⟩ hy
  have e : z * A (z * y) + (1 - z) * B ((1 - z) * y) - A y
      = z * (A (z * y) - A y) + (1 - z) * (B ((1 - z) * y) - A y) := by ring
  have h2 : |B ((1 - z) * y) - A y| ≤ 4 * M :=
    (abs_sub _ _).trans ((add_le_add (abs_le_two_mul hB hB0 hzy')
      (abs_le_two_mul hA hA0 hy)).trans_eq (by ring))
  have h3 : z * |A (z * y) - A y| ≤ M * (1 - z) :=
    (mul_le_of_le_one_left (abs_nonneg _) hz.2.le).trans
      (abs_sub_fraction_le hA (Ioo_subset_Icc_self hz) hy)
  rw [e]
  refine (abs_convex_combination_le hz _ _).trans ?_
  refine (add_le_add h3 (mul_le_mul_of_nonneg_left h2 h1.le)).trans_eq ?_
  ring

/-- `g → g g`: the change is at most `2 M z (1 - z)`. -/
private theorem abs_gluonPair_le {B : ℝ → ℝ} {M : ℝ}
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |B x - B y| ≤ M * |x - y|)
    {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |z * B (z * y) + (1 - z) * B ((1 - z) * y) - B y| ≤ M * (2 * (z * (1 - z))) := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hd1 := abs_sub_fraction_le hB (Ioo_subset_Icc_self hz) hy
  have hd2 : |B ((1 - z) * y) - B y| ≤ M * z := by
    have h := abs_sub_fraction_le hB (z := 1 - z) ⟨h1.le, sub_le_self _ hz.1.le⟩ hy
    rwa [sub_sub_cancel] at h
  have e : z * B (z * y) + (1 - z) * B ((1 - z) * y) - B y
      = z * (B (z * y) - B y) + (1 - z) * (B ((1 - z) * y) - B y) := by ring
  rw [e]
  refine (abs_convex_combination_le hz _ _).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hd1 hz.1.le)
    (mul_le_mul_of_nonneg_left hd2 h1.le)).trans_eq ?_
  ring

/-- `g → q q̄`: the change is at most `4 M`. -/
private theorem abs_quarkPair_le {A B C : ℝ → ℝ} {M : ℝ}
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |A x - A y| ≤ M * |x - y|)
    (hA0 : |A 0| ≤ M)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |B x - B y| ≤ M * |x - y|)
    (hB0 : |B 0| ≤ M)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |C x - C y| ≤ M * |x - y|)
    (hC0 : |C 0| ≤ M) {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |z * A (z * y) + (1 - z) * B ((1 - z) * y) - C y| ≤ M * 4 := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hzy := mul_mem_unit_fraction (Ioo_subset_Icc_self hz) hy
  have hzy' : (1 - z) * y ∈ Icc (0 : ℝ) 1 :=
    mul_mem_unit_fraction ⟨h1.le, sub_le_self _ hz.1.le⟩ hy
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_convex_combination_le hz _ _) (abs_le_two_mul hC hC0 hy)).trans ?_
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le_two_mul hA hA0 hzy) hz.1.le)
    (mul_le_mul_of_nonneg_left (abs_le_two_mul hB hB0 hzy') h1.le)) le_rfl).trans_eq ?_
  ring

/-- The branchings of quarks and gluons: the species `none` is the gluon, `some k` a kind of
quark, and `species i false`, `species i true` are the quark and antiquark of flavour `i`. -/
noncomputable def partonFragmentation (species : Fin nf → Bool → κ) :
    Fragmentation (Option κ) (κ ⊕ Unit ⊕ Fin nf) where
  parent := Sum.elim some fun _ => none
  first := Sum.elim some (Sum.elim (fun _ => none) fun i => some (species i false))
  second := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun i => some (species i true))
  rate := Sum.elim (fun _ => splittingKernel)
    (Sum.elim (fun _ => gluonPairRate) fun _ => quarkPairRate)
  weight := Sum.elim (fun _ z => 5 * (1 - z))
    (Sum.elim (fun _ z => 2 * (z * (1 - z))) fun _ _ => 4)
  measurable_rate := by
    rintro (k | u | i)
    · exact measurable_splittingKernel
    · change Measurable gluonPairRate
      unfold gluonPairRate
      fun_prop
    · change Measurable quarkPairRate
      unfold quarkPairRate
      fun_prop
  continuousOn_rate := by
    rintro (k | u | i)
    · change ContinuousOn splittingKernel (Ioo 0 1)
      unfold splittingKernel
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (sub_pos.2 hz.2).ne'
    · change ContinuousOn gluonPairRate (Ioo 0 1)
      unfold gluonPairRate
      refine continuousOn_const.mul (ContinuousOn.add (ContinuousOn.add ?_ ?_) (by fun_prop))
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => (sub_pos.2 hz.2).ne'
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hz.1.ne'
    · change ContinuousOn quarkPairRate (Ioo 0 1)
      unfold quarkPairRate
      fun_prop
  rate_nonneg := by
    rintro (k | u | i) z hz
    all_goals
      have h0 := hz.1
      have h1 : 0 < 1 - z := sub_pos.2 hz.2
      simp only [Sum.elim_inl, Sum.elim_inr, splittingKernel, colourFactor, gluonPairRate,
        gluonColour, quarkPairRate, quarkIndex]
      positivity
  abs_le := by
    intro F M hL h0 j z hz y hy
    rcases j with k | u | i
    · exact abs_quarkGluon_le (hL _) (h0 _) (hL _) (h0 _) hz hy
    · exact abs_gluonPair_le (hL _) hz hy
    · exact abs_quarkPair_le (hL _) (h0 _) (hL _) (h0 _) (hL _) (h0 _) hz hy
  integrable := by
    have hc : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo (0 : ℝ) 1) := fun f hf =>
      (hf.continuousOn.integrableOn_compact (μ := volume)
        (isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set Ioo_subset_Icc_self
    rintro (k | u | i)
    · simp only [Sum.elim_inl]
      refine (hc (fun z => 5 * colourFactor * (1 + z ^ 2)) (by fun_prop)).congr_fun
        (fun z hz => ?_) measurableSet_Ioo
      have := (sub_pos.2 hz.2).ne'
      simp only [splittingKernel]
      field_simp
    · simp only [Sum.elim_inr, Sum.elim_inl]
      refine (hc (fun z => 2 * gluonColour * (z ^ 2 + (1 - z) ^ 2 + (z * (1 - z)) ^ 2))
        (by fun_prop)).congr_fun (fun z hz => ?_) measurableSet_Ioo
      have := (sub_pos.2 hz.2).ne'
      have := hz.1.ne'
      simp only [gluonPairRate]
      field_simp
    · simp only [Sum.elim_inr]
      refine hc _ ?_
      unfold quarkPairRate
      fun_prop

variable [Fintype κ]

/-- The operator of a quark is its balance. -/
private theorem op_some (F : Option κ → ℝ → ℝ) (k : κ) (y : ℝ) :
    (partonFragmentation species).op F (some k) y
      = quarkBranching (F (some k)) (F none) y := by
  simp only [Fragmentation.op, partonFragmentation, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Option.some.injEq, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- The operator of the gluon is its balance. -/
private theorem op_none {F : Option κ → ℝ → ℝ} (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1))
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (partonFragmentation species).op F none y
      = gluonBranching (fun i b => F (some (species i b))) (F none) y := by
  choose G K hG eG using fun a => exists_lipschitzWith_eqOn (hF a)
  have eG' : ∀ a, EqOn (F a) (G a) (Icc 0 1) := fun a => (eG a).symm
  rw [(partonFragmentation species).op_congr eG' none hy,
    gluonBranching_congr (fun i b => eG' (some (species i b))) (eG' none) hy]
  -- the two parts of the integral exist separately
  have hg := (gluonBranching_regular (nf := 0) (f := fun _ _ _ => 0) (h := G none)
    (fun _ _ => continuous_const) (hG none)).1 y hy
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hg
  have hq : ∀ i : Fin nf, IntegrableOn (fun z => quarkPairRate z
      * (z * G (some (species i false)) (z * y)
        + (1 - z) * G (some (species i true)) ((1 - z) * y) - G none y)) (Ioo (0 : ℝ) 1) := by
    intro i
    have h1 := (hG (some (species i false))).continuous
    have h2 := (hG (some (species i true))).continuous
    refine (Continuous.continuousOn ?_).integrableOn_compact (μ := volume)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.mono_set Ioo_subset_Icc_self
    unfold quarkPairRate
    fun_prop
  rw [gluonBranching, integral_add hg (integrable_finsetSum _ fun i _ => hq i),
    integral_finsetSum _ fun i _ => hq i]
  simp only [Fragmentation.op, partonFragmentation, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, reduceCtorEq, ite_false, Finset.sum_const_zero, zero_add, ite_true,
    Finset.univ_unique, Finset.sum_singleton]
  rfl

/-- The measures of the species: the gluons and the kinds of quarks. -/
private def speciesMeasures (Q : κ → ℝ → Measure ℝ) (G : ℝ → Measure ℝ) (τ : ℝ) :
    Option κ → Measure ℝ :=
  fun a => a.elim (G τ) fun k => Q k τ

/-- The equations of quarks and gluons say that the measures solve the fragmentation. -/
private theorem isSolution_iff {Q : κ → ℝ → Measure ℝ} {G : ℝ → Measure ℝ}
    (hQ : ∀ k, IsDensityFamily (Q k)) (hG : IsDensityFamily G) :
    (partonFragmentation species).IsSolution (speciesMeasures Q G) ↔
      ∀ (f : κ → ℝ → ℝ) (h : ℝ → ℝ), (∀ k, ContDiffOn ℝ 1 (f k) (Icc 0 1)) →
        ContDiffOn ℝ 1 h (Icc 0 1) → ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt
          (fun τ => (∑ k, ∫ x, f k x ∂Q k τ) + ∫ x, h x ∂G τ)
          ((∑ k, ∫ x, quarkBranching (f k) h x ∂Q k τ)
            + ∫ x, gluonBranching (fun i b => f (species i b)) h x ∂G τ) (Ici 0) τ := by
  have hfin : ∀ τ a, IsFiniteMeasure (speciesMeasures Q G τ a) := fun τ a => by
    cases a with
    | none => exact hG.finite τ
    | some k => exact (hQ k).finite τ
  have hsupp : ∀ τ a, ∀ᵐ x ∂speciesMeasures Q G τ a, x ∈ Icc (0 : ℝ) 1 := fun τ a => by
    cases a with
    | none => exact hG.supported τ
    | some k => exact (hQ k).supported τ
  have hL : ∀ (F : Option κ → ℝ → ℝ) (τ : ℝ), ∑ a, ∫ x, F a x ∂speciesMeasures Q G τ a
      = (∑ k, ∫ x, F (some k) x ∂Q k τ) + ∫ x, F none x ∂G τ := fun F τ => by
    rw [Fintype.sum_option, add_comm]
    rfl
  have hR : ∀ (F : Option κ → ℝ → ℝ), (∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) → ∀ τ : ℝ,
      ∑ a, ∫ x, (partonFragmentation species).op F a x ∂speciesMeasures Q G τ a
      = (∑ k, ∫ x, quarkBranching (F (some k)) (F none) x ∂Q k τ)
        + ∫ x, gluonBranching (fun i b => F (some (species i b))) (F none) x ∂G τ := by
    intro F hF τ
    rw [Fintype.sum_option, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [op_some]
      rfl
    · refine integral_congr_ae ?_
      filter_upwards [hG.supported τ] with y hy
      exact op_none hF hy
  constructor
  · intro hsol f h hf hh τ hτ
    set F : Option κ → ℝ → ℝ := fun a => a.elim h f with hFdef
    have hF : ∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1) := fun a => by
      cases a with
      | none => exact hh
      | some k => exact hf k
    have h1 := hsol.evolves F hF τ hτ
    rw [hR F hF] at h1
    simp only [hL] at h1
    exact h1
  · intro hev
    refine ⟨hfin, hsupp, fun F hF τ hτ => ?_⟩
    rw [hR F hF]
    simp only [hL]
    exact hev (fun k => F (some k)) (F none) (fun k => hF _) (hF _) τ hτ

/-- Existence for any set of kinds of quarks. -/
private theorem exists_evolution (species : Fin nf → Bool → κ) (Q₀ : κ → Measure ℝ)
    (G₀ : Measure ℝ) [∀ k, IsFiniteMeasure (Q₀ k)] [IsFiniteMeasure G₀]
    (hQ : ∀ k, ∀ᵐ x ∂Q₀ k, x ∈ Icc (0 : ℝ) 1) (hG : ∀ᵐ x ∂G₀, x ∈ Icc (0 : ℝ) 1) :
    ∃ (Q : κ → ℝ → Measure ℝ) (G : ℝ → Measure ℝ), (∀ k, IsDensityFamily (Q k)) ∧
      IsDensityFamily G ∧ (∀ k, Q k 0 = Q₀ k) ∧ G 0 = G₀ ∧
      (partonFragmentation species).IsSolution (speciesMeasures Q G) := by
  set q₀ : Option κ → Measure ℝ := fun a => a.elim G₀ Q₀ with hq₀
  have : ∀ a, IsFiniteMeasure (q₀ a) := fun a => by
    cases a with
    | none => exact inferInstanceAs (IsFiniteMeasure G₀)
    | some k => exact inferInstanceAs (IsFiniteMeasure (Q₀ k))
  obtain ⟨q, hq, h0⟩ := (partonFragmentation species).exists_solution q₀ fun a => by
    cases a with
    | none => exact hG
    | some k => exact hQ k
  have e : speciesMeasures (fun k τ => q τ (some k)) (fun τ => q τ none) = q := by
    funext τ a
    cases a <;> rfl
  refine ⟨fun k τ => q τ (some k), fun τ => q τ none,
    fun k => ⟨fun τ => hq.finite τ _, fun τ => hq.supported τ _⟩,
    ⟨fun τ => hq.finite τ _, fun τ => hq.supported τ _⟩,
    fun k => congrFun h0 (some k), congrFun h0 none, e ▸ hq⟩

/-! ### Quarks and gluons -/

private theorem isPartonEvolution_iff {Q : Fin nf → Bool → ℝ → Measure ℝ} {G : ℝ → Measure ℝ}
    (hQ : ∀ i b, IsDensityFamily (Q i b)) (hG : IsDensityFamily G) :
    IsPartonEvolution nf Q G ↔ (partonFragmentation (Prod.mk (α := Fin nf) (β := Bool))).IsSolution
      (speciesMeasures (fun k => Q k.1 k.2) G) := by
  rw [isSolution_iff (Q := fun k : Fin nf × Bool => Q k.1 k.2) (fun k => hQ k.1 k.2) hG]
  constructor
  · intro h f g hf hg τ hτ
    simp only [Fintype.sum_prod_type]
    exact h.evolves (fun i b => f (i, b)) g (fun i b => hf _) hg τ hτ
  · intro h
    refine ⟨hQ, hG, fun f g hf hg τ hτ => ?_⟩
    have h1 := h (fun k => f k.1 k.2) g (fun k => hf _ _) hg τ hτ
    simpa only [Fintype.sum_prod_type] using h1

/-- **The equations of quarks and gluons have a solution** for all initial momentum
distributions. -/
theorem exists_isPartonEvolution (nf : ℕ) (Q₀ : Fin nf → Bool → Measure ℝ) (G₀ : Measure ℝ)
    [∀ i b, IsFiniteMeasure (Q₀ i b)] [IsFiniteMeasure G₀]
    (hQ : ∀ i b, ∀ᵐ x ∂Q₀ i b, x ∈ Icc (0 : ℝ) 1) (hG : ∀ᵐ x ∂G₀, x ∈ Icc (0 : ℝ) 1) :
    ∃ (Q : Fin nf → Bool → ℝ → Measure ℝ) (G : ℝ → Measure ℝ),
      IsPartonEvolution nf Q G ∧ (∀ i b, Q i b 0 = Q₀ i b) ∧ G 0 = G₀ := by
  obtain ⟨Q, G, hQf, hGf, hQ0, hG0, h⟩ := exists_evolution (Prod.mk (α := Fin nf) (β := Bool))
    (fun k => Q₀ k.1 k.2) G₀ (fun k => hQ _ _) hG
  exact ⟨fun i b => Q (i, b), G, (isPartonEvolution_iff (fun i b => hQf _) hGf).2 h,
    fun i b => hQ0 _, hG0⟩

/-- **The solution is unique**: two solutions with the same initial distributions agree at all
`τ ≥ 0`. -/
theorem IsPartonEvolution.unique {Q Q' : Fin nf → Bool → ℝ → Measure ℝ} {G G' : ℝ → Measure ℝ}
    (h : IsPartonEvolution nf Q G) (h' : IsPartonEvolution nf Q' G')
    (hQ : ∀ i b, Q i b 0 = Q' i b 0) (hG : G 0 = G' 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ i b, Q i b τ = Q' i b τ) ∧ G τ = G' τ := by
  have h1 := (isPartonEvolution_iff h.quarks h.gluons).1 h
  have h2 := (isPartonEvolution_iff h'.quarks h'.gluons).1 h'
  have e := h1.unique h2 (funext fun a => by
    cases a with
    | none => exact hG
    | some k => exact hQ _ _) hτ
  exact ⟨fun i b => congrFun e (some (i, b)), congrFun e none⟩

/-! ### The pair -/

private theorem isPairEvolution_iff {S G : ℝ → Measure ℝ} (hS : IsDensityFamily S)
    (hG : IsDensityFamily G) :
    IsPairEvolution nf S G ↔ (partonFragmentation (fun (_ : Fin nf) (_ : Bool) => ())).IsSolution
      (speciesMeasures (fun _ => S) G) := by
  rw [isSolution_iff (Q := fun _ : Unit => S) (fun _ => hS) hG]
  constructor
  · intro h f g hf hg τ hτ
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact h.evolves (f ()) g (hf _) hg τ hτ
  · intro h
    refine ⟨hS, hG, fun f g hf hg τ hτ => ?_⟩
    simpa only [Finset.univ_unique, Finset.sum_singleton]
      using h (fun _ => f) g (fun _ => hf) hg τ hτ

/-- **The equations of the pair have a solution** for all initial momentum distributions. -/
theorem exists_isPairEvolution (nf : ℕ) (S₀ G₀ : Measure ℝ) [IsFiniteMeasure S₀]
    [IsFiniteMeasure G₀] (hS : ∀ᵐ x ∂S₀, x ∈ Icc (0 : ℝ) 1) (hG : ∀ᵐ x ∂G₀, x ∈ Icc (0 : ℝ) 1) :
    ∃ S G : ℝ → Measure ℝ, IsPairEvolution nf S G ∧ S 0 = S₀ ∧ G 0 = G₀ := by
  obtain ⟨Q, G, hQf, hGf, hQ0, hG0, h⟩ := exists_evolution
    (fun (_ : Fin nf) (_ : Bool) => ()) (fun _ => S₀) G₀ (fun _ => hS) hG
  have e : (fun _ : Unit => Q ()) = Q := rfl
  exact ⟨Q (), G, (isPairEvolution_iff (hQf _) hGf).2 (e ▸ h), hQ0 _, hG0⟩

/-- **The solution of the pair is unique.** -/
theorem IsPairEvolution.unique {S S' G G' : ℝ → Measure ℝ} (h : IsPairEvolution nf S G)
    (h' : IsPairEvolution nf S' G') (hS : S 0 = S' 0) (hG : G 0 = G' 0) {τ : ℝ} (hτ : 0 ≤ τ) :
    S τ = S' τ ∧ G τ = G' τ := by
  have h1 := (isPairEvolution_iff h.quarks h.gluons).1 h
  have h2 := (isPairEvolution_iff h'.quarks h'.gluons).1 h'
  have e := h1.unique h2 (funext fun a => by
    cases a with
    | none => exact hG
    | some _ => exact hS) hτ
  exact ⟨congrFun e (some ()), congrFun e none⟩

end PhysicsMath.ParticlePhysics.Partons
