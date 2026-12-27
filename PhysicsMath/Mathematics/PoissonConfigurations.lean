module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Finset.Sort

/-!
# Poisson processes with a finite intensity measure

A finite random set of points is described by the number `N` of points and their positions
`c : Fin N → α`. For a finite measure `ν`, the Poisson process of intensity `ν` has a Poisson
distributed number of points with mean `ν univ`, and the points are independent with the law
`ν / ν univ`. Pure mathematics; no physical assumption is used.

## Main definitions
- `Configuration α`, `poissonProcess ν`

## Main results
- `lintegral_poissonProcess`: the expectation as a series, and `isProbabilityMeasure` instance
- `map_restrictConfiguration`: **restriction** — the points in a set `B` are a Poisson process of
  intensity `ν.restrict B`
- `lintegral_sum_embedding`: **Mecke's formula** (Slivnyak): the expectation of the sum over all
  ordered tuples of distinct points, when the other points must avoid a set that depends on the
  tuple
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Nat

namespace PhysicsMath.Mathematics

/-- A finite configuration of points: their number and their positions. -/
abbrev Configuration (α : Type*) := Σ N : ℕ, Fin N → α

variable {α : Type*} [MeasurableSpace α]

theorem measurable_of_sigma {β γ : Type*} {s : β → Type*} [∀ b, MeasurableSpace (s b)]
    [MeasurableSpace γ] {f : Sigma s → γ} (h : ∀ b, Measurable fun x => f ⟨b, x⟩) :
    Measurable f := by
  intro t ht
  refine MeasurableSpace.measurableSet_iInf.2 fun b => ?_
  exact h b ht

theorem measurable_sigmaMk {β : Type*} {s : β → Type*} [∀ b, MeasurableSpace (s b)] (b : β) :
    Measurable (Sigma.mk b : s b → Sigma s) :=
  fun _ ht => MeasurableSpace.measurableSet_iInf.1 ht b

/-- The Poisson process of the intensity `ν`. -/
noncomputable def poissonProcess (ν : Measure α) : Measure (Configuration α) :=
  Measure.sum fun N : ℕ => (ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (N ! : ℝ≥0∞)⁻¹) •
    (Measure.pi fun _ : Fin N => ν).map (Sigma.mk N)

theorem lintegral_poissonProcess (ν : Measure α) {F : Configuration α → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ c, F c ∂poissonProcess ν
      = ∑' N : ℕ, ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (N ! : ℝ≥0∞)⁻¹
        * ∫⁻ c, F ⟨N, c⟩ ∂Measure.pi fun _ : Fin N => ν := by
  rw [poissonProcess, lintegral_sum_measure]
  refine tsum_congr fun N => ?_
  rw [lintegral_smul_measure, lintegral_map hF (measurable_sigmaMk N), smul_eq_mul]

theorem tsum_pow_div_factorial_ennreal {m : ℝ≥0∞} (hm : m ≠ ∞) :
    ∑' N : ℕ, m ^ N * (N ! : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp m.toReal) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg (pow_nonneg ENNReal.toReal_nonneg _)
      (Nat.cast_nonneg _)) (Real.summable_pow_div_factorial _)]
  refine tsum_congr fun N => ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hm, ENNReal.ofReal_natCast, div_eq_mul_inv]

theorem ofReal_exp_neg_mul_tsum {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ∑' N : ℕ, ENNReal.ofReal (Real.exp (-(a + b).toReal)) * (b ^ N * (N ! : ℝ≥0∞)⁻¹)
      = ENNReal.ofReal (Real.exp (-a.toReal)) := by
  rw [ENNReal.tsum_mul_left, tsum_pow_div_factorial_ennreal hb,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ENNReal.toReal_add ha hb]
  congr 2
  ring

instance (ν : Measure α) [IsFiniteMeasure ν] : IsProbabilityMeasure (poissonProcess ν) := by
  refine ⟨?_⟩
  have h := lintegral_poissonProcess ν (F := 1) measurable_one
  simp only [Pi.one_apply, lintegral_one, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [h]
  have := ofReal_exp_neg_mul_tsum ENNReal.zero_ne_top (measure_ne_top ν univ)
  simp only [zero_add, ENNReal.toReal_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at this
  rw [← this]
  exact tsum_congr fun N => by ring

/-! ## Selecting coordinates -/

/-- Keeping only the coordinates `e j` of independent points: the others contribute their total
mass. -/
theorem map_comp_pi {k N : ℕ} (μ : Fin N → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    {e : Fin k → Fin N} (he : Function.Injective e) :
    (Measure.pi μ).map (fun c => c ∘ e)
      = (∏ i ∈ (Finset.univ.image e)ᶜ, μ i univ) • Measure.pi (μ ∘ e) := by
  have hC : (∏ i ∈ (Finset.univ.image e)ᶜ, μ i univ) ≠ ∞ :=
    (ENNReal.prod_lt_top fun i _ => measure_lt_top _ _).ne
  have hm : Measurable fun c : Fin N → α => c ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  set C := ∏ i ∈ (Finset.univ.image e)ᶜ, μ i univ with hCdef
  by_cases h0 : C = 0
  · obtain ⟨i, hi, hi0⟩ := Finset.prod_eq_zero_iff.1 h0
    have : Measure.pi μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
    simp [this, h0]
  have : ∀ j, IsFiniteMeasure ((μ ∘ e) j) := fun j => inferInstanceAs (IsFiniteMeasure (μ (e j)))
  have key : Measure.pi (μ ∘ e) = C⁻¹ • (Measure.pi μ).map fun c => c ∘ e := by
    refine Measure.pi_eq fun s hs => ?_
    set t : Fin N → Set α := fun i => ⋂ (j : Fin k) (_ : e j = i), s j with ht
    have hpre : (fun c : Fin N → α => c ∘ e) ⁻¹' univ.pi s = univ.pi t := by
      ext c
      simp only [mem_preimage, mem_univ_pi, Function.comp_apply, ht, mem_iInter]
      exact ⟨fun h i j hj => hj ▸ h j, fun h j => h (e j) j rfl⟩
    have hte : ∀ j, t (e j) = s j := fun j => by
      ext x
      simp only [ht, mem_iInter]
      exact ⟨fun h => h j rfl, fun h j' hj' => he hj' ▸ h⟩
    have htc : ∀ i ∈ (Finset.univ.image e)ᶜ, t i = univ := fun i hi => by
      refine eq_univ_of_forall fun x => mem_iInter₂.2 fun j hj => absurd hi ?_
      simp [← hj]
    have h1 : ∏ i ∈ (Finset.univ.image e)ᶜ, μ i (t i) = C :=
      Finset.prod_congr rfl fun i hi => by rw [htc i hi]
    rw [smul_apply, Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre,
      Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_prod_compl (Finset.univ.image e),
      Finset.prod_image he.injOn, h1]
    simp only [hte, Function.comp_apply]
    rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 hC, mul_one]
  rw [key, smul_smul, ENNReal.mul_inv_cancel h0 hC, one_smul]

theorem lintegral_comp_pi {k N : ℕ} (μ : Fin N → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    {e : Fin k → Fin N} (he : Function.Injective e) {G : (Fin k → α) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ c, G (c ∘ e) ∂Measure.pi μ
      = (∏ i ∈ (Finset.univ.image e)ᶜ, μ i univ) * ∫⁻ d, G d ∂Measure.pi (μ ∘ e) := by
  have hm : Measurable fun c : Fin N → α => c ∘ e :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  rw [← lintegral_map hG hm, map_comp_pi μ he, lintegral_smul_measure, smul_eq_mul]

theorem card_compl_image {k N : ℕ} {e : Fin k → Fin N} (he : Function.Injective e) :
    (Finset.univ.image e)ᶜ.card = N - k := by
  rw [Finset.card_compl, Finset.card_image_of_injective _ he]
  simp

/-! ## Restriction -/

open Classical in
/-- The indices of the points of a configuration that lie in `B`. -/
noncomputable def indicesIn (B : Set α) {N : ℕ} (c : Fin N → α) : Finset (Fin N) :=
  Finset.univ.filter fun i => c i ∈ B

/-- The points of a configuration with the indices `S`, in their order. -/
def selectPoints {N : ℕ} (S : Finset (Fin N)) (c : Fin N → α) : Configuration α :=
  ⟨S.card, c ∘ S.orderEmbOfFin rfl⟩

/-- The configuration of the points that lie in `B`. -/
noncomputable def restrictConfiguration (B : Set α) (c : Configuration α) : Configuration α :=
  selectPoints (indicesIn B c.2) c.2

omit [MeasurableSpace α] in
theorem range_restrictConfiguration (B : Set α) (c : Configuration α) :
    range (restrictConfiguration B c).2 = range c.2 ∩ B := by
  classical
  unfold restrictConfiguration selectPoints indicesIn
  rw [Set.range_comp, Finset.range_orderEmbOfFin]
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image, mem_ofPred_eq,
    mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

omit [MeasurableSpace α] in
theorem indicesIn_eq_iff {B : Set α} {N : ℕ} (c : Fin N → α) (S : Finset (Fin N)) :
    indicesIn B c = S ↔ c ∈ univ.pi fun i => if i ∈ S then B else Bᶜ := by
  classical
  unfold indicesIn
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, mem_univ_pi]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [hi]

theorem measurableSet_indicesIn_eq {B : Set α} (hB : MeasurableSet B) {N : ℕ}
    (S : Finset (Fin N)) : MeasurableSet {c : Fin N → α | indicesIn B c = S} := by
  have : {c : Fin N → α | indicesIn B c = S} = univ.pi fun i => if i ∈ S then B else Bᶜ :=
    Set.ext fun c => indicesIn_eq_iff c S
  rw [this]
  refine MeasurableSet.univ_pi fun i => ?_
  split_ifs
  exacts [hB, hB.compl]

theorem measurable_selectPoints {N : ℕ} (S : Finset (Fin N)) :
    Measurable (selectPoints S : (Fin N → α) → Configuration α) :=
  (measurable_sigmaMk S.card).comp (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

omit [MeasurableSpace α] in
theorem comp_restrictConfiguration_eq_sum {B : Set α} {N : ℕ} (F : Configuration α → ℝ≥0∞)
    (c : Fin N → α) :
    F (restrictConfiguration B ⟨N, c⟩)
      = ∑ S : Finset (Fin N),
        {c : Fin N → α | indicesIn B c = S}.indicator (fun c => F (selectPoints S c)) c := by
  rw [Finset.sum_eq_single (indicesIn B c)]
  · rw [indicator_of_mem (by exact rfl)]
    rfl
  · exact fun S _ hS => indicator_of_notMem (fun h => hS (Eq.symm h)) _
  · exact fun h => absurd (Finset.mem_univ _) h

theorem measurable_restrictConfiguration {B : Set α} (hB : MeasurableSet B) :
    Measurable (restrictConfiguration B) := by
  refine measurable_of_sigma fun N t ht => ?_
  have : (fun c : Fin N → α => restrictConfiguration B ⟨N, c⟩) ⁻¹' t
      = ⋃ S : Finset (Fin N), {c | indicesIn B c = S} ∩ selectPoints S ⁻¹' t := by
    ext c
    constructor
    · exact fun h => mem_iUnion.2 ⟨indicesIn B c, rfl, h⟩
    · intro h
      obtain ⟨S, hS, h'⟩ := mem_iUnion.1 h
      subst hS
      exact h'
  rw [this]
  exact MeasurableSet.iUnion fun S =>
    (measurableSet_indicesIn_eq hB S).inter (measurable_selectPoints S ht)

private theorem sum_choose_tsum (w a b : ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∑' N : ℕ, w * (N ! : ℝ≥0∞)⁻¹
        * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * (a ^ (N - k) * g k)
      = ∑' k : ℕ, ((k ! : ℝ≥0∞)⁻¹ * g k) * ∑' M : ℕ, w * (a ^ M * (M ! : ℝ≥0∞)⁻¹) * b ^ 0 := by
  have hfac : ∀ k M : ℕ, ((k + M)! : ℝ≥0∞)⁻¹ * ((k + M).choose k : ℝ≥0∞)
      = (k ! : ℝ≥0∞)⁻¹ * (M ! : ℝ≥0∞)⁻¹ := by
    intro k M
    have h := Nat.add_choose_mul_factorial_mul_factorial k M
    have h' : ((k + M)! : ℝ≥0∞) = ((k + M).choose k : ℝ≥0∞) * (k ! : ℝ≥0∞) * (M ! : ℝ≥0∞) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      congr 1
      rw [← h, Nat.choose_symm_add]
    have hc : ((k + M).choose k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right k M)).ne'
    have hct : ((k + M).choose k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hk : (k ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    rw [h', ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inr (by exact_mod_cast (Nat.factorial_pos M).ne')),
      ENNReal.mul_inv (Or.inl hc) (Or.inl hct)]
    calc ((k + M).choose k : ℝ≥0∞)⁻¹ * (k ! : ℝ≥0∞)⁻¹ * (M ! : ℝ≥0∞)⁻¹ * ((k + M).choose k)
        = (((k + M).choose k : ℝ≥0∞)⁻¹ * ((k + M).choose k))
          * ((k ! : ℝ≥0∞)⁻¹ * (M ! : ℝ≥0∞)⁻¹) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hc hct, one_mul]
  set f : ℕ → ℕ → ℝ≥0∞ := fun k M =>
    ((k ! : ℝ≥0∞)⁻¹ * g k) * (w * (a ^ M * (M ! : ℝ≥0∞)⁻¹)) with hf
  have h1 : ∀ N, w * (N ! : ℝ≥0∞)⁻¹
        * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * (a ^ (N - k) * g k)
      = ∑ p ∈ Finset.antidiagonal N, f p.1 p.2 := by
    intro N
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [hf]
    simp only [Nat.add_sub_cancel_left]
    calc w * ((k + M)! : ℝ≥0∞)⁻¹ * (((k + M).choose k : ℝ≥0∞) * (a ^ M * g k))
        = w * (((k + M)! : ℝ≥0∞)⁻¹ * ((k + M).choose k)) * (a ^ M * g k) := by ring
      _ = _ := by rw [hfac]; ring
  rw [tsum_congr h1]
  have h2 : ∑' N, ∑ p ∈ Finset.antidiagonal N, f p.1 p.2 = ∑' k, ∑' M, f k M := by
    rw [← tsum_prod (f := f), ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
      (fun p : ℕ × ℕ => f p.1 p.2), tsum_sigma']
    refine tsum_congr fun N => ?_
    exact (Finset.tsum_subtype (Finset.antidiagonal N) fun p : ℕ × ℕ => f p.1 p.2).symm
  rw [h2]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]
  simp [hf]

/-- **Restriction of a Poisson process**: the points that lie in `B` form the Poisson process of
the restricted intensity. -/
theorem map_restrictConfiguration (ν : Measure α) [IsFiniteMeasure ν] {B : Set α}
    (hB : MeasurableSet B) :
    (poissonProcess ν).map (restrictConfiguration B) = poissonProcess (ν.restrict B) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (measurable_restrictConfiguration hB),
    lintegral_poissonProcess ν ((show Measurable fun c => F (restrictConfiguration B c) from
      hF.comp (measurable_restrictConfiguration hB))),
    lintegral_poissonProcess _ hF, Measure.restrict_apply_univ]
  set g : ℕ → ℝ≥0∞ := fun k => ∫⁻ d, F ⟨k, d⟩ ∂Measure.pi fun _ : Fin k => ν.restrict B with hg
  set a := ν Bᶜ with ha
  have hinner : ∀ N, ∫⁻ c, F (restrictConfiguration B ⟨N, c⟩) ∂(Measure.pi fun _ : Fin N => ν)
      = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ≥0∞) * (a ^ (N - k) * g k) := by
    intro N
    have hFS : ∀ S : Finset (Fin N), Measurable fun c : Fin N → α => F (selectPoints S c) :=
      fun S => hF.comp (measurable_selectPoints S)
    simp_rw [comp_restrictConfiguration_eq_sum F]
    rw [lintegral_finsetSum _ fun S _ => (hFS S).indicator (measurableSet_indicesIn_eq hB S)]
    have hS : ∀ S : Finset (Fin N),
        ∫⁻ c, {c | indicesIn B c = S}.indicator (fun c => F (selectPoints S c)) c
          ∂(Measure.pi fun _ : Fin N => ν) = a ^ (N - S.card) * g S.card := by
      intro S
      have hset : {c : Fin N → α | indicesIn B c = S}
          = univ.pi fun i => if i ∈ S then B else Bᶜ :=
        Set.ext fun c => indicesIn_eq_iff c S
      rw [lintegral_indicator (measurableSet_indicesIn_eq hB S), hset, Measure.restrict_pi_pi]
      have he := (S.orderEmbOfFin rfl).injective
      have := lintegral_comp_pi (fun i => ν.restrict (if i ∈ S then B else Bᶜ)) he
        (G := fun d => F ⟨S.card, d⟩) (hF.comp (measurable_sigmaMk _))
      refine this.trans ?_
      congr 1
      · have hc : ∀ i ∈ (Finset.univ.image (S.orderEmbOfFin rfl))ᶜ,
            (ν.restrict (if i ∈ S then B else Bᶜ)) univ = a := by
          intro i hi
          rw [Finset.image_orderEmbOfFin_univ, Finset.mem_compl] at hi
          rw [ite_eq_right hi, Measure.restrict_apply_univ]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, card_compl_image he]
      · have : ((fun i => ν.restrict (if i ∈ S then B else Bᶜ)) ∘ S.orderEmbOfFin rfl)
            = fun _ => ν.restrict B := by
          funext j
          simp only [Function.comp_apply, ite_eq_left (Finset.orderEmbOfFin_mem S rfl j)]
        rw [this]
    rw [Finset.sum_congr rfl fun S _ => hS S, ← Finset.powerset_univ,
      Finset.sum_powerset_apply_card (fun k => a ^ (N - k) * g k)]
    simp [nsmul_eq_mul]
  simp_rw [hinner]
  rw [sum_choose_tsum _ a 0 g]
  refine tsum_congr fun k => ?_
  have hBa : ν univ = ν B + a := (measure_add_measure_compl hB).symm
  have := ofReal_exp_neg_mul_tsum (measure_ne_top ν B) (measure_ne_top ν Bᶜ)
  rw [← ha, ← hBa] at this
  simp only [pow_zero, mul_one]
  rw [this]
  ring

/-! ## Mecke's formula -/

theorem sum_embedding_factorial (k M : ℕ) :
    ((k + M)! : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k ↪ Fin (k + M)) : ℝ≥0∞) = (M ! : ℝ≥0∞)⁻¹ := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_right k M)
  rw [Nat.add_sub_cancel_left] at h
  have h0 : ((k + M).descFactorial k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (Nat.le_add_right k M)).ne'
  have ht : ((k + M).descFactorial k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [← h, Nat.cast_mul, ENNReal.mul_inv (Or.inr ht) (Or.inr h0), mul_assoc,
    ENNReal.inv_mul_cancel h0 ht, mul_one]

open Classical in
/-- **Mecke's formula** for a Poisson process. The sum runs over the ordered tuples of `k` distinct
points of the configuration such that the remaining points avoid the set `T d` of the tuple `d`. -/
theorem lintegral_sum_embedding (ν : Measure α) [IsFiniteMeasure ν] {k : ℕ}
    {G : (Fin k → α) → ℝ≥0∞} (hG : Measurable G) {T : (Fin k → α) → Set α}
    (hT : MeasurableSet {p : (Fin k → α) × α | p.2 ∈ T p.1}) :
    ∫⁻ c, ∑ e : Fin k ↪ Fin c.1,
        (if ∀ i, i ∉ range e → c.2 i ∉ T (c.2 ∘ e) then G (c.2 ∘ e) else 0) ∂poissonProcess ν
      = ∫⁻ d, G d * ENNReal.ofReal (Real.exp (-(ν (T d)).toReal))
          ∂Measure.pi fun _ : Fin k => ν := by
  have hTd : ∀ d, MeasurableSet (T d) := fun d => hT.preimage measurable_prodMk_left
  -- the term of one tuple
  set H : (N : ℕ) → (Fin k ↪ Fin N) → (Fin N → α) → ℝ≥0∞ := fun N e c =>
    if ∀ i, i ∉ range e → c i ∉ T (c ∘ e) then G (c ∘ e) else 0 with hH
  have hHm : ∀ N e, Measurable (H N e) := by
    intro N e
    have he : Measurable fun c : Fin N → α => c ∘ e :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
    refine Measurable.ite ?_ (hG.comp he) measurable_const
    have : {c : Fin N → α | ∀ i, i ∉ range e → c i ∉ T (c ∘ e)}
        = ⋂ (i : Fin N) (_ : i ∉ range e), {c | c i ∈ T (c ∘ e)}ᶜ := by
      ext c
      simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (hT.preimage (he.prodMk (measurable_pi_apply i))).compl
  have hsum : Measurable fun c : Configuration α => ∑ e : Fin k ↪ Fin c.1, H c.1 e c.2 :=
    measurable_of_sigma fun N => by
      change Measurable fun c : Fin N → α => ∑ e : Fin k ↪ Fin N, H N e c
      exact Finset.measurable_sum Finset.univ fun e _ => hHm N e
  have hterm : ∀ N (e : Fin k ↪ Fin N), ∫⁻ c, H N e c ∂(Measure.pi fun _ : Fin N => ν)
      = ∫⁻ d, G d * ν (T d)ᶜ ^ (N - k) ∂Measure.pi fun _ : Fin k => ν := by
    intro N e
    set p : Fin N → Prop := fun i => i ∈ range e with hp
    set ε := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => α) p with hε
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => ν) p
    set σ : Fin k ≃ {i // p i} := Equiv.ofInjective e e.injective with hσ
    let _ : Fintype {i // p i} := Subtype.fintype p
    have hmp' := measurePreserving_piCongrLeft (α := fun _ : {i // p i} => α)
      (fun _ : {i // p i} => ν) σ
    set ψ := MeasurableEquiv.piCongrLeft (fun _ : {i // p i} => α) σ with hψ
    set H' : (Fin k → α) × ({i // ¬p i} → α) → ℝ≥0∞ := fun q =>
      if ∀ i, q.2 i ∉ T q.1 then G q.1 else 0 with hH'
    have hH'm : Measurable H' := by
      refine Measurable.ite ?_ (hG.comp measurable_fst) measurable_const
      have : {q : (Fin k → α) × ({i // ¬p i} → α) | ∀ i, q.2 i ∉ T q.1}
          = ⋂ i, {q | q.2 i ∈ T q.1}ᶜ := by
        ext q
        simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        (hT.preimage (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).compl
    have hHH' : ∀ c, H N e c = H' (ψ.symm (ε c).1, (ε c).2) := by
      intro c
      have h1 : ψ.symm (ε c).1 = c ∘ e := by
        funext j
        simp [hψ, hε, hσ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, 
          MeasurableEquiv.piEquivPiSubtypeProd]
        rfl
      have h2 : (∀ i, i ∉ range e → c i ∉ T (c ∘ e)) ↔ ∀ i : {i // ¬p i}, (ε c).2 i ∉ T (c ∘ e) :=
        ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
      simp only [hH, hH', h1, h2]
    have hcomp : MeasurePreserving (fun c => (ψ.symm (ε c).1, (ε c).2))
        (Measure.pi fun _ : Fin N => ν)
        ((Measure.pi fun _ : Fin k => ν).prod (Measure.pi fun _ : {i // ¬p i} => ν)) :=
      ((MeasurePreserving.symm ψ hmp').prod (MeasurePreserving.id _)).comp hmp
    rw [lintegral_congr hHH', hcomp.lintegral_comp hH'm, lintegral_prod _ hH'm.aemeasurable]
    refine lintegral_congr fun d => ?_
    have hbox : (fun r : {i // ¬p i} → α => H' (d, r))
        = (univ.pi fun _ => (T d)ᶜ).indicator fun _ => G d := by
      funext r
      simp only [hH', indicator_apply, mem_univ_pi, mem_compl_iff]
    have hcard : Fintype.card {i // ¬p i} = N - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
      rw [← Fintype.card_congr σ, Fintype.card_fin]
    rw [hbox, lintegral_indicator_const (MeasurableSet.univ_pi fun _ => (hTd d).compl),
      Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard]
  have hmeas : Measurable fun d : Fin k → α => ν (T d) := measurable_measure_prodMk_left hT
  have hgm : ∀ M : ℕ, Measurable fun d => G d * ν (T d)ᶜ ^ M := by
    intro M
    refine hG.mul (Measurable.pow_const ?_ M)
    exact measurable_measure_prodMk_left (ν := ν) hT.compl
  rw [lintegral_poissonProcess ν hsum]
  have hN : ∀ N, ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (N ! : ℝ≥0∞)⁻¹
      * ∫⁻ c, ∑ e : Fin k ↪ Fin N, H N e c ∂(Measure.pi fun _ : Fin N => ν)
      = ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (N ! : ℝ≥0∞)⁻¹
        * (Fintype.card (Fin k ↪ Fin N)
          * ∫⁻ d, G d * ν (T d)ᶜ ^ (N - k) ∂Measure.pi fun _ : Fin k => ν) := by
    intro N
    rw [lintegral_finsetSum _ fun e _ => hHm N e, Finset.sum_congr rfl fun e _ => hterm N e,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [tsum_congr hN, ← (add_left_injective k).tsum_eq]
  swap
  · intro N hN0
    refine ⟨N - k, Nat.sub_add_cancel (not_lt.1 fun h => hN0 ?_)⟩
    have : Fintype.card (Fin k ↪ Fin N) = 0 := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_eq_zero_iff_lt]
      exact h
    simp [this]
  have hM : ∀ M, ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * ((M + k)! : ℝ≥0∞)⁻¹
      * (Fintype.card (Fin k ↪ Fin (M + k))
        * ∫⁻ d, G d * ν (T d)ᶜ ^ (M + k - k) ∂Measure.pi fun _ : Fin k => ν)
      = ∫⁻ d, ENNReal.ofReal (Real.exp (-(ν univ).toReal)) * (M ! : ℝ≥0∞)⁻¹ * (G d * ν (T d)ᶜ ^ M)
        ∂Measure.pi fun _ : Fin k => ν := by
    intro M
    rw [Nat.add_sub_cancel, lintegral_const_mul _ (hgm M), add_comm M k, ← mul_assoc,
      mul_assoc (ENNReal.ofReal _), sum_embedding_factorial]
  rw [tsum_congr hM, ← lintegral_tsum fun M => ((hgm M).const_mul _).aemeasurable]
  refine lintegral_congr fun d => ?_
  have hsplit : ν univ = ν (T d) + ν (T d)ᶜ := (measure_add_measure_compl (hTd d)).symm
  have := ofReal_exp_neg_mul_tsum (measure_ne_top ν (T d)) (measure_ne_top ν (T d)ᶜ)
  rw [← hsplit] at this
  rw [← this, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun M => by ring

end PhysicsMath.Mathematics
