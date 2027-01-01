module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import PhysicsMath.QuantumMechanics.Nonlocality.Postulates

/-!
# Local models

## Main results
- `isLocal_iff_exists_weights`: a local model exists exactly if `p` is a mixture of deterministic
  strategies, so probabilistic local models can be replaced by deterministic ones
- `IsLocalHiddenVariableModel.isLocal`: this holds for hidden variables in any universe
- `isLocal_iff_exists_joint_distribution`: **Fine's theorem**, first half: a local model exists
  exactly if there is one joint distribution of the outcomes for all settings, `(a_x)` and `(b_y)`,
  that has `p` as its marginals
- `IsLocal.isBehaviour`, `IsLocal.isNoSignalling`: local implies no-signalling

## References
- A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48,
  291 (1982)
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.QuantumMechanics.Nonlocality

universe u v w z

variable {A : Type u} {B : Type v} {X : Type w} {Y : Type z}
variable [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
variable [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq B] [Fintype B] [Fintype Y] [DecidableEq Y] in
/-- Summing the product distribution `∏ x, P (f x) x` over the functions `f` with `f x₀ = a`
gives `P a x₀`. -/
theorem sum_prod_ite_eq (P : A → X → ℝ) (hP : ∀ x, ∑ a, P a x = 1) (x₀ : X) (a : A) :
    ∑ f : X → A, (∏ x, P (f x) x) * (if f x₀ = a then 1 else 0) = P a x₀ := by
  have h : ∀ f : X → A, (∏ x, P (f x) x) * (if f x₀ = a then 1 else 0)
      = ∏ x, P (f x) x * (if x = x₀ then (if f x = a then 1 else 0) else 1) := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ x₀,
      ite_eq_left (Finset.mem_univ _)]
  simp only [h]
  rw [← Fintype.prod_sum (fun x a' => P a' x * (if x = x₀ then (if a' = a then 1 else 0) else 1)),
    Finset.prod_eq_single x₀]
  · simp
  · intro x _ hx
    simp [hx, hP]
  · simp

/-- `p` is the mixture of the deterministic strategies `(f, g)` with the weights `q (f, g)`.
Equivalently, `q` is a joint distribution of the outcomes for all settings, with marginals `p`. -/
structure IsDeterministicMixture (q : (X → A) × (Y → B) → ℝ) (p : Behaviour A B X Y) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ s, 0 ≤ q s
  /-- Weights sum to one. -/
  sum_eq_one : ∑ s, q s = 1
  /-- `p` is the mixture. -/
  eq_sum : ∀ a b x y, p a b x y = ∑ s, q s * deterministic s.1 s.2 a b x y

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A deterministic strategy has nonnegative probabilities. -/
theorem deterministic_nonneg (f : X → A) (g : Y → B) (a : A) (b : B) (x : X) (y : Y) :
    0 ≤ deterministic f g a b x y := by
  unfold deterministic
  positivity

namespace IsLocalHiddenVariableModel

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {PA : A → X → Λ → ℝ}
  {PB : B → Y → Λ → ℝ} {p : Behaviour A B X Y}

/-- **Local models can be replaced by deterministic ones**: the weight of the strategy `(f, g)` is
the average of `∏ x, PA (f x) x · ∏ y, PB (g y) y`. -/
theorem exists_weights (h : IsLocalHiddenVariableModel μ PA PB p) :
    ∃ q, IsDeterministicMixture q p := by
  have := h.isProbability
  let W : (X → A) × (Y → B) → Λ → ℝ := fun s l =>
    (∏ x, PA (s.1 x) x l) * ∏ y, PB (s.2 y) y l
  have hW0 : ∀ s l, 0 ≤ W s l := fun s l =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => h.nonneg_fst _ _ _)
      (Finset.prod_nonneg fun _ _ => h.nonneg_snd _ _ _)
  have hW1 : ∀ l, ∑ s, W s l = 1 := fun l => by
    rw [Fintype.sum_prod_type]
    simp only [W, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (fun x a => PA a x l), ← Fintype.prod_sum (fun y b => PB b y l)]
    simp [h.sum_fst, h.sum_snd]
  have hWm : ∀ s, Measurable (W s) := fun s =>
    (Finset.measurable_prod _ fun x _ => h.measurable_fst _ _).mul
      (Finset.measurable_prod _ fun y _ => h.measurable_snd _ _)
  have hWi : ∀ s, Integrable (W s) μ := fun s => by
    refine Integrable.of_bound (hWm s).aestronglyMeasurable 1 (ae_of_all _ fun l => ?_)
    rw [Real.norm_of_nonneg (hW0 s l), ← hW1 l]
    exact Finset.single_le_sum (fun t _ => hW0 t l) (Finset.mem_univ s)
  refine ⟨fun s => ∫ l, W s l ∂μ, fun s => integral_nonneg (hW0 s), ?_, fun a b x y => ?_⟩
  · rw [← integral_finsetSum _ fun s _ => hWi s]
    simp [hW1]
  · have key : ∀ l, ∑ s, W s l * deterministic s.1 s.2 a b x y = PA a x l * PB b y l := by
      intro l
      rw [← sum_prod_ite_eq (fun a x => PA a x l) (fun x => h.sum_fst x l) x a,
        ← sum_prod_ite_eq (fun b y => PB b y l) (fun y => h.sum_snd y l) y b,
        Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      simp only [W, deterministic]
      ring
    rw [h.eq_integral]
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun s _ => (hWi s).mul_const _]
    simp only [key]

end IsLocalHiddenVariableModel

/-- A mixture of deterministic strategies is a local hidden variable model, with the strategy as
the hidden variable. -/
theorem IsDeterministicMixture.isLocal {q : (X → A) × (Y → B) → ℝ} {p : Behaviour A B X Y}
    (h : IsDeterministicMixture q p) : IsLocal p := by
  let _ : MeasurableSpace ((X → A) × (Y → B)) := ⊤
  have _ : DiscreteMeasurableSpace ((X → A) × (Y → B)) := ⟨fun _ => trivial⟩
  let μ : Measure ((X → A) × (Y → B)) := ∑ s, ENNReal.ofReal (q s) • Measure.dirac s
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => h.nonneg s, h.sum_eq_one, ENNReal.ofReal_one]⟩
  refine ⟨(X → A) × (Y → B), ⊤, μ, fun a x s => if s.1 x = a then 1 else 0,
    fun b y s => if s.2 y = b then 1 else 0, hμ, fun _ _ => .of_discrete,
    fun _ _ => .of_discrete, fun _ _ _ => by positivity, fun _ _ _ => by positivity,
    fun _ _ => by simp, fun _ _ => by simp, fun a b x y => ?_⟩
  rw [h.eq_sum, integral_finsetSum_measure fun s _ =>
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h.nonneg s), smul_eq_mul,
    deterministic]

omit [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- A local model with a hidden variable in any universe shows that `p` is local. -/
theorem IsLocalHiddenVariableModel.isLocal {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    {PA : A → X → Λ → ℝ} {PB : B → Y → Λ → ℝ} {p : Behaviour A B X Y}
    (h : IsLocalHiddenVariableModel μ PA PB p) : IsLocal p := by
  classical
  obtain ⟨_, hq⟩ := h.exists_weights
  exact hq.isLocal

/-- A local model exists exactly if `p` is a mixture of deterministic strategies. -/
theorem isLocal_iff_exists_weights {p : Behaviour A B X Y} :
    IsLocal p ↔ ∃ q, IsDeterministicMixture q p :=
  ⟨fun ⟨_, _, _, _, _, h⟩ => h.exists_weights, fun ⟨_, h⟩ => h.isLocal⟩

/-- **Fine's theorem**, first half: a local model exists exactly if there is a joint distribution
of the outcomes `(a_x)` and `(b_y)` for all settings whose marginal on `(a_x, b_y)` is
`p · · x y`. -/
theorem isLocal_iff_exists_joint_distribution {p : Behaviour A B X Y} :
    IsLocal p ↔ ∃ q : (X → A) × (Y → B) → ℝ, (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 ∧
      ∀ a b x y, p a b x y = ∑ s with s.1 x = a ∧ s.2 y = b, q s := by
  have h : ∀ (q : (X → A) × (Y → B) → ℝ) a b x y,
      ∑ s, q s * deterministic s.1 s.2 a b x y = ∑ s with s.1 x = a ∧ s.2 y = b, q s := by
    intro q a b x y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h₁ : s.1 x = a <;> by_cases h₂ : s.2 y = b <;> simp [deterministic, h₁, h₂]
  rw [isLocal_iff_exists_weights]
  exact ⟨fun ⟨q, hq⟩ => ⟨q, hq.nonneg, hq.sum_eq_one, fun a b x y => by rw [hq.eq_sum, h]⟩,
    fun ⟨q, h0, h1, h2⟩ => ⟨q, h0, h1, fun a b x y => by rw [h2, h]⟩⟩

omit [Fintype A] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The first party's marginal of a deterministic strategy. -/
theorem sum_deterministic_snd (f : X → A) (g : Y → B) (a : A) (x : X) (y : Y) :
    ∑ b, deterministic f g a b x y = if f x = a then 1 else 0 := by
  simp [deterministic]

omit [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The second party's marginal of a deterministic strategy. -/
theorem sum_deterministic_fst (f : X → A) (g : Y → B) (b : B) (x : X) (y : Y) :
    ∑ a, deterministic f g a b x y = if g y = b then 1 else 0 := by
  simp [deterministic]

namespace IsDeterministicMixture

variable {q : (X → A) × (Y → B) → ℝ} {p : Behaviour A B X Y}

/-- The first party's marginal of a mixture. -/
theorem marginalFst_eq (h : IsDeterministicMixture q p) (a : A) (x : X) (y : Y) :
    marginalFst p a x y = ∑ s, q s * if s.1 x = a then 1 else 0 := by
  simp only [marginalFst, h.eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_deterministic_snd]

/-- The second party's marginal of a mixture. -/
theorem marginalSnd_eq (h : IsDeterministicMixture q p) (b : B) (x : X) (y : Y) :
    marginalSnd p b x y = ∑ s, q s * if s.2 y = b then 1 else 0 := by
  simp only [marginalSnd, h.eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_deterministic_fst]

/-- A mixture consists of probability distributions. -/
theorem isBehaviour (h : IsDeterministicMixture q p) : IsBehaviour p where
  nonneg a b x y := by
    rw [h.eq_sum]
    exact Finset.sum_nonneg fun s _ =>
      mul_nonneg (h.nonneg s) (deterministic_nonneg _ _ _ _ _ _)
  sum_eq_one x y := by
    change ∑ a, marginalFst p a x y = 1
    simp only [h.marginalFst_eq]
    rw [Finset.sum_comm]
    simp [h.sum_eq_one]

/-- A mixture satisfies no-signalling. -/
theorem isNoSignalling (h : IsDeterministicMixture q p) : IsNoSignalling p :=
  ⟨fun a x y y' => by rw [h.marginalFst_eq, h.marginalFst_eq],
    fun b x x' y => by rw [h.marginalSnd_eq, h.marginalSnd_eq]⟩

end IsDeterministicMixture

/-! ### Consequences for the observed probabilities

These hold for any sets of settings, also infinite ones. -/

namespace IsLocalHiddenVariableModel

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ} {PA : A → X → Λ → ℝ}
  {PB : B → Y → Λ → ℝ} {p : Behaviour A B X Y}

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- The joint response probability for a value of the hidden variable is integrable. -/
theorem integrable_mul (h : IsLocalHiddenVariableModel μ PA PB p) (a : A) (b : B) (x : X)
    (y : Y) : Integrable (fun l => PA a x l * PB b y l) μ := by
  have := h.isProbability
  refine Integrable.of_bound
    ((h.measurable_fst a x).mul (h.measurable_snd b y)).aestronglyMeasurable 1
    (ae_of_all _ fun l => ?_)
  have h1 : PA a x l ≤ 1 :=
    (Finset.single_le_sum (fun a' _ => h.nonneg_fst a' x l) (Finset.mem_univ a)).trans_eq
      (h.sum_fst x l)
  have h2 : PB b y l ≤ 1 :=
    (Finset.single_le_sum (fun b' _ => h.nonneg_snd b' y l) (Finset.mem_univ b)).trans_eq
      (h.sum_snd y l)
  rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg_fst _ _ _) (h.nonneg_snd _ _ _))]
  exact (mul_le_of_le_one_left (h.nonneg_snd _ _ _) h1).trans h2

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- The first party's marginal is the average of its response probability. -/
theorem marginalFst_eq_integral (h : IsLocalHiddenVariableModel μ PA PB p) (a : A) (x : X)
    (y : Y) : marginalFst p a x y = ∫ l, PA a x l ∂μ := by
  simp only [marginalFst, h.eq_integral]
  rw [← integral_finsetSum _ fun b _ => h.integrable_mul a b x y]
  simp only [← Finset.mul_sum, h.sum_snd, mul_one]

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- The second party's marginal is the average of its response probability. -/
theorem marginalSnd_eq_integral (h : IsLocalHiddenVariableModel μ PA PB p) (b : B) (x : X)
    (y : Y) : marginalSnd p b x y = ∫ l, PB b y l ∂μ := by
  simp only [marginalSnd, h.eq_integral]
  rw [← integral_finsetSum _ fun a _ => h.integrable_mul a b x y]
  simp only [← Finset.sum_mul, h.sum_fst, one_mul]

end IsLocalHiddenVariableModel

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- A local `p` consists of probability distributions. -/
theorem IsLocal.isBehaviour {p : Behaviour A B X Y} (h : IsLocal p) : IsBehaviour p := by
  obtain ⟨_, _, μ, PA, PB, h⟩ := h
  have := h.isProbability
  refine ⟨fun a b x y => ?_, fun x y => ?_⟩
  · rw [h.eq_integral]
    exact integral_nonneg fun l => mul_nonneg (h.nonneg_fst _ _ _) (h.nonneg_snd _ _ _)
  · simp only [h.eq_integral]
    have hi := fun a => integrable_finsetSum Finset.univ fun b _ => h.integrable_mul a b x y
    simp only [← integral_finsetSum _ fun b _ => h.integrable_mul _ b x y]
    rw [← integral_finsetSum _ fun a _ => hi a]
    simp [← Finset.sum_mul_sum, h.sum_fst, h.sum_snd]

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] in
/-- **Local implies no-signalling.** -/
theorem IsLocal.isNoSignalling {p : Behaviour A B X Y} (h : IsLocal p) : IsNoSignalling p := by
  obtain ⟨_, _, _, _, _, h⟩ := h
  exact ⟨fun a x y y' => by rw [h.marginalFst_eq_integral, h.marginalFst_eq_integral],
    fun b x x' y => by rw [h.marginalSnd_eq_integral, h.marginalSnd_eq_integral]⟩

end PhysicsMath.QuantumMechanics.Nonlocality
