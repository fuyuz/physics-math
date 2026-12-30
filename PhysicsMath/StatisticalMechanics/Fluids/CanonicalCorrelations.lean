module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import PhysicsMath.StatisticalMechanics.Fluids.Configurations

/-!
# Correlation functions in the canonical state

`N` particles with a pair interaction in the canonical state: the positions have the density
`∏_{i<j} e(x i - x j) / Q_N`. The densities of one and of two particles, `ρ` and `ρ₂`, give the
means of all one-body and two-body quantities: the potential energy and the structure factor.
Everything here is exact.

## Physical assumptions
- The interaction is a stable pair interaction (see `Configurations.lean`).

## Main definitions
- `canonicalMean`: the mean of a function of the positions
- `canonicalDensity`, `canonicalPairDensity`: `ρ(x)` and `ρ₂(x, y)`
- `structureFactor`: `S(k) = ⟨|∑ exp (i k·x j)|²⟩/N`

## Main results
- `canonicalMean_sum`, `canonicalMean_sum_pair`: `⟨∑ g(x i)⟩ = ∫ g ρ` and
  `⟨∑_{i≠j} g(x i, x j)⟩ = ∫∫ g ρ₂`
- `canonicalMean_potentialEnergy`: `⟨U⟩ = ½ ∫∫ u(x - y) ρ₂(x, y)`
- `structureFactor_eq`: `S(k) = 1 + (1/N) ∫∫ ρ₂(x, y) cos (k·(x - y))`

## References
- J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, J. Chem. Phys. **5**, 67
  (1937)
-/

@[expose] public section

open MeasureTheory Finset Real

namespace PhysicsMath.StatisticalMechanics.Fluids

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) {e : X → ℝ} {b : ℝ}
  {N : ℕ}

/-- The mean `⟨F⟩ = ∫ F w / Q_N` of a function of the positions in the canonical state. -/
noncomputable def canonicalMean (e : X → ℝ) (N : ℕ) (F : (Fin N → X) → ℝ) : ℝ :=
  (∫ x, F x * boltzmannWeight e x ∂(Measure.pi fun _ : Fin N => μ)) / configIntegral μ e N

/-- The **density** of particles at `t`. -/
noncomputable def canonicalDensity (e : X → ℝ) (N : ℕ) (t : X) : ℝ :=
  N * insertion μ e (N - 1) ![t] / configIntegral μ e N

/-- The **density of pairs** `ρ₂(t, s)`. -/
noncomputable def canonicalPairDensity (e : X → ℝ) (N : ℕ) (t s : X) : ℝ :=
  N * (N - 1) * e (t - s) * insertion μ e (N - 2) ![s, t] / configIntegral μ e N

variable [MeasurableSub₂ X] [IsFiniteMeasure μ]

variable {μ}

/-- **One-body quantities**: `⟨∑ g(x i)⟩ = ∫ g ρ`. -/
theorem canonicalMean_sum (h : IsStableFactor e b) {g : X → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ t, |g t| ≤ M) :
    canonicalMean μ e (N + 1) (fun x => ∑ i, g (x i))
      = ∫ t, g t * canonicalDensity μ e (N + 1) t ∂μ := by
  rw [canonicalMean, integral_sum_mul_weight h hg hM, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [canonicalDensity, Nat.add_sub_cancel]
  push_cast
  ring

/-- **Two-body quantities**: `⟨∑_{i≠j} g(x i, x j)⟩ = ∫∫ g ρ₂`. -/
theorem canonicalMean_sum_pair (h : IsStableFactor e b) {g : X → X → ℝ}
    (hg : Measurable fun p : X × X => g p.1 p.2) {M : ℝ} (hM : ∀ t s, |g t s| * e (t - s) ≤ M) :
    canonicalMean μ e (N + 2) (fun x => ∑ i, ∑ j ∈ univ.erase i, g (x i) (x j))
      = ∫ t, ∫ s, g t s * canonicalPairDensity μ e (N + 2) t s ∂μ ∂μ := by
  rw [canonicalMean, integral_sum_pair_mul_weight h hg hM, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [← integral_const_mul, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [canonicalPairDensity, Nat.add_sub_cancel]
  push_cast
  ring

/-- The sum over unordered pairs is half the sum over ordered pairs. -/
theorem sum_Ioi_eq_half_sum_erase {f : Fin N → Fin N → ℝ} (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ Ioi i, f i j = (∑ i, ∑ j ∈ univ.erase i, f i j) / 2 := by
  have h1 : ∀ i : Fin N, ∑ j ∈ univ.erase i, f i j
      = ∑ j ∈ Ioi i, f i j + ∑ j ∈ Iio i, f i j := by
    intro i
    rw [← sum_union (disjoint_left.2 fun j h1 h2 => lt_asymm (mem_Ioi.1 h1) (mem_Iio.1 h2))]
    congr 1
    ext j
    simp [lt_or_lt_iff_ne, ne_comm]
  have h2 : ∑ i : Fin N, ∑ j ∈ Iio i, f i j = ∑ i, ∑ j ∈ Ioi i, f i j := by
    rw [sum_comm' (s' := fun j => Ioi j) (t' := univ) (fun i j => by simp)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hf _ _
  simp only [h1, sum_add_distrib, h2]
  ring

/-- **The potential energy**: `⟨∑_{i<j} u(x i - x j)⟩ = ½ ∫∫ u(t - s) ρ₂(t, s)`, for a pair
potential `u` for which `u e` is bounded. -/
theorem canonicalMean_potentialEnergy (h : IsStableFactor e b) {u : X → ℝ} (hu : Measurable u)
    (hue : ∀ t, u (-t) = u t) {M : ℝ} (hM : ∀ t, |u t| * e t ≤ M) :
    canonicalMean μ e (N + 2) (fun x => ∑ i, ∑ j ∈ Ioi i, u (x i - x j))
      = 1 / 2 * ∫ t, ∫ s, u (t - s) * canonicalPairDensity μ e (N + 2) t s ∂μ ∂μ := by
  rw [← canonicalMean_sum_pair h (g := fun t s => u (t - s))
    (hu.comp (measurable_fst.sub measurable_snd)) fun t s => hM (t - s)]
  have hs : ∀ x : Fin (N + 2) → X, ∑ i, ∑ j ∈ Ioi i, u (x i - x j)
      = (∑ i, ∑ j ∈ univ.erase i, u (x i - x j)) / 2 := fun x =>
    sum_Ioi_eq_half_sum_erase fun i j => by rw [← neg_sub, hue]
  simp only [canonicalMean, hs, div_mul_eq_mul_div, integral_div]
  ring

/-! ### The structure factor -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **structure factor** `S(k) = ⟨|∑ exp (i k·x j)|²⟩/N` of `N` particles. -/
noncomputable def structureFactor (μ : Measure E) (e : E → ℝ) (N : ℕ) (k : E) : ℝ :=
  canonicalMean μ e N
    (fun x => ‖∑ j, Complex.exp (inner ℝ k (x j) * Complex.I)‖ ^ 2) / N

theorem structureFactor_nonneg {μ : Measure E} {e : E → ℝ} (h : ∀ t, 0 ≤ e t) (N : ℕ) (k : E) :
    0 ≤ structureFactor μ e N k := by
  refine div_nonneg (div_nonneg ?_ (configIntegral_nonneg h)) N.cast_nonneg
  exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (boltzmannWeight_nonneg h x)

private theorem norm_sum_exp_sq (θ : Fin N → ℝ) :
    ‖∑ j, Complex.exp (θ j * Complex.I)‖ ^ 2
      = N + ∑ i, ∑ j ∈ univ.erase i, cos (θ i - θ j) := by
  have h1 : ‖∑ j, Complex.exp (θ j * Complex.I)‖ ^ 2 = ∑ i, ∑ j, cos (θ i - θ j) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, sum_mul_sum, ← sum_add_distrib, cos_sub]
  have h2 : ∀ i : Fin N, ∑ j, cos (θ i - θ j) = 1 + ∑ j ∈ univ.erase i, cos (θ i - θ j) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i), sub_self, cos_zero]
  rw [h1]
  simp only [h2, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

variable [MeasurableSub₂ E] [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **The structure factor is given by the density of pairs**:
`S(k) = 1 + (1/N) ∫∫ ρ₂(t, s) cos (k·(t - s))`. -/
theorem structureFactor_eq {μ : Measure E} [IsFiniteMeasure μ] {e : E → ℝ}
    (h : IsStableFactor e b) (k : E) (hQ : configIntegral μ e (N + 2) ≠ 0) :
    structureFactor μ e (N + 2) k
      = 1 + (∫ t, ∫ s, cos (inner ℝ k (t - s)) * canonicalPairDensity μ e (N + 2) t s ∂μ ∂μ)
        / (N + 2 : ℕ) := by
  set g : E → E → ℝ := fun t s => cos (inner ℝ k (t - s)) with hg
  have hgm : Measurable fun p : E × E => g p.1 p.2 :=
    continuous_cos.measurable.comp ((measurable_const.inner (measurable_fst.sub measurable_snd)))
  have hM : ∀ t s, |g t s| * e (t - s) ≤ exp (b * 2) := fun t s =>
    (mul_le_of_le_one_left (h.nonneg _) (abs_cos_le_one _)).trans (h.le_exp _)
  have hsq : ∀ x : Fin (N + 2) → E, ‖∑ j, Complex.exp (inner ℝ k (x j) * Complex.I)‖ ^ 2
      = (N + 2 : ℕ) + ∑ i, ∑ j ∈ univ.erase i, g (x i) (x j) := fun x => by
    rw [norm_sum_exp_sq fun j => inner ℝ k (x j)]
    simp only [hg, inner_sub_right]
  have hint : Integrable (fun x : Fin (N + 2) → E =>
      (∑ i, ∑ j ∈ univ.erase i, g (x i) (x j)) * boltzmannWeight e x)
      (Measure.pi fun _ => μ) := by
    refine h.integrable_weight.bdd_mul
      (c := ∑ _i : Fin (N + 2), ∑ _j : Fin (N + 2), (1 : ℝ))
      (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
    · exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        hgm.comp (f := fun x : Fin (N + 2) → E => (x i, x j))
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
      exact (sum_le_sum fun j _ => by exact abs_cos_le_one _).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => zero_le_one)
  have hsplit : canonicalMean μ e (N + 2)
      (fun x => ‖∑ j, Complex.exp (inner ℝ k (x j) * Complex.I)‖ ^ 2)
      = (N + 2 : ℕ) + canonicalMean μ e (N + 2)
        (fun x => ∑ i, ∑ j ∈ univ.erase i, g (x i) (x j)) := by
    simp only [canonicalMean, hsq, add_mul]
    rw [integral_add (h.integrable_weight.const_mul _) hint, integral_const_mul,
      ← configIntegral, add_div, mul_div_assoc, div_self hQ, mul_one]
  rw [structureFactor, hsplit, canonicalMean_sum_pair h hgm hM, add_div,
    div_self (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]

end Structure

end PhysicsMath.StatisticalMechanics.Fluids
