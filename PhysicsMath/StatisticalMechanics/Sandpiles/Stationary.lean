module

public import PhysicsMath.StatisticalMechanics.Canonical.Basic
public import PhysicsMath.StatisticalMechanics.Sandpiles.Operators

/-!
# The stationary state of the sandpile

Grains are added one by one at random sites, each avalanche running to its end. This is a Markov
chain on the stable configurations. Its only stationary distribution is the uniform distribution on
the recurrent configurations, whatever the probabilities of the sites are, as long as every site
can receive a grain.

## Physical assumptions
The rule of toppling of `Toppling.lean`; grains are added at sites chosen independently with
probabilities `p x`, and an avalanche is over before the next grain is added. These are inputs that
describe a model.

## Main definitions
- `grainStep hΔ p μ`: the distribution after one more grain
- `uniformRecurrent hΔ`: the uniform distribution on the recurrent configurations

## Main results
- `grainStep_uniformRecurrent`: it is stationary
- `isDistribution_and_grainStep_eq_iff`: **it is the only stationary distribution**

## References
- D. Dhar, *Self-organized critical state of sandpile automaton models*, Phys. Rev. Lett. **64**,
  1613 (1990)
- D. Dhar, *Theoretical studies of self-organized criticality*, Physica A **369**, 29 (2006)
-/

@[expose] public section

open Finset Matrix
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.Sandpiles

variable {V : Type*} [Fintype V] [DecidableEq V] {Δ : Matrix V V ℤ} {hΔ : IsTopplingMatrix Δ}
  {p : V → ℝ} {μ : StableConfig Δ → ℝ}

/-- One step of the chain: a grain is added at the site `x` with probability `p x`. -/
noncomputable def grainStep (hΔ : IsTopplingMatrix Δ) (p : V → ℝ) (μ : StableConfig Δ → ℝ) :
    StableConfig Δ → ℝ :=
  fun θ => ∑ x, ∑ η, if addGrain hΔ x η = θ then p x * μ η else 0

open scoped Classical in
/-- The uniform distribution on the recurrent configurations. -/
noncomputable def uniformRecurrent (hΔ : IsTopplingMatrix Δ) : StableConfig Δ → ℝ :=
  fun η => if IsRecurrent hΔ η then ((recurrentConfigs hΔ).card : ℝ)⁻¹ else 0

/-- The mean of `f` after one step. -/
theorem sum_grainStep_mul (f : StableConfig Δ → ℝ) :
    ∑ θ, grainStep hΔ p μ θ * f θ = ∑ η, μ η * ∑ x, p x * f (addGrain hΔ x η) := by
  have h : ∀ θ, grainStep hΔ p μ θ * f θ
      = ∑ x, ∑ η, if addGrain hΔ x η = θ then p x * μ η * f θ else 0 := fun θ => by
    simp only [grainStep, sum_mul, ite_mul, zero_mul]
  have h' : ∀ (x : V) (η : StableConfig Δ),
      ∑ θ, (if addGrain hΔ x η = θ then p x * μ η * f θ else 0)
        = μ η * (p x * f (addGrain hΔ x η)) := fun x η => by
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    ring
  simp only [h, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun η _ => h' x η

theorem uniformRecurrent_of_mem {η : StableConfig Δ} (h : η ∈ recurrentConfigs hΔ) :
    uniformRecurrent hΔ η = ((recurrentConfigs hΔ).card : ℝ)⁻¹ :=
  ite_eq_left (mem_recurrentConfigs.1 h)

theorem uniformRecurrent_of_notMem {η : StableConfig Δ} (h : η ∉ recurrentConfigs hΔ) :
    uniformRecurrent hΔ η = 0 :=
  ite_eq_right fun h' => h (mem_recurrentConfigs.2 h')

/-- A mean in the uniform distribution is the average over the recurrent configurations. -/
theorem sum_uniformRecurrent_mul (f : StableConfig Δ → ℝ) :
    ∑ η, uniformRecurrent hΔ η * f η
      = ((recurrentConfigs hΔ).card : ℝ)⁻¹ * ∑ η ∈ recurrentConfigs hΔ, f η := by
  rw [mul_sum, ← sum_subset (subset_univ (recurrentConfigs hΔ))
    fun η _ h => by rw [uniformRecurrent_of_notMem h, zero_mul]]
  exact sum_congr rfl fun η h => by rw [uniformRecurrent_of_mem h]

theorem isDistribution_uniformRecurrent : IsDistribution (uniformRecurrent hΔ) := by
  refine ⟨fun η => ?_, ?_⟩
  · unfold uniformRecurrent
    split_ifs
    exacts [inv_nonneg.2 (Nat.cast_nonneg _), le_rfl]
  · have h := sum_uniformRecurrent_mul (hΔ := hΔ) fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at h
    rw [h, inv_mul_cancel₀]
    exact_mod_cast recurrentConfigs_nonempty.card_pos.ne'

/-- **The uniform distribution on the recurrent configurations is stationary.** -/
theorem grainStep_uniformRecurrent (hp : ∑ x, p x = 1) :
    grainStep hΔ p (uniformRecurrent hΔ) = uniformRecurrent hΔ := by
  funext θ
  have key : ∀ x, ∑ η, (if addGrain hΔ x η = θ then p x * uniformRecurrent hΔ η else 0)
      = p x * uniformRecurrent hΔ θ := fun x => by
    have h := sum_uniformRecurrent_mul (hΔ := hΔ)
      fun η => if addGrain hΔ x η = θ then p x else 0
    have e : ∀ η, (if addGrain hΔ x η = θ then p x * uniformRecurrent hΔ η else 0)
        = uniformRecurrent hΔ η * (if addGrain hΔ x η = θ then p x else 0) := fun η => by
      split_ifs <;> ring
    rw [sum_congr rfl fun η _ => e η, h]
    have hb := bijOn_addGrain (hΔ := hΔ) x
    by_cases hθ : θ ∈ recurrentConfigs hΔ
    · obtain ⟨η₀, h₀, e₀⟩ := hb.surjOn hθ
      rw [sum_eq_single_of_mem η₀ h₀ fun η hη hne =>
        ite_eq_right fun h => hne (hb.injOn hη h₀ (h.trans e₀.symm)), ite_eq_left e₀,
        uniformRecurrent_of_mem hθ, mul_comm]
    · rw [sum_eq_zero fun η hη => ite_eq_right fun h => hθ (by exact_mod_cast h ▸ hb.mapsTo hη),
        uniformRecurrent_of_notMem hθ, mul_zero, mul_zero]
  simp only [grainStep, key, ← sum_mul, hp, one_mul]

/-- What a stationary distribution can reach in one step it gives positive probability. -/
private theorem pos_addGrain (hp : ∀ x, 0 < p x) (hμ : IsDistribution μ)
    (hs : grainStep hΔ p μ = μ) {η : StableConfig Δ} (h : 0 < μ η) (x : V) :
    0 < μ (addGrain hΔ x η) := by
  have hnn : ∀ (y : V) (θ ζ : StableConfig Δ),
      0 ≤ if addGrain hΔ y ζ = θ then p y * μ ζ else 0 := fun y θ ζ => by
    split_ifs
    exacts [mul_nonneg (hp y).le (hμ.nonneg ζ), le_rfl]
  have h1 := single_le_sum (s := univ) (fun ζ _ => hnn x (addGrain hΔ x η) ζ) (mem_univ η)
  have h2 := single_le_sum (s := univ)
    (f := fun y => ∑ ζ, if addGrain hΔ y ζ = addGrain hΔ x η then p y * μ ζ else 0)
    (fun y _ => sum_nonneg fun ζ _ => hnn y _ ζ) (mem_univ x)
  rw [ite_eq_left rfl] at h1
  exact (mul_pos (hp x) h).trans_le ((h1.trans h2).trans_eq (congrFun hs _))

/-- **A stationary distribution gives no weight to configurations that are not recurrent.** -/
theorem eq_zero_of_not_isRecurrent (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hμ : IsDistribution μ) (hs : grainStep hΔ p μ = μ) {η : StableConfig Δ}
    (hη : ¬IsRecurrent hΔ η) : μ η = 0 := by
  classical
  set T : StableConfig Δ → ℝ := fun θ => if IsRecurrent hΔ θ then 0 else 1 with hT
  have hle : ∀ θ : StableConfig Δ, ∑ x, p x * T (addGrain hΔ x θ) ≤ T θ := fun θ => by
    by_cases hθ : IsRecurrent hΔ θ
    · have h : ∀ x, T (addGrain hΔ x θ) = 0 := fun x => ite_eq_left (hθ.addGrains _)
      rw [show T θ = 0 from ite_eq_left hθ]
      exact (sum_eq_zero fun x _ => by rw [h, mul_zero]).le
    · refine (sum_le_sum fun x _ => mul_le_of_le_one_right (hp x).le ?_).trans ?_
      · simp only [hT]
        split_ifs <;> norm_num
      · rw [hp1]
        exact (ite_eq_right hθ).ge
  have hzero : ∑ θ, μ θ * (T θ - ∑ x, p x * T (addGrain hΔ x θ)) = 0 := by
    have h := sum_grainStep_mul (hΔ := hΔ) (p := p) (μ := μ) T
    rw [hs] at h
    simp only [mul_sub, sum_sub_distrib, ← h, sub_self]
  have hterm := (sum_eq_zero_iff_of_nonneg fun θ _ =>
    mul_nonneg (hμ.nonneg θ) (sub_nonneg.2 (hle θ))).1 hzero
  -- a weighted configuration that is not recurrent only leads to such configurations
  have step : ∀ θ : StableConfig Δ, 0 < μ θ → ¬IsRecurrent hΔ θ → ∀ x,
      0 < μ (addGrain hΔ x θ) ∧ ¬IsRecurrent hΔ (addGrain hΔ x θ) := by
    intro θ hθ hr x
    refine ⟨pos_addGrain hp hμ hs hθ x, fun hx => ?_⟩
    have h1 := (mul_eq_zero.1 (hterm θ (mem_univ θ))).resolve_left hθ.ne'
    have h2 : ∑ y, p y * T (addGrain hΔ y θ) < ∑ y, p y := by
      refine sum_lt_sum (fun y _ => mul_le_of_le_one_right (hp y).le ?_) ⟨x, mem_univ x, ?_⟩
      · simp only [hT]
        split_ifs <;> norm_num
      · rw [show T (addGrain hΔ x θ) = 0 from ite_eq_left hx, mul_zero]
        exact hp x
    have h3 : T θ = 1 := ite_eq_right hr
    linarith
  by_contra h0
  have hpos : 0 < μ η := (hμ.nonneg η).lt_of_ne' h0
  have all : ∀ ξ, 0 < μ (addGrains hΔ ξ η) ∧ ¬IsRecurrent hΔ (addGrains hΔ ξ η) := by
    refine grains_induction (by rw [addGrains_zero]; exact ⟨hpos, hη⟩) fun ξ x ih => ?_
    rw [← addGrains_addGrains]
    exact step _ ih.1 ih.2 x
  exact (all _).2 (by rw [addGrains_toNat_maxConfig]; exact isRecurrent_maxConfig)

/-- **The only stationary distribution is the uniform one on the recurrent configurations.** -/
theorem eq_uniformRecurrent (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hμ : IsDistribution μ)
    (hs : grainStep hΔ p μ = μ) : μ = uniformRecurrent hΔ := by
  have h0 : ∀ η, η ∉ recurrentConfigs hΔ → μ η = 0 := fun η h =>
    eq_zero_of_not_isRecurrent hp hp1 hμ hs fun h' => h (mem_recurrentConfigs.2 h')
  obtain ⟨θ, hθ, hmax⟩ := exists_max_image (recurrentConfigs hΔ) μ recurrentConfigs_nonempty
  set M := μ θ with hM
  -- the maximum spreads to the predecessors
  have step : ∀ (x : V), ∀ η ∈ recurrentConfigs hΔ, μ (addGrain hΔ x η) = M → μ η = M := by
    intro x η hη hx
    have hR : addGrain hΔ x η ∈ recurrentConfigs hΔ := (bijOn_addGrain x).mapsTo hη
    -- at a recurrent configuration every step has one recurrent predecessor
    have key : ∀ y, ∀ η₀ ∈ recurrentConfigs hΔ, addGrain hΔ y η₀ = addGrain hΔ x η →
        ∑ ζ, (if addGrain hΔ y ζ = addGrain hΔ x η then p y * μ ζ else 0) = p y * μ η₀ := by
      intro y η₀ h₀ e₀
      rw [sum_eq_single_of_mem η₀ (mem_univ _), ite_eq_left e₀]
      intro ζ _ hne
      split_ifs with h
      · have : ζ ∉ recurrentConfigs hΔ := fun hζ =>
          hne ((bijOn_addGrain y).injOn hζ h₀ (h.trans e₀.symm))
        rw [h0 ζ this, mul_zero]
      · rfl
    have pre : ∀ y, ∃ η₀ ∈ recurrentConfigs hΔ, addGrain hΔ y η₀ = addGrain hΔ x η := fun y =>
      (bijOn_addGrain y).surjOn hR
    choose f hf hfe using pre
    have hsum : ∑ y, p y * (M - μ (f y)) = 0 := by
      have h := congrFun hs (addGrain hΔ x η)
      rw [grainStep, sum_congr rfl fun y _ => key y (f y) (hf y) (hfe y), hx] at h
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul, h, sub_self]
    have h := (sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hp y).le (sub_nonneg.2 (hmax _ (hf y)))).1 hsum x (mem_univ x)
    have e : f x = η := (bijOn_addGrain x).injOn (hf x) hη (hfe x)
    rw [e] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (hp x).ne')).symm
  have back : ∀ ξ, ∀ η ∈ recurrentConfigs hΔ, μ (addGrains hΔ ξ η) = M → μ η = M := by
    refine grains_induction (fun η _ h => by rwa [addGrains_zero] at h) fun ξ x ih η hη h => ?_
    rw [add_comm, ← addGrains_addGrains] at h
    exact step x η hη (ih _ ((bijOn_addGrain x).mapsTo hη) h)
  have hconst : ∀ η ∈ recurrentConfigs hΔ, μ η = M := fun η hη => by
    obtain ⟨ξ, h⟩ := mem_recurrentConfigs.1 hθ η
    exact back ξ η hη (by rw [h])
  have hcard : (recurrentConfigs hΔ).card * M = 1 := by
    rw [← hμ.sum_eq_one, ← sum_subset (subset_univ (recurrentConfigs hΔ)) fun η _ h => h0 η h,
      sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  funext η
  by_cases hη : η ∈ recurrentConfigs hΔ
  · rw [uniformRecurrent_of_mem hη, hconst η hη]
    exact eq_inv_of_mul_eq_one_right hcard
  · rw [uniformRecurrent_of_notMem hη, h0 η hη]

/-- **The stationary state of the sandpile** (Dhar): a distribution is stationary if and only if
it is the uniform distribution on the recurrent configurations. -/
theorem isDistribution_and_grainStep_eq_iff (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) :
    IsDistribution μ ∧ grainStep hΔ p μ = μ ↔ μ = uniformRecurrent hΔ :=
  ⟨fun h => eq_uniformRecurrent hp hp1 h.1 h.2, fun h =>
    h ▸ ⟨isDistribution_uniformRecurrent, grainStep_uniformRecurrent hp1⟩⟩

end PhysicsMath.StatisticalMechanics.Sandpiles
