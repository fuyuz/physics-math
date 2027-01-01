module

public import PhysicsMath.ParticlePhysics.Jets.ThreePartonRate
public import PhysicsMath.ParticlePhysics.Jets.ThrustDistribution

/-!
# Jet rates and the cancellation of the infrared divergences

An event of three partons counts as three jets if every pair has an invariant mass
`(pⱼ+p_k)² > y s` (the JADE criterion), that is `1 - xᵢ > y` for all three, or `T < 1 - y`. The
rate of three jets is `Γ₀ (C_F α_s/2π)` times

`(3-6y) ln(y/(1-2y)) + 2 ln²(y/(1-y)) + 5/2 - 6y - 9y²/2 + 4 Li₂(y/(1-y)) - π²/3`

for `0 < y ≤ 1/3`, and zero for `y ≥ 1/3`. For `y → 0` it is
`2 ln² y + 3 ln y + 5/2 - π²/3 + o(1)`.

Without a cut a gluon of mass `μ` gives, with `β = μ²/s`, the real rate
`Γ₀ (C_F α_s/2π) (ln² β + 3 ln β + 5 - π²/3 + o(1))`. The loop with a virtual gluon of the same
mass gives `Γ₀ (C_F α_s/2π) (-ln² β - 3 ln β - 7/2 + π²/3 + o(1))`, and in the sum all the
logarithms cancel: `Γ = Γ₀ (1 + α_s/π)`. The two-jet fraction to this order is then one minus the
three-jet fraction.

## Physical assumptions
Those of `ThreePartonRate.lean`. **The virtual correction is an input** (a loop integral), not
derived here: it enters `tendsto_totalRate` as a hypothesis on a function `V`.

## Main definitions
- `ThreeJets`, `threeJetRegion`, `threeJetIntegral`

## Main results
- `threeJets_iff`: the criterion in the fractions of the energy
- `isDecayRate_threeJets_iff`: **the rate of three jets** is finite
- `threeJetIntegral_eq`, `tendsto_threeJetIntegral_sub_logs`, `threeJetIntegral_anti`,
  `threeJetIntegral_eq_zero`
- `tendsto_totalRate`: **the divergences cancel and leave `1 + α_s/π`**

## Not covered
Hadronization, higher orders, the running of `α_s`, modern jet algorithms. The theorem of
Kinoshita and of Lee and Nauenberg, which states that such sums over degenerate states are finite
in every order, is not proved.

## References
- G. Sterman, S. Weinberg, *Jets from quantum chromodynamics*, Phys. Rev. Lett. **39**, 1436
  (1977)
- T. Kinoshita, *Mass singularities of Feynman amplitudes*, J. Math. Phys. **3**, 650 (1962)
- T. D. Lee, M. Nauenberg, *Degenerate systems and mass singularities*, Phys. Rev. **133**, B1549
  (1964)
- W. Bartel et al. (JADE), *Experimental studies on multijet production in e⁺e⁻ annihilation at
  PETRA energies*, Z. Phys. C **33**, 23 (1986)
- G. Kramer, B. Lampe, *Jet cross sections in e⁺e⁻ annihilation*, Fortschr. Phys. **37**, 161
  (1989)
- R. D. Field, *Applications of Perturbative QCD* (1989), for the calculation with a massive gluon
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open MeasureTheory Filter Set Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Partons
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The **JADE criterion** for the quark `p`, the antiquark `q` and the massless gluon `-p - q`:
the square of the invariant mass of every pair exceeds `y E²`. -/
def ThreeJets (y : ℝ) (p q : Momentum) : Prop :=
  ∀ a b : FourVector,
    (a, b) ∈ [(fourMomentum 0 p, fourMomentum 0 q), (fourMomentum 0 p, fourMomentum 0 (-p - q)),
      (fourMomentum 0 q, fourMomentum 0 (-p - q))] →
    y * totalEnergy 0 p q ^ 2 < minkowski (a + b) (a + b)

/-- The fractions of three jets, `1 - xᵢ > y`. -/
def threeJetRegion (y : ℝ) : Set (ℝ × ℝ) := {x | maxFraction x < 1 - y}

/-- The rate of three jets in units of `Γ₀ C_F α_s/2π`. -/
noncomputable def threeJetIntegral (y : ℝ) : ℝ := ∫ x in threeJetRegion y, vectorPoles x

/-- The square of the invariant mass of a pair is `s (1 - x)` of the third parton. -/
private theorem pair_invariant (p q : Momentum) :
    let E := totalEnergy 0 p q
    let P := fourMomentum 0 p
    let Q := fourMomentum 0 q
    let K := fourMomentum 0 (-p - q)
    minkowski (P + Q) (P + Q) = E ^ 2 - 2 * E * ‖-p - q‖ ∧
      minkowski (P + K) (P + K) = E ^ 2 - 2 * E * ‖q‖ ∧
      minkowski (Q + K) (Q + K) = E ^ 2 - 2 * E * ‖p‖ := by
  intro E P Q K
  have hE : E = ‖p‖ + ‖q‖ + ‖-p - q‖ := by
    simp only [E, totalEnergy, particleEnergy_massless]
  have key : ∀ a b : Momentum,
      minkowski (fourMomentum 0 a + fourMomentum 0 b) (fourMomentum 0 a + fourMomentum 0 b)
        = (‖a‖ + ‖b‖) ^ 2 - ‖a + b‖ ^ 2 := fun a b => by
    have h : ∀ c : Momentum, minkowski (fourMomentum 0 c) (fourMomentum 0 c) = 0 := fun c => by
      rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]
    simp only [map_add, LinearMap.add_apply]
    rw [h, h, minkowski_comm (fourMomentum 0 b), minkowski_massless, norm_add_sq_real]
    ring
  have h1 : p + q = -(-p - q) := by abel
  have h2 : p + (-p - q) = -q := by abel
  have h3 : q + (-p - q) = -p := by abel
  refine ⟨?_, ?_, ?_⟩
  · simp only [P, Q, key, h1, norm_neg (-p - q), hE]
    ring
  · simp only [P, K, key, h2, norm_neg q, hE]
    ring
  · simp only [Q, K, key, h3, norm_neg p, hE]
    ring

/-- **The criterion in the fractions of the energy**: `max xᵢ < 1 - y`. -/
theorem threeJets_iff {y : ℝ} {p q : Momentum} (hE : 0 < totalEnergy 0 p q) :
    ThreeJets y p q ↔ energyFractions 0 p q ∈ threeJetRegion y := by
  obtain ⟨h3, h2, h1⟩ := pair_invariant p q
  set E := totalEnergy 0 p q with hE'
  have e : E = ‖p‖ + ‖q‖ + ‖-p - q‖ := by
    simp only [hE', totalEnergy, particleEnergy_massless]
  have key : ∀ r : ℝ, y * E ^ 2 < E ^ 2 - 2 * E * r ↔ 2 * r / E < 1 - y := fun r => by
    rw [div_lt_iff₀ hE]
    constructor
    · intro h
      refine lt_of_mul_lt_mul_left ?_ hE.le
      linear_combination h
    · intro h
      linear_combination mul_lt_mul_of_pos_left h hE
  have x3 : 2 - 2 * ‖p‖ / E - 2 * ‖q‖ / E = 2 * ‖-p - q‖ / E := by
    rw [eq_div_iff hE.ne']
    field_simp
    rw [e]
    ring
  simp only [ThreeJets, threeJetRegion, mem_ofPred_eq, maxFraction, energyFractions, ← hE',
    max_lt_iff, x3, ← key, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h1 ▸ h _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)), h2 ▸ h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      h3 ▸ h _ _ (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨a1, a2, a3⟩ a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rwa [h3]
    · rwa [h2]
    · rwa [h1]

theorem measurableSet_threeJetRegion (y : ℝ) : MeasurableSet (threeJetRegion y) :=
  measurableSet_lt measurable_maxFraction measurable_const

theorem threeJetRegion_subset_cutTriangle (y : ℝ) : threeJetRegion y ⊆ cutTriangle y := by
  intro x hx
  simp only [threeJetRegion, mem_ofPred_eq, maxFraction, max_lt_iff] at hx
  exact ⟨hx.1.le, hx.2.1.le, by linarith [hx.2.2]⟩

theorem partonTriangle_inter_threeJetRegion {y : ℝ} (hy : 0 ≤ y) :
    partonTriangle ∩ threeJetRegion y = threeJetRegion y :=
  inter_eq_right.2 ((threeJetRegion_subset_cutTriangle y).trans
    (cutTriangle_subset_partonTriangle hy))

theorem integrableOn_threeJetRegion {y : ℝ} (hy : 0 < y) :
    IntegrableOn vectorPoles (threeJetRegion y) :=
  (integrableOn_vectorPoles hy).mono_set (threeJetRegion_subset_cutTriangle y)

/-- The boundary of the cut triangle has no area. -/
private theorem threeJetRegion_ae_eq (y : ℝ) : threeJetRegion y =ᵐ[volume] cutTriangle y := by
  have h1 : volume {x : ℝ × ℝ | x.1 = 1 - y} = 0 := by
    have : {x : ℝ × ℝ | x.1 = 1 - y} = {1 - y} ×ˢ univ := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume {x : ℝ × ℝ | x.2 = 1 - y} = 0 := by
    have : {x : ℝ × ℝ | x.2 = 1 - y} = univ ×ˢ {1 - y} := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have h3 : volume {x : ℝ × ℝ | x.1 + x.2 = 1 + y} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    have : ∀ a : ℝ, Prod.mk a ⁻¹' {x : ℝ × ℝ | x.1 + x.2 = 1 + y} = {1 + y - a} := fun a => by
      ext b
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    simp only [this, Real.volume_singleton, lintegral_zero]
  refine ae_eq_set.2 ⟨by
    rw [sdiff_eq_empty.2 (threeJetRegion_subset_cutTriangle y), measure_empty], ?_⟩
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null (measure_union_null h1 h2) h3)
  obtain ⟨⟨a, b, c⟩, hx⟩ := hx
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or] at h
  refine hx ?_
  simp only [threeJetRegion, mem_ofPred_eq, maxFraction, max_lt_iff]
  exact ⟨a.lt_of_ne h.1.1, b.lt_of_ne h.1.2, by linarith [c.lt_of_ne' h.2]⟩

/-- **The rate of three jets in closed form.** -/
theorem threeJetIntegral_eq {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1 / 3) :
    threeJetIntegral y = vectorCut y := by
  rw [threeJetIntegral, setIntegral_congr_set (threeJetRegion_ae_eq y),
    integral_cutTriangle_vectorPoles hy hy']

/-- There are no three jets for `y ≥ 1/3`. -/
theorem threeJetIntegral_eq_zero {y : ℝ} (hy : 1 / 3 ≤ y) : threeJetIntegral y = 0 := by
  have : threeJetRegion y = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    simp only [threeJetRegion, mem_ofPred_eq, maxFraction, max_lt_iff] at hx
    linarith [hx.1, hx.2.1, hx.2.2]
  rw [threeJetIntegral, this, setIntegral_empty]

/-- A finer resolution finds more jets. -/
theorem threeJetIntegral_anti : AntitoneOn threeJetIntegral (Ioi 0) := by
  intro y hy y' _ h
  refine setIntegral_mono_set (integrableOn_threeJetRegion hy) ?_ ?_
  · refine (ae_restrict_iff' (measurableSet_threeJetRegion y)).2 (ae_of_all _ fun x hx => ?_)
    exact vectorPoles_nonneg
      (cutTriangle_subset_partonTriangle (le_of_lt hy) (threeJetRegion_subset_cutTriangle y hx))
  · have hsub : threeJetRegion y' ⊆ threeJetRegion y := fun x hx =>
      lt_of_lt_of_le (b := 1 - y') hx (by linarith)
    exact ae_of_all _ hsub

/-- **The rate of three jets for a small cut**: `2 ln² y + 3 ln y + 5/2 - π²/3 + o(1)`. -/
theorem tendsto_threeJetIntegral_sub_logs :
    Tendsto (fun y => threeJetIntegral y - (2 * log y ^ 2 + 3 * log y + 5 / 2 - π ^ 2 / 3))
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_vectorCut_sub_logs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with y hy
  rw [threeJetIntegral_eq hy.1 hy.2.le]

/-- **The rate of three jets** is finite and equal to `Γ₀ (C_F α_s/2π) threeJetIntegral y`. -/
theorem isDecayRate_threeJets_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e g : ℝ)
    {s Γ y : ℝ} (hs : 0 < s) (hy : 0 < y) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p))
    [∀ p q, Decidable (ThreeJets y p q)] :
    IsDecayRate₃ (√s) 0 0 0 (fun p q => if ThreeJets y p q
        then gluonSquare γ (e * g) 0 u v p q else 0) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π) * threeJetIntegral y) := by
  classical
  have hiff : ∀ p q : Momentum,
      ThreeJets y p q ↔ energyFractions 0 p q ∈ threeJetRegion y := by
    intro p q
    have h0 : 0 ≤ totalEnergy 0 p q := add_nonneg (add_nonneg (particleEnergy_nonneg _ _)
      (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)
    rcases h0.lt_or_eq with hE | hE
    · exact threeJets_iff hE
    -- all momenta vanish: neither side holds
    refine iff_of_false (fun hc => ?_) (fun hc => ?_)
    · have := hc _ _ List.mem_cons_self
      rw [(pair_invariant p q).1, ← hE] at this
      norm_num at this
    · simp only [threeJetRegion, mem_ofPred_eq, maxFraction, energyFractions, ← hE, div_zero,
        max_lt_iff] at hc
      linarith [hc.2.2]
  have hne : ∀ x ∈ threeJetRegion y, x.1 ≠ 1 ∧ x.2 ≠ 1 := fun x hx => by
    simp only [threeJetRegion, mem_ofPred_eq, maxFraction, max_lt_iff] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
  have hint : IntegrableOn vectorPoles (partonTriangle ∩ threeJetRegion y) := by
    rw [partonTriangle_inter_threeJetRegion hy.le]
    exact integrableOn_threeJetRegion hy
  simp only [hiff]
  rw [isDecayRate_threePartons_iff h hcard e g hs hu hv (measurableSet_threeJetRegion y) hne hint,
    partonTriangle_inter_threeJetRegion hy.le, threeJetIntegral]

/-- **The infrared divergences cancel**: let `R μ` be the rate with a real gluon of mass `μ`, and
`V(μ²/s)` the virtual correction in units of `Γ₀ C_F α_s/2π`, with the behaviour of the loop
integral (an input). Then the sum of all rates tends to `Γ₀ (1 + α_s/π)`. -/
theorem tendsto_totalRate (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e g : ℝ) {s : ℝ}
    (hs : 0 < s) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) {V R : ℝ → ℝ}
    (hV : Tendsto (fun β => V β - (-log β ^ 2 - 3 * log β - 7 / 2 + π ^ 2 / 3)) (𝓝[>] 0) (𝓝 0))
    (hR : ∀ μ, 0 < μ → μ < √s →
      IsDecayRate₃ (√s) 0 0 μ (gluonSquare γ (e * g) μ u v) (R μ)) :
    Tendsto (fun μ => bornRate e s + R μ
        + bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π) * V (μ ^ 2 / s)))
      (𝓝[>] 0) (𝓝 (bornRate e s * (1 + g ^ 2 / (4 * π) / π))) := by
  set c := colourFactor * (g ^ 2 / (4 * π)) / (2 * π) with hc
  have hβ : Tendsto (fun μ : ℝ => μ ^ 2 / s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun μ : ℝ => μ ^ 2 / s) (𝓝 0) (𝓝 (0 ^ 2 / s)) :=
        (Continuous.tendsto (by fun_prop) 0)
      rw [zero_pow two_ne_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact div_pos (pow_pos hμ 2) hs
  have key := (((tendsto_regulatedCut_sub_logs.add hV).comp hβ).add_const (3 / 2)).const_mul c
    |>.const_add 1 |>.const_mul (bornRate e s)
  have e1 : bornRate e s * (1 + c * (0 + 0 + 3 / 2))
      = bornRate e s * (1 + g ^ 2 / (4 * π) / π) := by
    have := pi_ne_zero
    rw [hc, colourFactor]
    field_simp
    ring
  rw [e1] at key
  refine key.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.2 hs)] with μ hμ
  rw [(isDecayRate_massiveGluon_iff h hcard e g hμ.1 hμ.2 hu hv).1 (hR μ hμ.1 hμ.2), ← hc]
  simp only [Function.comp_apply]
  ring

end PhysicsMath.ParticlePhysics.Jets
