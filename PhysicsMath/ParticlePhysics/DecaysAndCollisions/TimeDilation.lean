module

public import PhysicsMath.Mathematics.MovingTwoBodyPhaseSpace
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PionDecay

/-!
# Moving particles live longer

A particle of mass `M` and momentum `P` decays into two particles. If the square of the amplitude
is Lorentz invariant, that is a function of the product `p₁·p₂` of the two final four-momenta, the
golden rule gives for the rate

`Γ_P = Γ₀ M / E_P = Γ₀ √(1 - v²)`, `v = P/E_P`,

where `Γ₀` is the rate at rest: the time dilation of the lifetime follows from the rule and is
not put in. The example is the decay of the pion.

## Physical assumptions
- The golden rule, `IsMovingDecayRate₂` and `IsDecayRate₂`.
- The square of the amplitude depends on the momenta only through `p₁·p₂`.

## Main results
- `isMovingDecayRate₂_invariant_iff`: the rate of a moving particle
- `isMovingDecayRate₂_iff_isDecayRate₂`: **`Γ_P = Γ₀ M/E_P`**
- `IsDecayRate₂.moving`: **`Γ_P = Γ₀ √(1 - v²)`**
- `isMovingDecayRate_pion_iff`: the pion in flight

## Not covered
Decays into three or more particles; particles with spin whose polarization is not averaged.

## References
- B. Rossi, D. B. Hall, *Variation of the rate of decay of mesotrons with momentum*, Phys. Rev.
  **59**, 223 (1941)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix MeasureTheory Filter Set Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ENNReal RealInnerProductSpace

/-- `2 p₁·p₂ = (E₁ + E₂)² - |p₁ + p₂|² - m₁² - m₂²`. -/
private theorem minkowski_pair (m₁ m₂ : ℝ) (p q : Momentum) :
    minkowski (fourMomentum m₁ p) (fourMomentum m₂ q)
      = ((particleEnergy m₁ p + particleEnergy m₂ q) ^ 2 - ‖p + q‖ ^ 2 - m₁ ^ 2 - m₂ ^ 2) / 2 := by
  have h₁ : particleEnergy m₁ p ^ 2 = ‖p‖ ^ 2 + m₁ ^ 2 := shellEnergy_sq _ _
  have h₂ : particleEnergy m₂ q ^ 2 = ‖q‖ ^ 2 + m₂ ^ 2 := shellEnergy_sq _ _
  rw [minkowski_fourMomentum, norm_add_sq_real]
  linear_combination (-(1 / 2) : ℝ) * h₁ - (1 / 2 : ℝ) * h₂

/-- Above the threshold `√λ(s)/s` lies between `0` and `1`. -/
private theorem sqrt_twoShellKallen_div_mem_Icc {m₁ m₂ s : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (h1 : (m₁ + m₂) ^ 2 < s) : √(twoShellKallen m₁ m₂ s) / s ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 < s := (sq_nonneg _).trans_lt h1
  have h2 : (m₁ - m₂) ^ 2 ≤ (m₁ + m₂) ^ 2 := by nlinarith [mul_nonneg h₁ h₂]
  refine ⟨div_nonneg (sqrt_nonneg _) hs0.le, (div_le_one hs0).2 ((sqrt_le_left hs0.le).2 ?_)⟩
  rw [twoShellKallen_eq, sq s]
  exact mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ (sq_nonneg _))
    (sub_nonneg.2 (h2.trans h1.le)) hs0.le

/-- `√λ(s)/s g` is integrable up to every energy, with `s = T² - a²`, if `g` is continuous. -/
private theorem integrableOn_sqrt_twoShellKallen_div_mul {m₁ m₂ a T₀ : ℝ} (h₁ : 0 ≤ m₁)
    (h₂ : 0 ≤ m₂) {g : ℝ → ℝ} (hg : Continuous g) (E : ℝ)
    (hs : ∀ T, T₀ < T → (m₁ + m₂) ^ 2 < T ^ 2 - a ^ 2) :
    IntegrableOn (fun T => √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) / (T ^ 2 - a ^ 2) * g T)
      (Ioc T₀ E) := by
  have hm : Measurable fun T =>
      √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) / (T ^ 2 - a ^ 2) * g T := by
    have := hg.measurable
    have := (continuous_twoShellKallen m₁ m₂).measurable
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := T₀) (b := E)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable (M := C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  have h1 := sqrt_twoShellKallen_div_mem_Icc h₁ h₂ (hs T hT.1)
  rw [norm_mul, Real.norm_of_nonneg h1.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1.2).trans (hC T (Ioc_subset_Icc_self hT))

/-- The integral over the two-particle states with total energy at most `E`, for a density that is
a function `g` of the total energy divided by `4 E₁ E₂`, as an integral over that energy. -/
private theorem lintegral_two_shells_energy_le {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (P : Momentum) {g : ℝ → ℝ} {total density : Momentum → ℝ} (hgc : Continuous g)
    (hgt : ∀ p, 0 ≤ g (particleEnergy m₁ p + particleEnergy m₂ (P - p)))
    (hdens : ∀ p, density p = (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p))⁻¹
      * g (particleEnergy m₁ p + particleEnergy m₂ (P - p))) (E : ℝ)
    (hkint : IntegrableOn (fun T => √(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2))
      / (T ^ 2 - ‖P‖ ^ 2) * g T) (Ioc (√(‖P‖ ^ 2 + (m₁ + m₂) ^ 2)) E))
    (hk0 : ∀ T ∈ Ioc (√(‖P‖ ^ 2 + (m₁ + m₂) ^ 2)) E,
      0 ≤ √(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2)) / (T ^ 2 - ‖P‖ ^ 2) * g T)
    (htot : total = fun p => particleEnergy m₁ p + particleEnergy m₂ (P - p)) :
    ∫⁻ p in {p | total p ≤ E}, ENNReal.ofReal (density p)
      = ENNReal.ofReal (π / 2 * ∫ T in Ioc (√(‖P‖ ^ 2 + (m₁ + m₂) ^ 2)) E,
        √(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2)) / (T ^ 2 - ‖P‖ ^ 2) * g T) := by
  set T₀ := √(‖P‖ ^ 2 + (m₁ + m₂) ^ 2) with hT₀
  have htm : Measurable total := by
    simp only [htot, particleEnergy]
    fun_prop
  set G : ℝ → ℝ≥0∞ := (Iic E).indicator fun T => ENNReal.ofReal (g T) with hG
  have hGm : Measurable G := hgc.measurable.ennreal_ofReal.indicator measurableSet_Iic
  have h1 : ∫⁻ p in {p | total p ≤ E}, ENNReal.ofReal (density p)
      = ∫⁻ p : Momentum, ENNReal.ofReal
        (4 * shellEnergy m₁ ‖p‖ * shellEnergy m₂ ‖P - p‖)⁻¹
        * G (shellEnergy m₁ ‖p‖ + shellEnergy m₂ ‖P - p‖) := by
    rw [← lintegral_indicator (measurableSet_le htm measurable_const)]
    refine lintegral_congr fun p => ?_
    change _ = ENNReal.ofReal (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p))⁻¹
      * G (particleEnergy m₁ p + particleEnergy m₂ (P - p))
    simp only [hG, htot, indicator_apply, mem_ofPred_eq, mem_Iic]
    split_ifs
    · rw [hdens, ENNReal.ofReal_mul' (hgt p)]
    · rw [mul_zero]
  have h2 : ∀ T ∈ Ioi T₀, ENNReal.ofReal (√(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2))
        / (T ^ 2 - ‖P‖ ^ 2)) * G T
      = (Iic E).indicator (fun T => ENNReal.ofReal
        (√(twoShellKallen m₁ m₂ (T ^ 2 - ‖P‖ ^ 2)) / (T ^ 2 - ‖P‖ ^ 2) * g T)) T := by
    intro T hT
    have h0T : 0 < T := (sqrt_nonneg _).trans_lt hT
    have hs : (m₁ + m₂) ^ 2 < T ^ 2 - ‖P‖ ^ 2 := by
      have := (sqrt_lt' h0T).1 hT
      linarith
    simp only [hG, indicator_apply]
    split_ifs
    · rw [← ENNReal.ofReal_mul (sqrt_twoShellKallen_div_mem_Icc h₁ h₂ hs).1]
    · rw [mul_zero]
  rw [h1, lintegral_two_shells h₁ h₂ P hGm, setLIntegral_congr_fun measurableSet_Ioi h2,
    setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hkint, ← ENNReal.ofReal_mul (by positivity)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
  exact hk0 T hT

/-- **The rate of a moving particle** with an invariant amplitude: with `h(p₁·p₂)` the squared
amplitude, `Γ = h((M² - m₁² - m₂²)/2) √λ(M², m₁², m₂²) / (16 π M² E_P)`. -/
theorem isMovingDecayRate₂_invariant_iff {M m₁ m₂ Γ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (P : Momentum) {W : Momentum → Momentum → ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (h0 : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hW : ∀ p q, W p q = h (minkowski (fourMomentum m₁ p) (fourMomentum m₂ q))) :
    IsMovingDecayRate₂ M m₁ m₂ P W Γ
      ↔ Γ = h ((M ^ 2 - m₁ ^ 2 - m₂ ^ 2) / 2) * √(twoShellKallen m₁ m₂ (M ^ 2))
        / (16 * π * M ^ 2 * particleEnergy M P) := by
  have hM0 : 0 < M := (add_nonneg h₁ h₂).trans_lt hM
  set a := ‖P‖ with ha
  set E₀ := particleEnergy M P with hE₀
  set T₀ := √(a ^ 2 + (m₁ + m₂) ^ 2) with hT₀
  set g : ℝ → ℝ := fun T => h ((T ^ 2 - a ^ 2 - m₁ ^ 2 - m₂ ^ 2) / 2) with hg
  set k : ℝ → ℝ := fun T => √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) / (T ^ 2 - a ^ 2) * g T with hk
  have hgc : Continuous g := hc.comp (by fun_prop)
  have hkm : Measurable k := by
    have := hgc.measurable
    simp only [hk]
    fun_prop
  -- on the region of integration
  have hs : ∀ T, T₀ < T → (m₁ + m₂) ^ 2 < T ^ 2 - a ^ 2 := fun T hT => by
    have h0T : 0 < T := (sqrt_nonneg _).trans_lt hT
    have := (sqrt_lt' h0T).1 hT
    linarith
  have hg0 : ∀ T, T₀ < T → 0 ≤ g T := fun T hT => by
    refine h0 _ (div_nonneg ?_ two_pos.le)
    nlinarith [hs T hT, mul_nonneg h₁ h₂]
  have hfac : ∀ T, T₀ < T →
      √(twoShellKallen m₁ m₂ (T ^ 2 - a ^ 2)) / (T ^ 2 - a ^ 2) ∈ Icc (0 : ℝ) 1 := fun T hT =>
    sqrt_twoShellKallen_div_mem_Icc h₁ h₂ (hs T hT)
  have hk0 : ∀ T, T₀ < T → 0 ≤ k T := fun T hT => mul_nonneg (hfac T hT).1 (hg0 T hT)
  have hkint : ∀ E, IntegrableOn k (Ioc T₀ E) := fun E =>
    integrableOn_sqrt_twoShellKallen_div_mul h₁ h₂ hgc E hs
  -- the integral over the states
  set total : Momentum → ℝ := fun p => particleEnergy m₁ p + particleEnergy m₂ (P - p) with htot
  set density : Momentum → ℝ := fun p =>
    W p (P - p) / (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p)) with hden
  have hdens : ∀ p, density p
      = (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p))⁻¹ * g (total p) := by
    intro p
    simp only [hden, hg, htot]
    rw [hW, minkowski_pair, add_sub_cancel, div_eq_inv_mul]
  have hE : ∀ (m : ℝ) (p : Momentum), 0 ≤ particleEnergy m p := fun m p => shellEnergy_nonneg _ _
  have hgt : ∀ p, 0 ≤ g (total p) := by
    intro p
    refine h0 _ ?_
    have h3 := minkowski_pair m₁ m₂ p (P - p)
    rw [add_sub_cancel, ← ha] at h3
    simp only [htot]
    rw [← h3]
    exact minkowski_fourMomentum_nonneg _ _ _ _
  have hd0 : ∀ p, 0 ≤ density p := fun p => by
    rw [hdens]
    exact mul_nonneg (inv_nonneg.2 (mul_nonneg (mul_nonneg (by norm_num) (hE _ _)) (hE _ _)))
      (hgt p)
  have htm : Measurable total := by
    simp only [htot, particleEnergy]
    fun_prop
  have hdm : Measurable density := by
    have := hgc.measurable
    have e : density = fun p =>
        (4 * particleEnergy m₁ p * particleEnergy m₂ (P - p))⁻¹ * g (total p) := funext hdens
    rw [e]
    unfold particleEnergy
    fun_prop
  have hlin : ∀ E, ∫⁻ p in {p | total p ≤ E}, ENNReal.ofReal (density p)
      = ENNReal.ofReal (π / 2 * ∫ T in Ioc T₀ E, k T) := fun E =>
    lintegral_two_shells_energy_le h₁ h₂ P hgc hgt hdens E (hkint E)
      (fun T hT => hk0 T hT.1) htot
  have hIk : ∀ E, 0 ≤ π / 2 * ∫ T in Ioc T₀ E, k T := fun E => by
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
    exact hk0 T hT.1
  have hint : ∀ E, IntegrableOn density {p | total p ≤ E} := fun E => by
    refine ⟨hdm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hd0), hlin]
    exact ENNReal.ofReal_lt_top
  have hval : ∀ E, ∫ p in {p | total p ≤ E}, density p = π / 2 * ∫ T in Ioc T₀ E, k T := by
    intro E
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hd0) hdm.aestronglyMeasurable, hlin,
      ENNReal.toReal_ofReal (hIk E)]
  -- the derivative at the energy of the particle
  have hTE : T₀ < E₀ := by
    refine sqrt_lt_sqrt (by positivity) ?_
    rw [← ha]
    linarith [pow_lt_pow_left₀ hM (add_nonneg h₁ h₂) two_ne_zero]
  have hsE : E₀ ^ 2 - a ^ 2 = M ^ 2 := by
    rw [hE₀, particleEnergy, shellEnergy_sq, ← ha, add_sub_cancel_left]
  have hkc : ContinuousAt k E₀ := by
    have h1 : E₀ ^ 2 - a ^ 2 ≠ 0 := by
      rw [hsE]
      positivity
    have h2 : ContinuousAt (fun T : ℝ => T ^ 2 - a ^ 2) E₀ := by fun_prop
    exact (((continuous_twoShellKallen m₁ m₂).continuousAt.comp h2).sqrt.div h2 h1).mul
      hgc.continuousAt
  have hderiv : HasDerivAt (fun E => ∫ p in {p | total p ≤ E}, density p) (π / 2 * k E₀) E₀ := by
    have hFTC := intervalIntegral.integral_hasDerivAt_right (a := T₀) (b := E₀) (f := k)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hTE.le).2 (hkint E₀))
      hkm.stronglyMeasurable.stronglyMeasurableAtFilter hkc
    refine (hFTC.const_mul (π / 2)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hTE] with E hE'
    rw [hval, intervalIntegral.integral_of_le hE'.le]
  have hrule : IsMovingDecayRate₂ M m₁ m₂ P W
      (h ((M ^ 2 - m₁ ^ 2 - m₂ ^ 2) / 2) * √(twoShellKallen m₁ m₂ (M ^ 2))
        / (16 * π * M ^ 2 * E₀)) := by
    refine ⟨hint, (hderiv.const_mul _).congr_deriv ?_⟩
    have hE0 : E₀ ≠ 0 := ((sqrt_nonneg _).trans_lt hTE).ne'
    have hπ := pi_ne_zero
    have hM' := hM0.ne'
    simp only [hk, hg, hsE, ← hE₀]
    norm_num only
    field_simp
    ring
  exact hrule.iff_eq

/-- **Time dilation**: with an invariant amplitude, a particle of momentum `P` has the rate `Γ`
if and only if the particle at rest has the rate `Γ E_P/M`. -/
theorem isMovingDecayRate₂_iff_isDecayRate₂ {M m₁ m₂ Γ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ < M) (P : Momentum) {W : Momentum → Momentum → ℝ} {h : ℝ → ℝ}
    (hc : Continuous h) (h0 : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hW : ∀ p q, W p q = h (minkowski (fourMomentum m₁ p) (fourMomentum m₂ q))) :
    IsMovingDecayRate₂ M m₁ m₂ P W Γ ↔ IsDecayRate₂ M m₁ m₂ W (Γ * particleEnergy M P / M) := by
  have hM0 : 0 < M := (add_nonneg h₁ h₂).trans_lt hM
  have hE0 : particleEnergy M 0 = M := particleEnergy_at_rest hM0.le
  have hE : 0 < particleEnergy M P :=
    hM0.trans_le (mass_le_particleEnergy _ _)
  rw [← isMovingDecayRate₂_zero_iff hM0.le,
    isMovingDecayRate₂_invariant_iff h₁ h₂ hM P hc h0 hW,
    isMovingDecayRate₂_invariant_iff h₁ h₂ hM 0 hc h0 hW, hE0]
  have hπ := pi_ne_zero
  have hM' := hM0.ne'
  have hE' := hE.ne'
  constructor <;> intro h
  · rw [h]
    field_simp
  · field_simp at h ⊢
    exact h

/-- **A moving particle lives longer**: `Γ_P = Γ₀ √(1 - v²)` with the velocity `v = P/E_P`. -/
theorem IsDecayRate₂.moving {M m₁ m₂ Γ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M)
    (P : Momentum) {W : Momentum → Momentum → ℝ} {h : ℝ → ℝ} (hc : Continuous h)
    (h0 : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hW : ∀ p q, W p q = h (minkowski (fourMomentum m₁ p) (fourMomentum m₂ q)))
    (hΓ : IsDecayRate₂ M m₁ m₂ W Γ) :
    IsMovingDecayRate₂ M m₁ m₂ P W (Γ * √(1 - ‖(particleEnergy M P)⁻¹ • P‖ ^ 2)) := by
  have hM0 : 0 < M := (add_nonneg h₁ h₂).trans_lt hM
  have hE : 0 < particleEnergy M P :=
    hM0.trans_le (mass_le_particleEnergy _ _)
  have hsq : particleEnergy M P ^ 2 = ‖P‖ ^ 2 + M ^ 2 := shellEnergy_sq _ _
  have hv : √(1 - ‖(particleEnergy M P)⁻¹ • P‖ ^ 2) = M / particleEnergy M P := by
    rw [sqrt_eq_iff_mul_self_eq]
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hE.le]
      field_simp
      linear_combination hsq
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hE.le, sub_nonneg, inv_mul_eq_div]
      refine pow_le_one₀ (by positivity) ((div_le_one hE).2 ?_)
      exact le_shellEnergy _ _
    · exact (div_pos hM0 hE).le
  rw [isMovingDecayRate₂_iff_isDecayRate₂ h₁ h₂ hM P hc h0 hW, hv]
  have hM' := hM0.ne'
  have hE' := hE.ne'
  have e : Γ * (M / particleEnergy M P) * particleEnergy M P / M = Γ := by
    field_simp
  rwa [e]

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The pion in flight**: `Γ_P = Γ₀ M/E_P` with the rate `Γ₀` of `isDecayRate_pion_iff`. -/
theorem isMovingDecayRate_pion_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G fV : ℝ)
    {M ml Γ : ℝ} (hml : 0 ≤ ml) (hM : ml < M) (P : Momentum) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ ml (fourMomentum ml p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsMovingDecayRate₂ M ml 0 P (pionSquare γ G fV ml u v) Γ
      ↔ Γ = G ^ 2 * fV ^ 2 * ml ^ 2 * M * (1 - ml ^ 2 / M ^ 2) ^ 2 / (8 * π)
        * (M / particleEnergy M P) := by
  have hM0 : 0 < M := hml.trans_lt hM
  have hE : 0 < particleEnergy M P :=
    hM0.trans_le (mass_le_particleEnergy _ _)
  rw [isMovingDecayRate₂_iff_isDecayRate₂ hml le_rfl (by rwa [add_zero]) P
    (h := fun x => 4 * G ^ 2 * fV ^ 2 * ml ^ 2 * x) (by fun_prop)
    (fun x hx => mul_nonneg (by positivity) hx) (pionSquare_eq h hcard G fV ml hu hv),
    isDecayRate_pion_iff h hcard G fV hml hM hu hv]
  have hM' := hM0.ne'
  have hE' := hE.ne'
  constructor <;> intro h1
  · rw [← h1]
    field_simp
  · rw [h1]
    field_simp

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
