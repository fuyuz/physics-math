module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ElectronExchange
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MasslessCrossSection

/-!
# The cross sections of Møller and Bhabha scattering

The cross section into the angles `θ` with `cos θ ∈ [c₁, c₂]` to the beam, away from the forward
direction, is

`σ = (πα²/(4s)) ∫ F_M d cos θ` (Møller, identical particles counted once),
`σ = (πα²/(2s)) ∫ F_B d cos θ` (Bhabha),

with `F_M`, `F_B` the forms of `ElectronExchange.lean` at `t = -s(1 - cos θ)/2`,
`u = -s(1 + cos θ)/2`.

## Physical assumptions
Those of `ElectronExchange.lean`, the golden rule `IsCrossSection`, and the propagators `1/t`,
`1/u`, `1/s` of the photon. The mass of the electron is neglected.

## Main definitions
- `mollerSquare`, `bhabhaSquare`: the squared amplitudes, restricted to a set of angles

## Main results
- `isCrossSection_moller_iff`, `isCrossSection_bhabha_iff`
- `mollerForm_cos_neg`: Møller's distribution is symmetric about `90°`

## References
- C. Møller, *Zur Theorie des Durchgangs schneller Elektronen durch Materie*, Ann. Phys. **406**,
  531 (1932)
- H. J. Bhabha, *The scattering of positrons by electrons with exchange on Dirac's theory of the
  positron*, Proc. R. Soc. Lond. A **154**, 195 (1936)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- The square `t = (p₁ - q₁)²` of the momentum transferred from `k` to `p`. -/
noncomputable def transfer (k p : Momentum) : ℝ :=
  minkowski (fourMomentum 0 k - fourMomentum 0 p) (fourMomentum 0 k - fourMomentum 0 p)

/-- The squared amplitude of `e⁻e⁻ → e⁻e⁻` in the centre of momentum frame, averaged over the
initial spins, with the factor `½` for the two identical particles, restricted to the final states
whose angle to the beam has its cosine in `A`. The electrons come in with `±k` and leave with the
momenta `p`, `q`. -/
noncomputable def mollerSquare (A : Set ℝ) [DecidablePred (· ∈ A)] (γ : Fin 4 → Matrix m m ℂ)
    (e : ℝ) (k : Momentum) (u₁ u₂ : Fin 2 → m → ℂ) (u₃ u₄ : Momentum → Fin 2 → m → ℂ)
    (p q : Momentum) : ℝ :=
  if ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ A then
    2⁻¹ * (4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (exchangeAmplitude γ (e ^ 2 / transfer k p)
      (e ^ 2 / transfer k q) (u₁ a) (u₂ b) (u₃ p c) (u₄ q d)))
  else 0

/-- The squared amplitude of `e⁻e⁺ → e⁻e⁺`: the electron comes in with `k` and leaves with `p`,
the positron comes in with `-k` and leaves with `q`; `s = 4|k|²`. -/
noncomputable def bhabhaSquare (A : Set ℝ) [DecidablePred (· ∈ A)] (γ : Fin 4 → Matrix m m ℂ)
    (e : ℝ) (k : Momentum) (u₁ v₂ : Fin 2 → m → ℂ) (u₃ v₄ : Momentum → Fin 2 → m → ℂ)
    (p q : Momentum) : ℝ :=
  if ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ A then
    4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (exchangeAmplitude γ (e ^ 2 / transfer k p)
      (e ^ 2 / (4 * ‖k‖ ^ 2)) (u₁ a) (v₄ q d) (u₃ p c) (v₂ b))
  else 0

/-- **Møller's distribution is symmetric about `90°`**. -/
theorem mollerForm_cos_neg (s z : ℝ) :
    mollerForm s (-s * (1 - -z) / 2) (-s * (1 + -z) / 2)
      = mollerForm s (-s * (1 - z) / 2) (-s * (1 + z) / 2) := by
  simp only [mollerForm, sub_neg_eq_add, ← sub_eq_add_neg,
    mul_comm (-s * (1 + z) / 2) (-s * (1 - z) / 2)]
  ring

/-- `½ · ¼ ∑ |amp|²` for Møller as a function of the cosine, divided by `e⁴`. -/
noncomputable def mollerAngle (z : ℝ) : ℝ :=
  (4 + (1 + z) ^ 2) / (1 - z) ^ 2 + (4 + (1 - z) ^ 2) / (1 + z) ^ 2 + 8 / ((1 - z) * (1 + z))

/-- The same for Bhabha divided by `2 e⁴`, at the length `ρ |k|` of the outgoing momentum. -/
noncomputable def bhabhaAngle (ρ z : ℝ) : ℝ :=
  (4 + (1 + z) ^ 2) / (1 - z) ^ 2 - ρ * ((1 + z) ^ 2 / (1 - z))
    + ρ ^ 2 * (((1 + z) ^ 2 + (1 - z) ^ 2) / 4)

private theorem massless_dot (x y : Momentum) :
    minkowski (fourMomentum 0 x) (fourMomentum 0 y) = ‖x‖ * ‖y‖ - ⟪x, y⟫ := by
  have h : ∀ x : Momentum, particleEnergy 0 x = ‖x‖ := fun x =>
    shellEnergy_zero_left (norm_nonneg _)
  rw [minkowski_fourMomentum, h, h]

/-- The scalar products of the incoming momentum `k` and the outgoing `±p`. -/
private theorem centre_dot {k p : Momentum} (hk : k ≠ 0) (hp : p ≠ 0) :
    let z := ⟪k, p⟫ / (‖k‖ * ‖p‖)
    ⟪k, p⟫ = ‖k‖ * ‖p‖ * z ∧ transfer k p = -(2 * (‖k‖ * ‖p‖) * (1 - z))
      ∧ transfer k (-p) = -(2 * (‖k‖ * ‖p‖) * (1 + z)) := by
  intro z
  have h : ⟪k, p⟫ = ‖k‖ * ‖p‖ * z := by
    have := norm_ne_zero_iff.2 hk
    have := norm_ne_zero_iff.2 hp
    simp only [z]
    field_simp
  refine ⟨h, ?_, ?_⟩
  · rw [transfer, minkowski_transfer, h]
    ring
  · rw [transfer, minkowski_transfer, norm_neg, inner_neg_right, h]
    ring

/-- Møller's squared amplitude in the centre of momentum frame depends on the angle only. -/
theorem mollerSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {k p : Momentum} (hk : k ≠ 0) (hp : p ≠ 0) (A : Set ℝ) [DecidablePred (· ∈ A)]
    {u₁ u₂ : Fin 2 → m → ℂ} {u₃ u₄ : Momentum → Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) u₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (u₄ q)) :
    mollerSquare A γ e k u₁ u₂ u₃ u₄ p (-p)
      = if ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ A then e ^ 4 * mollerAngle (⟪k, p⟫ / (‖k‖ * ‖p‖)) else 0 := by
  rw [mollerSquare]
  split_ifs with hA
  swap
  · rfl
  obtain ⟨hz, ht, hu⟩ := centre_dot hk hp
  rw [sum_normSq_exchangeAmplitude h hcard _ _ h₁ h₂ (h₃ p) (h₄ (-p)), ht, hu]
  simp only [massless_dot, norm_neg, inner_neg_right, inner_neg_left, real_inner_comm k p,
    real_inner_self_eq_norm_sq]
  generalize hzz : ⟪k, p⟫ / (‖k‖ * ‖p‖) = z at hz ⊢
  rw [hz, mollerAngle]
  have hk0 := norm_ne_zero_iff.2 hk
  have hp0 := norm_ne_zero_iff.2 hp
  rcases eq_or_ne (1 - z) 0 with h1 | h1
  · have h2 : z = 1 := by linear_combination -h1
    subst h2
    norm_num
    field_simp
    ring
  rcases eq_or_ne (1 + z) 0 with h2 | h2
  · have h3 : z = -1 := by linear_combination h2
    subst h3
    norm_num
    field_simp
    ring
  field_simp
  ring

/-- Bhabha's squared amplitude in the centre of momentum frame. -/
theorem bhabhaSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {k p : Momentum} (hk : k ≠ 0) (hp : p ≠ 0) (A : Set ℝ) [DecidablePred (· ∈ A)]
    {u₁ v₂ : Fin 2 → m → ℂ} {u₃ v₄ : Momentum → Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) v₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (v₄ q)) (hz1 : ⟪k, p⟫ / (‖k‖ * ‖p‖) ≠ 1) :
    bhabhaSquare A γ e k u₁ v₂ u₃ v₄ p (-p)
      = if ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ A
        then 2 * e ^ 4 * bhabhaAngle (‖p‖ / ‖k‖) (⟪k, p⟫ / (‖k‖ * ‖p‖)) else 0 := by
  rw [bhabhaSquare]
  split_ifs with hA
  swap
  · rfl
  obtain ⟨hz, ht, -⟩ := centre_dot hk hp
  have hr : ∀ x y : ℝ, ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ x y (u₁ a) (v₄ (-p) d) (u₃ p c) (v₂ b))
      = ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ x y (u₁ a) (v₄ (-p) b) (u₃ p c) (v₂ d)) := by
    intro x y
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.sum_univ_two]
    ring
  rw [hr, sum_normSq_exchangeAmplitude h hcard _ _ h₁ (h₄ (-p)) (h₃ p) h₂, ht]
  simp only [massless_dot, norm_neg, inner_neg_right, inner_neg_left, real_inner_comm k p,
    real_inner_self_eq_norm_sq]
  generalize hzz : ⟪k, p⟫ / (‖k‖ * ‖p‖) = z at hz hz1 ⊢
  rw [hz, bhabhaAngle]
  have hk0 := norm_ne_zero_iff.2 hk
  have hp0 := norm_ne_zero_iff.2 hp
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz1)
  field_simp
  ring

/-- A cross section of particles without mass restricted to angles `cos θ ∈ [c₁, c₂]`, with a
density that is a quadratic polynomial in `|p|/|k|`. -/
private theorem isCrossSection_window_iff {s σ c₁ c₂ : ℝ} (hs : 0 < s) (h1 : -1 ≤ c₁)
    (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ 1) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {W : Momentum → Momentum → ℝ} {A B C : ℝ → ℝ} (hA : ContinuousOn A (Icc c₁ c₂))
    (hB : ContinuousOn B (Icc c₁ c₂)) (hC : ContinuousOn C (Icc c₁ c₂))
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = if ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ Icc c₁ c₂
      then A (⟪k, p⟫ / (‖k‖ * ‖p‖)) + ‖p‖ / ‖k‖ * B (⟪k, p⟫ / (‖k‖ * ‖p‖))
        + (‖p‖ / ‖k‖) ^ 2 * C (⟪k, p⟫ / (‖k‖ * ‖p‖)) else 0) :
    IsCrossSection s 0 0 W σ
      ↔ σ = (∫ z in c₁..c₂, (A z + B z + C z)) / (32 * π * s) := by
  classical
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0.ne']
  -- continuous extensions of the coefficients
  set E : (ℝ → ℝ) → ℝ → ℝ := fun f z => IccExtend h12 ((Icc c₁ c₂).domRestrict f) z with hE
  have hEc : ∀ f, ContinuousOn f (Icc c₁ c₂) → Continuous (E f) := fun f hf =>
    hf.domRestrict.Icc_extend'
  have hEe : ∀ f z, z ∈ Icc c₁ c₂ → E f z = f z := fun f z hz => by
    simp only [hE, IccExtend_of_mem h12 _ hz, domRestrict_apply]
  set G : ℝ → ℝ → ℝ := fun r z =>
    (E A z + r / ‖k‖ * E B z + (r / ‖k‖) ^ 2 * E C z) / (4 * r ^ 2) with hG
  set g : ℝ → ℝ → ℝ := fun r z => if z ∈ Icc c₁ c₂ then G r z else 0 with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite (measurableSet_Icc.preimage measurable_snd) ?_ measurable_const
    have hA' := (hEc A hA).measurable
    have hB' := (hEc B hB).measurable
    have hC' := (hEc C hC).measurable
    simp only [hG]
    fun_prop
  -- `r² g` is bounded for bounded `r`
  have hbound : ∀ ρ, ∃ C', ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C' := by
    intro ρ
    obtain ⟨a, ha⟩ := (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn hA
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn hB
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn hC
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha c₁ (left_mem_Icc.2 h12))
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb c₁ (left_mem_Icc.2 h12))
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc c₁ (left_mem_Icc.2 h12))
    refine ⟨(a + |ρ| / ‖k‖ * b + (|ρ| / ‖k‖) ^ 2 * c) / 4, fun r z hr hrρ _ => ?_⟩
    have hρ : r ≤ |ρ| := hrρ.trans (le_abs_self ρ)
    simp only [hg]
    split_ifs with hz
    swap
    · rw [abs_zero, mul_zero]
      positivity
    have e1 : r ^ 2 * |G r z|
        = |E A z + r / ‖k‖ * E B z + (r / ‖k‖) ^ 2 * E C z| / 4 := by
      simp only [hG]
      rw [abs_div, abs_of_nonneg (show 0 ≤ 4 * r ^ 2 by positivity)]
      field_simp
    have hrk : r / ‖k‖ ≤ |ρ| / ‖k‖ := div_le_div_of_nonneg_right hρ hk0.le
    have hrk0 : 0 ≤ r / ‖k‖ := by positivity
    rw [e1, hEe A z hz, hEe B z hz, hEe C z hz]
    refine div_le_div_of_nonneg_right ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add (ha z hz) ?_) ?_)) (by norm_num)
    · rw [abs_mul, abs_of_nonneg hrk0]
      exact mul_le_mul hrk (hb z hz) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (pow_le_pow_left₀ hrk0 hrk 2) (hc z hz) (abs_nonneg _) (sq_nonneg _)
  have hwin : Icc (-1 : ℝ) 1 ∩ Icc c₁ c₂ = Icc c₁ c₂ :=
    inter_eq_right.2 (Icc_subset_Icc h1 h2)
  have hint : ∀ r, ∫ z in (-1 : ℝ)..1, g r z = ∫ z in c₁..c₂, G r z := by
    intro r
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le h12,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    have : g r = (Icc c₁ c₂).indicator (G r) := by
      funext z
      simp only [hg, indicator_apply]
    rw [this, setIntegral_indicator measurableSet_Icc, hwin]
  have hcont : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) (√s / 2) := by
    have hq : 0 < √s / 2 := hk ▸ hk0
    set H : ℝ → ℝ → ℝ := fun r z => (E A z + r / ‖k‖ * E B z + (r / ‖k‖) ^ 2 * E C z) / 4 with hH
    have hHc : Continuous (Function.uncurry H) := by
      have hA' := hEc A hA
      have hB' := hEc B hB
      have hC' := hEc C hC
      simp only [Function.uncurry_def, hH]
      fun_prop
    refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hHc c₁ c₂).continuousAt).congr ?_
    filter_upwards [eventually_gt_nhds hq] with r hr
    rw [hint, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [hH, hG]
    have := hr.ne'
    field_simp
  rw [isCrossSection_massless_angle_iff hs hu1 (g := g) hgm hbound (fun p hp => ?_) hcont]
  · have hval : ∫ z in (-1 : ℝ)..1, g (√s / 2) z
        = (∫ z in c₁..c₂, (A z + B z + C z)) / s := by
      rw [hint, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le h12] at hz
      simp only [hG, ← hk, div_self hk0.ne', one_mul, one_pow, hEe _ z hz]
      rw [hk, div_pow, sq_sqrt hs.le]
      ring
    rw [hval, div_div, mul_comm s]
  · have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
      rw [hu, real_inner_smul_left]
      ring
    rw [hW p hp, hc]
    simp only [hg]
    split_ifs with hz
    · simp only [hG, hEe _ _ hz]
      ring
    · rw [zero_div]

/-- **The cross section of Møller scattering** into `cos θ ∈ [c₁, c₂]`, away from the forward and
the backward direction. -/
theorem isCrossSection_moller_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {s σ c₁ c₂ : ℝ} (hs : 0 < s) (h1 : -1 < c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ < 1) {k : Momentum}
    (hk : ‖k‖ = √s / 2) {u₁ u₂ : Fin 2 → m → ℂ} {u₃ u₄ : Momentum → Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) u₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (u₄ q)) :
    IsCrossSection s 0 0 (mollerSquare (Icc c₁ c₂) γ e k u₁ u₂ u₃ u₄) σ
      ↔ σ = π * (e ^ 2 / (4 * π)) ^ 2 / (4 * s)
        * ∫ z in c₁..c₂, mollerForm s (-s * (1 - z) / 2) (-s * (1 + z) / 2) := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (hk ▸ div_pos (sqrt_pos.2 hs) two_pos)
  have hA : ContinuousOn (fun z => e ^ 4 * mollerAngle z) (Icc c₁ c₂) := by
    have hm : ∀ z ∈ Icc c₁ c₂, 1 - z ≠ 0 := fun z hz => by linarith [hz.2]
    have hp : ∀ z ∈ Icc c₁ c₂, 1 + z ≠ 0 := fun z hz => by linarith [hz.1]
    unfold mollerAngle
    exact continuousOn_const.mul (((ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => pow_ne_zero 2 (hm z hz)).add (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => pow_ne_zero 2 (hp z hz))).add (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => mul_ne_zero (hm z hz) (hp z hz)))
  rw [isCrossSection_window_iff hs h1.le h12 h2.le hk (A := fun z => e ^ 4 * mollerAngle z)
    (B := fun _ => 0) (C := fun _ => 0) hA continuousOn_const continuousOn_const (fun p hp => by
      rw [mollerSquare_eq h hcard e hk0 hp _ h₁ h₂ h₃ h₄]
      simp only [mul_zero, add_zero])]
  have hF : (∫ z in c₁..c₂, (e ^ 4 * mollerAngle z + 0 + 0))
      = e ^ 4 / 2 * ∫ z in c₁..c₂, mollerForm s (-s * (1 - z) / 2) (-s * (1 + z) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h12] at hz
    have hm : 1 - z ≠ 0 := by linarith [hz.2]
    have hp : 1 + z ≠ 0 := by linarith [hz.1]
    have := hs.ne'
    simp only [mollerAngle, mollerForm, add_zero]
    field_simp
    ring
  have hval : ∀ I : ℝ, e ^ 4 / 2 * I / (32 * π * s)
      = π * (e ^ 2 / (4 * π)) ^ 2 / (4 * s) * I := by
    intro I
    have := pi_ne_zero
    have := hs.ne'
    field_simp
    ring
  rw [hF, hval]

/-- **The cross section of Bhabha scattering** into `cos θ ∈ [c₁, c₂]`, away from the forward
direction. -/
theorem isCrossSection_bhabha_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {s σ c₁ c₂ : ℝ} (hs : 0 < s) (h1 : -1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ < 1) {k : Momentum}
    (hk : ‖k‖ = √s / 2) {u₁ v₂ : Fin 2 → m → ℂ} {u₃ v₄ : Momentum → Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 (-k)) v₂)
    (h₃ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u₃ p))
    (h₄ : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (v₄ q)) :
    IsCrossSection s 0 0 (bhabhaSquare (Icc c₁ c₂) γ e k u₁ v₂ u₃ v₄) σ
      ↔ σ = π * (e ^ 2 / (4 * π)) ^ 2 / (2 * s)
        * ∫ z in c₁..c₂, bhabhaForm s (-s * (1 - z) / 2) (-s * (1 + z) / 2) := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (hk ▸ div_pos (sqrt_pos.2 hs) two_pos)
  have hm : ∀ z ∈ Icc c₁ c₂, 1 - z ≠ 0 := fun z hz => by linarith [hz.2]
  set A : ℝ → ℝ := fun z => 2 * e ^ 4 * ((4 + (1 + z) ^ 2) / (1 - z) ^ 2) with hA
  set B : ℝ → ℝ := fun z => -(2 * e ^ 4 * ((1 + z) ^ 2 / (1 - z))) with hB
  set C : ℝ → ℝ := fun z => 2 * e ^ 4 * (((1 + z) ^ 2 + (1 - z) ^ 2) / 4) with hC
  have hAc : ContinuousOn A (Icc c₁ c₂) :=
    continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => pow_ne_zero 2 (hm z hz))
  have hBc : ContinuousOn B (Icc c₁ c₂) :=
    (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) hm)).neg
  have hCc : ContinuousOn C (Icc c₁ c₂) := by
    rw [hC]
    fun_prop
  rw [isCrossSection_window_iff hs h1 h12 h2.le hk hAc hBc hCc (fun p hp => by
    by_cases hz : ⟪k, p⟫ / (‖k‖ * ‖p‖) ∈ Icc c₁ c₂
    · rw [bhabhaSquare_eq h hcard e hk0 hp _ h₁ h₂ h₃ h₄ (ne_of_lt (hz.2.trans_lt h2)),
        ite_eq_left hz, ite_eq_left hz, bhabhaAngle]
      simp only [hA, hB, hC]
      ring
    · rw [bhabhaSquare, ite_eq_right hz, ite_eq_right hz])]
  have hF : (∫ z in c₁..c₂, (A z + B z + C z))
      = e ^ 4 * ∫ z in c₁..c₂, bhabhaForm s (-s * (1 - z) / 2) (-s * (1 + z) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h12] at hz
    have := hm z hz
    have := hs.ne'
    simp only [hA, hB, hC, bhabhaForm]
    field_simp
    ring
  have hval : ∀ I : ℝ, e ^ 4 * I / (32 * π * s)
      = π * (e ^ 2 / (4 * π)) ^ 2 / (2 * s) * I := by
    intro I
    have := pi_ne_zero
    have := hs.ne'
    field_simp
    ring
  rw [hF, hval]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
