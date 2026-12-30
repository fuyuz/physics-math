module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.YukawaFourier
public import PhysicsMath.QuantumMechanics.PotentialScattering.ScatteredWave

/-!
# The optical theorem and reciprocity

For a real potential with compact support and every solution of the equation of Lippmann and
Schwinger, whether or not the potential is weak,

`∫_{S²} |f(m)|² dm = (4π/k) Im f(n)`

where `n` is the direction of the incoming wave: the total cross section is given by the
amplitude in the forward direction. Also `f(m, n) = f(-n, -m)`.

## Physical assumptions
Those of `LippmannSchwinger.lean`; the potential is real.

## Main results
- `IsScatteringWave.optical_theorem`, `IsScatteringWave.crossSection_le`
- `IsScatteringWave.reciprocity`

## References
- E. Feenberg, *The Scattering of Slow Electrons by Neutral Atoms*, Phys. Rev. **40**, 40 (1932)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §125
-/

@[expose] public section

open MeasureTheory Set Metric Filter Complex
open scoped Real Topology ComplexConjugate

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

local notation "ℝ³" => (Fin 3 → ℝ)

variable {U : ℝ³ → ℝ} {k : ℝ} {n : ℝ³} {ψ : ℝ³ → ℂ}

/-! ### The Green function between two sources -/

private theorem integrable_greenKernel_mul_mul (k : ℝ) {a b : ℝ³ → ℂ} (ha : Continuous a)
    (has : HasCompactSupport a) (hb : Continuous b) (hbs : HasCompactSupport b) :
    Integrable (Function.uncurry fun x y => greenKernel k (x - y) * (a y * b x))
      (volume.prod volume) := by
  obtain ⟨R₁, hR₁⟩ := hbs.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨R₂, hR₂⟩ := has.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨C₁, hC₁⟩ := hb.bounded_above_of_compact_support hbs
  obtain ⟨C₂, hC₂⟩ := ha.bounded_above_of_compact_support has
  have zero : ∀ {f : ℝ³ → ℂ} {R : ℝ}, tsupport f ⊆ closedBall 0 R → ∀ x : ℝ³, R < ‖x‖ → f x = 0 :=
    fun hR x hx => image_eq_zero_of_notMem_tsupport fun hm =>
      not_le.2 hx (mem_closedBall_zero_iff.1 (hR hm))
  refine integrable_greenKernel_prod (F := fun p => a p.2 * b p.1)
    ((ha.comp continuous_snd).mul (hb.comp continuous_fst)).aestronglyMeasurable
    (R₁ := R₁) (R₂ := R₂) (C := C₂ * C₁) (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_) k
  · rw [norm_mul]
    exact mul_le_mul (hC₂ _) (hC₁ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ p.2))
  · rw [zero hR₁ p.1 hp, mul_zero]
  · rw [zero hR₂ p.2 hp, zero_mul]

/-- The Green function is symmetric between two sources. -/
private theorem integral_greenKernel_symm (k : ℝ) {a b : ℝ³ → ℂ} (ha : Continuous a)
    (has : HasCompactSupport a) (hb : Continuous b) (hbs : HasCompactSupport b) :
    ∫ x, (∫ y, greenKernel k (x - y) * a y) * b x
      = ∫ y, (∫ x, greenKernel k (y - x) * b x) * a y := by
  have e1 : ∀ x, (∫ y, greenKernel k (x - y) * a y) * b x
      = ∫ y, greenKernel k (x - y) * (a y * b x) := fun x => by
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
  have e2 : ∀ y, (∫ x, greenKernel k (y - x) * b x) * a y
      = ∫ x, greenKernel k (x - y) * (a y * b x) := fun y => by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change greenKernel k (y - x) * b x * a y = greenKernel k (x - y) * (a y * b x)
    rw [greenKernel_sub_comm k x y]
    ring
  simp only [e1, e2]
  exact integral_integral_swap (integrable_greenKernel_mul_mul k ha has hb hbs)

/-! ### The integral over the directions -/

private theorem integral_sphere_planeWave (hk : k ≠ 0) (z : ℝ³) :
    ∫ m, planeWave (-k) m z ∂sphereMeasure 3 = ((4 * π * Real.sinc (k * radius z) : ℝ) : ℂ) := by
  by_cases hz : radius z = 0
  · have h0 : z = 0 := radius_eq_zero.1 hz
    have e : ∀ m : ℝ³, planeWave (-k) m z = 1 := fun m => by
      simp [planeWave, h0]
    simp only [e, integral_const, sphereMeasure_three_real_univ, hz, mul_zero, Real.sinc_zero,
      mul_one, Complex.real_smul]
  set a := (radius z)⁻¹ • z with ha
  have ha1 : a ⬝ᵥ a = 1 := by
    have h1 : z ⬝ᵥ z = radius z ^ 2 := by
      rw [radius_sq, radiusSq, dotProduct]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [ha, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
    field_simp
  have ht : k * radius z ≠ 0 := mul_ne_zero hk hz
  have e : ∀ m : ℝ³, planeWave (-k) m z = cexp (-(I * (k * radius z * (m ⬝ᵥ a) : ℝ))) := by
    intro m
    have h1 : k * radius z * (m ⬝ᵥ a) = k * (m ⬝ᵥ z) := by
      rw [ha, dotProduct_smul, smul_eq_mul]
      field_simp
    rw [planeWave, h1]
    congr 1
    push_cast
    ring
  simp only [e]
  rw [integral_sphere_cexp ha1 ht, Real.sinc_of_ne_zero ht]

private theorem conj_planeWave (k : ℝ) (m y : ℝ³) :
    conj (planeWave k m y) = planeWave (-k) m y := by
  rw [planeWave, planeWave, ← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal]
  push_cast
  ring_nf

/-- The integral of `|∫ e^{-ik m·y} h(y) dy|²` over the directions `m`. -/
private theorem integral_sphere_normSq (hk : k ≠ 0) {h : ℝ³ → ℂ} (hc : Continuous h)
    (hs : HasCompactSupport h) :
    ∫ m, (∫ y, planeWave (-k) m y * h y) * conj (∫ y, planeWave (-k) m y * h y) ∂sphereMeasure 3
      = ((4 * π : ℝ) : ℂ) * ∫ p : ℝ³ × ℝ³,
          (Real.sinc (k * radius (p.1 - p.2)) : ℂ) * (h p.1 * conj (h p.2)) := by
  have hi : Integrable h := hc.integrable_of_hasCompactSupport hs
  set F : ℝ³ → ℝ³ × ℝ³ → ℂ := fun m p =>
    planeWave (-k) m (p.1 - p.2) * (h p.1 * conj (h p.2)) with hF
  have e1 : ∀ m, (∫ y, planeWave (-k) m y * h y) * conj (∫ y, planeWave (-k) m y * h y)
      = ∫ p : ℝ³ × ℝ³, F m p := by
    intro m
    have e2 : conj (∫ y, planeWave (-k) m y * h y) = ∫ y, planeWave k m y * conj (h y) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change conj (planeWave (-k) m y * h y) = planeWave k m y * conj (h y)
      rw [map_mul, conj_planeWave, neg_neg]
    rw [e2, Measure.volume_eq_prod, ← integral_prod_mul (fun y => planeWave (-k) m y * h y)
      (fun y => planeWave k m y * conj (h y))]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have e3 : planeWave (-k) m p.1 * planeWave k m p.2 = planeWave (-k) m (p.1 - p.2) := by
      rw [planeWave, planeWave, planeWave, ← exp_add, dotProduct_sub]
      congr 1
      push_cast
      ring
    simp only [hF, ← e3]
    ring
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : ℝ³ × ℝ³ × ℝ³ => planeWave (-k) q.1 (q.2.1 - q.2.2) := by
      unfold planeWave dotProduct
      fun_prop
    exact h1.mul ((hc.comp (continuous_fst.comp continuous_snd)).mul
      (continuous_conj.comp (hc.comp (continuous_snd.comp continuous_snd))))
  have hFi : Integrable (Function.uncurry F) ((sphereMeasure 3).prod volume) := by
    have hG : Integrable (fun p : ℝ³ × ℝ³ => ‖h p.1‖ * ‖h p.2‖) volume := by
      rw [Measure.volume_eq_prod]
      exact hi.norm.mul_prod hi.norm
    have hb : Integrable (fun q : ℝ³ × ℝ³ × ℝ³ => ‖h q.2.1‖ * ‖h q.2.2‖)
        ((sphereMeasure 3).prod volume) := hG.comp_snd (sphereMeasure 3)
    refine hb.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun q => le_of_eq ?_)
    simp only [Function.uncurry, hF, norm_mul, norm_planeWave, RCLike.norm_conj, one_mul]
  simp only [e1]
  rw [integral_integral_swap hFi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [hF, integral_mul_const]
  rw [integral_sphere_planeWave hk]
  push_cast
  ring

/-! ### The optical theorem -/

/-- The imaginary part of the Green function between a source and its conjugate. -/
private theorem im_integral_conj_greenKernel (k : ℝ) {h : ℝ³ → ℂ} (hc : Continuous h)
    (hs : HasCompactSupport h) (hk : k ≠ 0) :
    ((∫ x, conj (∫ y, greenKernel k (x - y) * h y) * h x).im : ℂ)
      = -((k / (4 * π) : ℝ) : ℂ) * ∫ p : ℝ³ × ℝ³,
          (Real.sinc (k * radius (p.1 - p.2)) : ℂ) * (h p.1 * conj (h p.2)) := by
  have hcc : Continuous fun y => conj (h y) := continuous_conj.comp hc
  have hcs : HasCompactSupport fun y => conj (h y) := hs.comp_left (map_zero _)
  set A := ∫ x, conj (∫ y, greenKernel k (x - y) * h y) * h x with hA
  set a : ℝ³ × ℝ³ → ℂ := fun p =>
    conj (greenKernel k (p.1 - p.2)) * (h p.1 * conj (h p.2)) with ha
  set b : ℝ³ × ℝ³ → ℂ := fun p =>
    greenKernel k (p.1 - p.2) * (h p.1 * conj (h p.2)) with hb
  have hbi : Integrable b (volume.prod volume) := by
    refine (integrable_greenKernel_mul_mul k hcc hcs hc hs).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hb]
    ring
  have hai : Integrable a (volume.prod volume) := by
    refine (integrable_norm_iff ?_).1 (hbi.norm.congr (Eventually.of_forall fun p => ?_))
    · exact ((continuous_conj.measurable.comp ((measurable_greenKernel k).comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable).mul
        ((hc.comp continuous_fst).mul (hcc.comp continuous_snd)).aestronglyMeasurable
    · simp only [ha, hb, norm_mul, RCLike.norm_conj]
  have e1 : A = ∫ p, a p ∂(volume.prod volume) := by
    rw [hA, integral_prod a hai]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change conj (∫ y, greenKernel k (x - y) * h y) * h x = ∫ y, a (x, y)
    rw [← integral_conj, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ha, map_mul]
    ring
  have e2 : conj A = ∫ p, b p ∂(volume.prod volume) := by
    have e3 : conj A = ∫ x, (∫ y, greenKernel k (x - y) * h y) * conj (h x) := by
      rw [hA, ← integral_conj]
      simp only [map_mul, conj_conj]
    rw [e3, integral_greenKernel_symm k hc hs hcc hcs, integral_prod b hbi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ y, greenKernel k (x - y) * conj (h y)) * h x = ∫ y, b (x, y)
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hb]
    ring
  have e4 : A - conj A = -(2 * I) * ((k / (4 * π) : ℝ) : ℂ) * ∫ p : ℝ³ × ℝ³,
      (Real.sinc (k * radius (p.1 - p.2)) : ℂ) * (h p.1 * conj (h p.2)) := by
    rw [e2, e1, ← integral_sub hai hbi, ← integral_const_mul, ← Measure.volume_eq_prod]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ p : ℝ³ × ℝ³, p.1 - p.2 ≠ 0 := by
      have h1 := (measurePreserving_sub_prod (volume : Measure ℝ³) volume).quasiMeasurePreserving.ae
        (p := fun q : ℝ³ × ℝ³ => q.1 ≠ 0)
      rw [← Measure.volume_eq_prod] at h1
      refine h1 ?_
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne 0)
    filter_upwards [hne] with p hp
    have hr : radius (p.1 - p.2) ≠ 0 := fun h0 => hp (radius_eq_zero.1 h0)
    have hg : conj (greenKernel k (p.1 - p.2)) - greenKernel k (p.1 - p.2)
        = -(2 * I) * ((k / (4 * π) : ℝ) : ℂ) * (Real.sinc (k * radius (p.1 - p.2)) : ℂ) := by
      have h1 : (greenKernel k (p.1 - p.2)).im
          = k / (4 * π) * Real.sinc (k * radius (p.1 - p.2)) := by
        rw [greenKernel, newtonKernel, im_mul_ofReal,
          show I * (k : ℂ) * (radius (p.1 - p.2) : ℂ)
            = ((k * radius (p.1 - p.2) : ℝ) : ℂ) * I by push_cast; ring,
          exp_ofReal_mul_I_im, Real.sinc_of_ne_zero (mul_ne_zero hk hr)]
        field_simp
      rw [← neg_sub, sub_conj, h1]
      push_cast
      ring
    simp only [ha, hb, ← sub_mul]
    rw [hg]
    ring
  rw [sub_conj] at e4
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  refine mul_left_cancel₀ h2I ?_
  rw [ofReal_mul] at e4
  push_cast at e4 ⊢
  linear_combination e4

/-- **The optical theorem**: `∫ |f|² = (4π/k) Im f(n)`, for every solution of the equation of
Lippmann and Schwinger with a real potential. -/
theorem IsScatteringWave.optical_theorem (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) (hk : k ≠ 0) :
    ∫ m, ‖scatteringAmplitude U k ψ m‖ ^ 2 ∂sphereMeasure 3
      = 4 * π / k * (scatteringAmplitude U k ψ n).im := by
  set g : ℝ³ → ℂ := fun y => (U y : ℂ) * ψ y with hg
  have hgc : Continuous g := continuous_source hU h.continuous
  have hgs : HasCompactSupport g := hasCompactSupport_source hs ψ
  set W := ∫ p : ℝ³ × ℝ³, (Real.sinc (k * radius (p.1 - p.2)) : ℂ) * (g p.1 * conj (g p.2)) with hW
  -- the left side
  have left : ((∫ m, ‖scatteringAmplitude U k ψ m‖ ^ 2 ∂sphereMeasure 3 : ℝ) : ℂ)
      = ((1 / (4 * π) : ℝ) : ℂ) * W := by
    have e : ∀ m, ((‖scatteringAmplitude U k ψ m‖ ^ 2 : ℝ) : ℂ)
        = (((1 / (4 * π)) ^ 2 : ℝ) : ℂ) * ((∫ y, planeWave (-k) m y * g y)
          * conj (∫ y, planeWave (-k) m y * g y)) := by
      intro m
      rw [ofReal_pow, ← mul_conj', scatteringAmplitude, map_mul, map_neg, conj_ofReal, hg]
      push_cast
      ring
    rw [← integral_complex_ofReal]
    simp only [e, integral_const_mul]
    rw [integral_sphere_normSq hk hgc hgs, ← hW]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  -- the right side
  have right : (((scatteringAmplitude U k ψ n).im : ℝ) : ℂ)
      = ((k / (16 * π ^ 2) : ℝ) : ℂ) * W := by
    have hcg : Continuous fun x => ∫ y, greenKernel k (x - y) * g y :=
      continuous_integral_greenKernel k hgc hgs
    have i1 : Integrable fun y => ((U y * ‖ψ y‖ ^ 2 : ℝ) : ℂ) :=
      ((hU.mul (h.continuous.norm.pow 2)).integrable_of_hasCompactSupport hs.mul_right).ofReal
    have i2 : Integrable fun x => conj (∫ y, greenKernel k (x - y) * g y) * g x :=
      ((continuous_conj.comp hcg).mul hgc).integrable_of_hasCompactSupport hgs.mul_left
    have split : ∫ y, planeWave (-k) n y * g y
        = ((∫ y, U y * ‖ψ y‖ ^ 2 : ℝ) : ℂ)
          + ∫ x, conj (∫ y, greenKernel k (x - y) * g y) * g x := by
      rw [← integral_complex_ofReal, ← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e1 : planeWave k n x = ψ x + ∫ y, greenKernel k (x - y) * g y := by
        rw [h.equation x, hg]
        ring
      change planeWave (-k) n x * g x = ((U x * ‖ψ x‖ ^ 2 : ℝ) : ℂ)
        + conj (∫ y, greenKernel k (x - y) * g y) * g x
      rw [← conj_planeWave, e1, map_add, add_mul, ofReal_mul, ofReal_pow, ← mul_conj', hg]
      ring
    have e : (scatteringAmplitude U k ψ n).im
        = -(1 / (4 * π)) * (∫ x, conj (∫ y, greenKernel k (x - y) * g y) * g x).im := by
      rw [scatteringAmplitude, ← ofReal_neg, im_ofReal_mul, split, add_im, ofReal_im, zero_add]
    rw [e, ofReal_mul, im_integral_conj_greenKernel k hgc hgs hk, ← hW]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring
  apply ofReal_injective
  rw [left, ofReal_mul, right]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  push_cast
  field_simp
  ring

/-- The total cross section is at most `4π |f(n)|/k`. -/
theorem IsScatteringWave.crossSection_le (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) (hk : 0 < k) :
    ∫ m, ‖scatteringAmplitude U k ψ m‖ ^ 2 ∂sphereMeasure 3
      ≤ 4 * π / k * ‖scatteringAmplitude U k ψ n‖ := by
  rw [h.optical_theorem hU hs hk.ne']
  exact mul_le_mul_of_nonneg_left (im_le_norm _) (by positivity)

/-- **Reciprocity**: `f(m, n) = f(-n, -m)`; the amplitude is unchanged if the directions of the
incoming and the outgoing wave are exchanged and reversed. -/
theorem IsScatteringWave.reciprocity {m : ℝ³} {φ : ℝ³ → ℂ} (h : IsScatteringWave U k n ψ)
    (h' : IsScatteringWave U k (-m) φ) (hU : Continuous U) (hs : HasCompactSupport U) :
    scatteringAmplitude U k ψ m = scatteringAmplitude U k φ (-n) := by
  set a : ℝ³ → ℂ := fun y => (U y : ℂ) * ψ y with ha
  set b : ℝ³ → ℂ := fun y => (U y : ℂ) * φ y with hb
  have hac : Continuous a := continuous_source hU h.continuous
  have has : HasCompactSupport a := hasCompactSupport_source hs ψ
  have hbc : Continuous b := continuous_source hU h'.continuous
  have hbs : HasCompactSupport b := hasCompactSupport_source hs φ
  have flip : ∀ (v y : ℝ³), planeWave (-k) v y = planeWave k (-v) y := fun v y => by
    rw [planeWave, planeWave, neg_dotProduct]
    push_cast
    ring_nf
  -- both are the same symmetric expression
  have key : ∀ {v w : ℝ³} {χ ξ : ℝ³ → ℂ}, IsScatteringWave U k v χ → IsScatteringWave U k w ξ →
      ∫ y, planeWave k w y * ((U y : ℂ) * χ y)
        = (∫ y, (U y : ℂ) * χ y * ξ y)
          + ∫ x, (∫ y, greenKernel k (x - y) * ((U y : ℂ) * ξ y)) * ((U x : ℂ) * χ x) := by
    intro v w χ ξ hχ hξ
    have c1 := continuous_source hU hχ.continuous
    have s1 := hasCompactSupport_source hs χ
    have i1 : Integrable fun y => (U y : ℂ) * χ y * ξ y :=
      (c1.mul hξ.continuous).integrable_of_hasCompactSupport s1.mul_right
    have i2 : Integrable fun x => (∫ y, greenKernel k (x - y) * ((U y : ℂ) * ξ y))
        * ((U x : ℂ) * χ x) :=
      ((continuous_integral_greenKernel k (continuous_source hU hξ.continuous)
        (hasCompactSupport_source hs ξ)).mul c1).integrable_of_hasCompactSupport s1.mul_left
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e1 : planeWave k w x = ξ x + ∫ y, greenKernel k (x - y) * ((U y : ℂ) * ξ y) := by
      rw [hξ.equation x]
      ring
    change planeWave k w x * ((U x : ℂ) * χ x) = (U x : ℂ) * χ x * ξ x
      + (∫ y, greenKernel k (x - y) * ((U y : ℂ) * ξ y)) * ((U x : ℂ) * χ x)
    rw [e1]
    ring
  have e : ∫ y, planeWave (-k) m y * a y = ∫ y, planeWave (-k) (-n) y * b y := by
    simp only [flip, neg_neg, ha, hb]
    rw [key h h', key h' h]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      ring
    · exact integral_greenKernel_symm k hbc hbs hac has
  simp only [ha, hb] at e
  rw [scatteringAmplitude, scatteringAmplitude, e]

end PhysicsMath.QuantumMechanics.PotentialScattering
