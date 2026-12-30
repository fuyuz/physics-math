module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# Decays into two particles with a density that depends only on the length of the momentum

The golden rule for a particle at rest that decays into two, evaluated once for the three cases of
this theory: two particles of the same mass, two particles without mass, and one without mass. The
squared amplitude on the momenta `p`, `-p` depends only on `|p|`, but it may vary off the energy
shell: the rule differentiates with respect to the total energy, and only the value at the momentum
of the decay remains. In all cases `Γ = |p| W/(8π M²)`.

## Physical assumptions
The golden rule (`DecaysAndCollisions/Postulates.lean`).

## Main results
- `isDecayRate₂_equal_iff`: two particles of the mass `m > 0`
- `isDecayRate₂_massless_iff`: two particles without mass
- `isDecayRate₂_massless_massive_iff`: one without mass and one of the mass `m > 0`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology

/-- The rule for two particles with a density `f |p|`, `f` continuous: the integrability and the
derivative follow. -/
theorem isGoldenRate_two_body_radial_iff {F E₀ R' Γ : ℝ} {total density : Momentum → ℝ}
    {f R : ℝ → ℝ} (ht : ∀ p, ‖p‖ ≤ total p) (hf : Continuous f)
    (hd : ∀ p, p ≠ 0 → density p = f ‖p‖) (hR : HasDerivAt R R' E₀) (hR0 : 0 < R E₀)
    (hstates : ∀ᶠ E in 𝓝 E₀, {p | total p ≤ E} = closedBall 0 (R E)) :
    IsGoldenRate 2 F E₀ total density Γ
      ↔ Γ = F⁻¹ * ((2 * π) ^ 2)⁻¹ * (4 * π * (R E₀ ^ 2 * f (R E₀) * R')) := by
  have hae : ∀ᵐ p : Momentum, density p = f ‖p‖ := by
    filter_upwards [Measure.ae_ne volume (0 : Momentum)] with p hp
    exact hd p hp
  have hfr : Continuous fun r => r ^ 2 * f r := (continuous_pow 2).mul hf
  have hrule : IsGoldenRate 2 F E₀ total density
      (F⁻¹ * ((2 * π) ^ 2)⁻¹ * (4 * π * (R E₀ ^ 2 * f (R E₀) * R'))) := by
    refine ⟨fun E => ?_, ?_⟩
    · have h1 : IntegrableOn (fun p : Momentum => f ‖p‖) (closedBall 0 E) :=
        (hf.comp continuous_norm).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      refine IntegrableOn.congr_fun_ae (h1.mono_set fun p hp => ?_)
        (ae_restrict_of_ae (hae.mono fun _ h => h.symm))
      rw [mem_closedBall_zero_iff]
      exact (ht p).trans hp
    rw [show 3 * 2 - 4 = 2 from rfl]
    refine ((hasDerivAt_integral_radius hfr hR).const_mul
      (F⁻¹ * ((2 * π) ^ 2)⁻¹)).congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ E in 𝓝 E₀, 0 < R E := hR.continuousAt.eventually_const_lt hR0
    filter_upwards [hstates, hpos] with E h1 h2
    rw [h1, ← setIntegral_closedBall_norm f h2.le]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae hae)
  exact ⟨fun h => h.hasDerivAt.unique hrule.hasDerivAt, fun h => h ▸ hrule⟩

/-- **Two particles of the same mass** `m > 0`: if `W(p, -p) = g |p|`, the rate is
`|p| g(|p|)/(8π M²)` with `|p| = √(M²/4 - m²)`. -/
theorem isDecayRate₂_equal_iff {M m Γ : ℝ} (hm : 0 < m) (hM : 2 * m < M)
    {W : Momentum → Momentum → ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = g ‖p‖) :
    IsDecayRate₂ M m m W Γ
      ↔ Γ = √(M ^ 2 / 4 - m ^ 2) * g √(M ^ 2 / 4 - m ^ 2) / (8 * π * M ^ 2) := by
  have hM0 : 0 < M := (mul_pos two_pos hm).trans hM
  set R : ℝ → ℝ := fun E => √(E ^ 2 / 4 - m ^ 2) with hR
  set f : ℝ → ℝ := fun r => g r / (4 * shellEnergy m r * shellEnergy m r) with hf
  have hE0 : ∀ r, shellEnergy m r ≠ 0 := fun r =>
    (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))).ne'
  have hfc : Continuous f := by
    refine hg.div (by fun_prop) fun r => ?_
    exact mul_ne_zero (mul_ne_zero four_ne_zero (hE0 r)) (hE0 r)
  have hR2 : 0 < M ^ 2 / 4 - m ^ 2 := by
    have := pow_lt_pow_left₀ hM (mul_nonneg zero_le_two hm.le) two_ne_zero
    rw [mul_pow] at this
    linarith
  have hR0 : 0 < R M := sqrt_pos.2 hR2
  have hstates : ∀ᶠ E in 𝓝 M,
      {p : Momentum | particleEnergy m p + particleEnergy m (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hM] with E hE
    have hE' : 0 < E := (mul_pos two_pos hm).trans hE
    have hE2 : 0 ≤ E ^ 2 / 4 - m ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg zero_le_two hm.le) hE.le 2
      rw [mul_pow] at this
      linarith
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_neg, ← two_mul,
      ← le_div_iff₀' two_pos, particleEnergy, shellEnergy, sqrt_le_iff, hR]
    simp only
    rw [le_sqrt (norm_nonneg _) hE2, div_pow, le_sub_iff_add_le]
    norm_num
    exact fun _ => (half_pos hE').le
  have hderiv : HasDerivAt R (M / (4 * R M)) M := by
    have h1 := (((hasDerivAt_pow 2 M).div_const 4).sub_const (m ^ 2)).sqrt hR2.ne'
    refine h1.congr_deriv ?_
    simp only [hR, Nat.cast_ofNat]
    rw [show 2 - 1 = 1 from rfl, pow_one]
    have := (sqrt_pos.2 hR2).ne'
    field_simp
  have hE : shellEnergy m (R M) = M / 2 := by
    have h1 : R M ^ 2 + m ^ 2 = (M / 2) ^ 2 := by
      rw [hR]
      simp only
      rw [sq_sqrt hR2.le]
      ring
    rw [shellEnergy, h1, sqrt_sq (half_pos hM0).le]
  unfold IsDecayRate₂
  rw [isGoldenRate_two_body_radial_iff (f := f) (R := R) (R' := M / (4 * R M)) (fun p => ?_) hfc
    (fun p hp => ?_) hderiv hR0 hstates]
  · have hval : (2 * M)⁻¹ * ((2 * π) ^ 2)⁻¹ * (4 * π * (R M ^ 2 * f (R M) * (M / (4 * R M))))
        = R M * g (R M) / (8 * π * M ^ 2) := by
      simp only [hf, hE]
      have := hR0.ne'
      have := hM0.ne'
      have := pi_ne_zero
      field_simp
      ring
    rw [hval]
  · exact le_add_of_le_of_nonneg (norm_le_particleEnergy _ _) (particleEnergy_nonneg _ _)
  · rw [hW p hp, particleEnergy_neg]
    simp only [particleEnergy, hf]

/-- **Two particles without mass**: if `W(p, -p) = 4 |p|² h |p|`, the rate is `M h(M/2)/(16π)`. -/
theorem isDecayRate₂_massless_iff {M Γ : ℝ} (hM : 0 < M) {W : Momentum → Momentum → ℝ}
    {h : ℝ → ℝ} (hh : Continuous h) (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = 4 * ‖p‖ ^ 2 * h ‖p‖) :
    IsDecayRate₂ M 0 0 W Γ ↔ Γ = M * h (M / 2) / (16 * π) := by
  have hstates : ∀ᶠ E in 𝓝 M,
      {p : Momentum | particleEnergy 0 p + particleEnergy 0 (-p) ≤ E} = closedBall 0 (E / 2) := by
    refine Eventually.of_forall fun E => ?_
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_neg, particleEnergy_massless]
    constructor <;> intro h <;> linarith
  unfold IsDecayRate₂
  rw [isGoldenRate_two_body_radial_iff (f := h) (R := fun E => E / 2) (R' := 1 / 2)
    (fun p => ?_) hh (fun p hp => ?_) ((hasDerivAt_id' M).div_const 2) (half_pos hM) hstates]
  · have hval : (2 * M)⁻¹ * ((2 * π) ^ 2)⁻¹ * (4 * π * ((M / 2) ^ 2 * h (M / 2) * (1 / 2)))
        = M * h (M / 2) / (16 * π) := by
      have := hM.ne'
      have := pi_ne_zero
      field_simp
      ring
    rw [hval]
  · exact le_add_of_le_of_nonneg (norm_le_particleEnergy _ _) (particleEnergy_nonneg _ _)
  · have := norm_ne_zero_iff.2 hp
    rw [hW p hp, particleEnergy_neg, particleEnergy_massless]
    field_simp

/-- **One particle without mass and one of the mass** `m > 0`: if `W(p, -p) = |p| h |p|`, the rate
is `|p|² h(|p|)/(8π M²)` with `|p| = (M² - m²)/(2M)`. -/
theorem isDecayRate₂_massless_massive_iff {M m Γ : ℝ} (hm : 0 < m) (hM : m < M)
    {W : Momentum → Momentum → ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = ‖p‖ * h ‖p‖) :
    IsDecayRate₂ M 0 m W Γ
      ↔ Γ = ((M ^ 2 - m ^ 2) / (2 * M)) ^ 2 * h ((M ^ 2 - m ^ 2) / (2 * M))
          / (8 * π * M ^ 2) := by
  have hM0 : 0 < M := hm.trans hM
  set R : ℝ → ℝ := fun E => (E ^ 2 - m ^ 2) / (2 * E) with hR
  set f : ℝ → ℝ := fun r => h r / (4 * shellEnergy m r) with hf
  have hE0 : ∀ r, shellEnergy m r ≠ 0 := fun r =>
    (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))).ne'
  have hfc : Continuous f := hh.div (by fun_prop) fun r => mul_ne_zero four_ne_zero (hE0 r)
  have hR0 : 0 < R M :=
    div_pos (sub_pos.2 (pow_lt_pow_left₀ hM hm.le two_ne_zero)) (mul_pos two_pos hM0)
  have hstates : ∀ᶠ E in 𝓝 M,
      {p : Momentum | particleEnergy 0 p + particleEnergy m (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hM0] with E hE
    exact setOf_massless_add_massive_le m hE
  have hE : shellEnergy m (R M) = (M ^ 2 + m ^ 2) / (2 * M) := by
    have h1 : R M ^ 2 + m ^ 2 = ((M ^ 2 + m ^ 2) / (2 * M)) ^ 2 := by
      rw [hR]
      field_simp
      ring
    rw [shellEnergy, h1, sqrt_sq (by positivity)]
  unfold IsDecayRate₂
  rw [isGoldenRate_two_body_radial_iff (f := f) (R := R) (R' := (M ^ 2 + m ^ 2) / (2 * M ^ 2))
    (fun p => ?_) hfc (fun p hp => ?_) (hasDerivAt_massless_add_massive_radius m hM0.ne') hR0
    hstates]
  · have hval : (2 * M)⁻¹ * ((2 * π) ^ 2)⁻¹
          * (4 * π * (R M ^ 2 * f (R M) * ((M ^ 2 + m ^ 2) / (2 * M ^ 2))))
        = R M ^ 2 * h (R M) / (8 * π * M ^ 2) := by
      simp only [hf, hE]
      have : M ^ 2 + m ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < M ^ 2 + m ^ 2).ne'
      have := hM0.ne'
      have := pi_ne_zero
      field_simp
      ring
    rw [hval]
  · exact le_add_of_le_of_nonneg (norm_le_particleEnergy _ _) (particleEnergy_nonneg _ _)
  · have := norm_ne_zero_iff.2 hp
    have := hE0 ‖p‖
    rw [hW p hp, particleEnergy_massless, particleEnergy_neg]
    simp only [particleEnergy, hf]
    field_simp

end PhysicsMath.ParticlePhysics.WeakBosons
