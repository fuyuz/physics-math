module

public import PhysicsMath.AtomicPhysics.Photoionization.MomentumWave
public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.RadialBallIntegrals
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# The photoelectric effect

Light of frequency `ω` sets the electron of a hydrogen-like atom free. Its energy
`p²/2m = ω - 1/(2ma²)` depends on the frequency and not on the intensity (Einstein), and there is
no electron below the threshold. The cross section is

`dσ/dΩ = (2α p³/(m⁵ω⁵a⁵)) (ε·p̂)²`, `σ = (8π/3) α p³/(m⁵ω⁵a⁵)`:

the electrons prefer the direction of the electric field, and after the average over the two
polarizations `sin²θ` relative to the light. For `ω → ∞` and `a = 1/Zαm`,
`σ ω^(7/2) → (8π/3) 2√2 α⁶ Z⁵ m^(3/2)`: the fifth power of the charge.

## Physical assumptions
- The golden rule (the postulate `IsGoldenRate`), with a nucleus that takes up the momentum and no
  energy, so that the final states are those of one electron with `d³p/(2π)³`.
- Inputs that describe the system, approximations: the coupling `-(e/m) A·p` of lowest order in
  the dipole approximation, for which the squared amplitude of one photon in the volume `V`,
  times `V`, is `(e²/(2ωm²)) (ε·p)² |φ̃(p)|²`; a **free** electron as the final state, good only
  for `ω` far above the threshold; no spin, no relativity.
Heaviside–Lorentz units with `ħ = c = 1`, `α = e²/4π`.

## Main definitions
- `photoDensity`, `photoCrossSection`

## Main results
- `isGoldenRate_photo_iff`: **the angular distribution and the cross section**
- `isGoldenRate_photo_total_iff`: the total cross section
- `isGoldenRate_photo_below`: no electron below the threshold
- `sum_sq_inner_transverse`: the average over the polarizations
- `tendsto_photoCrossSection_mul_rpow`: **`ω^(-7/2)` and `Z⁵` for large frequency**

## References
- A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen
  Gesichtspunkt*, Ann. Phys. **322**, 132 (1905)
- M. Stobbe, *Zur Quantenmechanik photoelektrischer Prozesse*, Ann. Phys. **399**, 661 (1930)
-/

@[expose] public section

namespace PhysicsMath.AtomicPhysics.Photoionization

open Real MeasureTheory Set Filter Metric Matrix PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace

/-- The squared amplitude, times the volume, of the absorption of one photon with the
polarization `ε` in which the electron gets the momentum `p`:
`(e²/(2ωm²)) (ε·p)² |φ̃(p)|²` with `e² = 4πα`. -/
noncomputable def photoDensity (α m ω a : ℝ) (ε p : Momentum) : ℝ :=
  4 * π * α / (2 * ω * m ^ 2) * ⟪ε, p⟫ ^ 2 * groundMomentumAmplitude a ‖p‖ ^ 2

/-- `(8π/3) α p³/(m⁵ω⁵a⁵)` with the momentum `p` of the electron. -/
noncomputable def photoCrossSection (α m a ω : ℝ) : ℝ :=
  8 * π / 3 * α * √(2 * m * ω - (a ^ 2)⁻¹) ^ 3 / (m ^ 5 * ω ^ 5 * a ^ 5)

private theorem setOf_energy_le {m E : ℝ} (hm : 0 < m) (hE : 0 ≤ E) :
    {p : Momentum | ‖p‖ ^ 2 / (2 * m) ≤ E} = closedBall 0 (√(2 * m * E)) := by
  ext p
  rw [mem_ofPred_eq, mem_closedBall_zero_iff, div_le_iff₀ (by positivity), mul_comm E,
    le_sqrt (norm_nonneg p) (by positivity)]

/-- The radial part of the density, without the factor `p²`. -/
private noncomputable def radialDensity (α m ω a r : ℝ) : ℝ :=
  4 * π * α / (2 * ω * m ^ 2) * r ^ 2 * groundMomentumAmplitude a r ^ 2

private theorem continuous_groundMomentumAmplitude {a : ℝ} (ha : 0 < a) :
    Continuous (groundMomentumAmplitude a) := by
  have h : √(π * a ^ 3) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  refine continuous_const.div (by fun_prop) fun r => ?_
  have : 0 < (a ^ 2)⁻¹ + r ^ 2 := by
    have := pow_pos ha 2
    positivity
  exact mul_ne_zero (mul_ne_zero h ha.ne') (pow_ne_zero 2 this.ne')

/-- **The photoelectric effect**: with a weight `k` on the directions of the electron, the golden
rule gives `∫ k(n) (dσ/dΩ) dΩ` with `dσ/dΩ = (2α p³/(m⁵ω⁵a⁵)) (ε·n)²`. -/
theorem isGoldenRate_photo_iff {α m a ω σ : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hω : (a ^ 2)⁻¹ < 2 * m * ω) (ε : Momentum) {k : (Fin 3 → ℝ) → ℝ} (hk : Continuous k) :
    IsGoldenRate 2 1 (ω - (2 * m * a ^ 2)⁻¹) (fun p : Momentum => ‖p‖ ^ 2 / (2 * m))
        (fun p => photoDensity α m ω a ε p * k (‖p‖⁻¹ • WithLp.ofLp p)) σ
      ↔ σ = ∫ n, k n * (2 * α * √(2 * m * ω - (a ^ 2)⁻¹) ^ 3 / (m ^ 5 * ω ^ 5 * a ^ 5)
          * (WithLp.ofLp ε ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
  set E₀ := ω - (2 * m * a ^ 2)⁻¹ with hE₀
  set P := √(2 * m * ω - (a ^ 2)⁻¹) with hP
  have hω0 : 0 < ω := by
    have h1 : 0 < (a ^ 2)⁻¹ := inv_pos.2 (pow_pos ha 2)
    exact pos_of_mul_pos_right (h1.trans hω) (by positivity)
  have hPE : 2 * m * E₀ = 2 * m * ω - (a ^ 2)⁻¹ := by
    rw [hE₀]
    have := hm.ne'
    have := ha.ne'
    field_simp
  have hE₀0 : 0 < E₀ := by
    have h : 0 < 2 * m * E₀ := by rw [hPE]; linarith
    exact pos_of_mul_pos_right h (by positivity)
  have hP0 : 0 < P := sqrt_pos.2 (by linarith)
  have hP2 : P ^ 2 = 2 * m * ω - (a ^ 2)⁻¹ := sq_sqrt (by linarith)
  -- the density as a product of a radial and an angular function
  set f : ℝ → ℝ := radialDensity α m ω a with hf
  set g : (Fin 3 → ℝ) → ℝ := fun n => k n * (WithLp.ofLp ε ⬝ᵥ n) ^ 2 with hg
  have hgc : Continuous g := by
    refine hk.mul (Continuous.pow ?_ 2)
    unfold dotProduct
    fun_prop
  have hfc : Continuous f := by
    have := continuous_groundMomentumAmplitude ha
    rw [hf]
    unfold radialDensity
    fun_prop
  have hdens : ∀ p : Momentum, p ≠ 0 → photoDensity α m ω a ε p * k (‖p‖⁻¹ • WithLp.ofLp p)
      = f ‖p‖ * g (‖p‖⁻¹ • WithLp.ofLp p) := by
    intro p hp
    have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    have h1 : WithLp.ofLp ε ⬝ᵥ (‖p‖⁻¹ • WithLp.ofLp p) = ‖p‖⁻¹ * ⟪ε, p⟫ := by
      rw [dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
    simp only [hf, hg, radialDensity, photoDensity, h1]
    field_simp
  -- the integral over a ball
  have hball : ∀ r, 0 ≤ r →
      IntegrableOn (fun p : Momentum => f ‖p‖ * g (‖p‖⁻¹ • WithLp.ofLp p)) (closedBall 0 r) ∧
      ∫ p in closedBall (0 : Momentum) r, f ‖p‖ * g (‖p‖⁻¹ • WithLp.ofLp p)
        = sphereIntegral g * ∫ s in (0 : ℝ)..r, s ^ 2 * f s := by
    intro r hr
    set w : ℝ → ℝ := (Iic r).indicator f with hw
    have hw2 : (fun s => s ^ 2 * w s) = (Iic r).indicator (fun s => s ^ 2 * f s) := by
      funext s
      by_cases h : s ∈ Iic r
      · simp [hw, h]
      · simp [hw, h]
    have hwi : IntegrableOn (fun s => s ^ 2 * w s) (Ioi 0) := by
      rw [hw2, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact (((continuous_pow 2).mul hfc).integrableOn_Icc (a := 0) (b := r)).mono_set
        Ioc_subset_Icc_self
    have h1 := integrable_radial_mul_direction hgc hwi
    have h2 := integral_radial_mul_direction hgc hwi
    have hfun : (fun p : Momentum => w (radius (WithLp.ofLp p))
        * g ((radius (WithLp.ofLp p))⁻¹ • WithLp.ofLp p))
          = (closedBall (0 : Momentum) r).indicator
            (fun p => f ‖p‖ * g (‖p‖⁻¹ • WithLp.ofLp p)) := by
      funext p
      have hr' : radius (WithLp.ofLp p) = ‖p‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
      rw [hr']
      by_cases h : ‖p‖ ≤ r
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 h), hw,
          indicator_of_mem (mem_Iic.2 h)]
      · rw [indicator_of_notMem (mt mem_closedBall_zero_iff.1 h), hw,
          indicator_of_notMem (mt mem_Iic.1 h), zero_mul]
    have h3 := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable h1
    simp only [Function.comp_def] at h3
    rw [hfun, integrable_indicator_iff measurableSet_closedBall] at h3
    refine ⟨h3, ?_⟩
    have h4 := (PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y => w (radius y) * g ((radius y)⁻¹ • y))
    rw [h2, hfun, integral_indicator measurableSet_closedBall, hw2,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic] at h4
    rw [h4, intervalIntegral.integral_of_le hr]
  have hae : ∀ᵐ p : Momentum, photoDensity α m ω a ε p * k (‖p‖⁻¹ • WithLp.ofLp p)
      = f ‖p‖ * g (‖p‖⁻¹ • WithLp.ofLp p) := by
    filter_upwards [volume.ae_ne (0 : Momentum)] with p hp
    exact hdens p hp
  -- the derivative with respect to the total energy
  set R : ℝ → ℝ := fun E => √(2 * m * E) with hR
  have hRE : R E₀ = P := by rw [hR, hP]; simp only [hPE]
  have hRd : HasDerivAt R (m / P) E₀ := by
    have h := ((hasDerivAt_id E₀).const_mul (2 * m)).sqrt
      (by simpa [hPE] using (show (0 : ℝ) < 2 * m * ω - (a ^ 2)⁻¹ by linarith).ne')
    refine h.congr_deriv ?_
    simp only [id_eq, hPE, ← hP]
    have := hP0.ne'
    field_simp
  have hrule : IsGoldenRate 2 1 E₀ (fun p : Momentum => ‖p‖ ^ 2 / (2 * m))
      (fun p => photoDensity α m ω a ε p * k (‖p‖⁻¹ • WithLp.ofLp p))
      (((2 * π) ^ 2)⁻¹ * (sphereIntegral g * (P ^ 2 * f P * (m / P)))) := by
    refine ⟨fun E => ?_, ?_⟩
    · have hsub : {p : Momentum | ‖p‖ ^ 2 / (2 * m) ≤ E} ⊆ closedBall 0 (√(2 * m * max E 0)) := by
        rw [← setOf_energy_le hm (le_max_right E 0)]
        exact fun p (hp : _ ≤ E) => hp.trans (le_max_left _ _)
      refine IntegrableOn.congr_fun_ae ((hball _ (sqrt_nonneg _)).1.mono_set hsub)
        (ae_restrict_of_ae (hae.mono fun _ h => h.symm))
    have hfr : Continuous fun s => s ^ 2 * f s := (continuous_pow 2).mul hfc
    have h1 := (((hfr.integral_hasStrictDerivAt 0 (R E₀)).hasDerivAt).comp E₀ hRd).const_mul
      (((2 * π) ^ 2)⁻¹ * sphereIntegral g)
    rw [hRE, ← mul_assoc] at h1
    rw [show 3 * 2 - 4 = 2 from rfl]
    refine HasDerivAt.congr_deriv (h1.congr_of_eventuallyEq ?_) (by ring)
    filter_upwards [Ioi_mem_nhds hE₀0] with E (hE : 0 < E)
    rw [setOf_energy_le hm hE.le, inv_one, one_mul, integral_congr_ae (ae_restrict_of_ae hae),
      (hball _ (sqrt_nonneg _)).2]
    simp only [hR, Function.comp_apply, mul_assoc]
  have hval : ((2 * π) ^ 2)⁻¹ * (sphereIntegral g * (P ^ 2 * f P * (m / P)))
      = ∫ n, k n * (2 * α * P ^ 3 / (m ^ 5 * ω ^ 5 * a ^ 5)
          * (WithLp.ofLp ε ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
    have e : ∀ n : Fin 3 → ℝ, k n * (2 * α * P ^ 3 / (m ^ 5 * ω ^ 5 * a ^ 5)
        * (WithLp.ofLp ε ⬝ᵥ n) ^ 2) = 2 * α * P ^ 3 / (m ^ 5 * ω ^ 5 * a ^ 5) * g n := by
      intro n
      rw [hg]
      ring
    simp only [e]
    rw [integral_const_mul, show sphereIntegral g = ∫ n, g n ∂sphereMeasure 3 from rfl]
    have hs : √(π * a ^ 3) ^ 2 = π * a ^ 3 := sq_sqrt (by positivity)
    have hD : (a ^ 2)⁻¹ + P ^ 2 = 2 * m * ω := by rw [hP2]; ring
    have := pi_ne_zero
    have := ha.ne'
    have := hm.ne'
    have := hω0.ne'
    have := hP0.ne'
    simp only [hf, radialDensity, groundMomentumAmplitude, hD, div_pow,
      mul_pow (√(π * a ^ 3) * a), mul_pow (√(π * a ^ 3)), hs]
    field_simp
    ring
  rw [hval] at hrule
  exact hrule.iff_eq

/-- **The total cross section** `σ = (8π/3) α p³/(m⁵ω⁵a⁵)` for a unit polarization. -/
theorem isGoldenRate_photo_total_iff {α m a ω σ : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hω : (a ^ 2)⁻¹ < 2 * m * ω) {ε : Momentum} (hε : ‖ε‖ = 1) :
    IsGoldenRate 2 1 (ω - (2 * m * a ^ 2)⁻¹) (fun p : Momentum => ‖p‖ ^ 2 / (2 * m))
        (photoDensity α m ω a ε) σ
      ↔ σ = photoCrossSection α m a ω := by
  have h := isGoldenRate_photo_iff (α := α) (σ := σ) hm ha hω ε
    (k := fun _ => 1) continuous_const
  simp only [mul_one, one_mul] at h
  rw [h, integral_const_mul]
  have h1 : ∫ n, (WithLp.ofLp ε ⬝ᵥ n) ^ 2 ∂sphereMeasure 3 = 4 * π / 3 := by
    have h2 := integral_sphereMeasure_transverse (WithLp.ofLp ε) (WithLp.ofLp ε)
    have h3 : WithLp.ofLp ε ⬝ᵥ WithLp.ofLp ε = 1 := by
      have h4 := EuclideanSpace.inner_eq_star_dotProduct ε ε
      rw [star_trivial, real_inner_self_eq_norm_sq, hε, one_pow] at h4
      exact h4.symm
    have hi : Integrable (fun n : Fin 3 → ℝ => (n ⬝ᵥ WithLp.ofLp ε) * (n ⬝ᵥ WithLp.ofLp ε))
        (sphereMeasure 3) := by
      have e : ∀ n : Fin 3 → ℝ, (n ⬝ᵥ WithLp.ofLp ε) * (n ⬝ᵥ WithLp.ofLp ε)
          = ∑ i, ∑ j, ε i * ε j * (n i * n j) := by
        intro n
        simp only [dotProduct, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [e]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_sphereMeasure_mul i j).const_mul _
    have h5 : ∫ _ : Fin 3 → ℝ, (1 : ℝ) ∂sphereMeasure 3 = 4 * π := by
      rw [integral_const, sphereMeasure_three_real_univ, smul_eq_mul, mul_one]
    rw [integral_sub (by rw [h3]; exact integrable_const _) hi, h3, h5] at h2
    have h6 : ∫ n, (WithLp.ofLp ε ⬝ᵥ n) ^ 2 ∂sphereMeasure 3
        = ∫ n, (n ⬝ᵥ WithLp.ofLp ε) * (n ⬝ᵥ WithLp.ofLp ε) ∂sphereMeasure 3 := by
      congr 1
      funext n
      rw [dotProduct_comm, sq]
    rw [h6]
    linear_combination -h2
  rw [h1, photoCrossSection]
  constructor <;> intro h <;> rw [h] <;> ring

/-- **Below the threshold there is no electron**, at any intensity of the light. -/
theorem isGoldenRate_photo_below {α m a ω : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hω : ω - (2 * m * a ^ 2)⁻¹ < 0)
    (ε : Momentum) :
    IsGoldenRate 2 1 (ω - (2 * m * a ^ 2)⁻¹) (fun p : Momentum => ‖p‖ ^ 2 / (2 * m))
      (photoDensity α m ω a ε) 0 := by
  have hempty : ∀ E < (0 : ℝ), {p : Momentum | ‖p‖ ^ 2 / (2 * m) ≤ E} = ∅ := fun E hE =>
    eq_empty_of_forall_notMem fun p (hp : _ ≤ E) =>
      (hp.trans_lt hE).not_ge (div_nonneg (sq_nonneg _) (by positivity))
  refine ⟨fun E => ?_, ?_⟩
  · have hsub : {p : Momentum | ‖p‖ ^ 2 / (2 * m) ≤ E} ⊆ closedBall 0 (√(2 * m * max E 0)) := by
      rw [← setOf_energy_le hm (le_max_right E 0)]
      exact fun p (hp : _ ≤ E) => hp.trans (le_max_left _ _)
    have hc : ContinuousOn (photoDensity α m ω a ε) (closedBall 0 (√(2 * m * max E 0))) :=
      ((continuous_const.mul ((continuous_const.inner continuous_id).pow 2)).mul
        (((continuous_groundMomentumAmplitude ha).comp continuous_norm).pow 2)).continuousOn
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub
  refine (hasDerivAt_const (ω - (2 * m * a ^ 2)⁻¹) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hω] with E hE
  rw [hempty E hE, Measure.restrict_empty, integral_zero_measure, mul_zero]

/-- **The average over the polarizations**: for an orthonormal frame `b` with the light along
`b 2`, `((b₀·n)² + (b₁·n)²)/2 = (|n|² - (b₂·n)²)/2`, that is `sin²θ/2` for a unit vector. -/
theorem sum_sq_inner_transverse (b : OrthonormalBasis (Fin 3) ℝ Momentum) (n : Momentum) :
    ⟪b 0, n⟫ ^ 2 + ⟪b 1, n⟫ ^ 2 = ‖n‖ ^ 2 - ⟪b 2, n⟫ ^ 2 := by
  have h := b.sum_sq_inner_right n
  rw [Fin.sum_univ_three] at h
  linear_combination h

/-- **For large frequencies** and the Bohr radius `a = 1/(Zαm)`:
`σ ω^(7/2) → (8π/3) 2√2 α⁶ Z⁵ m^(3/2)`. -/
theorem tendsto_photoCrossSection_mul_rpow {α m Z : ℝ} (hα : α ≠ 0) (hm : 0 < m) (hZ : Z ≠ 0) :
    Tendsto (fun ω => photoCrossSection α m (Z * α * m)⁻¹ ω * ω ^ (7 / 2 : ℝ)) atTop
      (𝓝 (8 * π / 3 * (2 * √2) * α ^ 6 * Z ^ 5 * m ^ (3 / 2 : ℝ))) := by
  set c := ((Z * α * m)⁻¹ ^ 2)⁻¹ with hc
  have h1 : Tendsto (fun ω => √(2 * m - c / ω)) atTop (𝓝 √(2 * m)) := by
    have h := (tendsto_const_nhds (x := c)).div_atTop (l := atTop) tendsto_id
    have h2 := (h.const_sub (2 * m)).sqrt
    rwa [sub_zero] at h2
  have h := (h1.pow 3).const_mul (8 * π / 3 * α * (Z * α * m) ^ 5 / m ^ 5)
  have e : 8 * π / 3 * α * (Z * α * m) ^ 5 / m ^ 5 * √(2 * m) ^ 3
      = 8 * π / 3 * (2 * √2) * α ^ 6 * Z ^ 5 * m ^ (3 / 2 : ℝ) := by
    have h2 : √(2 * m) ^ 3 = 2 * √2 * m ^ (3 / 2 : ℝ) := by
      have h3 : m ^ (3 / 2 : ℝ) = m * √m := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hm, rpow_one, ← sqrt_eq_rpow]
      rw [h3, pow_succ, sq_sqrt (by positivity), sqrt_mul zero_le_two]
      ring
    rw [h2]
    have := hm.ne'
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ω hω
  have h3 : ω ^ (7 / 2 : ℝ) = ω ^ 3 * √ω := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, rpow_add hω, rpow_natCast,
      ← sqrt_eq_rpow]
  have h4 : √(2 * m * ω - c) = √(2 * m - c / ω) * √ω := by
    rw [← sqrt_mul' _ hω.le, sub_mul, div_mul_cancel₀ _ hω.ne']
  have h5 : √ω ^ 4 = ω ^ 2 := by rw [show √ω ^ 4 = (√ω ^ 2) ^ 2 by ring, sq_sqrt hω.le]
  rw [photoCrossSection, ← hc, h4, h3]
  generalize √(2 * m - c / ω) = t
  have h6 : (t * √ω) ^ 3 * (ω ^ 3 * √ω) = t ^ 3 * ω ^ 5 := by
    linear_combination t ^ 3 * ω ^ 3 * h5
  have h7 : 8 * π / 3 * α * (t * √ω) ^ 3 / (m ^ 5 * ω ^ 5 * (Z * α * m)⁻¹ ^ 5) * (ω ^ 3 * √ω)
      = 8 * π / 3 * α * ((t * √ω) ^ 3 * (ω ^ 3 * √ω))
        / (m ^ 5 * ω ^ 5 * (Z * α * m)⁻¹ ^ 5) := by ring
  rw [h7, h6]
  have := hω.ne'
  have := hm.ne'
  have := hα
  have := hZ
  field_simp

end PhysicsMath.AtomicPhysics.Photoionization
