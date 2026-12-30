module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.HomogeneousPolarCoordinates
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Postulates

/-!
# The shift of the levels of an atom by its self-energy, after Bethe

A bound electron with the energy levels `E_n` emits and reabsorbs a photon. In second-order
perturbation theory and the dipole approximation, the shift of the level `n` by photons with
energies below `K`, minus the same for a free electron with the same momentum, is
`(2α/3πm²) ∑ |𝐩_nn'|² (E_n' - E_n) log |(K + E_n' - E_n)/(E_n' - E_n)|`.
It grows like `(2α/3πm²) S log K` with `S = ∑ |𝐩_nn'|² (E_n' - E_n)`, one power less than each of
the two self-energies. For the Coulomb potential `S = -½ ∫ ∇V·∇|ψ|² = 2πZα |ψ(0)|²`, so only the
`s` states are shifted at this order; with `a = Zαm` the coefficient of the logarithm is
`4α(Zα)⁴m/(3πn³)` for `1s` and `2s` (`CoulombSumRule.lean`).

## Physical assumptions
Second-order perturbation theory with the coupling `(e/m) 𝐀·𝐩` of the nonrelativistic electron and
the dipole approximation are inputs; the principal value treats the states with real decay. The
atom has finitely many states here.

## Main definitions
- `transverseSq v n`: `|v|² - |n·v|²`
- `levelShift e m E P n K η`: bound minus free self-energy, without `|ω + E_n' - E_n| ≤ η`

## Main results
- `tendsto_levelShift`: **the shift of the level** as a principal value
- `tendsto_levelShift_sub_log`: its logarithmic growth
- `sum_norm_sq_mul_sub_eq_commutator`: the sum rule for finitely many states

## Not covered
Bethe's logarithm (the average excitation energy), the relativistic region and the spin.

## References
- H. A. Bethe, *The Electromagnetic Shift of Energy Levels*, Phys. Rev. 72, 339 (1947)
- V. F. Weisskopf, *On the Self-Energy and the Electromagnetic Field of the Electron*,
  Phys. Rev. 56, 72 (1939)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real Topology RealInnerProductSpace ComplexConjugate

/-! ### The coupling to a photon -/

/-- The component `n·v` of a complex vector along a direction. -/
def directionDot (n : Space3) (v : EuclideanSpace ℂ (Fin 3)) : ℂ := ∑ i, (n i : ℂ) * v i

/-- `|v|² - |n·v|²`, the sum of `|ε·v|²` over the two polarizations transverse to `n`. -/
noncomputable def transverseSq (v : EuclideanSpace ℂ (Fin 3)) (n : Space3) : ℝ :=
  ‖v‖ ^ 2 - ‖directionDot n v‖ ^ 2

private theorem continuous_transverseSq (v : EuclideanSpace ℂ (Fin 3)) :
    Continuous (transverseSq v) := by
  unfold transverseSq directionDot
  fun_prop

/-- **The integral over the directions**, `∮ (|v|² - |n·v|²) dn = (8π/3) |v|²`. -/
theorem sphereIntegral_transverseSq (v : EuclideanSpace ℂ (Fin 3)) :
    sphereIntegral (transverseSq v) = 8 * π / 3 * ‖v‖ ^ 2 := by
  have h1 : sphereIntegral (transverseSq v) = ∫ n, transverseSq v n ∂sphereMeasure 3 :=
    (integral_map measurable_ofLp_sphere.aemeasurable
      (continuous_transverseSq v).aestronglyMeasurable).symm
  set a : Space3 := fun i => (v i).re with ha
  set b : Space3 := fun i => (v i).im with hb
  have hv : ‖v‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, normSq_apply]
  have h2 : ∀ᵐ n ∂sphereMeasure 3, transverseSq v n
      = (a ⬝ᵥ a - (n ⬝ᵥ a) * (n ⬝ᵥ a)) + (b ⬝ᵥ b - (n ⬝ᵥ b) * (n ⬝ᵥ b)) := by
    refine ae_of_all _ fun n => ?_
    have hre : (directionDot n v).re = n ⬝ᵥ a := by
      simp only [directionDot, re_sum, re_ofReal_mul, dotProduct, ha]
    have him : (directionDot n v).im = n ⬝ᵥ b := by
      simp only [directionDot, im_sum, im_ofReal_mul, dotProduct, hb]
    rw [transverseSq, hv, Complex.sq_norm (directionDot n v), normSq_apply, hre, him]
    ring
  have hi : ∀ c : Space3,
      Integrable (fun n => c ⬝ᵥ c - (n ⬝ᵥ c) * (n ⬝ᵥ c)) (sphereMeasure 3) := by
    intro c
    refine (integrable_const _).sub ?_
    have e : (fun n : Space3 => (n ⬝ᵥ c) * (n ⬝ᵥ c))
        = fun n => ∑ i : Fin 3, ∑ j : Fin 3, c i * c j * (n i * n j) := by
      funext n
      simp only [dotProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrable_sphereMeasure_mul i j).const_mul _
  rw [h1, integral_congr_ae h2, integral_add (hi a) (hi b), integral_sphereMeasure_transverse,
    integral_sphereMeasure_transverse, hv]
  ring

/-! ### The shift of a level -/

variable {ι : Type*} [Fintype ι]

/-- The photons below `K`, without those with `|ω + Δ| ≤ η`. -/
def photonRegion (K η Δ : ℝ) : Set Momentum := {k | ‖k‖ < K ∧ η < |‖k‖ + Δ|}

/-- **The shift of the level `n` minus that of a free electron**, in second-order perturbation
theory and the dipole approximation: the sum over the intermediate states and over the photons of
`(e/m)² |ε·𝐩_nn'|² [1/(E_n - E_n' - ω) - 1/(-ω)]`, without the photons with
`|ω + E_n' - E_n| ≤ η`. -/
noncomputable def levelShift (e m : ℝ) (E : ι → ℝ) (P : ι → ι → EuclideanSpace ℂ (Fin 3))
    (n : ι) (K η : ℝ) : ℝ :=
  ∑ n', ∫ k in photonRegion K η (E n' - E n),
    (e / m) ^ 2 * transverseSq (P n n') (‖k‖⁻¹ • WithLp.ofLp k) / ((2 * π) ^ 3 * (2 * ‖k‖))
      * ((-(E n' - E n) - ‖k‖)⁻¹ - (-‖k‖)⁻¹)

/-- The principal value `∫₀^K dω/(ω + Δ) = log |(K + Δ)/Δ|`. -/
private theorem eventually_integral_principalValue {K Δ : ℝ} (hK : 0 < K) (hΔ : Δ ≠ 0)
    (hKΔ : K + Δ ≠ 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫ r in Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|}, (r + Δ)⁻¹
      = Real.log |(K + Δ) / Δ| := by
  -- an interval without the pole
  have key : ∀ a b : ℝ, a ≤ b → (0 < a + Δ ∨ b + Δ < 0) →
      ∫ r in Ioo a b, (r + Δ)⁻¹ = Real.log |(b + Δ) / (a + Δ)| := by
    intro a b hab h
    have h0 : (0 : ℝ) ∉ uIcc (a + Δ) (b + Δ) := by
      rw [uIcc_of_le (by linarith)]
      rintro ⟨h1, h2⟩
      rcases h with h | h <;> linarith
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹), integral_inv h0, Real.log_abs]
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < c := fun c hc =>
    Ioo_mem_nhdsGT hc
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · rcases lt_or_gt_of_ne hKΔ with h1 | h1
    · filter_upwards [hsmall (-(K + Δ)) (by linarith)] with η hη
      have e : Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|} = Ioo 0 K := by
        refine inter_eq_left.2 fun r hr => ?_
        rw [mem_ofPred_eq, abs_of_neg (by linarith [hr.2])]
        linarith [hr.2, hη.2]
      rw [e, key 0 K hK.le (Or.inr h1), zero_add]
    · filter_upwards [hsmall (min (-Δ) (K + Δ)) (lt_min (by linarith) h1)] with η hη
      have h2 := hη.2.trans_le (min_le_left _ _)
      have h3 := hη.2.trans_le (min_le_right _ _)
      have e : Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|} = Ioo 0 (-Δ - η) ∪ Ioo (-Δ + η) K := by
        ext r
        simp only [mem_inter_iff, mem_Ioo, mem_ofPred_eq, mem_union, lt_abs]
        constructor
        · rintro ⟨⟨a, b⟩, c | c⟩
          · exact Or.inr ⟨by linarith, b⟩
          · exact Or.inl ⟨a, by linarith⟩
        · rintro (⟨a, b⟩ | ⟨a, b⟩)
          · exact ⟨⟨a, by linarith [hη.1]⟩, Or.inr (by linarith)⟩
          · exact ⟨⟨by linarith [hη.1], b⟩, Or.inl (by linarith)⟩
      have hi : ∀ a b : ℝ, (0 < a + Δ ∨ b + Δ < 0) → a ≤ b →
          IntegrableOn (fun r => (r + Δ)⁻¹) (Ioo a b) := by
        intro a b h hab
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
        refine ContinuousOn.inv₀ (by fun_prop) fun r hr => ?_
        rcases h with h | h
        · exact (show 0 < r + Δ by linarith [hr.1]).ne'
        · exact (show r + Δ < 0 by linarith [hr.2]).ne
      have hl : -Δ - η + Δ < 0 := by linarith [hη.1]
      have hr : 0 < -Δ + η + Δ := by linarith [hη.1]
      rw [e, setIntegral_union (by
          refine Set.disjoint_left.2 fun r h4 h5 => ?_
          linarith [h4.2, h5.1, hη.1]) measurableSet_Ioo (hi _ _ (Or.inr hl) (by linarith))
          (hi _ _ (Or.inl hr) (by linarith)),
        key _ _ (by linarith) (Or.inr hl), key _ _ (by linarith) (Or.inl hr), zero_add]
      have a1 : (-Δ - η + Δ) / Δ = -(η / Δ) := by ring
      have a2 : -Δ + η + Δ = η := by ring
      rw [a1, a2, abs_neg, ← Real.log_mul (abs_ne_zero.2 (div_ne_zero hη.1.ne' hΔ))
        (abs_ne_zero.2 (div_ne_zero hKΔ hη.1.ne')), ← abs_mul]
      congr 2
      have := hη.1.ne'
      field_simp
  · filter_upwards [hsmall Δ hpos] with η hη
    have e : Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|} = Ioo 0 K := by
      refine inter_eq_left.2 fun r hr => ?_
      rw [mem_ofPred_eq, abs_of_pos (by linarith [hr.1])]
      linarith [hr.1, hη.2]
    rw [e, key 0 K hK.le (Or.inl (by linarith)), zero_add]

/-- One intermediate state in polar coordinates. -/
private theorem integral_photonRegion (e m Δ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) (K : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫ k in photonRegion K η Δ,
        (e / m) ^ 2 * transverseSq v (‖k‖⁻¹ • WithLp.ofLp k) / ((2 * π) ^ 3 * (2 * ‖k‖))
          * ((-Δ - ‖k‖)⁻¹ - (-‖k‖)⁻¹)
      = 2 * (e ^ 2 / (4 * π)) / (3 * π * m ^ 2) * ‖v‖ ^ 2
        * (Δ * ∫ r in Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|}, (r + Δ)⁻¹) := by
  set S : Set ℝ := Iio K ∩ {r | η < |r + Δ|} with hS
  have hSm : MeasurableSet S :=
    measurableSet_Iio.inter (measurableSet_lt measurable_const (by fun_prop))
  set w : ℝ → ℝ := S.indicator fun r =>
    (e / m) ^ 2 / ((2 * π) ^ 3 * (2 * r)) * ((-Δ - r)⁻¹ - (-r)⁻¹) with hw
  set C : ℝ := (e / m) ^ 2 / ((2 * π) ^ 3 * 2) with hC
  have hw2 : EqOn (fun r => r ^ 2 * w r)
      (S.indicator fun r => C * (Δ * (r + Δ)⁻¹)) (Ioi 0) := by
    intro r (hr : 0 < r)
    by_cases h : r ∈ S
    · have h1 : r + Δ ≠ 0 := abs_pos.1 (hη.trans h.2)
      have h2 : -Δ - r ≠ 0 := fun h0 => h1 (by linarith)
      have := hr.ne'
      have e1 : (-Δ - r)⁻¹ = -(r + Δ)⁻¹ := by
        rw [← inv_neg]
        congr 1
        ring
      simp only [hw, indicator_of_mem h, hC, e1, inv_neg]
      field_simp
      ring
    · simp only [hw, indicator_of_notMem h, mul_zero]
  have hKS : Ioi (0 : ℝ) ∩ S = Ioo 0 K ∩ {r | η < |r + Δ|} := by
    rw [hS, ← inter_assoc, Ioi_inter_Iio]
  have hwi : IntegrableOn (fun r => r ^ 2 * w r) (Ioi 0) := by
    refine (integrableOn_congr_fun hw2 measurableSet_Ioi).2 ?_
    rw [IntegrableOn, integrable_indicator_iff hSm, IntegrableOn, Measure.restrict_restrict hSm,
      inter_comm, hKS]
    have hfin : volume (Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|}) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|})) :=
      isFiniteMeasure_restrict.2 hfin.ne
    refine Integrable.mono' (integrable_const (|C| * (|Δ| * η⁻¹)))
      (by fun_prop : Measurable fun r : ℝ => C * (Δ * (r + Δ)⁻¹)).aestronglyMeasurable ?_
    have hm' : MeasurableSet (Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|}) :=
      measurableSet_Ioo.inter (measurableSet_lt measurable_const (by fun_prop))
    filter_upwards [ae_restrict_mem hm'] with r hr
    rw [norm_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (inv_anti₀ hη (le_of_lt hr.2)) (abs_nonneg _)) (abs_nonneg _)
  have hpt : ∀ k : Momentum, (photonRegion K η Δ).indicator (fun k =>
        (e / m) ^ 2 * transverseSq v (‖k‖⁻¹ • WithLp.ofLp k) / ((2 * π) ^ 3 * (2 * ‖k‖))
          * ((-Δ - ‖k‖)⁻¹ - (-‖k‖)⁻¹)) k
      = w (radius (WithLp.ofLp k))
        * transverseSq v ((radius (WithLp.ofLp k))⁻¹ • WithLp.ofLp k) := by
    intro k
    have hr : radius (WithLp.ofLp k) = ‖k‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
    rw [hr]
    by_cases h : k ∈ photonRegion K η Δ
    · rw [indicator_of_mem h, hw, indicator_of_mem (show ‖k‖ ∈ S from h)]
      ring
    · rw [indicator_of_notMem h, hw, indicator_of_notMem (show ‖k‖ ∉ S from h), zero_mul]
  have hm' : MeasurableSet (photonRegion K η Δ) :=
    (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const
        (by fun_prop : Measurable fun k : Momentum => |‖k‖ + Δ|))
  rw [← integral_indicator hm']
  simp only [hpt]
  rw [(PiLp.volume_preserving_ofLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y => w (radius y) * transverseSq v ((radius y)⁻¹ • y)),
    integral_radial_mul_direction (continuous_transverseSq v) hwi, sphereIntegral_transverseSq,
    setIntegral_congr_fun measurableSet_Ioi hw2, setIntegral_indicator hSm, hKS,
    integral_const_mul, integral_const_mul, hC]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The shift of the level** for photons with energies below `K`, as a principal value:
`(2α/3πm²) ∑ |𝐩_nn'|² (E_n' - E_n) log |(K + E_n' - E_n)/(E_n' - E_n)|`. -/
theorem tendsto_levelShift (e m : ℝ) (E : ι → ℝ) (P : ι → ι → EuclideanSpace ℂ (Fin 3)) (n : ι)
    {K : ℝ} (hK : 0 < K) (hKE : ∀ n', K + (E n' - E n) ≠ 0) :
    Tendsto (levelShift e m E P n K) (𝓝[>] 0)
      (𝓝 (2 * (e ^ 2 / (4 * π)) / (3 * π * m ^ 2) * ∑ n', ‖P n n'‖ ^ 2 * (E n' - E n)
        * Real.log |(K + (E n' - E n)) / (E n' - E n)|)) := by
  rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun n' _ => tendsto_const_nhds.congr' ?_
  set Δ := E n' - E n with hΔ
  have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), Δ * ∫ r in Ioo (0 : ℝ) K ∩ {r | η < |r + Δ|}, (r + Δ)⁻¹
      = Δ * Real.log |(K + Δ) / Δ| := by
    by_cases h0 : Δ = 0
    · simp [h0]
    · filter_upwards [eventually_integral_principalValue hK h0 (hKE n')] with η hη
      rw [hη]
  filter_upwards [h, self_mem_nhdsWithin] with η hη (hη0 : 0 < η)
  rw [integral_photonRegion e m Δ (P n n') K hη0, hη]
  ring

/-- **The shift grows like `(2α/3πm²) S log K`** with `S = ∑ |𝐩_nn'|² (E_n' - E_n)`. -/
theorem tendsto_levelShift_sub_log (c : ℝ) (E : ι → ℝ) (P : ι → ι → EuclideanSpace ℂ (Fin 3))
    (n : ι) :
    Tendsto (fun K => c * (∑ n', ‖P n n'‖ ^ 2 * (E n' - E n)
          * Real.log |(K + (E n' - E n)) / (E n' - E n)|)
        - c * (∑ n', ‖P n n'‖ ^ 2 * (E n' - E n)) * Real.log K) atTop
      (𝓝 (-(c * ∑ n', ‖P n n'‖ ^ 2 * (E n' - E n) * Real.log |E n' - E n|))) := by
  have h : ∀ n', Tendsto (fun K => ‖P n n'‖ ^ 2 * (E n' - E n)
        * (Real.log |(K + (E n' - E n)) / (E n' - E n)| - Real.log K)) atTop
      (𝓝 (‖P n n'‖ ^ 2 * (E n' - E n) * -Real.log |E n' - E n|)) := by
    intro n'
    set Δ := E n' - E n with hΔ
    by_cases h0 : Δ = 0
    · simp [h0]
    refine Tendsto.const_mul _ ?_
    have h1 : Tendsto (fun K : ℝ => 1 + Δ / K) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id (a := Δ)).const_add 1
    have h2 := (h1.log one_ne_zero).sub_const (Real.log |Δ|)
    rw [Real.log_one, zero_sub] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-Δ)] with K hK hKΔ
    have hs : K + Δ ≠ 0 := (show 0 < K + Δ by linarith).ne'
    have e : 1 + Δ / K = (K + Δ) / K := by rw [add_div, div_self hK.ne']
    rw [e, Real.log_abs, Real.log_abs, Real.log_div hs hK.ne', Real.log_div hs h0]
    ring
  have htot := (tendsto_finsetSum Finset.univ fun n' _ => h n').const_mul c
  have e : c * ∑ n', ‖P n n'‖ ^ 2 * (E n' - E n) * -Real.log |E n' - E n|
      = -(c * ∑ n', ‖P n n'‖ ^ 2 * (E n' - E n) * Real.log |E n' - E n|) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [e] at htot
  refine htot.congr fun K => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **The sum rule for finitely many states**:
`∑ |𝐩_nn'|² (E_n' - E_n) = ½ ∑ᵢ ⟨n|[pᵢ, [H, pᵢ]]|n⟩` for hermitian `pᵢ` and `H = diag E`. -/
theorem sum_norm_sq_mul_sub_eq_commutator [DecidableEq ι] (E : ι → ℝ)
    (p : Fin 3 → Matrix ι ι ℂ) (hp : ∀ i, (p i).IsHermitian) (n : ι) :
    ((∑ n', (∑ i, ‖p i n n'‖ ^ 2) * (E n' - E n) : ℝ) : ℂ)
      = (∑ i, (p i * (diagonal (fun a => (E a : ℂ)) * p i - p i * diagonal fun a => (E a : ℂ))
          - (diagonal (fun a => (E a : ℂ)) * p i - p i * diagonal fun a => (E a : ℂ)) * p i)
          n n) / 2 := by
  have h : ∀ i, (p i * (diagonal (fun a => (E a : ℂ)) * p i - p i * diagonal fun a => (E a : ℂ))
        - (diagonal (fun a => (E a : ℂ)) * p i - p i * diagonal fun a => (E a : ℂ)) * p i) n n
      = 2 * ∑ n', ((‖p i n n'‖ ^ 2 * (E n' - E n) : ℝ) : ℂ) := by
    intro i
    have hc : ∀ a b, (diagonal (fun a => (E a : ℂ)) * p i
        - p i * diagonal fun a => (E a : ℂ)) a b = ((E a : ℂ) - E b) * p i a b := by
      intro a b
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal]
      ring
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsym : p i a n = conj (p i n a) := ((hp i).apply a n).symm
    have hsq : p i n a * conj (p i n a) = ((‖p i n a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, Complex.sq_norm]
    rw [hc, hc, hsym, ofReal_mul, ← hsq]
    push_cast
    ring
  simp only [h]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero, Finset.sum_comm]
  push_cast
  simp only [Finset.sum_mul]

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
