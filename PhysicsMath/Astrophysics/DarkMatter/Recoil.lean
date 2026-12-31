module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.ClassicalMechanics.Scattering.TwoBody
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The recoil of a nucleus struck by a particle of dark matter

A particle of the mass `m` and the velocity `v` hits a nucleus of the mass `M` at rest. An elastic
collision turns the relative velocity by an angle `θ` and gives the nucleus the energy
`(μ² v²/M)(1 - cos θ)`, `μ` the reduced mass, at most `2 μ² v²/M`: the energy `E` needs a speed of
at least `v_min = √(M E/(2μ²))`. If the scattering is isotropic in the centre of mass, the energy
is uniformly distributed, and with a cross section that does not depend on the speed the rate per
energy is proportional to `η(v_min) = ∫_{|v| > v_min} f(v)/|v| d³v`. A nucleus of `A` nucleons
scatters coherently: the sum of the amplitudes has a square of at most `A²`, with equality for no
momentum transfer.

The particles of dark matter of this kind are **hypothetical**; none has been observed.

## Physical assumptions
Conservation of momentum and of kinetic energy of the two particles. **Inputs** that describe a
model: a nucleus at rest, scattering isotropic in the centre of mass with a total cross section
`σ` independent of the speed, the distribution `f` of the velocities, and amplitudes of the
nucleons that are equal up to the phase `e^{iq·r_j}`.

## Main definitions
- `IsElasticRecoil m M v v' V`, `maxRecoilEnergy m M s`, `minSpeed m M E`
- `meanSpeedIntegral f vm`: `η`

## Main results
- `isElasticRecoil_iff`, `IsElasticRecoil.recoil_energy`, `IsElasticRecoil.recoil_energy_le`
- `exists_recoil_of_energy_iff`: the energy `E` needs `|v| ≥ v_min`
- `average_isotropic`: the mean over the directions is the mean over the energies
- `recoil_rate`: the spectrum of the recoils is proportional to `η(v_min(E))`
- `normSq_sum_exp_le`, `normSq_sum_exp_zero`

## Not covered
The form factor of real nuclei; couplings to the spin; the motion of the nucleus in the lattice.

## References
- M. W. Goodman, E. Witten, *Detectability of certain dark-matter candidates*,
  Phys. Rev. D **31**, 3059 (1985), doi 10.1103/PhysRevD.31.3059
- J. D. Lewin, P. F. Smith, *Review of mathematics, numerical factors, and corrections for dark
  matter experiments based on elastic nuclear recoil*, Astropart. Phys. **6**, 87 (1996),
  doi 10.1016/S0927-6505(96)00047-3
-/

@[expose] public section

open Real MeasureTheory Set Metric Matrix PhysicsMath.Mathematics
  PhysicsMath.ClassicalMechanics.Scattering
open scoped InnerProductSpace ENNReal

namespace PhysicsMath.Astrophysics.DarkMatter

/-! ### The kinematics -/

section Kinematics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m M E : ℝ} {v v' W w : V}

/-- An elastic collision of a particle of the mass `m` and the velocity `v` with a particle of the
mass `M` at rest, with the velocities `v'` and `W` afterwards. -/
structure IsElasticRecoil (m M : ℝ) (v v' W : V) : Prop where
  /-- Conservation of momentum. -/
  momentum : m • v = m • v' + M • W
  /-- Conservation of kinetic energy. -/
  energy : m * ‖v‖ ^ 2 = m * ‖v'‖ ^ 2 + M * ‖W‖ ^ 2

/-- The largest energy `2 μ² s²/M` of the recoil at the speed `s`. -/
noncomputable def maxRecoilEnergy (m M s : ℝ) : ℝ := 2 * reducedMass m M ^ 2 * s ^ 2 / M

/-- The smallest speed `√(M E/(2μ²))` that can give the energy `E`. -/
noncomputable def minSpeed (m M E : ℝ) : ℝ := √(M * E / (2 * reducedMass m M ^ 2))

/-- **The outcomes of an elastic collision**: the relative velocity `v' - W = w` keeps its length,
and the nucleus gets the velocity `(m/(m + M)) (v - w)`. -/
theorem isElasticRecoil_iff (hm : 0 < m) (hM : 0 < M) :
    IsElasticRecoil m M v v' W
      ↔ W = (m / (m + M)) • (v - (v' - W)) ∧ ‖v' - W‖ = ‖v‖ := by
  have hs : m + M ≠ 0 := (add_pos hm hM).ne'
  obtain ⟨w, rfl⟩ : ∃ w, v' = w + W := ⟨v' - W, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right]
  have hmom : m • v = m • (w + W) + M • W ↔ W = (m / (m + M)) • (v - w) := by
    have h : m • v - (m • (w + W) + M • W) = (m + M) • ((m / (m + M)) • (v - w) - W) := by
      rw [smul_sub (m + M), smul_smul, mul_div_cancel₀ _ hs]
      module
    rw [← sub_eq_zero, h, smul_eq_zero_iff_right hs, sub_eq_zero, eq_comm]
  have hen : W = (m / (m + M)) • (v - w)
      → (m * ‖v‖ ^ 2 = m * ‖w + W‖ ^ 2 + M * ‖W‖ ^ 2 ↔ ‖w‖ = ‖v‖) := fun hW => by
    have key : m * ‖w + W‖ ^ 2 + M * ‖W‖ ^ 2 - m * ‖v‖ ^ 2
        = m * M / (m + M) * (‖w‖ ^ 2 - ‖v‖ ^ 2) := by
      rw [hW, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_sub_right, real_inner_comm v w]
      field_simp
      ring
    have hμ : m * M / (m + M) ≠ 0 := div_ne_zero (mul_ne_zero hm.ne' hM.ne') hs
    rw [eq_comm, ← sub_eq_zero, key, mul_eq_zero, or_iff_right hμ, sub_eq_zero,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  constructor
  · intro h
    have hW := hmom.1 h.momentum
    exact ⟨hW, (hen hW).1 h.energy⟩
  · rintro ⟨hW, hn⟩
    exact ⟨hmom.2 hW, (hen hW).2 hn⟩

/-- **The energy of the recoil**: `(μ²/(M)) (v² - ⟨v, w⟩)`, that is `(μ² v²/M)(1 - cos θ)` for the
angle `θ` between the relative velocities `v` and `w = v' - W`. -/
theorem IsElasticRecoil.recoil_energy (hm : 0 < m) (hM : 0 < M)
    (h : IsElasticRecoil m M v v' W) :
    M * ‖W‖ ^ 2 / 2 = reducedMass m M ^ 2 / M * (‖v‖ ^ 2 - ⟪v, v' - W⟫_ℝ) := by
  obtain ⟨hW, hn⟩ := (isElasticRecoil_iff hm hM).1 h
  set w := v' - W
  have h2 : ‖W‖ ^ 2 = (m / (m + M)) ^ 2 * (2 * (‖v‖ ^ 2 - ⟪v, w⟫_ℝ)) := by
    rw [hW, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hn]
    ring
  have := hM.ne'
  have := (add_pos hm hM).ne'
  rw [h2, reducedMass]
  field_simp

/-- The energy of the recoil is at most `2 μ² v²/M`. -/
theorem IsElasticRecoil.recoil_energy_le (hm : 0 < m) (hM : 0 < M)
    (h : IsElasticRecoil m M v v' W) : M * ‖W‖ ^ 2 / 2 ≤ maxRecoilEnergy m M ‖v‖ := by
  have hn := ((isElasticRecoil_iff hm hM).1 h).2
  have h1 : -⟪v, v' - W⟫_ℝ ≤ ‖v‖ ^ 2 := by
    have := (neg_le_abs _).trans (abs_real_inner_le_norm v (v' - W))
    rwa [hn, ← pow_two] at this
  rw [h.recoil_energy hm hM, maxRecoilEnergy, mul_div_right_comm,
    mul_div_assoc (2 : ℝ), mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) hM.le)
  linarith

/-- **The smallest speed**: a collision can give the nucleus the energy `E ≥ 0` exactly if
`|v| ≥ v_min = √(M E/(2μ²))`. -/
theorem exists_recoil_of_energy_iff (hV : 1 < Module.rank ℝ V) (hm : 0 < m) (hM : 0 < M)
    (hE : 0 ≤ E) (v : V) :
    (∃ v' W : V, IsElasticRecoil m M v v' W ∧ M * ‖W‖ ^ 2 / 2 = E)
      ↔ minSpeed m M E ≤ ‖v‖ := by
  have hμ : 0 < reducedMass m M := reducedMass_pos hm hM
  have hiff : minSpeed m M E ≤ ‖v‖ ↔ E ≤ maxRecoilEnergy m M ‖v‖ := by
    rw [minSpeed, maxRecoilEnergy, sqrt_le_left (norm_nonneg _),
      div_le_iff₀ (by positivity), le_div_iff₀ hM, mul_comm E M, mul_comm (‖v‖ ^ 2)]
  rw [hiff]
  constructor
  · rintro ⟨v', W, h, rfl⟩
    exact h.recoil_energy_le hm hM
  intro h
  -- the energy is continuous on the sphere of the relative velocities after the collision
  set F : V → ℝ := fun w => M * ‖(m / (m + M)) • (v - w)‖ ^ 2 / 2 with hF
  have hF1 : F v = 0 := by simp [hF]
  have hF2 : F (-v) = maxRecoilEnergy m M ‖v‖ := by
    have h2 : v - -v = (2 : ℝ) • v := by module
    have := (add_pos hm hM).ne'
    have := hM.ne'
    simp only [hF, h2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, maxRecoilEnergy,
      reducedMass]
    field_simp
  obtain ⟨w, hw, hFw⟩ := (isPreconnected_sphere hV (0 : V) ‖v‖).intermediate_value
    (a := v) (b := -v) (by simp) (by simp)
    (show ContinuousOn F (sphere 0 ‖v‖) by simp only [hF]; fun_prop)
    (show E ∈ Icc (F v) (F (-v)) by rw [hF1, hF2]; exact ⟨hE, h⟩)
  rw [mem_sphere_zero_iff_norm] at hw
  refine ⟨w + (m / (m + M)) • (v - w), (m / (m + M)) • (v - w),
    (isElasticRecoil_iff hm hM).2 ?_, hFw⟩
  rw [add_sub_cancel_right]
  exact ⟨rfl, hw⟩

end Kinematics

/-! ### Coherent scattering -/

/-- **Coherent scattering**: the amplitudes of `A` nucleons with the phases `e^{iq·r_j}` add up to
at most `A` in modulus. -/
theorem normSq_sum_exp_le {A : ℕ} (q : Space3) (r : Fin A → Space3) :
    ‖∑ j, Complex.exp ((q ⬝ᵥ r j : ℝ) * Complex.I)‖ ^ 2 ≤ (A : ℝ) ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
  simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Without momentum transfer the square is `A²`. -/
theorem normSq_sum_exp_zero {A : ℕ} (r : Fin A → Space3) :
    ‖∑ j, Complex.exp (((0 : Space3) ⬝ᵥ r j : ℝ) * Complex.I)‖ ^ 2 = (A : ℝ) ^ 2 := by
  simp [zero_dotProduct]

/-! ### The spectrum of the recoils -/

/-- **Isotropic scattering**: the mean over the directions `n` of the relative velocity, whose
angle to the incoming direction `a` gives the energy `E_max (1 - n·a)/2`, is the mean over the
energies from `0` to `E_max`. -/
theorem average_isotropic {a : Space3} (ha : a ⬝ᵥ a = 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {Emax : ℝ} (hE : Emax ≠ 0) :
    (4 * π)⁻¹ * ∫ n, φ (Emax * (1 - n ⬝ᵥ a) / 2) ∂sphereMeasure 3
      = Emax⁻¹ * ∫ E in (0 : ℝ)..Emax, φ E := by
  rw [integral_sphere_zonal ha (f := fun z => φ (Emax * (1 - z) / 2)) (by fun_prop)]
  have he : (fun z => φ (Emax * (1 - z) / 2)) = fun z => φ (Emax / 2 - Emax / 2 * z) := by
    funext z
    ring_nf
  rw [he, intervalIntegral.integral_comp_sub_mul φ (div_ne_zero hE two_ne_zero), smul_eq_mul,
    show Emax / 2 - Emax / 2 * 1 = 0 by ring, show Emax / 2 - Emax / 2 * -1 = Emax by ring]
  have := pi_ne_zero
  field_simp
  ring

/-- **The integral of the velocities** `η(v_min) = ∫_{|v| > v_min} f(v)/|v| d³v`. -/
noncomputable def meanSpeedIntegral (f : Space3 → ℝ≥0∞) (vm : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in {v | vm < radius v}, f v / ENNReal.ofReal (radius v)

/-- `η` does not increase with the smallest speed. -/
theorem meanSpeedIntegral_antitone (f : Space3 → ℝ≥0∞) : Antitone (meanSpeedIntegral f) :=
  fun _ _ h => lintegral_mono_set fun _ hv => lt_of_le_of_lt h hv

private theorem volume_radius_eq (c : ℝ) : volume {v : Space3 | radius v = c} = 0 := by
  have h : {v : Space3 | radius v = c}
      = WithLp.toLp 2 ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin 3)) c := by
    ext v
    rw [mem_preimage, mem_sphere_zero_iff_norm, mem_ofPred_eq, radius_eq_norm]
  rw [h, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere _ _ _

private theorem measurable_radius3 : Measurable (radius : Space3 → ℝ) :=
  continuous_radius.measurable

/-- The rate of one velocity, as an integral over the energies of the recoil. -/
private theorem rate_mul_average_eq {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (c a : ℝ≥0∞) (v : Space3)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    c * a * ENNReal.ofReal (radius v)
        * ((ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹
          * ∫⁻ E in Ioc 0 (maxRecoilEnergy m M (radius v)), φ E)
      = ∫⁻ E in Ioc 0 (maxRecoilEnergy m M (radius v)),
          c * ENNReal.ofReal (M / (2 * reducedMass m M ^ 2))
            * (a / ENNReal.ofReal (radius v)) * φ E := by
  have hμ : 0 < reducedMass m M := reducedMass_pos hm hM
  rw [lintegral_const_mul _ hφ]
  rcases (radius_nonneg v).eq_or_lt with h0 | h0
  · simp [← h0, maxRecoilEnergy]
  have hc : ENNReal.ofReal (radius v)
      * (ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹
      = ENNReal.ofReal (M / (2 * reducedMass m M ^ 2))
        * (ENNReal.ofReal (radius v))⁻¹ := by
    have hmax : 0 < maxRecoilEnergy m M (radius v) := by
      rw [maxRecoilEnergy]
      positivity
    rw [← ENNReal.ofReal_inv_of_pos hmax, ← ENNReal.ofReal_inv_of_pos h0,
      ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [maxRecoilEnergy]
    have := h0.ne'
    have := hM.ne'
    have := hμ.ne'
    field_simp
  simp only [ENNReal.div_eq_inv_mul]
  set J := ∫⁻ E in Ioc 0 (maxRecoilEnergy m M (radius v)), φ E
  rw [show c * a * ENNReal.ofReal (radius v)
      * ((ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹ * J)
      = c * a * J * (ENNReal.ofReal (radius v)
        * (ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹) by ring, hc]
  ring

/-- The velocities that can give the energy `E` are those above `v_min(E)`. -/
private theorem lintegral_setOf_le_maxRecoilEnergy {m M E : ℝ} (hm : 0 < m) (hM : 0 < M)
    (f : Space3 → ℝ≥0∞) :
    ∫⁻ v in {v | E ≤ maxRecoilEnergy m M (radius v)}, f v / ENNReal.ofReal (radius v)
      = meanSpeedIntegral f (minSpeed m M E) := by
  have hμ : 0 < reducedMass m M := reducedMass_pos hm hM
  have hmem : {v : Space3 | E ≤ maxRecoilEnergy m M (radius v)}
      = {v | minSpeed m M E ≤ radius v} := by
    ext v
    rw [mem_ofPred_eq, mem_ofPred_eq, minSpeed, maxRecoilEnergy, sqrt_le_left (radius_nonneg _),
      div_le_iff₀ (by positivity), le_div_iff₀ hM, mul_comm E M, mul_comm (radius v ^ 2)]
  have hae : {v : Space3 | minSpeed m M E ≤ radius v}
      =ᵐ[volume] {v | minSpeed m M E < radius v} := by
    have h0 : ∀ᵐ v : Space3, radius v ≠ minSpeed m M E :=
      measure_eq_zero_iff_ae_notMem.1 (volume_radius_eq _)
    exact Filter.eventuallyEqSet_iff.2 (h0.mono fun v hv => (Ne.symm hv).le_iff_lt)
  rw [hmem, setLIntegral_congr hae, meanSpeedIntegral]

/-- **The spectrum of the recoils**: for the number density `n` of the particles with the velocity
distribution `f`, the total cross section `σ`, and energies of the recoil distributed uniformly up
to `E_max(|v|)`, the rate of collisions weighted with `φ(E)` is
`(n σ M/(2μ²)) ∫ φ(E) η(v_min(E)) dE`: per energy it is proportional to `η(v_min(E))`. -/
theorem recoil_rate {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (n σ : ℝ≥0∞) {f : Space3 → ℝ≥0∞}
    (hf : Measurable f) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ v, n * σ * f v * ENNReal.ofReal (radius v)
        * ((ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹
          * ∫⁻ E in Ioc 0 (maxRecoilEnergy m M (radius v)), φ E)
      = n * σ * ENNReal.ofReal (M / (2 * reducedMass m M ^ 2))
        * ∫⁻ E in Ioi 0, φ E * meanSpeedIntegral f (minSpeed m M E) := by
  set K := n * σ * ENNReal.ofReal (M / (2 * reducedMass m M ^ 2)) with hK
  set g : Space3 → ℝ≥0∞ := fun v => f v / ENNReal.ofReal (radius v) with hg
  have hgm : Measurable g := hf.div measurable_radius3.ennreal_ofReal
  set S : Set (Space3 × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ maxRecoilEnergy m M (radius p.1)} with hS
  have hSm : MeasurableSet S := by
    have hE : Measurable fun p : Space3 × ℝ => maxRecoilEnergy m M (radius p.1) := by
      unfold maxRecoilEnergy
      exact (((measurable_radius3.comp measurable_fst).pow_const 2).const_mul _).div_const _
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hE)
  set F : Space3 → ℝ → ℝ≥0∞ := fun v E => S.indicator (fun p => K * (φ p.2 * g p.1)) (v, E)
    with hF
  have hFm : Measurable (Function.uncurry F) :=
    (((hφ.comp measurable_snd).mul (hgm.comp measurable_fst)).const_mul K).indicator hSm
  have h1 : ∀ v : Space3, n * σ * f v * ENNReal.ofReal (radius v)
      * ((ENNReal.ofReal (maxRecoilEnergy m M (radius v)))⁻¹
        * ∫⁻ E in Ioc 0 (maxRecoilEnergy m M (radius v)), φ E) = ∫⁻ E, F v E := fun v => by
    have hFv : (fun E => F v E)
        = (Ioc 0 (maxRecoilEnergy m M (radius v))).indicator fun E => K * g v * φ E := by
      funext E
      simp only [hF, hS, indicator_apply, mem_ofPred_eq, mem_Ioc]
      split_ifs
      · ring
      · rfl
    rw [hFv, lintegral_indicator measurableSet_Ioc]
    exact rate_mul_average_eq hm hM (n * σ) (f v) v hφ
  have h2 : ∀ E, ∫⁻ v, F v E
      = (Ioi 0).indicator (fun E => K * (φ E * meanSpeedIntegral f (minSpeed m M E))) E := by
    intro E
    by_cases hE : 0 < E
    swap
    · rw [indicator_of_notMem (s := Ioi (0 : ℝ)) hE]
      have : (fun v => F v E) = fun _ => 0 := by
        funext v
        exact indicator_of_notMem (fun h : (v, E) ∈ S => hE h.1) _
      rw [this, lintegral_zero]
    rw [indicator_of_mem (s := Ioi (0 : ℝ)) hE]
    have hFE : (fun v => F v E)
        = {v | E ≤ maxRecoilEnergy m M (radius v)}.indicator fun v => K * φ E * g v := by
      funext v
      simp only [hF, hS, indicator_apply, mem_ofPred_eq, hE, true_and, mul_assoc]
    have hm' : MeasurableSet {v : Space3 | E ≤ maxRecoilEnergy m M (radius v)} := by
      refine measurableSet_le measurable_const ?_
      unfold maxRecoilEnergy
      exact ((measurable_radius3.pow_const 2).const_mul _).div_const _
    rw [hFE, lintegral_indicator hm', lintegral_const_mul _ hgm, mul_assoc,
      lintegral_setOf_le_maxRecoilEnergy hm hM]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hFm.aemeasurable]
  simp_rw [h2]
  have hη : Measurable fun E => meanSpeedIntegral f (minSpeed m M E) := by
    refine (meanSpeedIntegral_antitone f).measurable.comp ?_
    unfold minSpeed
    exact continuous_sqrt.measurable.comp ((measurable_const_mul M).div_const _)
  rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul K (by exact hφ.mul hη)]

end PhysicsMath.Astrophysics.DarkMatter
