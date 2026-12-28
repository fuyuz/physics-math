module

public import PhysicsMath.Mathematics.BallOverlap
public import PhysicsMath.Mathematics.PoissonConfigurations
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Postulates

/-!
# The depletion attraction (Asakura and Oosawa)

Large balls of radius `R` sit at fixed positions in an ideal gas of small particles, which are
points that have to keep the distance `R + δ` from the centres of the balls. The gas is in
equilibrium with a reservoir. Its grand potential is `-T z` times the volume that is left for the
points, `z` being the activity. Two balls that come close share a part of the excluded volume, so
the points get more room: the balls attract each other, although no force acts between any two
particles other than the hard cores.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`) for the small particles.
- The model of Asakura and Oosawa is an **input**: small particles without interaction among
  themselves (ideal polymer coils), with a hard core of range `R' = R + δ` around each ball; the
  balls have fixed positions and do not overlap.
- The reference measure of `N` identical points is `dx₁ ⋯ dx_N / N!` on the free region. The
  activity `z = e^{μ/T}` absorbs the thermal wavelength.

## Main definitions
- `freeRegion`: the part of the container `Λ` that the points may visit
- `gasReference`: the reference measure of the small particles
- `gasPartitionFunction`: `Ξ`
- `grandPotential`: `-T log Ξ`
- `depletionPotential`: `-T z` times the volume of the overlap of the two enlarged balls

## Main results
- `gasPartitionFunction_eq`: `log Ξ = z · (free volume)`
- `isEquilibrium_gas`: the grand canonical density maximizes the entropy
- `grandPotential_eq_of_no_triple`: if no point lies in three enlarged balls, the grand potential
  is a constant plus a **sum over pairs** of depletion potentials
- `grandPotential_eq_of_small`: this holds for balls that do not overlap if `3 (R+δ)² < 4R²`, that
  is, `δ/R < 2/√3 - 1`
- `grandPotential_two`: the effective potential of two balls
- `depletionPotential_eq`, `strictMonoOn_depletionPotential`, `depletionPotential_neg`: it is
  `-T z (4π/3) R'³ (1 - 3r/(4R') + r³/(16R'³))` for `r ≤ 2R'`, zero beyond; it is attractive

## Not covered
Interactions between the small particles, the positions of the balls as statistical variables and
their phases, electrostatics, and dynamics.

## References
- S. Asakura, F. Oosawa, *On interaction between two bodies immersed in a solution of
  macromolecules*, J. Chem. Phys. **22**, 1255 (1954)
- A. Vrij, *Polymers at interfaces and the interactions in colloidal dispersions*, Pure Appl.
  Chem. **48**, 471 (1976)
- M. Dijkstra, J. M. Brader, R. Evans, *Phase behaviour and structure of model colloid–polymer
  mixtures*, J. Phys.: Condens. Matter **11**, 10079 (1999)
-/

@[expose] public section

open Real MeasureTheory Set
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped ENNReal Nat

namespace PhysicsMath.SoftMatter.Colloids

variable {M : ℕ} {Λ : Set Space3} {R' T z β μ : ℝ} {c : Fin M → Space3}

/-- The part of the container `Λ` that the small particles may visit: outside the balls of radius
`R'` around the centres `c k`. -/
def freeRegion (Λ : Set Space3) (R' : ℝ) (c : Fin M → Space3) : Set Space3 :=
  Λ \ ⋃ k, ball3 (c k) R'

/-- The reference measure of identical point particles in the region `F`: `dx₁ ⋯ dx_N / N!` for
`N` of them, for every `N`. -/
noncomputable def gasReference (F : Set Space3) : Measure (Configuration Space3) :=
  Measure.sum fun N : ℕ => (N ! : ℝ≥0∞)⁻¹ •
    (Measure.pi fun _ : Fin N => volume.restrict F).map (Sigma.mk N)

/-- The number of small particles. -/
def particleNumber (x : Configuration Space3) : ℝ := x.1

/-- The energy of the ideal gas minus `μ` times the particle number: the points have no potential
energy, and the momenta are absorbed into the activity. -/
def gasGrandEnergy (μ : ℝ) : Configuration Space3 → ℝ :=
  grandEnergy (fun _ => 0) particleNumber μ

/-- The grand partition function `Ξ` of the small particles around the balls. -/
noncomputable def gasPartitionFunction (Λ : Set Space3) (R' β μ : ℝ) (c : Fin M → Space3) : ℝ :=
  statePartitionFunction (gasReference (freeRegion Λ R' c)) (gasGrandEnergy μ) β

/-- The grand potential `-T log Ξ` of the small particles. As a function of the positions of the
balls it is their effective potential. -/
noncomputable def grandPotential (Λ : Set Space3) (R' T μ : ℝ) (c : Fin M → Space3) : ℝ :=
  -T * log (gasPartitionFunction Λ R' T⁻¹ μ c)

/-- The **depletion potential** of two balls at distance `r`: `-T z` times the volume shared by the
two excluded balls of radius `R'`. -/
noncomputable def depletionPotential (T z R' r : ℝ) : ℝ :=
  -(T * z) * lensVolume R' r

private theorem exp_gasGrandEnergy (β μ : ℝ) (x : Configuration Space3) :
    exp (-β * gasGrandEnergy μ x) = exp (β * μ) ^ x.1 := by
  rw [← exp_natCast_mul, gasGrandEnergy, grandEnergy, particleNumber]
  congr 1
  ring

/-- The integral of a nonnegative function of the particle number. -/
private theorem lintegral_gasReference (F : Set Space3) (hF : volume F ≠ ⊤) (g : ℕ → ℝ≥0∞) :
    ∫⁻ x, g x.1 ∂gasReference F = ∑' N, (N ! : ℝ≥0∞)⁻¹ * (g N * volume F ^ N) := by
  have : Fact (volume F < ⊤) := ⟨hF.lt_top⟩
  have hg : Measurable fun x : Configuration Space3 => g x.1 :=
    measurable_of_sigma fun N => (measurable_const : Measurable fun _ : Fin N → Space3 => g N)
  rw [gasReference, lintegral_sum_measure]
  refine tsum_congr fun N => ?_
  rw [lintegral_smul_measure, lintegral_map hg (measurable_sigmaMk N), smul_eq_mul]
  simp [Measure.pi_univ]

private theorem hasSum_weight {a V : ℝ} (ha : 0 ≤ a) (hV : 0 ≤ V) :
    ∑' N : ℕ, (N ! : ℝ≥0∞)⁻¹ * (ENNReal.ofReal a ^ N * ENNReal.ofReal V ^ N)
      = ENNReal.ofReal (exp (a * V)) := by
  have h : HasSum (fun N : ℕ => (a * V) ^ N / N !) (exp (a * V)) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * V)
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) h.summable]
  refine tsum_congr fun N => ?_
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ha, ENNReal.ofReal_pow hV]

/-- The partition function exists and is `exp (z V)`. -/
private theorem integrable_weight_and_value {F : Set Space3} (hF : volume F ≠ ⊤) (β μ : ℝ) :
    Integrable (fun x => exp (-β * gasGrandEnergy μ x)) (gasReference F)
      ∧ ∫ x, exp (-β * gasGrandEnergy μ x) ∂gasReference F
        = exp (exp (β * μ) * volume.real F) := by
  have hm : Measurable fun x => exp (-β * gasGrandEnergy μ x) := by
    refine measurable_of_sigma fun N => ?_
    simp only [exp_gasGrandEnergy]
    exact measurable_const
  have h0 : 0 ≤ᵐ[gasReference F] fun x => exp (-β * gasGrandEnergy μ x) :=
    ae_of_all _ fun x => (exp_pos _).le
  have hl : ∫⁻ x, ENNReal.ofReal (exp (-β * gasGrandEnergy μ x)) ∂gasReference F
      = ENNReal.ofReal (exp (exp (β * μ) * volume.real F)) := by
    simp only [exp_gasGrandEnergy]
    rw [lintegral_gasReference F hF fun N => ENNReal.ofReal (exp (β * μ) ^ N),
      ← hasSum_weight (exp_pos _).le measureReal_nonneg]
    refine tsum_congr fun N => ?_
    rw [ENNReal.ofReal_pow (exp_pos _).le, ofReal_measureReal hF]
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h0, hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h0 hm.aestronglyMeasurable, hl,
      ENNReal.toReal_ofReal (exp_pos _).le]

private theorem volume_freeRegion_ne_top (hV : volume Λ ≠ ⊤) :
    volume (freeRegion Λ R' c) ≠ ⊤ :=
  ne_top_of_le_ne_top hV (measure_mono sdiff_subset)

/-- **The partition function of the gas** is `log Ξ = z V_free` with the activity `z = e^{βμ}`. -/
theorem log_gasPartitionFunction (hV : volume Λ ≠ ⊤) (β μ : ℝ) :
    log (gasPartitionFunction Λ R' β μ c)
      = exp (β * μ) * volume.real (freeRegion Λ R' c) := by
  rw [gasPartitionFunction, statePartitionFunction,
    (integrable_weight_and_value (volume_freeRegion_ne_top hV) β μ).2, log_exp]

/-- The grand potential is `-T z` times the free volume. -/
theorem grandPotential_eq (hV : volume Λ ≠ ⊤) (T μ : ℝ) :
    grandPotential Λ R' T μ c
      = -(T * exp (μ / T)) * volume.real (freeRegion Λ R' c) := by
  rw [grandPotential, log_gasPartitionFunction hV, inv_mul_eq_div]
  ring

/-- The canonical state of `E - μ N` exists: the partition function and the mean particle number
are finite. -/
theorem isGibbsIntegrable_gas (hV : volume Λ ≠ ⊤) (β μ : ℝ) :
    IsGibbsIntegrable (gasReference (freeRegion Λ R' c)) (gasGrandEnergy μ) β := by
  set F := freeRegion Λ R' c
  have hF : volume F ≠ ⊤ := volume_freeRegion_ne_top hV
  refine ⟨(integrable_weight_and_value hF β μ).1, ?_⟩
  -- `N a^N ≤ (2a)^N`
  have hbound := (integrable_weight_and_value hF 1 (β * μ + log 2)).1
  refine Integrable.mono' (hbound.const_mul |μ|)
    (measurable_of_sigma fun N => ?_).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  · simp only [gasGrandEnergy, grandEnergy, particleNumber]
    exact measurable_const
  have h2 : (x.1 : ℝ) ≤ 2 ^ x.1 := by exact_mod_cast Nat.lt_two_pow_self.le
  have h3 : exp (1 * (β * μ + log 2)) ^ x.1 = exp (β * μ) ^ x.1 * 2 ^ x.1 := by
    rw [one_mul, exp_add, exp_log two_pos, mul_pow]
  have h4 : gasGrandEnergy μ x = -(μ * x.1) := by
    rw [gasGrandEnergy, grandEnergy, particleNumber, zero_sub]
  rw [exp_gasGrandEnergy, exp_gasGrandEnergy, h3, h4, norm_mul, norm_neg, norm_mul,
    Real.norm_of_nonneg (pow_nonneg (exp_pos _).le _), Real.norm_eq_abs, Real.norm_natCast]
  calc exp (β * μ) ^ x.1 * (|μ| * x.1) ≤ exp (β * μ) ^ x.1 * (|μ| * 2 ^ x.1) := by
        gcongr
    _ = |μ| * (exp (β * μ) ^ x.1 * 2 ^ x.1) := by ring

/-- **The grand canonical density maximizes the entropy** of the small particles at its mean
value of `E - μ N`. -/
theorem isEquilibrium_gas (hV : volume Λ ≠ ⊤) (β μ : ℝ) :
    IsEquilibrium (gasReference (freeRegion Λ R' c)) (gasGrandEnergy μ)
      (expectation (gasReference (freeRegion Λ R' c))
        (gibbsDensity (gasReference (freeRegion Λ R' c)) (gasGrandEnergy μ) β) (gasGrandEnergy μ))
      (gibbsDensity (gasReference (freeRegion Λ R' c)) (gasGrandEnergy μ) β) := by
  have : NeZero (gasReference (freeRegion Λ R' c)) := by
    refine ⟨fun h => ?_⟩
    have h1 := lintegral_gasReference (freeRegion Λ R' c) (volume_freeRegion_ne_top hV)
      fun _ => 1
    rw [h, lintegral_zero_measure] at h1
    have h2 := tsum_eq_zero_iff.1 h1.symm 0
    simp at h2
  exact isEquilibrium_gibbsDensity (isGibbsIntegrable_gas hV β μ)

/-- **The effective potential is a sum over pairs** if no point lies in three of the enlarged
balls and these lie in the container. -/
theorem grandPotential_eq_of_no_triple (hV : volume Λ ≠ ⊤) (hR : 0 ≤ R')
    (hin : ∀ k, ball3 (c k) R' ⊆ Λ)
    (h3 : ∀ i j k, i < j → j < k → ∀ x ∈ ball3 (c i) R', x ∈ ball3 (c j) R' → x ∉ ball3 (c k) R')
    (T μ : ℝ) :
    grandPotential Λ R' T μ c
      = -(T * exp (μ / T)) * (volume.real Λ - M * (4 * π / 3 * R' ^ 3))
        + ∑ i, ∑ j with j < i,
          depletionPotential T (exp (μ / T)) R' (radius (c i - c j)) := by
  have hball : ∀ k, volume (ball3 (c k) R') ≠ ⊤ := fun k => by
    rw [volume_ball3 _ hR]; exact ENNReal.ofReal_ne_top
  have hU := measureReal_biUnion_of_no_triple (μ := volume) (B := fun k => ball3 (c k) R')
    (fun k => measurableSet_ball3 _ _) hball Finset.univ
    (fun i _ j _ k _ => h3 i j k)
  simp only [Finset.mem_univ, iUnion_true] at hU
  have hreal : ∀ k, volume.real (ball3 (c k) R') = 4 * π / 3 * R' ^ 3 := fun k => by
    rw [Measure.real, volume_ball3 _ hR, ENNReal.toReal_ofReal (by positivity)]
  have hlens : ∀ i j, volume.real (ball3 (c j) R' ∩ ball3 (c i) R')
      = lensVolume R' (radius (c i - c j)) := fun i j => by
    have h0 : 0 ≤ lensVolume R' (radius (c i - c j)) := by
      unfold lensVolume
      split_ifs with h
      swap
      · exact le_rfl
      rcases hR.eq_or_lt with rfl | hR0
      · simp
      set r := radius (c i - c j)
      have hr : 0 ≤ r := radius_nonneg _
      have : 4 * π / 3 * R' ^ 3 * (1 - 3 * r / (4 * R') + r ^ 3 / (16 * R' ^ 3))
          = π / 12 * ((2 * R' - r) ^ 2 * (4 * R' + r)) := by
        field_simp
        ring
      rw [this]
      exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by positivity))
    rw [Measure.real, volume_ball3_inter _ _ hR, ENNReal.toReal_ofReal h0]
  have hfree : volume.real (freeRegion Λ R' c)
      = volume.real Λ - volume.real (⋃ k, ball3 (c k) R') := by
    rw [freeRegion, measureReal_sdiff (iUnion_subset hin)
      (MeasurableSet.iUnion fun _ => measurableSet_ball3 _ _) hV]
  rw [grandPotential_eq hV, hfree, hU]
  simp only [hreal, hlens, depletionPotential, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For balls of radius `R` that do not overlap, and small particles with `3 (R+δ)² < 4R²`, the
effective potential is exactly a sum over pairs. -/
theorem grandPotential_eq_of_small {R δ : ℝ} (hV : volume Λ ≠ ⊤) (hR : 0 ≤ R + δ)
    (hsmall : 3 * (R + δ) ^ 2 < 4 * R ^ 2) (hin : ∀ k, ball3 (c k) (R + δ) ⊆ Λ)
    (hcore : ∀ i j, i ≠ j → (2 * R) ^ 2 ≤ radiusSq (c i - c j)) (T μ : ℝ) :
    grandPotential Λ (R + δ) T μ c
      = -(T * exp (μ / T)) * (volume.real Λ - M * (4 * π / 3 * (R + δ) ^ 3))
        + ∑ i, ∑ j with j < i,
          depletionPotential T (exp (μ / T)) (R + δ) (radius (c i - c j)) :=
  grandPotential_eq_of_no_triple hV hR hin
    (fun i j k hij hjk _ hi hj => not_mem_three_balls hsmall (hcore i j hij.ne)
      (hcore i k (hij.trans hjk).ne) (hcore j k hjk.ne) hi hj) T μ

/-- **The effective potential of two balls** at distance `r`: up to the constant for two separate
balls it is the depletion potential. -/
theorem grandPotential_two {c : Fin 2 → Space3} (hV : volume Λ ≠ ⊤) (hR : 0 ≤ R')
    (hin : ∀ k, ball3 (c k) R' ⊆ Λ) (T μ : ℝ) :
    grandPotential Λ R' T μ c
      = -(T * exp (μ / T)) * (volume.real Λ - 2 * (4 * π / 3 * R' ^ 3))
        + depletionPotential T (exp (μ / T)) R' (radius (c 1 - c 0)) := by
  rw [grandPotential_eq_of_no_triple hV hR hin (fun i j k hij hjk => by lia)]
  have h0 : Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} := by decide
  rw [Fin.sum_univ_two, h0, h1, Finset.sum_empty, Finset.sum_singleton, zero_add, Nat.cast_ofNat]

/-- The depletion potential is
`-T z (4π/3) R'³ (1 - 3r/(4R') + r³/(16R'³))` up to the distance `2R'`, and zero beyond. -/
theorem depletionPotential_eq (T z R' r : ℝ) :
    depletionPotential T z R' r = if r ≤ 2 * R' then
      -(T * z) * (4 * π / 3 * R' ^ 3 * (1 - 3 * r / (4 * R') + r ^ 3 / (16 * R' ^ 3))) else 0 := by
  rw [depletionPotential, lensVolume, mul_ite, mul_zero]

/-- **The depletion force is attractive**: the potential increases with the distance up to `2R'`. -/
theorem strictMonoOn_depletionPotential (hT : 0 < T) (hz : 0 < z) (hR : 0 < R') :
    StrictMonoOn (depletionPotential T z R') (Icc 0 (2 * R')) := by
  have hpoly : ∀ r ∈ Icc 0 (2 * R'),
      depletionPotential T z R' r = -(T * z) * (π / 12 * ((2 * R' - r) ^ 2 * (4 * R' + r))) := by
    intro r hr
    rw [depletionPotential, lensVolume, ite_eq_left hr.2]
    have := hR.ne'
    field_simp
    ring
  intro a ha b hb hab
  rw [hpoly a ha, hpoly b hb]
  -- the difference is `(b - a) (12 R'² - (a² + ab + b²))`
  have h1 : (2 * R' - b) ^ 2 * (4 * R' + b) < (2 * R' - a) ^ 2 * (4 * R' + a) := by
    have h2 : a ^ 2 + a * b + b ^ 2 < 12 * R' ^ 2 := by
      have ha2 : a < 2 * R' := hab.trans_le hb.2
      nlinarith [ha.1, hb.1, hb.2, mul_le_mul ha2.le hb.2 hb.1 (by positivity : (0 : ℝ) ≤ 2 * R')]
    have h3 := mul_pos (sub_pos.2 hab) (sub_pos.2 h2)
    nlinarith
  exact mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_left h1 (by positivity))
    (neg_neg_of_pos (mul_pos hT hz))

/-- The potential is negative for distances below `2R'`. -/
theorem depletionPotential_neg (hT : 0 < T) (hz : 0 < z) {r : ℝ} (hr : 0 ≤ r) (h : r < 2 * R') :
    depletionPotential T z R' r < 0 := by
  have hR : 0 < R' := by linarith
  have h2 := strictMonoOn_depletionPotential hT hz hR ⟨hr, h.le⟩
    ⟨by linarith, le_rfl⟩ h
  have h0 : depletionPotential T z R' (2 * R') = 0 := by
    rw [depletionPotential, lensVolume, ite_eq_left le_rfl]
    have := hR.ne'
    field_simp
    ring
  rwa [h0] at h2

end PhysicsMath.SoftMatter.Colloids
