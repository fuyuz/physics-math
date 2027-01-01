module

public import PhysicsMath.Mathematics.ImplicitMonotone
public import PhysicsMath.Mathematics.Sommerfeld
public import PhysicsMath.StatisticalMechanics.IdealGases.Fermions

/-!
# The electron gas at low temperature

Independent electrons with the density of states `g(ε)` (number of one-particle states per unit of
energy, both spins included) at temperature `T` (`k_B = 1`) and chemical potential `μ` have the
mean particle number and energy

`N = ∫ g(ε) f((ε - μ)/T) dε`, `U = ∫ ε g(ε) f((ε - μ)/T) dε`,

with the Fermi function `f`. At low temperature and **fixed particle number** the heat capacity is

`C = (π²/3) g(ε_F) T + o(T)`,

linear in `T`, unlike the `T³` of the lattice (`LatticeVibrations/HeatCapacity.lean`). Here `ε_F`
is defined by `N = ∫_{-∞}^{ε_F} g`.

At fixed `μ` the same law holds for `∂(U - μN)/∂T = T ∂S/∂T`, but **not** for `∂U/∂T`, which
contains the energy of the particles that enter: `∂U/∂T = (π²/3) (g(μ) + μ g'(μ)) T + o(T)`.

## Physical assumptions
- The principle of maximum entropy, through the Fermi–Dirac occupation of each one-particle state
  (`fermiOccupation_eq_fermi`).
- Independent electrons with the density of states `g`, an input. That the sums over the states of
  a large system become integrals with `g` is assumed, not derived.

`g` is nonnegative, measurable, of polynomial growth and zero below the lowest band.

## Not covered
Interactions, disorder, phonons, the derivation of `g` from the bands of a crystal. For magnetic
fields acting on the orbital motion see `OrbitalMagnetism/`, for currents `ElectronTransport/`.

## Main results
- `tendsto_heatCapacity_fixed_potential`, `tendsto_energyDerivative_fixed_potential`
- `exists_chemicalPotential`: a chemical potential for the given number exists and tends to `ε_F`
- `hasDerivAt_energy_fixed_number`: `C = T (M₂ - M₁²/M₀)` with the thermal moments `Mⱼ`
- `tendsto_heatCapacity_fixed_number`: **`C/T → (π²/3) g(ε_F)`**
- `tendsto_chemicalPotential_shift`: `μ = ε_F - (π²/6) T² g'/g + o(T²)`

## References
- A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*, Z. Phys.
  **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 2
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Real MeasureTheory Set Filter
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics
open PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

/-- A density of states: nonnegative, measurable, of polynomial growth and zero below the lowest
band. -/
structure IsDensityOfStates (g : ℝ → ℝ) : Prop extends IsCutoffGrowth g where
  /-- There is no negative number of states. -/
  nonneg : ∀ ε, 0 ≤ g ε

/-- The mean number of electrons `∫ g f`. -/
noncomputable def electronNumber (g : ℝ → ℝ) (μ T : ℝ) : ℝ := fermiIntegral g μ T

/-- The mean energy of the electrons `∫ ε g f`. -/
noncomputable def electronEnergy (g : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  fermiIntegral (fun ε => ε * g ε) μ T

/-- The number of states below `μ`. At zero temperature all of them are occupied. -/
noncomputable def statesBelow (g : ℝ → ℝ) (μ : ℝ) : ℝ := ∫ ε in Iic μ, g ε

variable {g : ℝ → ℝ}

/-- The occupation of a one-particle state in the grand canonical distribution is the Fermi
function of `(ε - μ)/T`. -/
theorem fermiOccupation_eq_fermi {κ : Type*} (ε : κ → ℝ) (μ T : ℝ) (k : κ) :
    fermiOccupation ε T⁻¹ μ k = fermi ((ε k - μ) / T) := by
  rw [fermiOccupation, fermi, one_div, inv_mul_eq_div]

/-- The moments of `ε g(ε)`. -/
theorem thermalMoment_id_mul (hg : IsCutoffGrowth g) (j : ℕ) (μ T : ℝ) :
    thermalMoment (fun ε => ε * g ε) j μ T
      = μ * thermalMoment g j μ T + T * thermalMoment g (j + 1) μ T := by
  rw [thermalMoment, thermalMoment, thermalMoment, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_thermalMoment hg.measurable hg.growth j μ T).const_mul μ)
      ((integrable_thermalMoment hg.measurable hg.growth (j + 1) μ T).const_mul T)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  ring

/-- At zero temperature the states below `μ` are filled. -/
theorem tendsto_electronNumber_zero (hg : IsCutoffGrowth g) (μ : ℝ) :
    Tendsto (fun T => electronNumber g μ T) (𝓝[>] 0) (𝓝 (statesBelow g μ)) :=
  tendsto_fermiIntegral hg tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin

private theorem tendsto_moment (hg : IsCutoffGrowth g) {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {μ T : α → ℝ} {ε : ℝ} (hμ : Tendsto μ l (𝓝 ε))
    (hT : Tendsto T l (𝓝 0)) (hc : ContinuousAt g ε) (j : ℕ) {c : ℝ}
    (h : ∫ x, x ^ j * fermiWeight x = c) :
    Tendsto (fun a => thermalMoment g j (μ a) (T a)) l (𝓝 (g ε * c)) :=
  h ▸ tendsto_thermalMoment hg.measurable hg.growth hμ hT hc j

private theorem moment_zero : ∫ x, x ^ 0 * fermiWeight x = 1 := by
  simpa using integral_fermiWeight

private theorem moment_one : ∫ x, x ^ 1 * fermiWeight x = 0 := by
  simpa using integral_id_mul_fermiWeight

section FixedPotential

/-- At fixed `μ`, `∂(U - μN)/∂T = T M₂`. -/
theorem hasDerivAt_grandEnergy (hg : IsCutoffGrowth g) (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T => electronEnergy g μ T - μ * electronNumber g μ T)
      (T * thermalMoment g 2 μ T) T := by
  have h := (hasDerivAt_fermiIntegral_temperature hg.id_mul μ hT).sub
    ((hasDerivAt_fermiIntegral_temperature hg μ hT).const_mul μ)
  refine h.congr_deriv ?_
  rw [thermalMoment_id_mul hg]
  ring

/-- **The heat capacity at fixed chemical potential**, `∂(U - μN)/∂T = (π²/3) g(μ) T + o(T)`. -/
theorem tendsto_heatCapacity_fixed_potential (hg : IsCutoffGrowth g) {μ : ℝ}
    (hc : ContinuousAt g μ) :
    Tendsto (fun T => deriv (fun T => electronEnergy g μ T - μ * electronNumber g μ T) T / T)
      (𝓝[>] 0) (𝓝 (π ^ 2 / 3 * g μ)) := by
  have h := tendsto_moment hg (l := 𝓝[>] 0) (μ := fun _ => μ) (T := id) tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hc 2 integral_sq_mul_fermiWeight
  rw [mul_comm] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_)
  dsimp only
  rw [(hasDerivAt_grandEnergy hg μ hT).deriv, mul_div_cancel_left₀ _ hT.ne', id]

/-- At fixed `μ` the derivative of the energy itself also counts the energy of the particles that
enter: `∂U/∂T = (π²/3) (g(μ) + μ g'(μ)) T + o(T)`. -/
theorem tendsto_energyDerivative_fixed_potential (hg : IsCutoffGrowth g) {μ g' : ℝ}
    (hd : HasDerivAt g g' μ) :
    Tendsto (fun T => deriv (fun T => electronEnergy g μ T) T / T) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * (g μ + μ * g'))) := by
  have hd' : HasDerivAt (fun ε => ε * g ε) (g μ + μ * g') μ :=
    ((hasDerivAt_id μ).mul hd).congr_deriv (by simp only [id_eq]; ring)
  have value := tendsto_thermalMoment_one_div hg.id_mul hd'
  refine value.congr' (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_)
  have h := hasDerivAt_fermiIntegral_temperature hg.id_mul μ hT
  unfold electronEnergy
  dsimp only
  rw [h.deriv]

end FixedPotential

section FixedNumber

variable {εF : ℝ}

/-- The thermal average of a positive density of states is positive. -/
theorem thermalMoment_zero_pos (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (μ : ℝ) {T : ℝ} (hT : 0 < T) : 0 < thermalMoment g 0 μ T := by
  have integrable := integrable_thermalMoment hg.measurable hg.growth 0 μ T
  have nonneg : 0 ≤ fun x => g (μ + T * x) * (x ^ 0 * fermiWeight x) := fun x =>
    mul_nonneg (hg.nonneg _) (by rw [pow_zero, one_mul]; exact (fermiWeight_pos x).le)
  rw [thermalMoment, integral_pos_iff_support_of_nonneg nonneg integrable]
  have open_set : ∀ᶠ x in 𝓝 ((εF - μ) / T), 0 < g (μ + T * x) := by
    have e : μ + T * ((εF - μ) / T) = εF := by
      rw [mul_div_cancel₀ _ hT.ne', add_sub_cancel]
    have inner : ContinuousAt (fun x => μ + T * x) ((εF - μ) / T) := by fun_prop
    have outer : ∀ᶠ ε in 𝓝 (μ + T * ((εF - μ) / T)), 0 < g ε := by
      rw [e]
      exact hc.eventually_const_lt hpos
    exact inner.eventually outer
  refine lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume open_set)
    (measure_mono fun x hx => ?_)
  refine (mul_pos hx ?_).ne'
  rw [pow_zero, one_mul]
  exact fermiWeight_pos x

/-- At every positive temperature the number of electrons grows with the chemical potential. -/
theorem strictMono_electronNumber (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) {T : ℝ} (hT : 0 < T) : StrictMono fun μ => electronNumber g μ T :=
  strictMono_of_hasDerivAt_pos
    (fun μ => hasDerivAt_fermiIntegral_chemicalPotential hg.toIsCutoffGrowth μ hT)
    fun μ => thermalMoment_zero_pos hg hc hpos μ hT

/-- The number of states below the chemical potential grows strictly near `ε_F`. -/
theorem statesBelow_lt (hg : IsDensityOfStates g) (hc : ContinuousAt g εF) (hpos : 0 < g εF)
    {δ : ℝ} (hδ : 0 < δ) :
    statesBelow g (εF - δ) < statesBelow g εF ∧ statesBelow g εF < statesBelow g (εF + δ) := by
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_const_lt hpos)
  have positive : ∀ a b : ℝ, a < b → εF ∈ Icc a b → statesBelow g a < statesBelow g b := by
    intro a b hab hmem
    have h := hg.toIsCutoffGrowth.integral_Iic_sub a b
    suffices 0 < ∫ ε in a..b, g ε by
      unfold statesBelow
      linarith
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ hg.nonneg) (hg.toIsCutoffGrowth.intervalIntegrable a b)]
    refine ⟨hab, ?_⟩
    set c := max a (εF - r)
    set d := min b (εF + r)
    have hcd : c < d :=
      max_lt (lt_min hab (by linarith [hmem.1])) (lt_min (by linarith [hmem.2]) (by linarith))
    refine lt_of_lt_of_le (b := volume (Ioo c d)) (by simpa using hcd)
      (measure_mono fun ε hε => ?_)
    refine ⟨(near ?_).ne', (le_max_left _ _).trans_lt hε.1,
      (hε.2.trans_le (min_le_left _ _)).le⟩
    rw [dist_eq, abs_lt]
    constructor
    · linarith [(le_max_right a (εF - r)).trans_lt hε.1]
    · linarith [hε.2.trans_le (min_le_right b (εF + r))]
  exact ⟨positive _ _ (by linarith) ⟨by linarith, le_rfl⟩,
    positive _ _ (by linarith) ⟨le_rfl, by linarith⟩⟩

/-- **A chemical potential for the given number of electrons** `∫_{-∞}^{ε_F} g` exists at low
temperature and tends to `ε_F`. -/
theorem exists_chemicalPotential (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) :
    ∃ μ : ℝ → ℝ, Tendsto μ (𝓝[>] 0) (𝓝 εF) ∧
      ∀ᶠ T in 𝓝[>] 0, electronNumber g (μ T) T = statesBelow g εF := by
  refine exists_tendsto_solution (F := fun T μ => electronNumber g μ T)
    (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) =>
      continuous_iff_continuousAt.2 fun μ =>
        (hasDerivAt_fermiIntegral_chemicalPotential hg.toIsCutoffGrowth μ hT).continuousAt)
    fun δ hδ => ?_
  have h := statesBelow_lt hg hc hpos hδ
  exact ((tendsto_electronNumber_zero hg.toIsCutoffGrowth _).eventually_lt_const h.1).and
    ((tendsto_electronNumber_zero hg.toIsCutoffGrowth _).eventually_const_lt h.2)

/-- Every choice of chemical potentials with the given number of electrons tends to `ε_F`. -/
theorem tendsto_chemicalPotential (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) {μ : ℝ → ℝ}
    (hμ : ∀ᶠ T in 𝓝[>] 0, electronNumber g (μ T) T = statesBelow g εF) :
    Tendsto μ (𝓝[>] 0) (𝓝 εF) := by
  obtain ⟨ν, hν, level⟩ := exists_chemicalPotential hg hc hpos
  refine hν.congr' ?_
  filter_upwards [level, hμ, self_mem_nhdsWithin] with T h1 h2 (hT : 0 < T)
  exact (strictMono_electronNumber hg hc hpos hT).injective (h1.trans h2.symm)

/-- **The heat capacity at fixed particle number** is `T (M₂ - M₁²/M₀)`, where `Mⱼ` are the
thermal moments of the density of states. -/
theorem hasDerivAt_energy_fixed_number (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) {μ : ℝ → ℝ} {n T : ℝ} (hT : 0 < T)
    (level : ∀ᶠ t in 𝓝 T, electronNumber g (μ t) t = n) :
    HasDerivAt (fun t => electronEnergy g (μ t) t)
      (T * (thermalMoment g 2 (μ T) T
        - thermalMoment g 1 (μ T) T ^ 2 / thermalMoment g 0 (μ T) T)) T := by
  have hcg := hg.toIsCutoffGrowth
  have positive : ∀ᶠ t : ℝ in 𝓝 T, 0 < t := Ioi_mem_nhds hT
  have M0 := thermalMoment_zero_pos hg hc hpos (μ T) hT
  have derivμ : HasDerivAt μ
      (-thermalMoment g 1 (μ T) T / thermalMoment g 0 (μ T) T) T :=
    hasDerivAt_of_level_of_deriv_pos (F := fun m t => electronNumber g m t)
      (F₁ := fun m t => thermalMoment g 0 m t)
      (positive.mono fun t ht m => hasDerivAt_fermiIntegral_chemicalPotential hcg m ht)
      (positive.mono fun t ht m => thermalMoment_zero_pos hg hc hpos m ht)
      (continuousAt_thermalMoment hcg.measurable hcg.growth 0 (μ T) hT)
      (hasDerivAt_fermiIntegral_temperature hcg (μ T) hT)
      (fun m => (hasDerivAt_fermiIntegral_temperature hcg m hT).continuousAt) level
  have partialμ := hasDerivAt_fermiIntegral_chemicalPotential hcg.id_mul (μ T) hT
  have partialT := hasDerivAt_fermiIntegral_temperature hcg.id_mul (μ T) hT
  -- `U(μ(t), t) = U(μ(t), t) - μ(T) N(μ(t), t) + μ(T) n`, and the difference is stationary in `μ`
  have other : HasDerivAt (fun t => electronEnergy g (μ t) t - electronEnergy g (μ T) t)
      (thermalMoment (fun ε => ε * g ε) 0 (μ T) T
        * (-thermalMoment g 1 (μ T) T / thermalMoment g 0 (μ T) T)) T :=
    hasDerivAt_sub_of_partial (F := fun m t => electronEnergy g m t)
      (F₁ := fun m t => thermalMoment (fun ε => ε * g ε) 0 m t)
      (positive.mono fun t ht m => hasDerivAt_fermiIntegral_chemicalPotential hcg.id_mul m ht)
      (continuousAt_thermalMoment hcg.id_mul.measurable hcg.id_mul.growth 0 (μ T) hT) derivμ
  refine ((other.add partialT).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, electronEnergy, sub_add_cancel]
  · rw [thermalMoment_id_mul hcg, thermalMoment_id_mul hcg, zero_add]
    have h0 := M0.ne'
    field_simp
    ring

/-- **The heat capacity of a metal is linear in the temperature**: at fixed particle number,
`C = dU/dT = (π²/3) g(ε_F) T + o(T)`. -/
theorem tendsto_heatCapacity_fixed_number (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) {μ : ℝ → ℝ}
    (level : ∀ᶠ T in 𝓝[>] 0, electronNumber g (μ T) T = statesBelow g εF) :
    Tendsto (fun T => deriv (fun t => electronEnergy g (μ t) t) T / T) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * g εF)) := by
  have hcg := hg.toIsCutoffGrowth
  have hμ := tendsto_chemicalPotential hg hc hpos level
  have hT : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have M0 := tendsto_moment hcg hμ hT hc 0 moment_zero
  have M1 := tendsto_moment hcg hμ hT hc 1 moment_one
  have M2 := tendsto_moment hcg hμ hT hc 2 integral_sq_mul_fermiWeight
  rw [mul_one] at M0
  rw [mul_zero] at M1
  have lim := M2.sub ((M1.pow 2).div M0 hpos.ne')
  have e : g εF * (π ^ 2 / 3) - 0 ^ 2 / g εF = π ^ 2 / 3 * g εF := by
    rw [zero_pow two_ne_zero, zero_div, sub_zero, mul_comm]
  rw [e] at lim
  obtain ⟨t, ht, inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 level
  refine lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with T hT
  have near : ∀ᶠ s in 𝓝 T, electronNumber g (μ s) s = statesBelow g εF :=
    eventually_of_mem (Ioo_mem_nhds hT.1 hT.2) fun s hs => inside hs
  rw [(hasDerivAt_energy_fixed_number hg hc hpos hT.1 near).deriv,
    mul_div_cancel_left₀ _ hT.1.ne']
  simp only [Pi.div_apply]

/-- **The shift of the chemical potential**: `μ(T) = ε_F - (π²/6) T² g'(ε_F)/g(ε_F) + o(T²)`. -/
theorem tendsto_chemicalPotential_shift (hg : IsDensityOfStates g) {g' : ℝ}
    (hd : HasStrictDerivAt g g' εF) (hpos : 0 < g εF) {μ : ℝ → ℝ}
    (level : ∀ᶠ T in 𝓝[>] 0, electronNumber g (μ T) T = statesBelow g εF) :
    Tendsto (fun T => (μ T - εF) / T ^ 2) (𝓝[>] 0) (𝓝 (-(π ^ 2 / 6 * g' / g εF))) := by
  have hcg := hg.toIsCutoffGrowth
  have hc : ContinuousAt g εF := hd.hasDerivAt.continuousAt
  have hμ := tendsto_chemicalPotential hg hc hpos level
  have expansion := tendsto_sommerfeld_strict hcg hμ (T := id)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin hd
  have primitive : HasDerivAt (statesBelow g) (g εF) εF := by
    have e : statesBelow g = fun m => statesBelow g εF + ∫ ε in εF..m, g ε := by
      funext m
      unfold statesBelow
      rw [← hcg.integral_Iic_sub εF m]
      ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (hcg.intervalIntegrable _ _)
      hcg.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc).const_add _
  have slopes : Tendsto (fun T => dslope (statesBelow g) εF (μ T)) (𝓝[>] 0) (𝓝 (g εF)) := by
    have h : ContinuousAt (dslope (statesBelow g) εF) εF :=
      continuousAt_dslope_same.2 primitive.differentiableAt
    have value : dslope (statesBelow g) εF εF = g εF := by
      rw [dslope_same, primitive.deriv]
    exact value ▸ h.tendsto.comp hμ
  have lim := expansion.neg.div slopes hpos.ne'
  rw [neg_div] at lim
  refine lim.congr' ?_
  filter_upwards [level, slopes.eventually_const_lt hpos, self_mem_nhdsWithin]
    with T h1 h2 (hT : 0 < T)
  have key : -(fermiIntegral g (μ T) T - ∫ ε in Iic (μ T), g ε)
      = (μ T - εF) * dslope (statesBelow g) εF (μ T) := by
    have h3 := sub_smul_dslope (statesBelow g) εF (μ T)
    rw [smul_eq_mul] at h3
    unfold electronNumber at h1
    rw [h3, h1]
    unfold statesBelow
    ring
  have h0 := h2.ne'
  have hT0 := hT.ne'
  simp only [Pi.div_apply, id]
  rw [← neg_div, key]
  field_simp

end FixedNumber

end PhysicsMath.CondensedMatter.Electrons
