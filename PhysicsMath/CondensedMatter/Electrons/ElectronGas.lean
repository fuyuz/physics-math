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
Interactions, disorder, phonons, magnetic fields acting on the orbital motion, the derivation of
`g` from the bands of a crystal.

## Main results
- `tendsto_heatCapacity_fixed_potential`, `tendsto_energyDerivative_fixed_potential`
- `exists_chemicalPotential`: a chemical potential for the given number exists and tends to `ε_F`
- `hasDerivAt_energy_fixed_number`: `C = T (M₂ - M₁²/M₀)` with the thermal moments `Mⱼ`
- `tendsto_heatCapacity_fixed_number`: **`C/T → (π²/3) g(ε_F)`**
- `tendsto_chemicalPotential_shift`: `μ = ε_F - (π²/6) T² g'/g + o(T²)`

## References
- A. Sommerfeld, Z. Phys. **47**, 1 (1928)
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
  have value : Tendsto (fun T => thermalMoment (fun ε => ε * g ε) 1 μ T / T) (𝓝[>] 0)
      (𝓝 (π ^ 2 / 3 * (g μ + μ * g'))) := by
    set h := fun ε => ε * g ε with hh
    have hgh : IsCutoffGrowth h := hg.id_mul
    obtain ⟨C, p, bound⟩ := hgh.growth
    have key : Tendsto (fun T => ∫ x, (h (μ + T * x) - h μ) / T * (x * fermiWeight x))
        (𝓝[>] 0) (𝓝 (∫ x, (g μ + μ * g') * (x ^ 2 * fermiWeight x))) := by
      obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.1
        ((hasDerivAt_iff_isLittleO_nhds_zero.1 hd').def one_pos)
      have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (bound 0)
      set L := |g μ + μ * g'| + 1
      set D := C * (1 + |μ| + 1) ^ p + C * (1 + |μ|) ^ p
      have D0 : 0 ≤ D := by positivity
      have quotient : ∀ T x : ℝ, 0 < T → T ≤ 1 →
          |(h (μ + T * x) - h μ) / T| ≤ (L + D / δ) * (|x| * (1 + |x|) ^ p) := by
        intro T x hT hT1
        have one : 1 ≤ (1 + |x|) ^ p := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x))
        have hx0 := abs_nonneg x
        have main : |h (μ + T * x) - h μ| ≤ (L + D / δ) * (T * |x|) * (1 + |x|) ^ p := by
          have hTx : |T * x| = T * |x| := by rw [abs_mul, abs_of_pos hT]
          rcases lt_or_ge |T * x| δ with hlt | hge
          · have h1 := near (y := T * x) (by rwa [dist_zero_right, norm_eq_abs])
            rw [norm_eq_abs, norm_eq_abs, smul_eq_mul, one_mul] at h1
            have h2 := abs_sub_abs_le_abs_sub (h (μ + T * x) - h μ) (T * x * (g μ + μ * g'))
            rw [abs_mul (T * x)] at h2
            have h3 : |h (μ + T * x) - h μ| ≤ L * (T * |x|) := by
              rw [← hTx]
              linear_combination h1 + h2
            refine h3.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
              (div_nonneg D0 hδ.le)) (by positivity)).trans
              (le_mul_of_one_le_right (by positivity) one))
          · have h1 : |h (μ + T * x)| ≤ C * (1 + |μ| + 1) ^ p * (1 + |x|) ^ p := by
              refine (bound _).trans ?_
              rw [mul_assoc, ← mul_pow]
              refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) C0
              have t1 := abs_add_le μ (T * x)
              have t2 : |T * x| ≤ |x| := hTx.trans_le (mul_le_of_le_one_left hx0 hT1)
              have t3 := mul_nonneg (abs_nonneg μ) hx0
              linear_combination t1 + t2 + t3 + hx0
            have h2 : |h μ| ≤ C * (1 + |μ|) ^ p * (1 + |x|) ^ p :=
              (bound μ).trans (le_mul_of_one_le_right (by positivity) one)
            have far : D ≤ D / δ * (T * |x|) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hδ, ← hTx]
              exact mul_le_mul_of_nonneg_left hge D0
            have h3 : |h (μ + T * x) - h μ| ≤ D * (1 + |x|) ^ p :=
              (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
            refine h3.trans (mul_le_mul_of_nonneg_right (far.trans ?_) (by positivity))
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
              (by positivity)
        rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
        exact main.trans_eq (by ring)
      have small : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T ∧ T ≤ 1 :=
        eventually_mem_nhdsWithin.and
          (nhdsWithin_le_nhds (eventually_le_nhds one_pos))
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (L + D / δ) * ((1 + |x|) ^ (p + 2) * exp (-|x|)))
        (Eventually.of_forall fun T => ?_)
        (small.mono fun T hT => ae_of_all _ fun x => ?_)
        ((integrable_one_add_abs_pow_mul_exp _).const_mul _) (ae_of_all _ fun x => ?_)
      · have hm := hgh.measurable
        have hw := continuous_fermiWeight.measurable
        exact Measurable.aestronglyMeasurable (by fun_prop)
      · have hw : |x * fermiWeight x| ≤ (1 + |x|) * exp (-|x|) := by
          simpa only [pow_one] using abs_pow_mul_fermiWeight_le 1 x
        have hx : |x| * (1 + |x|) ^ p ≤ (1 + |x|) ^ (p + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
        rw [norm_mul, norm_eq_abs, norm_eq_abs]
        refine (mul_le_mul ((quotient T x hT.1 hT.2).trans
          (mul_le_mul_of_nonneg_left hx (by positivity))) hw (abs_nonneg _)
          (by positivity)).trans_eq ?_
        ring
      · have slope : Tendsto (fun T => (h (μ + x * T) - h μ) / T) (𝓝[>] 0)
            (𝓝 (x * (g μ + μ * g'))) := by
          have hc : HasDerivAt (fun T => h (μ + x * T)) (x * (g μ + μ * g')) 0 := by
            have inner : HasDerivAt (fun T => μ + x * T) x 0 :=
              ((hasDerivAt_id (0 : ℝ)).const_mul x |>.const_add μ).congr_deriv (mul_one x)
            have outer : HasDerivAt h (g μ + μ * g') (μ + x * 0) := by
              rwa [mul_zero, add_zero]
            exact (outer.comp (0 : ℝ) inner).congr_deriv (mul_comm _ _)
          refine (hc.tendsto_slope_zero_right).congr' (Eventually.of_forall fun T => ?_)
          simp only [zero_add, mul_zero, add_zero, smul_eq_mul, inv_mul_eq_div]
        have e : x * (g μ + μ * g') * (x * fermiWeight x)
            = (g μ + μ * g') * (x ^ 2 * fermiWeight x) := by ring
        rw [← e]
        refine (slope.mul_const (x * fermiWeight x)).congr fun T => ?_
        rw [mul_comm x T]
    have e : ∫ x, (g μ + μ * g') * (x ^ 2 * fermiWeight x) = π ^ 2 / 3 * (g μ + μ * g') := by
      rw [integral_const_mul, integral_sq_mul_fermiWeight, mul_comm]
    rw [e] at key
    refine key.congr' (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_)
    have split : ∀ x, (h (μ + T * x) - h μ) / T * (x * fermiWeight x)
        = T⁻¹ * (h (μ + T * x) * (x ^ 1 * fermiWeight x))
          - h μ / T * (x * fermiWeight x) := fun x => by ring
    have i1 := integrable_thermalMoment hgh.measurable hgh.growth 1 μ T
    have i2 : Integrable fun x => x * fermiWeight x := by
      simpa only [pow_one] using integrable_pow_mul_fermiWeight 1
    simp only [split]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_id_mul_fermiWeight, mul_zero, sub_zero, thermalMoment, inv_mul_eq_div]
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
  refine lt_of_lt_of_le (Measure.measure_pos_of_mem_nhds volume open_set) (measure_mono fun x hx => ?_)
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
        * (-thermalMoment g 1 (μ T) T / thermalMoment g 0 (μ T) T)) T := by
    have mean : ∀ t, ∃ ξ, 0 < t → |ξ - μ T| ≤ |μ t - μ T| ∧
        electronEnergy g (μ t) t - electronEnergy g (μ T) t
          = thermalMoment (fun ε => ε * g ε) 0 ξ t * (μ t - μ T) := by
      intro t
      by_cases ht : 0 < t
      swap
      · exact ⟨0, fun h => absurd h ht⟩
      have h : ∀ m, HasDerivAt (fun m => electronEnergy g m t)
          (thermalMoment (fun ε => ε * g ε) 0 m t) m :=
        fun m => hasDerivAt_fermiIntegral_chemicalPotential hcg.id_mul m ht
      have value : ∀ a b : ℝ, a < b → ∃ ξ ∈ Ioo a b,
          electronEnergy g b t - electronEnergy g a t
            = thermalMoment (fun ε => ε * g ε) 0 ξ t * (b - a) := by
        intro a b hab
        obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun m => electronEnergy g m t)
          (fun m => thermalMoment (fun ε => ε * g ε) 0 m t) hab
          (fun x _ => (h x).continuousAt.continuousWithinAt) fun x _ => h x
        exact ⟨ξ, hξ, by rw [e, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]⟩
      rcases lt_trichotomy (μ t) (μ T) with hlt | heq | hgt
      · obtain ⟨ξ, hξ, e⟩ := value _ _ hlt
        refine ⟨ξ, fun _ => ⟨?_, by linear_combination -e⟩⟩
        rw [abs_of_neg (sub_neg.2 hξ.2), abs_of_neg (sub_neg.2 hlt)]
        linarith [hξ.1]
      · exact ⟨μ T, fun _ => by simp [heq]⟩
      · obtain ⟨ξ, hξ, e⟩ := value _ _ hgt
        refine ⟨ξ, fun _ => ⟨?_, e⟩⟩
        rw [abs_of_pos (sub_pos.2 hξ.1), abs_of_pos (sub_pos.2 hgt)]
        linarith [hξ.2]
    choose ξ hξ using mean
    have ξ_tendsto : Tendsto ξ (𝓝 T) (𝓝 (μ T)) := by
      have bound : Tendsto (fun t => |μ t - μ T|) (𝓝 T) (𝓝 0) := by
        simpa using (derivμ.continuousAt.tendsto.sub_const (μ T)).abs
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
        fun _ => norm_nonneg _) (positive.mono fun t ht => ?_) bound)
      exact (hξ t ht).1
    have coefficient : Tendsto (fun t => thermalMoment (fun ε => ε * g ε) 0 (ξ t) t) (𝓝 T)
        (𝓝 (thermalMoment (fun ε => ε * g ε) 0 (μ T) T)) :=
      (continuousAt_thermalMoment hcg.id_mul.measurable hcg.id_mul.growth 0 (μ T) hT).tendsto.comp
        (ξ_tendsto.prodMk_nhds tendsto_id)
    rw [hasDerivAt_iff_tendsto_slope]
    have lim := (coefficient.mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.1 derivμ)
    refine lim.congr' (nhdsWithin_le_nhds (positive.mono fun t ht => ?_))
    simp only [slope_def_field, sub_self, sub_zero]
    rw [(hξ t ht).2, mul_div_assoc]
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
