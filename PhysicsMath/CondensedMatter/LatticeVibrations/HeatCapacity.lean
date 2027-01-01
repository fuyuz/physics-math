module

public import PhysicsMath.CondensedMatter.LatticeVibrations.ModeCounting
public import PhysicsMath.Mathematics.OscillatorHeat
public import PhysicsMath.StatisticalMechanics.IdealGases.HarmonicMode
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.NumberTheory.ZetaValues

/-!
# The heat capacity of the harmonic crystal

Every normal mode of nonzero frequency `ω_k` is a harmonic mode with quanta `ħω_k` in thermal
equilibrium at temperature `T` (`k_B = 1`). The **mode of zero frequency**, `k = 0`, is a free
motion of the whole crystal, not an oscillation: it is **excluded** from the energy and the heat
capacity. It is one of `N^d` modes, so this does not matter as `N → ∞`.

In the limit `N → ∞` the heat capacity per site is `C(T) = ∫_{[0,1)^d} h(ħω(θ)/T) dθ`, where
`h(x) = x² eˣ/(eˣ - 1)²`, and it is the derivative of the energy. Then

* `C(T)/T^d → d (d+1)! ζ(d+1) V_d / (2πħc)^d` as `T → 0`; for `d = 3`, `(2π²/15) (T/ħc)³`.
  This holds for the lattice itself; Debye's approximation is not used.
* `C(T) → 1` as `T → ∞` (Dulong–Petit: one per mode).
* For Einstein's model, with one frequency, `C(T)` is smaller than every power of `T`.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The energy levels `n ħω` of each normal mode, an input from quantum mechanics
  (`QuantumMechanics/HarmonicOscillator/`). The quantum theory of the whole crystal, in which the
  normal coordinates are independent oscillators, is not derived here.
- The model of `Crystal.lean`: one displacement component per site. A real crystal has three
  polarizations, and the values above are multiplied accordingly if they have the same speed.

## Not covered
Anharmonicity, thermal expansion (`C` is at fixed lattice spacing), electrons.

## Main results
- `hasDerivAt_modeEnergy_temperature`: the heat capacity of a mode
- `hasDerivAt_crystalEnergy_div`, `tendsto_crystalHeatCapacity`: the finite crystal and the limit
- `hasDerivAt_thermalEnergy`: `C = ∂U/∂T` in the limit
- `tendsto_heatCapacity_div_pow`, `tendsto_heatCapacity_three`: the `T^d` law
- `tendsto_heatCapacity_atTop`: Dulong–Petit
- `tendsto_einstein_div_pow`: Einstein's model

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 23
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §64–§65
-/

@[expose] public section

open Real Filter MeasureTheory Set PhysicsMath.Mathematics
  PhysicsMath.StatisticalMechanics.IdealGases PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d : ℕ}

/-! ### One mode -/

/-- `∂/∂T (T φ(q/T)) = h(q/T)`, also at `q = 0`. -/
theorem hasDerivAt_mul_bosePhi (q : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => T * bosePhi (q / T)) (oscillatorHeat (q / T)) T := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using hasDerivAt_id' T
  have hx : q / T ≠ 0 := div_ne_zero hq hT
  have he : exp (q / T) - 1 ≠ 0 := by
    rw [Ne, sub_eq_zero, exp_eq_one_iff]
    exact hx
  have h1 : HasDerivAt (fun T : ℝ => q / (exp (q / T) - 1))
      ((0 * (exp (q / T) - 1) - q * (exp (q / T) * (q * -(T ^ 2)⁻¹))) / (exp (q / T) - 1) ^ 2)
      T :=
    (hasDerivAt_const T q).div ((((hasDerivAt_inv hT).const_mul q).exp).sub_const 1) he
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_ne.mem_nhds hT] with S hS
    rw [bosePhi, ite_eq_right (div_ne_zero hq hS)]
    field_simp
  · rw [oscillatorHeat_of_ne hx]
    field_simp
    ring

theorem modeEnergy_eq_mul_bosePhi {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    modeEnergy q T⁻¹ = T * bosePhi (q / T) := by
  rw [modeEnergy_eq hq (inv_pos.2 hT), bosePhi, ite_eq_right (div_pos hq hT).ne', inv_mul_eq_div]
  have := hT.ne'
  field_simp

/-- **The heat capacity of a harmonic mode** of quantum `q = ħω` is `h(q/T)`. -/
theorem hasDerivAt_modeEnergy_temperature {q T : ℝ} (hq : 0 < q) (hT : 0 < T) :
    HasDerivAt (fun T => modeEnergy q T⁻¹) (oscillatorHeat (q / T)) T := by
  refine (hasDerivAt_mul_bosePhi q hT.ne').congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with S hS
  exact modeEnergy_eq_mul_bosePhi hq hS

/-! ### The finite crystal -/

theorem dispersion_latticePoint_pos {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c) {k : Site d N}
    (hk : k ≠ 0) : 0 < dispersion c (latticePoint k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have h := latticePoint_mem_unitCube k i (mem_univ i)
  have hpos : 0 < latticePoint k i := by
    refine h.1.lt_of_ne' fun h0 => hi ?_
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    rw [latticePoint, div_eq_zero_iff, or_iff_left hN, Nat.cast_eq_zero] at h0
    exact (ZMod.val_eq_zero _).1 h0
  have hs : 0 < Real.sin (π * latticePoint k i) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hpos)
      (by simpa using mul_lt_mul_of_pos_left h.2 pi_pos)
  refine mul_pos (by positivity) (Real.sqrt_pos.2 ?_)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos hs 2⟩

theorem dispersion_latticePoint_zero {N : ℕ} (c : ℝ) :
    dispersion c (latticePoint (0 : Site d N)) = 0 := by
  have h : latticePoint (0 : Site d N) = 0 := by
    funext i
    simp [latticePoint, ZMod.val_zero]
  simp [h, dispersion]

theorem mul_dispersion (ħ c : ℝ) (θ : Fin d → ℝ) :
    ħ * dispersion c θ = dispersion (ħ * c) θ := by
  unfold dispersion
  ring

/-- The mean energy of the crystal of `N^d` sites at temperature `T`: the Bose distribution of the
quanta of the modes `k ≠ 0`, the zero point energy left out. -/
noncomputable def crystalEnergy (d N : ℕ) [NeZero N] (ħ c T : ℝ) : ℝ :=
  expectation Measure.count
    (boseDistribution (fun k : {k : Site d N // k ≠ 0} => ħ * dispersion c (latticePoint k.1))
      T⁻¹ 0)
    (bosonEnergy fun k : {k : Site d N // k ≠ 0} => ħ * dispersion c (latticePoint k.1))

private theorem sum_ne_zero_eq {N : ℕ} [NeZero N] (f : Site d N → ℝ) :
    ∑ k : {k : Site d N // k ≠ 0}, f k.1 = ∑ k, f k - f 0 := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  exact (Finset.sum_subtype _ (fun k => by simp) f).symm

/-- The energy of the crystal is the sum of the energies of its modes. -/
theorem crystalEnergy_eq {N : ℕ} [NeZero N] {ħ c T : ℝ} (hħ : 0 < ħ) (hc : 0 < c)
    (hT : 0 < T) :
    crystalEnergy d N ħ c T
      = T * (∑ k : Site d N, bosePhi (dispersion (ħ * c) (latticePoint k) / T) - 1) := by
  have hpos : ∀ k : {k : Site d N // k ≠ 0}, 0 < ħ * dispersion c (latticePoint k.1) := fun k =>
    mul_pos hħ (dispersion_latticePoint_pos hc k.2)
  have h0 : bosePhi (dispersion (ħ * c) (latticePoint (0 : Site d N)) / T) = 1 := by
    rw [dispersion_latticePoint_zero, zero_div, bosePhi_zero]
  rw [crystalEnergy, meanEnergy_boson (inv_pos.2 hT) hpos, ← h0,
    ← sum_ne_zero_eq (fun k => bosePhi (dispersion (ħ * c) (latticePoint k) / T)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_dispersion, ← modeEnergy_eq_mul_bosePhi (hpos k) hT,
    modeEnergy_eq (hpos k) (inv_pos.2 hT), boseOccupation, sub_zero, mul_one_div]

/-- The heat capacity per site of the crystal of `N^d` sites. -/
noncomputable def crystalHeatCapacity (d N : ℕ) [NeZero N] (ħ c T : ℝ) : ℝ :=
  (∑ k : Site d N, oscillatorHeat (dispersion (ħ * c) (latticePoint k) / T) - 1) / (N : ℝ) ^ d

/-- `C = ∂U/∂T` per site for the finite crystal. -/
theorem hasDerivAt_crystalEnergy_div {N : ℕ} [NeZero N] {ħ c T : ℝ} (hħ : 0 < ħ) (hc : 0 < c)
    (hT : 0 < T) :
    HasDerivAt (fun T => crystalEnergy d N ħ c T / (N : ℝ) ^ d)
      (crystalHeatCapacity d N ħ c T) T := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (k : Site d N) _ =>
    hasDerivAt_mul_bosePhi (dispersion (ħ * c) (latticePoint k)) hT.ne'
  have h' := (h.sub (hasDerivAt_id T)).div_const ((N : ℝ) ^ d)
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hT] with S hS
  rw [crystalEnergy_eq hħ hc hS, mul_sub, mul_one, Finset.mul_sum]
  rfl

/-! ### The infinite crystal -/

/-- The energy per site of the infinite crystal; `c` is here the quantum of the frequency unit,
`ħ` times the speed of sound. -/
noncomputable def thermalEnergy (d : ℕ) (c T : ℝ) : ℝ :=
  ∫ θ in unitCube d, T * bosePhi (dispersion c θ / T)

/-- The heat capacity per site of the infinite crystal. -/
noncomputable def heatCapacity (d : ℕ) (c T : ℝ) : ℝ :=
  ∫ θ in unitCube d, oscillatorHeat (dispersion c θ / T)

theorem continuous_heat_integrand (c T : ℝ) :
    Continuous fun θ : Fin d → ℝ => oscillatorHeat (dispersion c θ / T) :=
  continuous_oscillatorHeat.comp ((continuous_dispersion c).div_const T)

theorem continuous_energy_integrand (c T : ℝ) :
    Continuous fun θ : Fin d → ℝ => T * bosePhi (dispersion c θ / T) :=
  continuous_const.mul (continuous_bosePhi.comp ((continuous_dispersion c).div_const T))

private instance : IsFiniteMeasure (volume.restrict (unitCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; exact ENNReal.one_lt_top⟩

theorem integrableOn_heat_integrand (c T : ℝ) :
    IntegrableOn (fun θ : Fin d → ℝ => oscillatorHeat (dispersion c θ / T)) (unitCube d) :=
  Integrable.of_bound (continuous_heat_integrand c T).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => by
      rw [Real.norm_of_nonneg (oscillatorHeat_nonneg _)]
      exact oscillatorHeat_le_one _)

/-- **`C = ∂U/∂T`** for the infinite crystal. -/
theorem hasDerivAt_thermalEnergy {c : ℝ} (hc : 0 ≤ c) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (thermalEnergy d c) (heatCapacity d c T) T := by
  have hsm : Ioi (T / 2) ∈ 𝓝 T := Ioi_mem_nhds (half_lt_self hT)
  have hint : IntegrableOn (fun θ : Fin d → ℝ => T * bosePhi (dispersion c θ / T))
      (unitCube d) := by
    refine Integrable.of_bound (continuous_energy_integrand c T).aestronglyMeasurable T
      (Eventually.of_forall fun θ => ?_)
    have hx : 0 ≤ dispersion c θ / T := div_nonneg (dispersion_nonneg hc θ) hT.le
    have h0 : 0 ≤ bosePhi (dispersion c θ / T) ∧ bosePhi (dispersion c θ / T) ≤ 1 := by
      rcases hx.eq_or_lt with h | h
      · simp [← h]
      rw [bosePhi, ite_eq_right h.ne']
      have he : 0 < exp (dispersion c θ / T) - 1 := sub_pos.2 (one_lt_exp_iff.2 h)
      refine ⟨div_nonneg h.le he.le, (div_le_one he).2 ?_⟩
      linarith [add_one_le_exp (dispersion c θ / T)]
    rw [Real.norm_of_nonneg (mul_nonneg hT.le h0.1)]
    exact mul_le_of_le_one_right hT.le h0.2
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun S (θ : Fin d → ℝ) => S * bosePhi (dispersion c θ / S))
    (F' := fun S (θ : Fin d → ℝ) => oscillatorHeat (dispersion c θ / S)) (bound := fun _ => 1)
    hsm (Eventually.of_forall fun S => (continuous_energy_integrand c S).aestronglyMeasurable)
    hint (continuous_heat_integrand c T).aestronglyMeasurable
    (Eventually.of_forall fun θ S _ => by
      rw [Real.norm_of_nonneg (oscillatorHeat_nonneg _)]
      exact oscillatorHeat_le_one _)
    (integrable_const _)
    (Eventually.of_forall fun θ S hS => hasDerivAt_mul_bosePhi _
      ((half_pos hT).trans hS).ne')).2

/-- The energy per site of the finite crystal tends to that of the infinite one. -/
theorem tendsto_crystalEnergy [NeZero d] {ħ c T : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hT : 0 < T) :
    Tendsto (fun N : ℕ => crystalEnergy d (N + 1) ħ c T / ((N : ℝ) + 1) ^ d) atTop
      (𝓝 (thermalEnergy d (ħ * c) T)) := by
  have h1 := (tendsto_latticeAverage (F := fun θ : Fin d → ℝ =>
    bosePhi (dispersion (ħ * c) θ / T))
    (continuous_bosePhi.comp ((continuous_dispersion _).div_const T)))
  have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1) ^ d) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow d
    simpa only [div_pow, one_pow, zero_pow (NeZero.ne d)] using this
  have h := (h1.sub h2).const_mul T
  rw [sub_zero, ← integral_const_mul] at h
  refine h.congr fun N => ?_
  rw [crystalEnergy_eq hħ hc hT]
  ring

/-- The heat capacity per site of the finite crystal tends to that of the infinite one. -/
theorem tendsto_crystalHeatCapacity [NeZero d] (ħ c T : ℝ) :
    Tendsto (fun N : ℕ => crystalHeatCapacity d (N + 1) ħ c T) atTop
      (𝓝 (heatCapacity d (ħ * c) T)) := by
  have h1 := tendsto_latticeAverage (continuous_heat_integrand (d := d) (ħ * c) T)
  have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1) ^ d) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow d
    simpa only [div_pow, one_pow, zero_pow (NeZero.ne d)] using this
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [crystalHeatCapacity, Nat.cast_add, Nat.cast_one, sub_div]

/-! ### Low and high temperature -/

/-- The radial integral of `h(a |φ|)` over `ℝ^d`. -/
theorem integrable_and_integral_oscillatorHeat_radius [NeZero d] {a : ℝ} (ha : 0 < a) :
    Integrable (fun φ : Fin d → ℝ => oscillatorHeat (a * radius φ)) ∧
      ∫ φ : Fin d → ℝ, oscillatorHeat (a * radius φ)
        = d * (d + 1).factorial * (∑' k : ℕ, 1 / (k : ℝ) ^ (d + 1)) * unitBallVolume d / a ^ d := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  obtain ⟨hI, hval⟩ := integrableOn_and_integral_pow_mul_oscillatorHeat hd
  set f : ℝ → ℝ := fun r => oscillatorHeat (a * r) with hf
  have hscale : ∀ r : ℝ, r ^ (d - 1) * f r
      = (a ^ (d - 1))⁻¹ * ((a * r) ^ (d - 1) * oscillatorHeat (a * r)) := fun r => by
    rw [mul_pow, mul_assoc (a ^ (d - 1)), inv_mul_cancel_left₀ (pow_ne_zero _ ha.ne')]
  have hrad : IntegrableOn (fun r => r ^ (d - 1) * f r) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x => x ^ (d - 1) * oscillatorHeat x) 0 ha).2 (by rwa [mul_zero])
    simp only [hscale]
    exact h.const_mul _
  have hradval : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f r
      = (d + 1).factorial * (∑' k : ℕ, 1 / (k : ℝ) ^ (d + 1)) / a ^ d := by
    simp only [hscale]
    rw [integral_const_mul,
      integral_comp_mul_left_Ioi (fun x => x ^ (d - 1) * oscillatorHeat x) 0 ha, mul_zero, hval,
      smul_eq_mul]
    have e : a ^ d = a ^ (d - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 := ha.ne'
    have h2 := pow_ne_zero (d - 1) h1
    rw [e]
    field_simp
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hE : Integrable fun x : EuclideanSpace ℝ (Fin d) => f ‖x‖ :=
    (integrable_fun_norm_addHaar volume).2 (by
      simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using hrad)
  have htr : (fun φ : Fin d → ℝ => oscillatorHeat (a * radius φ))
      = (fun x : EuclideanSpace ℝ (Fin d) => f ‖x‖) ∘ WithLp.toLp 2 := by
    funext φ
    simp only [hf, Function.comp_apply, radius_eq_norm]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  constructor
  · rw [htr]
    exact (hmp.integrable_comp hE.aestronglyMeasurable).2 hE
  · rw [htr]
    refine (hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      fun x => f ‖x‖).trans ?_
    rw [integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [hradval, unitBallVolume]
    ring

/-- The coefficient of `T^d` in the heat capacity at low temperature, for sound speed `c`
(`ħ = 1`). -/
noncomputable def lowTemperatureCoefficient (d : ℕ) (c : ℝ) : ℝ :=
  d * (d + 1).factorial * (∑' k : ℕ, 1 / (k : ℝ) ^ (d + 1)) * unitBallVolume d / (2 * π * c) ^ d

/-- **The `T^d` law**: `C(T)/T^d` tends to `d (d+1)! ζ(d+1) V_d / (2πc)^d` as `T → 0`. -/
theorem tendsto_heatCapacity_div_pow [NeZero d] {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T => heatCapacity d c T / T ^ d) (𝓝[>] 0)
      (𝓝 (lowTemperatureCoefficient d c)) := by
  have h2πc : 0 < 2 * π * c := by have := pi_pos; positivity
  have h := tendsto_integral_dispersion_div (d := d) hc (g := oscillatorHeat)
    continuous_oscillatorHeat.measurable (fun x _ => oscillatorHeat_nonneg x)
    antitoneOn_oscillatorHeat 0 (fun x _ => continuous_oscillatorHeat.continuousAt)
    (integrable_and_integral_oscillatorHeat_radius (by positivity)).1
  rwa [(integrable_and_integral_oscillatorHeat_radius h2πc).2] at h

/-- **The `T³` law** in three dimensions, one displacement component:
`C ≈ (2π²/15) (T/c)³`, where `c` is `ħ` times the speed of sound. -/
theorem tendsto_heatCapacity_three {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T => heatCapacity 3 c T / T ^ 3) (𝓝[>] 0) (𝓝 (2 * π ^ 2 / 15 / c ^ 3)) := by
  have h := tendsto_heatCapacity_div_pow (d := 3) hc
  have hV : unitBallVolume 3 = π * 4 / 3 := by
    rw [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hz : ∑' k : ℕ, 1 / (k : ℝ) ^ (3 + 1) = π ^ 4 / 90 := hasSum_zeta_four.tsum_eq
  have e : lowTemperatureCoefficient 3 c = 2 * π ^ 2 / 15 / c ^ 3 := by
    rw [lowTemperatureCoefficient, hz, hV]
    have := pi_ne_zero
    have := hc.ne'
    norm_num [Nat.factorial]
    field_simp
    ring
  rwa [e] at h

/-- **Dulong–Petit**: at high temperature the heat capacity per site tends to one. -/
theorem tendsto_heatCapacity_atTop (c : ℝ) : Tendsto (heatCapacity d c) atTop (𝓝 1) := by
  have h : Tendsto (heatCapacity d c) atTop (𝓝 (∫ _ in unitCube d, (1 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun T => (continuous_heat_integrand c T).aestronglyMeasurable)
      (Eventually.of_forall fun T => Eventually.of_forall fun θ => ?_) (integrable_const _)
      (Eventually.of_forall fun θ => ?_)
    · rw [Real.norm_of_nonneg (oscillatorHeat_nonneg _)]
      exact oscillatorHeat_le_one _
    · have := (continuous_oscillatorHeat.tendsto 0).comp
        ((tendsto_const_nhds (x := dispersion c θ)).div_atTop tendsto_id)
      rwa [oscillatorHeat_zero] at this
  rwa [setIntegral_const, measureReal_def, volume_unitCube, ENNReal.toReal_one, one_smul] at h

/-- For the finite crystal, the heat capacity at high temperature is one per mode of nonzero
frequency. -/
theorem tendsto_crystalHeatCapacity_atTop {N : ℕ} [NeZero N] (ħ c : ℝ) :
    Tendsto (crystalHeatCapacity d N ħ c) atTop (𝓝 (((N : ℝ) ^ d - 1) / (N : ℝ) ^ d)) := by
  have h : ∀ k : Site d N,
      Tendsto (fun T => oscillatorHeat (dispersion (ħ * c) (latticePoint k) / T)) atTop (𝓝 1) := by
    intro k
    have := (continuous_oscillatorHeat.tendsto 0).comp
      ((tendsto_const_nhds (x := dispersion (ħ * c) (latticePoint k))).div_atTop tendsto_id)
    rwa [oscillatorHeat_zero] at this
  have hs := ((tendsto_finsetSum Finset.univ fun k _ => h k).sub_const 1).div_const ((N : ℝ) ^ d)
  have e : (((N : ℝ) ^ d - 1) / (N : ℝ) ^ d)
      = (∑ _ : Site d N, (1 : ℝ) - 1) / (N : ℝ) ^ d := by
    simp [ZMod.card]
  rw [e]
  exact hs

/-! ### Einstein's model -/

/-- **Einstein's model**: if all modes have the same quantum `q > 0`, the heat capacity
`h(q/T)` (`hasDerivAt_modeEnergy_temperature`) is smaller than every power of `T` at low
temperature, unlike the `T^d` law of the crystal. -/
theorem tendsto_einstein_div_pow {q : ℝ} (hq : 0 < q) (n : ℕ) :
    Tendsto (fun T => oscillatorHeat (q / T) / T ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => q / T) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hq
  have h := ((tendsto_pow_mul_oscillatorHeat n).comp h1).div_const (q ^ n)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have := hq.ne'
  have := hT.ne'
  rw [Function.comp_apply, div_pow]
  field_simp

end PhysicsMath.CondensedMatter.LatticeVibrations
