module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.Jacobian
public import PhysicsMath.Mathematics.FermiLogIntegrals

/-!
# Thermionic emission: the law of Richardson and Dushman

Free electrons of the mass `m` in a metal, both spins, occupy the momenta `p` with Fermi's function
`f((p²/2m - μ)/T)`. Those that arrive at the surface `z = 0` with an energy of the motion across
it, `p_z²/2m`, above `μ + W` leave the metal; `W` is the work function. The current per area is

`j = 2e ∫ d³p/(2πħ)³ (p_z/m) f`, taken over `p_z > √(2m(μ + W))`.

The integral over the momenta along the surface leaves

`j = (emT/(2π²ħ³)) ∫_W^∞ ln(1 + e^{-ε/T}) dε`,

and `A T² e^{-W/T}(1 - e^{-W/T}/4) ≤ j ≤ A T² e^{-W/T}` with `A = em/(2π²ħ³)`. So
`ln(j/T²)` against `1/T` is a straight line at low temperature, of the slope `-W`.
`k_B = 1`: `T` and `W` are energies.

## Physical assumptions
- Independent electrons with Fermi's function and free motion in the metal: inputs that describe
  the model.
- A barrier of a given height: every electron with enough energy across the surface leaves, none
  other does (no reflection above the barrier, no tunnelling). The metal stays in equilibrium, and
  nothing comes back. All of this is input.

## Main definitions
- `suppliedCurrent`: the current through a surface with a given transmission
- `emissionCurrent`: the flux over the barrier as an integral over momenta
- `thermionicCurrent`, `richardsonConstant`

## Main results
- `emissionCurrent_eq`: the integral over the momenta is `thermionicCurrent`
- `thermionicCurrent_eq_suppliedCurrent`
- `thermionicCurrent_le`, `le_thermionicCurrent`: **the law of Richardson and Dushman**
- `richardsonConstant_si`: `A k_B²` is `1.2017 · 10⁶ A/(m² K²)`
- `tendsto_log_thermionicCurrent`, `hasDerivAt_richardsonPlot`,
  `tendsto_deriv_richardsonPlot`: the plot of Richardson has the slope `-W`

## Not covered
Reflection of electrons at the surface, the band structure of the metal, the dependence of the work
function on temperature and crystal face, the space charge (`SpaceCharge.lean`).

## References
- S. Dushman, *Electron Emission from Metals as a Function of Temperature*, Phys. Rev. **21**, 623
  (1923), doi 10.1103/PhysRev.21.623
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- **The current through a surface with the transmission `D`**: `(em/(2π²ħ³)) ∫ T ln(1 + e^{-x/T})
D(x) dx`. Here `x` is the energy of the motion across the surface, counted from the chemical
potential, and `T ln(1 + e^{-x/T})` comes from the integral of Fermi's function over the momenta
along the surface (`emissionCurrent_eq`). It is meant for `D` for which the integral exists. -/
noncomputable def suppliedCurrent (e m ħ T : ℝ) (D : ℝ → ℝ) : ℝ :=
  e * m / (2 * π ^ 2 * ħ ^ 3) * ∫ x, T * fermiLog (x / T) * D x

/-- **The emission current as a flux**: charge `e`, two spin states per cell `(2πħ)³`, velocity
`p_z/m` towards the surface and Fermi's function, over all momenta with `p_z²/2m > μ + W`. -/
noncomputable def emissionCurrent (e m ħ T μ W : ℝ) : ℝ :=
  2 * e / (2 * π * ħ) ^ 3 *
    ∫ pz in Ioi (√(2 * m * (μ + W))), ∫ q : Fin 2 → ℝ,
      pz / m * fermi (((pz ^ 2 + radiusSq q) / (2 * m) - μ) / T)

/-- Richardson's constant `A = em/(2π²ħ³)` (for `k_B = 1`). -/
noncomputable def richardsonConstant (e m ħ : ℝ) : ℝ := e * m / (2 * π ^ 2 * ħ ^ 3)

/-- The **thermionic current** `(emT/(2π²ħ³)) ∫_W^∞ ln(1 + e^{-ε/T}) dε`. -/
noncomputable def thermionicCurrent (e m ħ T W : ℝ) : ℝ :=
  richardsonConstant e m ħ * T * ∫ ε in Ioi W, fermiLog (ε / T)

variable {e m ħ T μ W : ℝ}

theorem richardsonConstant_pos (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) :
    0 < richardsonConstant e m ħ := by
  unfold richardsonConstant
  positivity

/-- **The integral over the momenta.** For `μ + W ≥ 0` (the barrier is above the bottom of the
band) the flux over the barrier is the thermionic current. -/
theorem emissionCurrent_eq (e : ℝ) (hm : 0 < m) (hT : 0 < T) (hħ : ħ ≠ 0) (hW : 0 ≤ μ + W) :
    emissionCurrent e m ħ T μ W = thermionicCurrent e m ħ T W := by
  have along : ∀ pz : ℝ, ∫ q : Fin 2 → ℝ,
      pz / m * fermi (((pz ^ 2 + radiusSq q) / (2 * m) - μ) / T)
        = 2 * π * m * T * (pz / m * fermiLog ((pz ^ 2 / (2 * m) - μ) / T)) := by
    intro pz
    have split : ∀ q : Fin 2 → ℝ, ((pz ^ 2 + radiusSq q) / (2 * m) - μ) / T
        = (pz ^ 2 / (2 * m) - μ) / T + 1 / (2 * m * T) * radiusSq q := fun q => by
      field_simp
      ring
    simp only [split]
    rw [integral_const_mul, integral_fermi_plane _ (by positivity)]
    field_simp
  set p0 := √(2 * m * (μ + W)) with hp0
  have sq : p0 ^ 2 = 2 * m * (μ + W) := sq_sqrt (by positivity)
  have p00 : 0 ≤ p0 := sqrt_nonneg _
  have image : (fun p : ℝ => p ^ 2 / (2 * m)) '' Ioi p0 = Ioi (μ + W) := by
    ext E
    constructor
    · rintro ⟨p, hp : p0 < p, rfl⟩
      rw [mem_Ioi, lt_div_iff₀ (by positivity), mul_comm, ← sq]
      exact pow_lt_pow_left₀ hp p00 two_ne_zero
    · intro (hE : μ + W < E)
      have hE0 : 0 ≤ E := hW.trans hE.le
      refine ⟨√(2 * m * E), sqrt_lt_sqrt (by positivity)
        (mul_lt_mul_of_pos_left hE (by positivity)), ?_⟩
      dsimp only
      rw [sq_sqrt (by positivity)]
      field_simp
  have energy : ∫ pz in Ioi p0, pz / m * fermiLog ((pz ^ 2 / (2 * m) - μ) / T)
      = ∫ E in Ioi (μ + W), fermiLog ((E - μ) / T) := by
    have inj : InjOn (fun p : ℝ => p ^ 2 / (2 * m)) (Ioi p0) := by
      intro a ha b hb h
      rw [div_left_inj₀ (by positivity : 2 * m ≠ 0)] at h
      exact (pow_left_inj₀ (p00.trans ha.le) (p00.trans hb.le) two_ne_zero).1 h
    have d : ∀ p ∈ Ioi p0, HasDerivWithinAt (fun p : ℝ => p ^ 2 / (2 * m)) (p / m) (Ioi p0) p :=
      fun p _ => (((hasDerivAt_pow 2 p).div_const (2 * m)).congr_deriv (by
        push_cast
        field_simp)).hasDerivWithinAt
    rw [← image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : p0 < p) => ?_
    rw [abs_of_nonneg (div_nonneg (p00.trans hp.le) hm.le), smul_eq_mul]
  have shift : ∫ E in Ioi (μ + W), fermiLog ((E - μ) / T) = ∫ ε in Ioi W, fermiLog (ε / T) := by
    have h := (measurePreserving_add_right volume μ).setIntegral_preimage_emb
      (measurableEmbedding_addRight μ) (fun E => fermiLog ((E - μ) / T)) (Ioi (μ + W))
    simp only [add_sub_cancel_right, preimage_add_const_Ioi, add_sub_cancel_left] at h
    exact h.symm
  unfold emissionCurrent thermionicCurrent richardsonConstant
  rw [← hp0]
  simp only [along]
  rw [integral_const_mul, energy, shift]
  field_simp

/-- The thermionic current is the current through a surface that transmits exactly the electrons
above the barrier. -/
theorem thermionicCurrent_eq_suppliedCurrent (e m ħ T W : ℝ) :
    thermionicCurrent e m ħ T W = suppliedCurrent e m ħ T ((Ioi W).indicator 1) := by
  have h : (fun x => T * fermiLog (x / T) * (Ioi W).indicator 1 x)
      = (Ioi W).indicator fun x => T * fermiLog (x / T) := by
    funext x
    by_cases hx : x ∈ Ioi W <;> simp [hx]
  rw [thermionicCurrent, suppliedCurrent, h, integral_indicator measurableSet_Ioi,
    integral_const_mul, richardsonConstant, mul_assoc]

/-- `j = A T² ∫_{W/T}^∞ ln(1 + e^{-x}) dx`. -/
theorem thermionicCurrent_eq_tail (e m ħ : ℝ) (hT : 0 < T) (W : ℝ) :
    thermionicCurrent e m ħ T W
      = richardsonConstant e m ħ * T ^ 2 * fermiLogTail (W / T) := by
  have h : ∫ ε in Ioi W, fermiLog (ε / T) = T * fermiLogTail (W / T) := by
    have := integral_comp_mul_left_Ioi fermiLog W (inv_pos.2 hT)
    simp only [inv_mul_eq_div, inv_inv, smul_eq_mul] at this
    exact this
  rw [thermionicCurrent, h]
  ring

/-- **The law of Richardson and Dushman**, upper bound: `j ≤ A T² e^{-W/T}`. -/
theorem thermionicCurrent_le (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (W : ℝ) :
    thermionicCurrent e m ħ T W ≤ richardsonConstant e m ħ * T ^ 2 * exp (-(W / T)) := by
  have A := richardsonConstant_pos he hm hħ
  rw [thermionicCurrent_eq_tail e m ħ hT]
  exact mul_le_mul_of_nonneg_left (fermiLogTail_le _) (by positivity)

/-- **The law of Richardson and Dushman**, lower bound: the correction for Fermi's function is at
most the factor `1 - e^{-W/T}/4`. -/
theorem le_thermionicCurrent (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (W : ℝ) :
    richardsonConstant e m ħ * T ^ 2 * (exp (-(W / T)) * (1 - exp (-(W / T)) / 4))
      ≤ thermionicCurrent e m ħ T W := by
  have A := richardsonConstant_pos he hm hħ
  rw [thermionicCurrent_eq_tail e m ħ hT]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_fermiLogTail _)) (by positivity)
  ring

theorem thermionicCurrent_pos (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (W : ℝ) :
    0 < thermionicCurrent e m ħ T W := by
  have A := richardsonConstant_pos he hm hħ
  rw [thermionicCurrent_eq_tail e m ħ hT]
  exact mul_pos (by positivity) (fermiLogTail_pos _)

/-- A higher barrier lets fewer electrons pass. -/
theorem strictAnti_thermionicCurrent (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) :
    StrictAnti (thermionicCurrent e m ħ T) := by
  have A := richardsonConstant_pos he hm hħ
  have tail : StrictAnti fermiLogTail := by
    refine strictAnti_of_deriv_neg fun x => ?_
    rw [(hasDerivAt_fermiLogTail x).deriv]
    exact neg_neg_of_pos (fermiLog_pos x)
  intro a b hab
  rw [thermionicCurrent_eq_tail e m ħ hT, thermionicCurrent_eq_tail e m ħ hT]
  exact mul_lt_mul_of_pos_left (tail (div_lt_div_of_pos_right hab hT)) (by positivity)

/-- **Richardson's constant in SI units**, `A k_B²` with the charge and the mass of the electron,
lies between `1.2017` and `1.2018 · 10⁶ A/(m² K²)`. -/
theorem richardsonConstant_si :
    richardsonConstant 1.602176634e-19 9.1093837e-31 (6.62607015e-34 / (2 * π))
        * 1.380649e-23 ^ 2 ∈ Ioo (1.2017e6 : ℝ) 1.2018e6 := by
  have value : richardsonConstant 1.602176634e-19 9.1093837e-31 (6.62607015e-34 / (2 * π))
      * 1.380649e-23 ^ 2 = π * (4 * 1.602176634e-19 * 9.1093837e-31 * 1.380649e-23 ^ 2
        / 6.62607015e-34 ^ 3) := by
    unfold richardsonConstant
    field_simp
    ring
  rw [value]
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_right h1 (by norm_num))
    norm_num
  · refine lt_trans (mul_lt_mul_of_pos_right h2 (by norm_num)) ?_
    norm_num

/-! ### The plot of Richardson -/

/-- **At low temperature `ln(j/T²) + W/T → ln A`.** -/
theorem tendsto_log_thermionicCurrent (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hW : 0 < W) :
    Tendsto (fun T => log (thermionicCurrent e m ħ T W / T ^ 2) + W / T) (𝓝[>] 0)
      (𝓝 (log (richardsonConstant e m ħ))) := by
  have A := richardsonConstant_pos he hm hħ
  have large : Tendsto (fun T : ℝ => W / T) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hW
  have h0 := tendsto_exp_neg_atTop_nhds_zero.comp large
  have lower : Tendsto (fun T => log (richardsonConstant e m ħ)
      + log (1 - exp (-(W / T)) / 4)) (𝓝[>] 0) (𝓝 (log (richardsonConstant e m ħ))) := by
    have := ((h0.div_const 4).const_sub 1).log (by norm_num)
    simpa using this.const_add (log (richardsonConstant e m ħ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    have y1 : exp (-(W / T)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_pos hW hT).le)
    have pos : 0 < 1 - exp (-(W / T)) / 4 := by linarith
    have j := div_pos (thermionicCurrent_pos he hm hħ hT W) (pow_pos hT 2)
  · have h := (le_div_iff₀ (pow_pos hT 2)).2 (le_of_eq_of_le (by ring)
      (le_thermionicCurrent he hm hħ hT W) :
      richardsonConstant e m ħ * (1 - exp (-(W / T)) / 4) * exp (-(W / T)) * T ^ 2
        ≤ thermionicCurrent e m ħ T W)
    have := log_le_log (mul_pos (mul_pos A pos) (exp_pos _)) h
    rw [log_mul (mul_pos A pos).ne' (exp_pos _).ne', log_mul A.ne' pos.ne', log_exp] at this
    linarith
  · have h := (div_le_iff₀ (pow_pos hT 2)).2 (le_of_le_of_eq
      (thermionicCurrent_le he hm hħ hT W) (by ring) :
      thermionicCurrent e m ħ T W ≤ richardsonConstant e m ħ * exp (-(W / T)) * T ^ 2)
    have := log_le_log j h
    rw [log_mul A.ne' (exp_pos _).ne', log_exp] at this
    linarith

/-- **The slope of `ln(j/T²)` against `β = 1/T`.** -/
theorem hasDerivAt_richardsonPlot (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (W : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    HasDerivAt (fun β => log (thermionicCurrent e m ħ β⁻¹ W / β⁻¹ ^ 2))
      (-W * (fermiLog (β * W) / fermiLogTail (β * W))) β := by
  have A := richardsonConstant_pos he hm hħ
  have h := (((hasDerivAt_fermiLogTail (β * W)).comp β ((hasDerivAt_id β).mul_const W)).log
    (fermiLogTail_pos (β * W)).ne').const_add (log (richardsonConstant e m ħ))
  have d := h.congr_of_eventuallyEq
    (f₁ := fun β => log (thermionicCurrent e m ħ β⁻¹ W / β⁻¹ ^ 2)) (by
      filter_upwards [Ioi_mem_nhds hβ] with b (hb : 0 < b)
      have b' := inv_pos.2 hb
      rw [thermionicCurrent_eq_tail e m ħ b', mul_right_comm,
        mul_div_cancel_right₀ _ (pow_pos b' 2).ne', log_mul A.ne' (fermiLogTail_pos _).ne',
        div_inv_eq_mul, mul_comm W]
      rfl)
  exact d.congr_deriv (by
    simp only [Function.comp_apply, id_eq]
    ring)

/-- **The slope of the plot of Richardson tends to `-W`.** -/
theorem tendsto_deriv_richardsonPlot (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hW : 0 < W) :
    Tendsto (deriv fun β => log (thermionicCurrent e m ħ β⁻¹ W / β⁻¹ ^ 2)) atTop
      (𝓝 (-W)) := by
  have h := (tendsto_fermiLog_div_tail.comp
    (tendsto_id.atTop_mul_const hW)).const_mul (-W)
  rw [mul_one] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun β hβ => ?_)
  exact (hasDerivAt_richardsonPlot he hm hħ W hβ).deriv.symm

end PhysicsMath.CondensedMatter.ElectronEmission
