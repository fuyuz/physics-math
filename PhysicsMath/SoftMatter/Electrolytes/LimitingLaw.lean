module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.SoftMatter.Electrolytes.DebyeHuckel

/-!
# The limiting law of Debye and Hückel

All ions of a dilute solution are charged together from nothing to their charges `q_i` (the
charging process of Debye). At the stage `λ` the charges are `λ q_i` and the screening length
belongs to these charges; each ion is charged against the potential of its own cloud. The work
per volume is `-Tκ³/(12π)`. It gives the osmotic pressure `T ∑ n_i - Tκ³/(24π)` and the activity
coefficients `ln γ_i = -q_i² κ/(8πεT)`, proportional to the square root of the concentration.

## Physical assumptions
The assumptions of `DebyeHuckel.lean` (the mean field of Poisson and Boltzmann and its
linearization, both **approximations**), and further:
- the ions are points (`a = 0`), which gives the limit of small concentrations;
- **the work of charging is the free energy of the interaction** (charging at fixed densities,
  temperature and permittivity).

## Main definitions
- `screeningConstant`: `κ`
- `chargingFreeEnergy`: the free energy per volume
- `excessPressure`, `logActivity`

## Main results
- `chargingFreeEnergy_eq`: `-Tκ³/(12π)`
- `excessPressure_eq`: `-Tκ³/(24π)`
- `logActivity_eq`: **the limiting law** `ln γ_i = -q_i² κ/(8πεT)`
- `logActivity_smul`: proportionality to the square root of the concentration

## Not covered
The finite size of the ions, and the error of the mean field approximation.

## References
- P. Debye, E. Hückel, *Zur Theorie der Elektrolyte. I*, Phys. Z. **24**, 185 (1923)
-/

@[expose] public section

open MeasureTheory Set Real Filter PhysicsMath.PlasmaPhysics
open scoped Topology

namespace PhysicsMath.SoftMatter.Electrolytes

variable {ι : Type*} [Fintype ι] {n q : ι → ℝ} {T ε c : ℝ}

/-- The inverse `κ` of the screening length. -/
noncomputable def screeningConstant (n q : ι → ℝ) (T ε : ℝ) : ℝ :=
  √(inverseDebyeSq n q T ε)

/-- **The free energy per volume of the interaction**: the work to charge all ions together,
`∑ n_i ∫₀¹ q_i ψ_i(λ) dλ`, where `ψ_i(λ)` is the potential that the cloud of an ion of the
charge `λ q_i` produces at it when all charges are `λ q`. -/
noncomputable def chargingFreeEnergy (n q : ι → ℝ) (T ε : ℝ) : ℝ :=
  ∑ i, n i * ∫ l in (0 : ℝ)..1,
    q i * cloudPotential ε (ionCloud (l * q i) (screeningConstant n (l • q) T ε) ε 0)

private theorem screeningConstant_smul (n q : ι → ℝ) (T ε : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    screeningConstant n (l • q) T ε = l * screeningConstant n q T ε := by
  have h : inverseDebyeSq n (l • q) T ε = l ^ 2 * inverseDebyeSq n q T ε := by
    simp only [inverseDebyeSq_eq, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_assoc', Finset.mul_sum]
    exact congrArg (· / (ε * T)) (Finset.sum_congr rfl fun i _ => by ring)
  rw [screeningConstant, h, sqrt_mul (sq_nonneg l), sqrt_sq hl, screeningConstant]

/-- **The free energy of the interaction** is `-Tκ³/(12π)` per volume. -/
theorem chargingFreeEnergy_eq (hT : T ≠ 0) (hε : ε ≠ 0) (h : 0 < inverseDebyeSq n q T ε) :
    chargingFreeEnergy n q T ε = -(T * screeningConstant n q T ε ^ 3) / (12 * π) := by
  set κ := screeningConstant n q T ε with hκ
  have hκ0 : 0 < κ := sqrt_pos.2 h
  have hint : ∀ i, ∫ l in (0 : ℝ)..1,
      q i * cloudPotential ε (ionCloud (l * q i) (screeningConstant n (l • q) T ε) ε 0)
      = -(q i ^ 2 * κ / (12 * π * ε)) := by
    intro i
    have h1 : ∀ᵐ l ∂volume, l ∈ uIoc (0 : ℝ) 1 →
        q i * cloudPotential ε (ionCloud (l * q i) (screeningConstant n (l • q) T ε) ε 0)
        = -(q i ^ 2 * κ / (4 * π * ε)) * l ^ 2 := by
      refine ae_of_all _ fun l hl => ?_
      rw [uIoc_of_le zero_le_one] at hl
      rw [screeningConstant_smul n q T ε hl.1.le, ← hκ,
        cloudPotential_ionCloud (mul_pos hl.1 hκ0) hε le_rfl, mul_zero, add_zero, mul_one]
      ring
    rw [intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const_mul,
      integral_pow]
    norm_num
    ring
  have hsum : ∑ i, n i * q i ^ 2 = κ ^ 2 * (ε * T) := by
    rw [hκ, screeningConstant, sq_sqrt h.le, inverseDebyeSq_eq,
      div_mul_cancel₀ _ (mul_ne_zero hε hT)]
  have h2 : ∀ i, n i * -(q i ^ 2 * κ / (12 * π * ε))
      = -(κ / (12 * π * ε)) * (n i * q i ^ 2) := fun i => by ring
  unfold chargingFreeEnergy
  simp only [hint, h2]
  rw [← Finset.mul_sum, hsum]
  have := pi_ne_zero
  field_simp

/-! ### The osmotic pressure -/

/-- The pressure of the interaction, `-∂(V f(N/V))/∂V` at the densities `n`. -/
noncomputable def excessPressure (n q : ι → ℝ) (T ε : ℝ) : ℝ :=
  -deriv (fun V => V * chargingFreeEnergy (V⁻¹ • n) q T ε) 1

private theorem inverseDebyeSq_smul_density (c : ℝ) (n q : ι → ℝ) (T ε : ℝ) :
    inverseDebyeSq (c • n) q T ε = c * inverseDebyeSq n q T ε := by
  simp only [inverseDebyeSq_eq, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  exact congrArg (· / (ε * T)) (Finset.sum_congr rfl fun i _ => by ring)

private theorem screeningConstant_smul_density (hc : 0 ≤ c) (n q : ι → ℝ) (T ε : ℝ) :
    screeningConstant (c • n) q T ε = √c * screeningConstant n q T ε := by
  rw [screeningConstant, inverseDebyeSq_smul_density, sqrt_mul hc, screeningConstant]

/-- The derivative of the free energy `V f(N/V)` with respect to the volume. -/
theorem hasDerivAt_volume_mul_chargingFreeEnergy (hT : T ≠ 0) (hε : ε ≠ 0)
    (h : 0 < inverseDebyeSq n q T ε) :
    HasDerivAt (fun V => V * chargingFreeEnergy (V⁻¹ • n) q T ε)
      (T * screeningConstant n q T ε ^ 3 / (24 * π)) 1 := by
  set κ := screeningConstant n q T ε with hκ
  have h1 : HasDerivAt (fun V : ℝ => -(T * κ ^ 3) / (12 * π) * (√V)⁻¹)
      (T * κ ^ 3 / (24 * π)) 1 := by
    refine (((hasDerivAt_sqrt one_ne_zero).fun_inv (by simp)).const_mul _).congr_deriv ?_
    rw [sqrt_one]
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds zero_lt_one] with V hV
  have hV' : 0 < inverseDebyeSq (V⁻¹ • n) q T ε := by
    rw [inverseDebyeSq_smul_density]
    exact mul_pos (inv_pos.2 hV) h
  have hs : 0 < √V := sqrt_pos.2 hV
  have h2 : V * (√V)⁻¹ ^ 3 = (√V)⁻¹ := by
    have := sq_sqrt hV.le
    field_simp
    exact this.symm
  rw [chargingFreeEnergy_eq hT hε hV', screeningConstant_smul_density (inv_nonneg.2 hV.le),
    sqrt_inv, ← hκ]
  linear_combination -(T * κ ^ 3 / (12 * π)) * h2

/-- **The osmotic pressure** is lowered by `Tκ³/(24π)` below that of the ideal solution. -/
theorem excessPressure_eq (hT : T ≠ 0) (hε : ε ≠ 0) (h : 0 < inverseDebyeSq n q T ε) :
    excessPressure n q T ε = -(T * screeningConstant n q T ε ^ 3 / (24 * π)) := by
  rw [excessPressure, (hasDerivAt_volume_mul_chargingFreeEnergy hT hε h).deriv]

/-! ### Activity coefficients -/

variable [DecidableEq ι]

/-- The logarithm of the activity coefficient of the ions of the kind `i`: the derivative of the
free energy of the interaction with respect to their density, divided by `T`. -/
noncomputable def logActivity (n q : ι → ℝ) (T ε : ℝ) (i : ι) : ℝ :=
  deriv (fun m => chargingFreeEnergy (Function.update n i m) q T ε) (n i) / T

/-- The derivative of the free energy with respect to the density of one kind of ions. -/
theorem hasDerivAt_chargingFreeEnergy_update (hT : T ≠ 0) (hε : ε ≠ 0)
    (h : 0 < inverseDebyeSq n q T ε) (i : ι) :
    HasDerivAt (fun m => chargingFreeEnergy (Function.update n i m) q T ε)
      (-(q i ^ 2 * screeningConstant n q T ε) / (8 * π * ε)) (n i) := by
  set s : ℝ → ℝ := fun m => inverseDebyeSq n q T ε + (m - n i) * q i ^ 2 / (ε * T) with hs
  have hupd : ∀ m, inverseDebyeSq (Function.update n i m) q T ε = s m := by
    intro m
    have h1 : ∀ j, Function.update n i m j * q j ^ 2
        = n j * q j ^ 2 + if j = i then (m - n i) * q i ^ 2 else 0 := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, ite_eq_left rfl]
        ring
      · rw [Function.update_of_ne hj, ite_eq_right hj, add_zero]
    simp only [hs, inverseDebyeSq_eq, h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i), add_div]
  have hsn : s (n i) = inverseDebyeSq n q T ε := by simp [hs]
  have hsd : HasDerivAt s (q i ^ 2 / (ε * T)) (n i) := by
    refine (((((hasDerivAt_id' (n i)).sub_const (n i)).mul_const (q i ^ 2)).div_const
      (ε * T)).const_add _).congr_deriv ?_
    rw [one_mul]
  have h2 : HasDerivAt (fun m => -(T / (12 * π)) * √(s m) ^ 3)
      (-(q i ^ 2 * screeningConstant n q T ε) / (8 * π * ε)) (n i) := by
    refine (((hsd.sqrt (by rw [hsn]; exact h.ne')).fun_pow 3).const_mul
      (-(T / (12 * π)))).congr_deriv ?_
    have := (sqrt_pos.2 h).ne'
    have := pi_ne_zero
    rw [hsn, screeningConstant]
    push_cast
    field_simp
    ring
  refine h2.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ m in 𝓝 (n i), 0 < s m :=
    hsd.continuousAt.eventually_const_lt (by rw [hsn]; exact h)
  filter_upwards [hpos] with m hm
  rw [chargingFreeEnergy_eq hT hε (by rwa [hupd]), screeningConstant, hupd]
  ring

/-- **The limiting law of Debye and Hückel**: `ln γ_i = -q_i² κ/(8πεT)`. -/
theorem logActivity_eq (hT : T ≠ 0) (hε : ε ≠ 0) (h : 0 < inverseDebyeSq n q T ε) (i : ι) :
    logActivity n q T ε i = -(q i ^ 2 * screeningConstant n q T ε) / (8 * π * ε * T) := by
  rw [logActivity, (hasDerivAt_chargingFreeEnergy_update hT hε h i).deriv, div_div]

/-- **The square root of the concentration**: diluting all densities by the factor `c` multiplies
`ln γ_i` by `√c`. -/
theorem logActivity_smul (hT : T ≠ 0) (hε : ε ≠ 0) (h : 0 < inverseDebyeSq n q T ε)
    (hc : 0 < c) (i : ι) :
    logActivity (c • n) q T ε i = √c * logActivity n q T ε i := by
  have h' : 0 < inverseDebyeSq (c • n) q T ε := by
    rw [inverseDebyeSq_smul_density]
    exact mul_pos hc h
  rw [logActivity_eq hT hε h', logActivity_eq hT hε h, screeningConstant_smul_density hc.le]
  ring

end PhysicsMath.SoftMatter.Electrolytes
