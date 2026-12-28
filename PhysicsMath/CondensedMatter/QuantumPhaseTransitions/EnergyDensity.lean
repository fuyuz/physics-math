module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.RingEnergies
public import PhysicsMath.Mathematics.MidpointSum

/-!
# The ground-state energy per site

For `J > 0` and `h ≥ 0` the ground-state energy per site of the ring and of the open chain tends to
`e(J, h) = -(1/π) ∫₀^π √(J² + h² - 2 J h cos q) dq`. This function is symmetric under the exchange
of `J` and `h` (the duality of Kramers and Wannier) and concave in `h`.

## Physical assumptions
Those of `Chain`.

## Main definitions
- `openHamiltonian J h N`: the chain with `N - 1` bonds
- `isingEnergyDensity J h`: `e(J, h)`

## Main results
- `tendsto_ringGroundEnergy_div`, `tendsto_openGroundEnergy_div`
- `isingEnergyDensity_comm`, `concaveOn_isingEnergyDensity`

## References
- P. Pfeuty, Ann. Phys. **57**, 79 (1970)
- S. Katsura, Phys. Rev. **127**, 1508 (1962)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real Filter MeasureTheory PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.IsingModel
open scoped Topology

variable {N : ℕ} [NeZero N] {J h : ℝ}

/-- The Hamiltonian of the open chain of `N` spins, with `N - 1` bonds. -/
noncomputable abbrev openHamiltonian (J h : ℝ) (N : ℕ) [NeZero N] :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  chainHamiltonian (openCouplings J) (fun _ => h)

/-- The **ground-state energy per site** `e(J, h) = -(1/π) ∫₀^π √(J² + h² - 2 J h cos q) dq`. -/
noncomputable def isingEnergyDensity (J h : ℝ) : ℝ :=
  -(∫ q in (0 : ℝ)..π, √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)) / π

theorem continuous_isingDispersion (J h : ℝ) : Continuous (isingDispersion J h) := by
  unfold isingDispersion
  fun_prop

/-- A function of `cos q` has the same mean over `[0, 2π]` as over `[0, π]`. -/
theorem integral_unit_comp_cos {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (0 : ℝ)..1, f (cos (2 * π * x)) = (∫ q in (0 : ℝ)..π, f (cos q)) / π := by
  have hc : Continuous fun q => f (cos q) := hf.comp continuous_cos
  have h2 : ∫ q in (0 : ℝ)..2 * π, f (cos q) = 2 * ∫ q in (0 : ℝ)..π, f (cos q) := by
    have href : ∫ q in π..2 * π, f (cos q) = ∫ q in (0 : ℝ)..π, f (cos q) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun q => f (cos q))
        (2 * π)
      rw [show 2 * π - π = π by ring, sub_zero] at h
      rw [← h]
      simp only [cos_two_pi_sub]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π)), href, two_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun q => f (cos q)) (two_pi_pos.ne'), mul_zero,
    mul_one, h2, smul_eq_mul]
  field_simp

/-- The midpoint sums of a function of `cos q` over the antiperiodic momenta. -/
theorem tendsto_antiMomentum_mean {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ k : Fin N, f (cos ((2 * k + 1) * π / N))) / N) atTop
      (𝓝 ((∫ q in (0 : ℝ)..π, f (cos q)) / π)) := by
  have h := tendsto_midpointSum (f := fun x => f (cos (2 * π * x))) (hf.comp (by fun_prop))
  rw [integral_unit_comp_cos hf] at h
  refine h.congr fun N => ?_
  congr 1
  refine sum_congr rfl fun k _ => ?_
  congr 2
  ring

/-- **The ground-state energy per site of the ring** tends to `e(J, h)`. -/
theorem tendsto_ringGroundEnergy_div (hJ : 0 < J) (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ => chainGroundEnergy (N := N + 1) (fun _ => J) (fun _ => h) / (N + 1 : ℕ))
      atTop (𝓝 (isingEnergyDensity J h)) := by
  have h1 := (tendsto_antiMomentum_mean
    (f := fun c => -√(J ^ 2 + h ^ 2 - 2 * J * h * c)) (by fun_prop)).comp
    (tendsto_add_atTop_nat 1)
  rw [intervalIntegral.integral_neg] at h1
  refine h1.congr fun N => ?_
  rw [Function.comp_apply, chainGroundEnergy_ring hJ hh, ringEnergyEven]
  congr 1
  simp only [isingDispersion, ← mul_sum, sum_neg_distrib]
  ring

omit [NeZero N] in
/-- Changing the couplings of the bonds changes the energy expectation by at most the sum of the
changes. -/
theorem abs_chainForm_sub_le [NeZero N] (J J' h : Fin N → ℝ) (v : Finset (Fin N) → ℝ) :
    |v ⬝ᵥ (chainHamiltonian J h *ᵥ v) - v ⬝ᵥ (chainHamiltonian J' h *ᵥ v)|
      ≤ (∑ j, |J j - J' j|) * (v ⬝ᵥ v) := by
  have hbond : ∀ T, |bondEnergy J T - bondEnergy J' T| ≤ ∑ j, |J j - J' j| := by
    intro T
    rw [bondEnergy, bondEnergy, neg_sub_neg, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    have h1 : |rowSpin T j * rowSpin T (j + 1)| = 1 := by
      unfold rowSpin
      split_ifs <;> norm_num
    rw [← sub_mul, abs_mul, h1, mul_one, abs_sub_comm]
  have hsub : v ⬝ᵥ (chainHamiltonian J h *ᵥ v) - v ⬝ᵥ (chainHamiltonian J' h *ᵥ v)
      = ∑ T, (bondEnergy J T - bondEnergy J' T) * (v T * v T) := by
    simp only [dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun T _ => ?_
    rw [chainHamiltonian_mulVec, chainHamiltonian_mulVec]
    ring
  rw [hsub, dotProduct, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  rw [abs_mul, abs_mul_self]
  exact mul_le_mul_of_nonneg_right (hbond T) (mul_self_nonneg _)

/-- The open chain and the ring differ by one bond. -/
theorem sum_abs_openCouplings_sub (J : ℝ) :
    ∑ j : Fin N, |openCouplings J j - J| = |J| := by
  have h : ∀ j : Fin N, |openCouplings J j - J| = if j = -1 then |J| else 0 := by
    intro j
    simp only [openCouplings, add_eq_zero_iff_eq_neg]
    split_ifs <;> simp
  simp only [h, sum_ite_eq', mem_univ, ite_true]

/-- The ground-state energies of the open chain and of the ring differ by at most `J`. -/
theorem abs_openGroundEnergy_sub_le (J h : ℝ) :
    |chainGroundEnergy (N := N) (openCouplings J) (fun _ => h)
      - chainGroundEnergy (N := N) (fun _ => J) (fun _ => h)| ≤ |J| :=
  abs_lowestEigenvalue_sub_le isSymm_chainHamiltonian isSymm_chainHamiltonian fun v =>
    (abs_chainForm_sub_le (openCouplings J) (fun _ => J) (fun _ => h) v).trans_eq
      (by rw [sum_abs_openCouplings_sub])

/-- **The ground-state energy per site of the open chain** tends to `e(J, h)`. -/
theorem tendsto_openGroundEnergy_div (hJ : 0 < J) (hh : 0 ≤ h) :
    Tendsto (fun N : ℕ => chainGroundEnergy (N := N + 1) (openCouplings J) (fun _ => h)
      / (N + 1 : ℕ)) atTop (𝓝 (isingEnergyDensity J h)) := by
  have hr := tendsto_ringGroundEnergy_div hJ hh
  have hd : Tendsto (fun N : ℕ => chainGroundEnergy (N := N + 1) (openCouplings J) (fun _ => h)
        / (N + 1 : ℕ) - chainGroundEnergy (N := N + 1) (fun _ => J) (fun _ => h) / (N + 1 : ℕ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => |J| * (1 / ((N : ℝ) + 1))) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, mul_one_div, ← Nat.cast_add_one]
      exact div_le_div_of_nonneg_right (abs_openGroundEnergy_sub_le J h) (Nat.cast_nonneg _)
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |J|
  simpa using hd.add hr

/-- **The duality of Kramers and Wannier**: `e(J, h) = e(h, J)`. -/
theorem isingEnergyDensity_comm (J h : ℝ) : isingEnergyDensity J h = isingEnergyDensity h J := by
  unfold isingEnergyDensity
  congr 2
  refine intervalIntegral.integral_congr fun q _ => ?_
  congr 1
  ring

/-- `√(J² + h² - 2 J h cos q)` is the modulus of `h - J e^(iq)`. -/
theorem sqrt_dispersion_eq_norm (J h q : ℝ) :
    √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)
      = ‖(h : ℂ) - J * Complex.exp (q * Complex.I)‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  rw [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  linear_combination -(J ^ 2) * sin_sq_add_cos_sq q

/-- The energy per site is **concave** in the field. -/
theorem concaveOn_isingEnergyDensity (J : ℝ) :
    ConcaveOn ℝ Set.univ (isingEnergyDensity J) := by
  have hint : ∀ h : ℝ, IntervalIntegrable
      (fun q => √(J ^ 2 + h ^ 2 - 2 * J * h * cos q)) volume 0 π :=
    fun h => (by fun_prop : Continuous fun q => √(J ^ 2 + h ^ 2 - 2 * J * h * cos q))
      |>.intervalIntegrable _ _
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hle : (∫ q in (0 : ℝ)..π,
        √(J ^ 2 + (a * x + b * y) ^ 2 - 2 * J * (a * x + b * y) * cos q))
      ≤ a * (∫ q in (0 : ℝ)..π, √(J ^ 2 + x ^ 2 - 2 * J * x * cos q))
        + b * ∫ q in (0 : ℝ)..π, √(J ^ 2 + y ^ 2 - 2 * J * y * cos q) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hint x).const_mul a) ((hint y).const_mul b)]
    refine intervalIntegral.integral_mono_on pi_pos.le (hint _)
      (((hint x).const_mul a).add ((hint y).const_mul b)) fun q _ => ?_
    simp only [sqrt_dispersion_eq_norm]
    set z : ℂ := J * Complex.exp (q * Complex.I) with hz
    have h : ((a * x + b * y : ℝ) : ℂ) - z = a • ((x : ℂ) - z) + b • ((y : ℂ) - z) := by
      have h1 : (a : ℂ) + b = 1 := by exact_mod_cast hab
      simp only [Complex.real_smul]
      push_cast
      linear_combination z * h1
    rw [h]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have := div_le_div_of_nonneg_right hle pi_pos.le
  simp only [isingEnergyDensity, smul_eq_mul, neg_div]
  rw [add_div, mul_div_assoc, mul_div_assoc] at this
  linear_combination this

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
