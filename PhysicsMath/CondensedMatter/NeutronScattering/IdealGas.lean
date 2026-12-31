module

public import PhysicsMath.Mathematics.GaussianLinearForms

/-!
# Neutron scattering by an ideal gas

A neutron gives a free particle of the mass `M` and the momentum `p` the momentum `ħQ`. The energy
that the particle receives is `ε = ħ²|Q|²/(2M) + ħ Q·p/M`: the recoil energy `E_R = ħ²|Q|²/(2M)`
and a Doppler shift. In a gas at the temperature `T` the momentum has Maxwell's distribution, and
therefore `ε` is normally distributed with the mean `E_R` and the variance `2 E_R T`. Its density
`S(ε)` satisfies detailed balance, `S(-ε) = e^{-ε/T} S(ε)`. Units with `k_B = 1`.

## Physical assumptions (inputs and approximations)
- The particles are free and do not interact, and their momenta have Maxwell's distribution (a
  classical gas). The neutron transfers its momentum to one particle (the incoherent scattering
  law of an ideal gas).
- Newtonian energy and momentum.
No new postulate.

## Main definitions
- `maxwellMomentum M T`, `energyTransfer ħ M Q p`, `freeRecoilEnergy ħ M Q`,
  `gasScatteringLaw ħ M T Q`

## Main results
- `hasLaw_energyTransfer`: `ε` is normal with the mean `E_R` and the variance `2 E_R T`
- `map_energyTransfer_eq_withDensity`: its density is `gasScatteringLaw`
- `integral_energyTransfer`, `variance_energyTransfer`
- `gasScatteringLaw_neg`: detailed balance

## References
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
-/

@[expose] public section

open MeasureTheory ProbabilityTheory PhysicsMath.Mathematics
open scoped NNReal Real Matrix

namespace PhysicsMath.CondensedMatter.NeutronScattering

/-- **Maxwell's distribution of the momentum** of a particle of the mass `M` at the temperature
`T`: the three components are independent and normal with the variance `M T`. -/
noncomputable def maxwellMomentum (M T : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 (M * T).toNNReal

instance (M T : ℝ) : IsProbabilityMeasure (maxwellMomentum M T) := by
  unfold maxwellMomentum
  infer_instance

/-- The **energy transferred** to a particle with the momentum `p` that receives the momentum
`ħQ`: the change of its kinetic energy. -/
noncomputable def energyTransfer (ħ M : ℝ) (Q p : Fin 3 → ℝ) : ℝ :=
  (p + ħ • Q) ⬝ᵥ (p + ħ • Q) / (2 * M) - p ⬝ᵥ p / (2 * M)

/-- The **recoil energy** `E_R = ħ²|Q|²/(2M)` of a particle at rest. -/
noncomputable def freeRecoilEnergy (ħ M : ℝ) (Q : Fin 3 → ℝ) : ℝ :=
  ħ ^ 2 * (Q ⬝ᵥ Q) / (2 * M)

/-- The energy transfer is the recoil energy and the Doppler shift `ħ Q·p/M`. -/
theorem energyTransfer_eq (ħ M : ℝ) (Q p : Fin 3 → ℝ) :
    energyTransfer ħ M Q p = freeRecoilEnergy ħ M Q + ∑ k, ħ * Q k / M * p k := by
  have h : ∑ k, ħ * Q k / M * p k = ħ * (Q ⬝ᵥ p) / M := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h, energyTransfer, freeRecoilEnergy]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm p Q]
  ring

/-- **The energy transfer in a gas is normally distributed**, with the mean `E_R` and the variance
`2 E_R T`. -/
theorem hasLaw_energyTransfer {M T : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (ħ : ℝ) (Q : Fin 3 → ℝ) :
    HasLaw (energyTransfer ħ M Q)
      (gaussianReal (freeRecoilEnergy ħ M Q) (2 * freeRecoilEnergy ħ M Q * T).toNNReal)
      (maxwellMomentum M T) := by
  have h := hasLaw_sum_mul_of_pi_gaussian (P := maxwellMomentum M T)
    (Z := fun p : Fin 3 → ℝ => p) (v := fun _ => (M * T).toNNReal) HasLaw.id
    fun k => ħ * Q k / M
  have hv : ∑ k, (ħ * Q k / M) ^ 2 * ((M * T).toNNReal : ℝ)
      = 2 * freeRecoilEnergy ħ M Q * T := by
    rw [Real.coe_toNNReal _ (mul_nonneg hM.le hT), freeRecoilEnergy, dotProduct, Finset.mul_sum,
      Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [hv] at h
  have h' := (HasLaw.mk (by fun_prop) (gaussianReal_map_const_add (freeRecoilEnergy ħ M Q))
    : HasLaw (freeRecoilEnergy ħ M Q + ·)
      (gaussianReal (0 + freeRecoilEnergy ħ M Q) (2 * freeRecoilEnergy ħ M Q * T).toNNReal)
      (gaussianReal 0 (2 * freeRecoilEnergy ħ M Q * T).toNNReal)).comp h
  rw [zero_add] at h'
  exact h'.congr (.of_forall fun p => energyTransfer_eq ħ M Q p)

/-- The **scattering law of the ideal gas**: the normal density with the mean `E_R` and the
variance `2 E_R T` of the energy transfer. -/
noncomputable def gasScatteringLaw (ħ M T : ℝ) (Q : Fin 3 → ℝ) (ε : ℝ) : ℝ :=
  gaussianPDFReal (freeRecoilEnergy ħ M Q) (2 * freeRecoilEnergy ħ M Q * T).toNNReal ε

theorem freeRecoilEnergy_pos {ħ M : ℝ} (hħ : ħ ≠ 0) (hM : 0 < M) {Q : Fin 3 → ℝ}
    (hQ : Q ≠ 0) : 0 < freeRecoilEnergy ħ M Q := by
  have h : 0 < Q ⬝ᵥ Q :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (Q k))
      (Ne.symm (mt dotProduct_self_eq_zero.1 hQ))
  exact div_pos (mul_pos (pow_two_pos_of_ne_zero hħ) h) (mul_pos two_pos hM)

/-- The distribution of the energy transfer has the density `gasScatteringLaw`. -/
theorem map_energyTransfer_eq_withDensity {ħ M T : ℝ} (hħ : ħ ≠ 0) (hM : 0 < M) (hT : 0 < T)
    {Q : Fin 3 → ℝ} (hQ : Q ≠ 0) :
    (maxwellMomentum M T).map (energyTransfer ħ M Q)
      = volume.withDensity fun ε => ENNReal.ofReal (gasScatteringLaw ħ M T Q ε) := by
  have hv : (2 * freeRecoilEnergy ħ M Q * T).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (mul_pos (mul_pos two_pos (freeRecoilEnergy_pos hħ hM hQ)) hT)).ne'
  rw [(hasLaw_energyTransfer hM hT.le ħ Q).map_eq, gaussianReal_of_var_ne_zero _ hv]
  rfl

/-- The mean energy transfer is the recoil energy. -/
theorem integral_energyTransfer {M T : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (ħ : ℝ) (Q : Fin 3 → ℝ) :
    ∫ p, energyTransfer ħ M Q p ∂maxwellMomentum M T = freeRecoilEnergy ħ M Q := by
  rw [(hasLaw_energyTransfer hM hT ħ Q).integral_eq, integral_id_gaussianReal]

/-- The variance of the energy transfer is `2 E_R T`. -/
theorem variance_energyTransfer {M T : ℝ} (hM : 0 < M) (hT : 0 ≤ T) (ħ : ℝ) (Q : Fin 3 → ℝ) :
    Var[energyTransfer ħ M Q; maxwellMomentum M T] = 2 * freeRecoilEnergy ħ M Q * T := by
  have h : 0 ≤ freeRecoilEnergy ħ M Q :=
    div_nonneg (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun k _ => mul_self_nonneg (Q k))) (mul_pos two_pos hM).le
  rw [(hasLaw_energyTransfer hM hT ħ Q).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg zero_le_two h) hT)]

/-- **Detailed balance** of the ideal gas: `S(-ε) = e^{-ε/T} S(ε)`. -/
theorem gasScatteringLaw_neg {ħ M T : ℝ} (hħ : ħ ≠ 0) (hM : 0 < M) (hT : 0 < T)
    {Q : Fin 3 → ℝ} (hQ : Q ≠ 0) (ε : ℝ) :
    gasScatteringLaw ħ M T Q (-ε) = Real.exp (-(ε / T)) * gasScatteringLaw ħ M T Q ε := by
  have hR := freeRecoilEnergy_pos hħ hM hQ
  rw [gasScatteringLaw, gasScatteringLaw, gaussianPDFReal, gaussianPDFReal,
    Real.coe_toNNReal _ (by positivity), mul_left_comm (Real.exp (-(ε / T))), ← Real.exp_add]
  congr 2
  have := hR.ne'
  have := hT.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.NeutronScattering
