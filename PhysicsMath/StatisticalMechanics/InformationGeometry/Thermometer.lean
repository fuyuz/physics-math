module

public import PhysicsMath.Mathematics.FisherInformation
public import PhysicsMath.StatisticalMechanics.Canonical.Thermodynamics

/-!
# How precisely a temperature can be measured

The energy of a system in the canonical state tells something about the temperature of its bath.
The Fisher information of the canonical distribution with respect to `β` is the variance of the
energy, `-dU/dβ`, and with respect to the temperature `T` it is `C/T²` with the heat capacity
`C = dU/dT`. Hence every unbiased estimate of the temperature from `N` independent systems has
`(ΔT/T)² ≥ 1/(N C)`. With the mean energy `U` as the parameter the energy itself is the best
estimate: `Var E · I(U) = 1`. Units are such that `k_B = 1`.

## Physical assumptions
The canonical distribution of `StatisticalMechanics/Canonical` for each system, and `N` systems
that are independent. The estimate is any function of the `N` microstates, so in particular of the
measured energies. No new postulate.

## Main results
- `fisherInformation_canonical`: `I(β) = Var E`
- `fisherInformation_temperature`: `I(T) = C/T²`
- `inv_mul_heatCapacity_le_variance`: `(ΔT/T)² ≥ 1/(N C)`
- `energyVariance_mul_fisherInformation_energy`: `Var E · I(U) = 1`

## Not covered
Estimates that reach the bound as `N → ∞`, thermometers that do not reach equilibrium, quantum
thermometers whose Hamiltonian depends on the temperature.

## References
- H. Cramér, *Mathematical Methods of Statistics* (Princeton University Press, 1946)
-/

@[expose] public section

open Real Finset Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.InformationGeometry

open Mathematics Canonical

variable {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ)

/-- The derivative of the canonical distribution: `∂pᵢ/∂β = pᵢ (U - Eᵢ)`. -/
theorem hasDerivAt_canonical (β : ℝ) (i : ι) :
    HasDerivAt (fun b => canonical E b i)
      (canonical E β i * (meanEnergy E (canonical E β) - E i)) β := by
  have h : (fun b => canonical E b i)
      = fun b => exp (-b * E i - log (partitionFunction E b)) :=
    funext fun b => by rw [← log_canonical, exp_log (canonical_pos E b i)]
  have h1 := (((hasDerivAt_id β).neg.mul_const (E i)).sub
    (hasDerivAt_log_partitionFunction E β)).exp
  rw [h]
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply, id_eq]
  rw [congrFun h β]
  ring

/-- The canonical distribution with its derivative with respect to `β`. -/
theorem isFisherTangent_canonical (β : ℝ) :
    IsFisherTangent (canonical E β)
      (fun i => canonical E β i * (meanEnergy E (canonical E β) - E i)) :=
  isFisherTangent_of_hasDerivAt (p := canonical E)
    (.of_forall fun b i => (canonical_pos E b i).le) (.of_forall (sum_canonical E))
    (hasDerivAt_canonical E β)

/-- **The Fisher information about `β`** is the variance of the energy, `-dU/dβ`. -/
theorem fisherInformation_canonical (β : ℝ) :
    fisherInformation (canonical E β)
        (fun i => canonical E β i * (meanEnergy E (canonical E β) - E i))
      = energyVariance E (canonical E β) := by
  refine sum_congr rfl fun i _ => ?_
  have := (canonical_pos E β i).ne'
  field_simp
  ring

/-- The derivative of the canonical distribution with respect to the temperature `T = 1/β`. -/
theorem hasDerivAt_canonical_temperature {T : ℝ} (hT : T ≠ 0) (i : ι) :
    HasDerivAt (fun τ => canonical E τ⁻¹ i)
      (-(T ^ 2)⁻¹ * (canonical E T⁻¹ i * (meanEnergy E (canonical E T⁻¹) - E i))) T :=
  ((hasDerivAt_canonical E T⁻¹ i).comp T (hasDerivAt_inv hT)).congr_deriv (mul_comm _ _)

/-- The heat capacity is `C = dU/dT = Var E / T²`. -/
theorem hasDerivAt_meanEnergy_temperature {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun τ => meanEnergy E (canonical E τ⁻¹))
      (energyVariance E (canonical E T⁻¹) / T ^ 2) T :=
  ((hasStrictDerivAt_meanEnergy_canonical E T⁻¹).hasDerivAt.comp T
    (hasDerivAt_inv hT)).congr_deriv (by ring)

/-- **The Fisher information about the temperature** is `C/T²`, with the heat capacity `C`. -/
theorem fisherInformation_temperature {T C : ℝ} (hT : T ≠ 0)
    (hC : HasDerivAt (fun τ => meanEnergy E (canonical E τ⁻¹)) C T) :
    fisherInformation (canonical E T⁻¹)
        (fun i => -(T ^ 2)⁻¹ * (canonical E T⁻¹ i * (meanEnergy E (canonical E T⁻¹) - E i)))
      = C / T ^ 2 := by
  rw [fisherInformation_smul, fisherInformation_canonical,
    hC.unique (hasDerivAt_meanEnergy_temperature E hT)]
  ring

/-- **The precision of a thermometer**: every estimate `est` of the temperature from `N`
independent systems whose mean is the temperature, for all temperatures near `T`, has the variance
`(ΔT/T)² ≥ 1/(N C)` with the heat capacity `C` of one system. -/
theorem inv_mul_heatCapacity_le_variance {T C : ℝ} (hT : T ≠ 0)
    (hC : HasDerivAt (fun τ => meanEnergy E (canonical E τ⁻¹)) C T) {N : ℕ}
    {est : (Fin N → ι) → ℝ}
    (hest : ∀ᶠ τ in 𝓝 T, ∑ x, (∏ k, canonical E τ⁻¹ (x k)) * est x = τ) :
    (N * C)⁻¹ ≤ outcomeVariance (fun x : Fin N → ι => ∏ k, canonical E T⁻¹ (x k)) est / T ^ 2 := by
  set dp : ι → ℝ := fun i =>
    -(T ^ 2)⁻¹ * (canonical E T⁻¹ i * (meanEnergy E (canonical E T⁻¹) - E i)) with hdp
  have h1 : IsFisherTangent (canonical E T⁻¹) dp :=
    isFisherTangent_of_hasDerivAt (p := fun τ => canonical E τ⁻¹)
      (.of_forall fun τ i => (canonical_pos E _ i).le) (.of_forall fun _ => sum_canonical E _)
      (hasDerivAt_canonical_temperature E hT)
  have hN := IsFisherTangent.pi fun _ : Fin N => h1
  have hd : ∑ x : Fin N → ι, est x
      * ∑ i, dp (x i) * ∏ k ∈ univ.erase i, canonical E T⁻¹ (x k) = 1 := by
    have h2 := HasDerivAt.fun_sum (u := univ) fun (x : Fin N → ι) _ =>
      (HasDerivAt.fun_finsetProd (u := univ) fun (k : Fin N) _ =>
        hasDerivAt_canonical_temperature E hT (x k)).mul_const (est x)
    refine Eq.trans (sum_congr rfl fun x _ => ?_)
      (h2.unique ((hasDerivAt_id T).congr_of_eventuallyEq hest))
    rw [mul_comm]
    exact congrArg (· * est x) (sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
  have h3 := hN.one_le_variance_mul hd
  rw [IsFisherTangent.fisherInformation_pi fun _ => h1, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hdp, fisherInformation_temperature E hT hC] at h3
  have hpos : 0 < (N : ℝ) * C := by
    have h4 := pos_of_mul_pos_right (one_pos.trans_le h3)
      (outcomeVariance_nonneg hN.nonneg est)
    rw [← mul_div_assoc] at h4
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero hT)).mp h4
  rw [inv_le_iff_one_le_mul₀ hpos]
  exact h3.trans_eq (by ring)

/-! ### The mean energy as the parameter -/

/-- The inverse temperature `b u` of the mean energy `u` has the derivative `-1/Var E`. -/
theorem hasDerivAt_inverseTemperature (hE : ∃ i j, E i ≠ E j) (β : ℝ) {b : ℝ → ℝ}
    (hb : ∀ᶠ u in 𝓝 (meanEnergy E (canonical E β)), meanEnergy E (canonical E (b u)) = u) :
    HasDerivAt b (-energyVariance E (canonical E β))⁻¹ (meanEnergy E (canonical E β)) := by
  have hU := hasStrictDerivAt_meanEnergy_canonical E β
  have hne : -energyVariance E (canonical E β) ≠ 0 :=
    neg_ne_zero.mpr (energyVariance_canonical_pos hE β).ne'
  refine (hU.to_localInverse hne).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [hb, (hU.hasStrictFDerivAt_equiv hne).eventually_right_inverse] with u h1 h2
  exact (strictAnti_meanEnergy_canonical hE).injective (h1.trans h2.symm)

/-- There is such a function `b`: the inverse temperature as a function of the mean energy. -/
theorem exists_inverseTemperature (hE : ∃ i j, E i ≠ E j) (β : ℝ) :
    ∃ b : ℝ → ℝ, ∀ᶠ u in 𝓝 (meanEnergy E (canonical E β)),
      meanEnergy E (canonical E (b u)) = u := by
  have hU := hasStrictDerivAt_meanEnergy_canonical E β
  have hne : -energyVariance E (canonical E β) ≠ 0 :=
    neg_ne_zero.mpr (energyVariance_canonical_pos hE β).ne'
  exact ⟨_, (hU.hasStrictFDerivAt_equiv hne).eventually_right_inverse⟩

/-- **The energy is the best estimate of the mean energy**: with the mean energy `u` as the
parameter, `Var E · I(u) = 1`. The energy of one system is an unbiased estimate of `u`, so it
reaches the bound of Cramér and Rao. -/
theorem energyVariance_mul_fisherInformation_energy (hE : ∃ i j, E i ≠ E j) (β : ℝ) {b : ℝ → ℝ}
    (hb : ∀ᶠ u in 𝓝 (meanEnergy E (canonical E β)), meanEnergy E (canonical E (b u)) = u) :
    b (meanEnergy E (canonical E β)) = β ∧
      ∃ dp : ι → ℝ,
        (∀ i, HasDerivAt (fun u => canonical E (b u) i) (dp i) (meanEnergy E (canonical E β))) ∧
        energyVariance E (canonical E β) * fisherInformation (canonical E β) dp = 1 := by
  have hbβ : b (meanEnergy E (canonical E β)) = β :=
    (strictAnti_meanEnergy_canonical hE).injective hb.self_of_nhds
  have hV := (energyVariance_canonical_pos hE β).ne'
  refine ⟨hbβ, fun i => (-energyVariance E (canonical E β))⁻¹
    * (canonical E β i * (meanEnergy E (canonical E β) - E i)), fun i => ?_, ?_⟩
  · have h1 := hasDerivAt_canonical E (b (meanEnergy E (canonical E β))) i
    have h2 := h1.comp _ (hasDerivAt_inverseTemperature E hE β hb)
    rw [hbβ] at h2
    exact h2.congr_deriv (mul_comm _ _)
  · rw [fisherInformation_smul, fisherInformation_canonical]
    field_simp

end PhysicsMath.StatisticalMechanics.InformationGeometry
