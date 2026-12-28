module

public import PhysicsMath.CondensedMatter.Superconductivity.BCS.Diagonalization
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.GapEquation

/-!
# The thermodynamics of the mean-field Hamiltonian

The partition function of `H_Δ` factorizes over the pairs, and the free energy of its Gibbs state
is

`F(Δ) = |Δ|²/G + ∑ (ξ_k - 2T log (2 cosh (E_k/2T)))`,

the function `bcsFreeEnergy` of `GapEquation.lean`. By `MeanField.lean` it is an upper bound for
the free energy of the pairing Hamiltonian. In the Gibbs state of `H_Δ`
`⟨b_k⟩ = Δ tanh (E_k/2T) / 2E_k`, so the **self-consistency condition** `Δ = G ⟨B⟩` holds exactly
if `Δ = 0` or the gap equation holds: these are the stationary points of `F`.

## Physical assumptions
Those of `MeanField.lean`; `k_B = 1`.

## Main results
- `sum_exp_levelEnergy`: the partition function
- `thermalFreeEnergy_meanField`
- `thermalFreeEnergy_pairing_le_bcsFreeEnergy`
- `thermalExpectation_pairOp`, `eq_mul_thermalExpectation_iff`

## References
- J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, Phys. Rev. **108**
  (1957) 1175
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
-/

@[expose] public section

open Matrix Complex Real PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {n : ℕ} {ξ : Fin n → ℝ} {G T β : ℝ} {Δ : ℂ}

/-! ### The partition function -/

/-- The sum over the occupied sets of a product of weights of the states factorizes. -/
private theorem sum_prod_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    ∑ S : Finset ι, ∏ i ∈ S, w i = ∏ i, (1 + w i) := by
  rw [Finset.prod_one_add, Finset.powerset_univ]

/-- The sum over the occupied sets that contain `m`. -/
private theorem sum_prod_weights_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (m : ι)
    (hm : 1 + w m ≠ 0) :
    ∑ S : Finset ι, (if m ∈ S then ∏ i ∈ S, w i else 0)
      = w m / (1 + w m) * ∏ i, (1 + w i) := by
  have hsplit : ∀ S : Finset ι, (if m ∈ S then ∏ i ∈ S, w i else 0)
      = ∏ i ∈ S, w i - ∏ i ∈ S, Function.update w m 0 i := by
    intro S
    split_ifs with h
    · rw [Finset.prod_eq_zero h (Function.update_self m 0 w), sub_zero]
    · rw [eq_comm, sub_eq_zero]
      exact Finset.prod_congr rfl fun i hi =>
        (Function.update_of_ne (fun he : i = m => h (he ▸ hi)) _ _).symm
  have h0 : (1 + w m) * ∏ i, (1 + Function.update w m 0 i) = ∏ i, (1 + w i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase (f := fun i => 1 + w i) _ (Finset.mem_univ m),
      Function.update_self, add_zero, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, sum_prod_weights, sum_prod_weights, ← h0]
  field_simp
  ring

/-- The Boltzmann factor of a quasiparticle in the state `m`. -/
private noncomputable def quasiWeight (ξ : Fin n → ℝ) (Δ : ℂ) (β : ℝ) (m : Fin (n * 2)) : ℝ :=
  Real.exp (-β * quasiEnergy (ξ (finProdFinEquiv.symm m).1) Δ)

private theorem quasiWeight_mode (k : Fin n) (σ : Fin 2) :
    quasiWeight ξ Δ β (mode k σ) = Real.exp (-β * quasiEnergy (ξ k) Δ) := by
  rw [quasiWeight, mode, Equiv.symm_apply_apply]

private theorem exp_levelEnergy (S : Finset (Fin (n * 2))) :
    Real.exp (-β * levelEnergy ξ G Δ S)
      = Real.exp (-β * levelEnergy ξ G Δ ∅) * ∏ m ∈ S, quasiWeight ξ Δ β m := by
  have h : ∑ k, quasiEnergy (ξ k) Δ * pairNumber S k
      = ∑ m ∈ S, quasiEnergy (ξ (finProdFinEquiv.symm m).1) Δ := by
    rw [← Finset.sum_ite_mem_eq S, sum_modes]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pairNumber, mode, Equiv.symm_apply_apply]
    by_cases h0 : finProdFinEquiv (k, 0) ∈ S <;> by_cases h1 : finProdFinEquiv (k, 1) ∈ S <;>
      simp [h0, h1, mul_add]
  have h0 : levelEnergy ξ G Δ S = levelEnergy ξ G Δ ∅ + ∑ k, quasiEnergy (ξ k) Δ
      * pairNumber S k := by
    rw [levelEnergy_empty, levelEnergy, add_assoc, ← Finset.sum_add_distrib]
  unfold quasiWeight
  rw [← Real.exp_sum, ← Real.exp_add, h0, h, mul_add, Finset.mul_sum]

private theorem sum_exp_levelEnergy_eq (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (β : ℝ) :
    ∑ S, Real.exp (-β * levelEnergy ξ G Δ S)
      = Real.exp (-β * levelEnergy ξ G Δ ∅) * ∏ m, (1 + quasiWeight ξ Δ β m) := by
  rw [← sum_prod_weights, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => exp_levelEnergy S

/-- **The partition function** of the mean-field Hamiltonian. -/
theorem sum_exp_levelEnergy (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (β : ℝ) :
    ∑ S, Real.exp (-β * levelEnergy ξ G Δ S)
      = Real.exp (-β * (‖Δ‖ ^ 2 / G + ∑ k, (ξ k - quasiEnergy (ξ k) Δ)))
        * ∏ k, (1 + Real.exp (-β * quasiEnergy (ξ k) Δ)) ^ 2 := by
  rw [sum_exp_levelEnergy_eq, levelEnergy_empty, ← finProdFinEquiv.prod_comp,
    Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have h : ∀ σ, quasiWeight ξ Δ β (finProdFinEquiv (k, σ))
      = Real.exp (-β * quasiEnergy (ξ k) Δ) := quasiWeight_mode k
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The free energy -/

/-- **The free energy of the mean-field Hamiltonian** is `bcsFreeEnergy`. -/
theorem thermalFreeEnergy_meanField (hT : T ≠ 0) (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    thermalFreeEnergy (meanFieldHamiltonian ξ G Δ) (isHermitian_meanFieldHamiltonian ξ G Δ)
      (1 / T) = bcsFreeEnergy ξ G T (‖Δ‖ ^ 2) := by
  rw [thermalFreeEnergy_conj_diagonal (bogoliubovUnitary_mem_unitary ξ Δ) _
    (meanFieldHamiltonian_eq_conj_diagonal ξ G Δ) (one_div_ne_zero hT), sum_exp_levelEnergy,
    bcsFreeEnergy_eq T ξ G (sq_nonneg _)]
  have hpos : ∀ k, 0 < 1 + Real.exp (-(1 / T) * quasiEnergy (ξ k) Δ) := fun k => by positivity
  have hlog : ∀ k, Real.log (2 * Real.cosh (√(ξ k ^ 2 + ‖Δ‖ ^ 2) / (2 * T)))
      = quasiEnergy (ξ k) Δ / (2 * T)
        + Real.log (1 + Real.exp (-(1 / T) * quasiEnergy (ξ k) Δ)) := by
    intro k
    have h : 2 * Real.cosh (quasiEnergy (ξ k) Δ / (2 * T))
        = Real.exp (quasiEnergy (ξ k) Δ / (2 * T))
          * (1 + Real.exp (-(1 / T) * quasiEnergy (ξ k) Δ)) := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, mul_div_cancel₀ _ two_ne_zero]
      congr 2
      field_simp
      ring
    have hq : √(ξ k ^ 2 + ‖Δ‖ ^ 2) = quasiEnergy (ξ k) Δ := by rw [quasiEnergy]
    rw [hq, h, Real.log_mul (Real.exp_pos _).ne' (hpos k).ne', Real.log_exp]
  have hprod : (∏ k, (1 + Real.exp (-(1 / T) * quasiEnergy (ξ k) Δ)) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hpos k).ne'
  rw [Real.log_mul (Real.exp_pos _).ne' hprod, Real.log_exp,
    Real.log_prod fun k _ => pow_ne_zero _ (hpos k).ne']
  simp only [Real.log_pow, hlog, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add,
    ← Finset.mul_sum, ← Finset.sum_div, Nat.cast_ofNat]
  field_simp
  ring

/-- **The mean-field free energy is an upper bound** for the free energy of the pairing
Hamiltonian, for every value of `|Δ|²`. -/
theorem thermalFreeEnergy_pairing_le_bcsFreeEnergy (hG : 0 < G) (hT : 0 < T) (ξ : Fin n → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    thermalFreeEnergy (pairingHamiltonian ξ G) (isHermitian_pairingHamiltonian ξ G) (1 / T)
      ≤ bcsFreeEnergy ξ G T x := by
  refine (thermalFreeEnergy_pairing_le_meanField hG (one_div_pos.2 hT) ξ (√x : ℝ)).trans_eq ?_
  rw [thermalFreeEnergy_meanField hT.ne', norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hx]

/-! ### The pair amplitude -/

private theorem pairOp_apply_self (k : Fin n) (S : Finset (Fin (n * 2))) : pairOp k S S = 0 := by
  have h := congrFun (congrFun (phaseRotation_conj_pairOp (n := n) (π / 2) k) S) S
  rw [star_phaseRotation, phaseRotation, phaseRotation, mul_diagonal, diagonal_mul,
    mul_right_comm, ← Complex.exp_add, Matrix.smul_apply, smul_eq_mul] at h
  have h1 : ((π / 2 * S.card : ℝ) : ℂ) * I + ((-(π / 2) * S.card : ℝ) : ℂ) * I = 0 := by
    push_cast
    ring
  have h2 : -(2 * ((π / 2 : ℝ) : ℂ) * I) = -(π * I) := by
    push_cast
    ring
  rw [h1, h2, Complex.exp_zero, one_mul, Complex.exp_neg, exp_pi_mul_I, inv_neg_one, neg_one_mul,
    eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

/-- The diagonal elements of `U* b U`. -/
private theorem conj_pairOp_apply_self (ξ : Fin n → ℝ) (Δ : ℂ) (k : Fin n)
    (S : Finset (Fin (n * 2))) :
    (star (bogoliubovUnitary ξ Δ) * pairOp k * bogoliubovUnitary ξ Δ) S S
      = uCoeff (ξ k) Δ * vCoeff (ξ k) Δ * (1 - pairNumber S k) := by
  set u := uCoeff (ξ k) Δ with hu
  set v := vCoeff (ξ k) Δ with hv
  set X : FockOp n := ((u : ℂ) ^ 2) • pairOp k - (v ^ 2) • star (pairOp k)
    + ((u : ℂ) * v) • (pairOp k * star (pairOp k) - star (pairOp k) * pairOp k) with hX
  have h : star (bogoliubovUnitary ξ Δ) * pairOp k * bogoliubovUnitary ξ Δ = X := by
    obtain ⟨R, hR, hcomm⟩ := exists_bogoliubovUnitary_eq_mul ξ Δ k
    have hXR : Commute X R := by
      refine hcomm _ fun j hj => ?_
      have hb := commute_pairOp_pairUnitary hj.symm ξ Δ
      exact ((hb.1.smul_left _).sub_left (hb.2.smul_left _)).add_left
        (((hb.1.mul_left hb.2).sub_left (hb.2.mul_left hb.1)).smul_left _)
    have hrot : pairOp k * pairUnitary ξ Δ k = pairUnitary ξ Δ k * X :=
      mul_pairRotation_self (pairOp_mul_self k) (pairOp_mul_star_mul k)
        (uCoeff_sq_add_normSq_vCoeff _ _)
    have hU : pairOp k * bogoliubovUnitary ξ Δ = bogoliubovUnitary ξ Δ * X := by
      rw [hR, ← mul_assoc, hrot, mul_assoc, hXR.eq, ← mul_assoc]
    rw [mul_assoc, hU, ← mul_assoc,
      Unitary.star_mul_self_of_mem (bogoliubovUnitary_mem_unitary ξ Δ), one_mul]
  have hn : pairOp k * star (pairOp k) - star (pairOp k) * pairOp k = 1 - occupation k := by
    rw [← neg_sub, star_pairOp_commutator, neg_sub]
  rw [h, hX, hn, occupation_eq_diagonal]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    pairOp_apply_self, star_apply, star_zero, mul_zero, sub_zero, zero_add, one_apply_eq,
    diagonal_apply_eq]

/-- The mean number of quasiparticles of a pair gives `⟨1 - n↑ - n↓⟩ = tanh (βE/2)`. -/
private theorem sum_exp_levelEnergy_mul_pairNumber (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (β : ℝ)
    (k : Fin n) :
    ∑ S, Real.exp (-β * levelEnergy ξ G Δ S) * (1 - pairNumber S k)
      = Real.tanh (β * quasiEnergy (ξ k) Δ / 2) * ∑ S, Real.exp (-β * levelEnergy ξ G Δ S) := by
  set x := Real.exp (-β * quasiEnergy (ξ k) Δ) with hx
  have hx0 : 0 < 1 + x := by positivity
  have hmem : ∀ σ, ∑ S, Real.exp (-β * levelEnergy ξ G Δ S)
        * (if mode k σ ∈ S then 1 else 0)
      = x / (1 + x) * ∑ S, Real.exp (-β * levelEnergy ξ G Δ S) := by
    intro σ
    have hw : quasiWeight ξ Δ β (mode k σ) = x := quasiWeight_mode k σ
    have h := sum_prod_weights_mem (quasiWeight ξ Δ β) (mode k σ) (hw ▸ hx0.ne')
    rw [hw] at h
    rw [sum_exp_levelEnergy_eq, mul_left_comm, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [exp_levelEnergy, mul_ite, mul_ite, mul_one, mul_zero, mul_zero]
  have htanh : Real.tanh (β * quasiEnergy (ξ k) Δ / 2) = 1 - (x / (1 + x) + x / (1 + x)) := by
    have h : x = (Real.exp (β * quasiEnergy (ξ k) Δ / 2))⁻¹
        * (Real.exp (β * quasiEnergy (ξ k) Δ / 2))⁻¹ := by
      rw [hx, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    have := Real.exp_pos (β * quasiEnergy (ξ k) Δ / 2)
    rw [Real.tanh_eq, Real.exp_neg, h]
    field_simp
    ring
  simp only [pairNumber, mul_sub, mul_add, mul_one, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hmem, htanh]
  ring

/-- **The pair amplitude** `⟨b_k⟩ = (Δ/2) tanh (E_k/2T) / E_k`. -/
theorem thermalExpectation_pairOp (T : ℝ) (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) (k : Fin n) :
    thermalExpectation (meanFieldHamiltonian ξ G Δ) (isHermitian_meanFieldHamiltonian ξ G Δ)
      (1 / T) (pairOp k) = Δ / 2 * pairKernel T (quasiEnergy (ξ k) Δ) := by
  have hZ : (0 : ℝ) < ∑ S, Real.exp (-(1 / T) * levelEnergy ξ G Δ S) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have huv : (uCoeff (ξ k) Δ : ℂ) * vCoeff (ξ k) Δ * Real.tanh (1 / T * quasiEnergy (ξ k) Δ / 2)
      = Δ / 2 * pairKernel T (quasiEnergy (ξ k) Δ) := by
    have h : 1 / T * quasiEnergy (ξ k) Δ / 2 = quasiEnergy (ξ k) Δ / (2 * T) := by ring
    have h2 := two_mul_quasiEnergy_mul_uv (ξ k) Δ
    rw [h, ← mul_pairKernel, ofReal_mul]
    linear_combination (pairKernel T (quasiEnergy (ξ k) Δ) / 2 : ℂ) * h2
  have hnum : ∑ S, (Real.exp (-(1 / T) * levelEnergy ξ G Δ S) : ℂ)
        * (star (bogoliubovUnitary ξ Δ) * pairOp k * bogoliubovUnitary ξ Δ) S S
      = Δ / 2 * pairKernel T (quasiEnergy (ξ k) Δ)
        * ∑ S, (Real.exp (-(1 / T) * levelEnergy ξ G Δ S) : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ))
      (sum_exp_levelEnergy_mul_pairNumber ξ G Δ (1 / T) k)
    simp only [ofReal_sum, ofReal_mul, ofReal_sub, ofReal_one] at h
    have h' : ∑ S, (Real.exp (-(1 / T) * levelEnergy ξ G Δ S) : ℂ)
          * (star (bogoliubovUnitary ξ Δ) * pairOp k * bogoliubovUnitary ξ Δ) S S
        = (uCoeff (ξ k) Δ : ℂ) * vCoeff (ξ k) Δ
          * ∑ S, (Real.exp (-(1 / T) * levelEnergy ξ G Δ S) : ℂ) * (1 - (pairNumber S k : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [conj_pairOp_apply_self]
      ring
    rw [h', h, ← huv]
    ring
  rw [thermalExpectation_conj_diagonal (bogoliubovUnitary_mem_unitary ξ Δ) _
    (meanFieldHamiltonian_eq_conj_diagonal ξ G Δ), hnum, mul_div_cancel_right₀]
  rw [← ofReal_sum]
  exact ofReal_ne_zero.2 hZ.ne'

/-- `⟨B⟩ = (Δ/2) ∑ tanh (E_k/2T) / E_k`. -/
theorem thermalExpectation_totalPairOp (T : ℝ) (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    thermalExpectation (meanFieldHamiltonian ξ G Δ) (isHermitian_meanFieldHamiltonian ξ G Δ)
      (1 / T) (totalPairOp n) = Δ / 2 * pairSum ξ T (‖Δ‖ ^ 2) := by
  have hsum : thermalExpectation (meanFieldHamiltonian ξ G Δ)
        (isHermitian_meanFieldHamiltonian ξ G Δ) (1 / T) (totalPairOp n)
      = ∑ k, thermalExpectation (meanFieldHamiltonian ξ G Δ)
          (isHermitian_meanFieldHamiltonian ξ G Δ) (1 / T) (pairOp k) := by
    simp only [thermalExpectation, totalPairOp, map_sum, Finset.mul_sum,
      PhysicsMath.QuantumMechanics.MixedStates.tr_sum]
  rw [hsum, pairSum, ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => thermalExpectation_pairOp T ξ G Δ k

/-- **Self-consistency**: `Δ = G ⟨B⟩` in the Gibbs state of `H_Δ` holds exactly if `Δ = 0` or the
gap equation holds. -/
theorem eq_mul_thermalExpectation_iff (T : ℝ) (ξ : Fin n → ℝ) (G : ℝ) (Δ : ℂ) :
    Δ = G * thermalExpectation (meanFieldHamiltonian ξ G Δ)
        (isHermitian_meanFieldHamiltonian ξ G Δ) (1 / T) (totalPairOp n)
      ↔ Δ = 0 ∨ G / 2 * pairSum ξ T (‖Δ‖ ^ 2) = 1 := by
  have h : (G : ℂ) * (Δ / 2 * pairSum ξ T (‖Δ‖ ^ 2))
      = Δ * ((G / 2 * pairSum ξ T (‖Δ‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [thermalExpectation_totalPairOp T, h, eq_comm, ← sub_eq_zero]
  have h2 : ∀ a : ℂ, Δ * a - Δ = Δ * (a - 1) := fun a => by ring
  rw [h2, mul_eq_zero, sub_eq_zero, ofReal_eq_one]

end PhysicsMath.CondensedMatter.Superconductivity.BCS
