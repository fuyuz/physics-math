module

public import PhysicsMath.StatisticalMechanics.Canonical.Composite
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.RelativeEntropy

/-!
# The work needed to measure, to use the information and to erase it: classical systems

A system with the microstates `ι` and a memory with the microstates `κ` do not interact before and
after a process. The nonequilibrium free energy `F(p) = ⟨E⟩ - H(p) / β` of the two together is then
`F(p_S) + F(p_M) + I(S:M) / β`. In a process that starts uncorrelated with a heat bath in its
canonical distribution and permutes the microstates of the whole, the mean work is at least the
change of `F`. This gives lower bounds for the work of measurement, feedback and erasure.

## Physical assumptions
No postulate is added. A *process* is a permutation `Φ` of the microstates of system and bath: the
microscopic dynamics is deterministic and reversible (Liouville's theorem for finitely many
microstates). The bath is finite, starts in its canonical distribution independently of the system,
and does not interact with the system before and after the process.

The quantum version, which also treats a whole cycle, is
`QuantumMechanics/InformationThermodynamics/MeasurementErasure`.

## Main definitions
- `nonequilibriumFreeEnergy`: `⟨E⟩ - H(p) / β`
- `marginalFst`, `marginalSnd`, `mutualInformation`
- `processDistribution`, `processWork`

## Main results
- `nonequilibriumFreeEnergy_add`: `F(p) = F(p_S) + F(p_M) + I(S:M) / β`
- `freeEnergy_sub_le_processWork`: `W ≥ ΔF`
- `measurement_work_ge`, `feedback_work_ge`: the bounds for measurement and feedback; erasure is
  `freeEnergy_sub_le_processWork` for the memory alone

## References
- T. Sagawa, M. Ueda, *Minimal energy cost for thermodynamic information processing: measurement
  and information erasure*, Phys. Rev. Lett. **102**, 250602 (2009)
- J. M. R. Parrondo, J. M. Horowitz, T. Sagawa, *Thermodynamics of information*, Nature Physics
  **11**, 131 (2015)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.InformationThermodynamics

open Canonical FluctuationTheorems

variable {ι κ X B : Type*} [Fintype ι] [Fintype κ] [Fintype X] [Fintype B]

/-- The **nonequilibrium free energy** `F = ⟨E⟩ - H(p) / β` of the distribution `p`. -/
noncomputable def nonequilibriumFreeEnergy (E : X → ℝ) (β : ℝ) (p : X → ℝ) : ℝ :=
  meanEnergy E p - entropy p / β

/-! ### Two systems -/

/-- The distribution of the first system. -/
def marginalFst (p : ι × κ → ℝ) (i : ι) : ℝ := ∑ j, p (i, j)

/-- The distribution of the second system. -/
def marginalSnd (p : ι × κ → ℝ) (j : κ) : ℝ := ∑ i, p (i, j)

/-- The mutual information `H(S) + H(M) - H(SM)`. -/
noncomputable def mutualInformation (p : ι × κ → ℝ) : ℝ :=
  entropy (marginalFst p) + entropy (marginalSnd p) - entropy p

variable {p : ι × κ → ℝ}

/-- The marginal of the first system is a probability distribution. -/
theorem isDistribution_marginalFst (hp : IsDistribution p) : IsDistribution (marginalFst p) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hp.nonneg _,
    (Fintype.sum_prod_type p).symm.trans hp.sum_eq_one⟩

/-- The marginal of the second system is a probability distribution. -/
theorem isDistribution_marginalSnd (hp : IsDistribution p) : IsDistribution (marginalSnd p) :=
  ⟨fun _ => Finset.sum_nonneg fun _ _ => hp.nonneg _,
    (Fintype.sum_prod_type_right p).symm.trans hp.sum_eq_one⟩

private theorem eq_zero_of_marginal (hp : IsDistribution p) (z : ι × κ)
    (h : marginalFst p z.1 * marginalSnd p z.2 = 0) : p z = 0 := by
  obtain ⟨i, j⟩ := z
  rcases mul_eq_zero.mp h with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hp.nonneg _).mp h j (Finset.mem_univ _)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hp.nonneg _).mp h i (Finset.mem_univ _)

/-- The mutual information is the relative entropy to the product of the marginals. -/
theorem mutualInformation_eq_relEntropy (hp : IsDistribution p) :
    mutualInformation p
      = relEntropy p fun z => marginalFst p z.1 * marginalSnd p z.2 := by
  have h : ∀ z : ι × κ, p z * log (p z / (marginalFst p z.1 * marginalSnd p z.2))
      = -negMulLog (p z) - p z * log (marginalFst p z.1) - p z * log (marginalSnd p z.2) :=
    fun z => by
      rcases eq_or_ne (p z) 0 with hz | hz
      · simp [hz]
      have hm : marginalFst p z.1 * marginalSnd p z.2 ≠ 0 :=
        fun h => hz (eq_zero_of_marginal hp z h)
      rw [log_div hz hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), negMulLog]
      ring
  have h1 : ∑ z : ι × κ, p z * log (marginalFst p z.1) = -entropy (marginalFst p) := by
    rw [Fintype.sum_prod_type, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have hi : ∑ j, p (i, j) = marginalFst p i := rfl
    rw [← Finset.sum_mul, hi, negMulLog, neg_mul, neg_neg]
  have h2 : ∑ z : ι × κ, p z * log (marginalSnd p z.2) = -entropy (marginalSnd p) := by
    rw [Fintype.sum_prod_type_right, entropy, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    have hj : ∑ i, p (i, j) = marginalSnd p j := rfl
    rw [← Finset.sum_mul, hj, negMulLog, neg_mul, neg_neg]
  simp only [relEntropy, h, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h1, h2,
    mutualInformation, entropy]
  ring

/-- **The mutual information is nonnegative** (subadditivity of the Shannon entropy). -/
theorem mutualInformation_nonneg (hp : IsDistribution p) : 0 ≤ mutualInformation p := by
  rw [mutualInformation_eq_relEntropy hp]
  refine relEntropy_nonneg hp ⟨fun z => mul_nonneg ((isDistribution_marginalFst hp).nonneg _)
    ((isDistribution_marginalSnd hp).nonneg _), ?_⟩ (eq_zero_of_marginal hp)
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, (isDistribution_marginalSnd hp).sum_eq_one, mul_one,
    (isDistribution_marginalFst hp).sum_eq_one]

/-- A product distribution carries no mutual information. -/
theorem mutualInformation_productDistribution {a : ι → ℝ} {b : κ → ℝ} (ha : IsDistribution a)
    (hb : IsDistribution b) :
    marginalFst (productDistribution a b) = a ∧ marginalSnd (productDistribution a b) = b ∧
      mutualInformation (productDistribution a b) = 0 := by
  have h1 : marginalFst (productDistribution a b) = a := funext fun i => by
    simp only [marginalFst, productDistribution, ← Finset.mul_sum, hb.sum_eq_one, mul_one]
  have h2 : marginalSnd (productDistribution a b) = b := funext fun j => by
    simp only [marginalSnd, productDistribution, ← Finset.sum_mul, ha.sum_eq_one, one_mul]
  refine ⟨h1, h2, ?_⟩
  rw [mutualInformation, h1, h2, entropy_productDistribution ha hb, sub_self]

/-- **The free energy of two systems that do not interact**:
`F(p) = F(p_S) + F(p_M) + I(S:M) / β`. -/
theorem nonequilibriumFreeEnergy_add (E₁ : ι → ℝ) (E₂ : κ → ℝ) (β : ℝ) (p : ι × κ → ℝ) :
    nonequilibriumFreeEnergy (jointEnergy E₁ E₂) β p
      = nonequilibriumFreeEnergy E₁ β (marginalFst p)
        + nonequilibriumFreeEnergy E₂ β (marginalSnd p) + mutualInformation p / β := by
  have h : meanEnergy (jointEnergy E₁ E₂) p
      = meanEnergy E₁ (marginalFst p) + meanEnergy E₂ (marginalSnd p) := by
    simp only [meanEnergy, jointEnergy, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [marginalFst, Finset.sum_mul]
    · rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun j _ => by rw [marginalSnd, Finset.sum_mul]
  rw [nonequilibriumFreeEnergy, nonequilibriumFreeEnergy, nonequilibriumFreeEnergy, h,
    mutualInformation]
  ring

/-! ### A process with a heat bath -/

variable (E E' : X → ℝ) (EB : B → ℝ) (β : ℝ) (q : X → ℝ) (Φ : Equiv.Perm (X × B))

/-- The joint distribution of system and bath after the process: the distribution `q ⊗ canonical`
carried along by the permutation `Φ` of the microstates. -/
noncomputable def processDistribution (z : X × B) : ℝ :=
  productDistribution q (canonical EB β) (Φ.symm z)

/-- The mean work of the process: the change of the mean energy of system and bath. -/
noncomputable def processWork : ℝ :=
  meanEnergy (jointEnergy E' EB) (processDistribution EB β q Φ)
    - meanEnergy (jointEnergy E EB) (productDistribution q (canonical EB β))

variable [Nonempty B] {q}

/-- The joint distribution after the process is a probability distribution. -/
theorem isDistribution_processDistribution (hq : IsDistribution q) :
    IsDistribution (processDistribution EB β q Φ) := by
  have h := isDistribution_productDistribution hq (isDistribution_canonical EB β)
  exact ⟨fun z => h.nonneg _, (Φ.symm.sum_comp _).trans h.sum_eq_one⟩

/-- **Second law** for a process with a bath, from any initial distribution: `W ≥ ΔF`, where the
final distribution of the system is the marginal. -/
theorem freeEnergy_sub_le_processWork (hβ : 0 < β) (hq : IsDistribution q) :
    nonequilibriumFreeEnergy E' β (marginalFst (processDistribution EB β q Φ))
        - nonequilibriumFreeEnergy E β q
      ≤ processWork E E' EB β q Φ := by
  set r := processDistribution EB β q Φ with hr
  have hrd : IsDistribution r := isDistribution_processDistribution EB β Φ hq
  have hg := isDistribution_canonical EB β
  have hS : entropy r = entropy q + entropy (canonical EB β) := by
    rw [← entropy_productDistribution hq hg, entropy, entropy, hr]
    exact Φ.symm.sum_comp fun z => negMulLog (productDistribution q (canonical EB β) z)
  have hsub := mutualInformation_nonneg hrd
  rw [mutualInformation] at hsub
  have hbath : entropy (marginalSnd r)
      ≤ β * meanEnergy EB (marginalSnd r) + log (partitionFunction EB β) := by
    rw [← neg_sum_mul_log_canonical EB β (isDistribution_marginalSnd hrd)]
    exact entropy_le_neg_sum_mul_log (isDistribution_marginalSnd hrd) hg (canonical_pos EB β)
  have hG := entropy_canonical EB β
  have h1 : meanEnergy (jointEnergy E' EB) r
      = meanEnergy E' (marginalFst r) + meanEnergy EB (marginalSnd r) := by
    simp only [meanEnergy, jointEnergy, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [marginalFst, Finset.sum_mul]
    · rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun j _ => by rw [marginalSnd, Finset.sum_mul]
  have h2 := meanEnergy_productDistribution (E := E) (E' := EB) hq hg
  have key : entropy q - entropy (marginalFst r)
      ≤ β * (meanEnergy EB (marginalSnd r) - meanEnergy EB (canonical EB β)) := by
    rw [mul_sub]
    linarith
  have key' : (entropy q - entropy (marginalFst r)) / β
      ≤ meanEnergy EB (marginalSnd r) - meanEnergy EB (canonical EB β) := by
    rw [div_le_iff₀ hβ, mul_comm]
    exact key
  rw [sub_div] at key'
  rw [processWork, ← hr, h1, h2, nonequilibriumFreeEnergy, nonequilibriumFreeEnergy]
  linarith

/-! ### Measurement and feedback -/

variable (ES ES' : ι → ℝ) (EM EM' : κ → ℝ)

/-- **The work of a measurement**, a process that starts with system and memory independent:
`W ≥ ΔF_S + ΔF_M + I / β`, where `I` is the mutual information that it creates. -/
theorem measurement_work_ge (hβ : 0 < β) {pS : ι → ℝ} {pM : κ → ℝ} (hS : IsDistribution pS)
    (hM : IsDistribution pM) (Φ : Equiv.Perm ((ι × κ) × B)) :
    let r := marginalFst (processDistribution EB β (productDistribution pS pM) Φ)
    (nonequilibriumFreeEnergy ES' β (marginalFst r) - nonequilibriumFreeEnergy ES β pS)
      + (nonequilibriumFreeEnergy EM' β (marginalSnd r) - nonequilibriumFreeEnergy EM β pM)
      + mutualInformation r / β
      ≤ processWork (jointEnergy ES EM) (jointEnergy ES' EM') EB β
          (productDistribution pS pM) Φ := by
  intro r
  have h := freeEnergy_sub_le_processWork (jointEnergy ES EM) (jointEnergy ES' EM') EB β Φ
    hβ (isDistribution_productDistribution hS hM)
  obtain ⟨h1, h2, h3⟩ := mutualInformation_productDistribution hS hM
  rw [nonequilibriumFreeEnergy_add, nonequilibriumFreeEnergy_add, h1, h2, h3, zero_div,
    add_zero] at h
  change _ ≤ _ at h ⊢
  linarith

/-- **The work of feedback**, a process that leaves the distribution of the memory unchanged:
`W ≥ ΔF_S - (I - I') / β`, where `I` and `I'` are the mutual information before and after. -/
theorem feedback_work_ge (hβ : 0 < β) {p : ι × κ → ℝ} (hp : IsDistribution p)
    (Φ : Equiv.Perm ((ι × κ) × B))
    (hM : marginalSnd (marginalFst (processDistribution EB β p Φ)) = marginalSnd p) :
    let r := marginalFst (processDistribution EB β p Φ)
    (nonequilibriumFreeEnergy ES' β (marginalFst r)
        - nonequilibriumFreeEnergy ES β (marginalFst p))
      - (mutualInformation p - mutualInformation r) / β
      ≤ processWork (jointEnergy ES EM) (jointEnergy ES' EM) EB β p Φ := by
  intro r
  have h := freeEnergy_sub_le_processWork (jointEnergy ES EM) (jointEnergy ES' EM) EB β Φ
    hβ hp
  rw [nonequilibriumFreeEnergy_add, nonequilibriumFreeEnergy_add, hM] at h
  rw [sub_div]
  change _ ≤ _ at h ⊢
  linarith

end PhysicsMath.StatisticalMechanics.InformationThermodynamics
