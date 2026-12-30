module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.FermiIntegrals
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Basic
public import PhysicsMath.StatisticalMechanics.QuantumTransport.CountingStatistics

/-!
# The exact fluctuation relation for the transferred charge

Two leads, the modes `M` on the right and the others on the left, start in equilibrium at the same
inverse temperature `β` with the chemical potentials `μ_L`, `μ_R`. They are coupled by a
one-particle evolution `u` that conserves the one-particle energies `ε`. The number `Q` of
fermions that goes from the left to the right in a finite time then satisfies exactly

* `⟨e^{-βVQ}⟩ = 1` with `V = μ_L - μ_R`, hence `V ⟨Q⟩ ≥ 0`;
* if `u` is symmetric (reversibility), `P(Q) = e^{βVQ} P(-Q)`, that is
  `χ(z) = χ(e^{-βV} / z)` for the characteristic function;
* and therefore `d⟨Q⟩/dV = (β/2) ⟨Q²⟩` at `V = 0`: the conductance from the noise.

The probabilities of the initial and final configurations, `pathWeight`, are those of the Born
rule for two successive measurements (`CountingStatistics`). Since the initial state is not
a canonical state of one temperature and chemical potential, the fluctuation theorems of
`FluctuationTheorems` do not apply directly; the argument is the same.

## Physical assumptions
Those of `CountingStatistics`; the initial state is the product of the grand canonical states of
the two leads (`twoLeadFilling`), the evolution conserves the energy `∑ ε_k n_k` of the uncoupled
leads at the two times of measurement (`[u, diag ε] = 0`), and `uᵀ = u` for reversibility.

Not covered: unequal temperatures; magnetic fields, for which reversibility relates `u` to the
evolution in the reversed field; an energy of the coupling that does not vanish at the two times.

## Main definitions
- `twoLeadFilling ε M β μ_L μ_R`, `transferredNumber M`

## Main results
- `sum_pathWeight_mul_exp_neg`: `⟨e^{-βVQ}⟩ = 1`
- `mul_meanTransfer_nonneg`: `V ⟨Q⟩ ≥ 0`
- `jointProbability_fluctuation`: `P(Q) = e^{βVQ} P(-Q)`
- `countingDeterminant_symmetry`: `χ(z) = χ(e^{-βV} / z)`
- `hasDerivAt_meanTransfer`: `d⟨Q⟩/dV = (β/2) ⟨Q²⟩` at `V = 0`

## References
- L. S. Levitov, H. Lee, G. B. Lesovik, *Electron counting statistics and coherent states of
  electric current*, J. Math. Phys. **37**, 4845 (1996)
-/

@[expose] public section

open Matrix Finset Real PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {u : Matrix ι ι ℂ} {M : Finset ι} {ε : ι → ℝ}
  {β μL μR : ℝ}

/-- The occupations of two leads in equilibrium: Fermi's function with the chemical potential
`μ_R` on the modes `M` and `μ_L` on the others. -/
noncomputable def twoLeadFilling (ε : ι → ℝ) (M : Finset ι) (β μL μR : ℝ) (i : ι) : ℝ :=
  fermi (β * (ε i - if i ∈ M then μR else μL))

/-- The number of fermions that went into the modes `M` between the initial configuration `x.1`
and the final one `x.2`. -/
def transferredNumber (M : Finset ι) (x : Finset ι × Finset ι) : ℤ :=
  (x.2 ∩ M).card - (x.1 ∩ M).card

omit [Fintype ι] in
theorem transferredNumber_swap (M : Finset ι) (x : Finset ι × Finset ι) :
    transferredNumber M x.swap = -transferredNumber M x := by
  rw [transferredNumber, transferredNumber, Prod.fst_swap, Prod.snd_swap, neg_sub]

omit [Fintype ι] in
private theorem twoLeadFilling_nonneg (i : ι) : 0 ≤ twoLeadFilling ε M β μL μR i :=
  (fermi_pos _).le

omit [Fintype ι] in
private theorem twoLeadFilling_le_one (i : ι) : twoLeadFilling ε M β μL μR i ≤ 1 :=
  fermi_le_one _

/-- The weight of a configuration is Boltzmann's factor of its energy and particle numbers. -/
private theorem coinWeight_twoLeadFilling (S : Finset ι) :
    coinWeight (twoLeadFilling ε M β μL μR) S
      = (∏ i, (1 - twoLeadFilling ε M β μL μR i))
        * exp (-β * (∑ i ∈ S, ε i) + β * μL * S.card - β * (μL - μR) * (S ∩ M).card) := by
  set p := twoLeadFilling ε M β μL μR with hp
  have hratio : ∀ i, p i = (1 - p i) * exp (-(β * (ε i - if i ∈ M then μR else μL))) := by
    intro i
    have h : ∀ y : ℝ, fermi y = (1 - fermi y) * exp (-y) := fun y => by
      have hy : exp y + 1 ≠ 0 := by positivity
      rw [fermi, exp_neg]
      field_simp
      ring
    exact h _
  have hsum : ∑ i ∈ S, -(β * (ε i - if i ∈ M then μR else μL))
      = -β * (∑ i ∈ S, ε i) + β * μL * S.card - β * (μL - μR) * (S ∩ M).card := by
    have h : ∀ i, -(β * (ε i - if i ∈ M then μR else μL))
        = -β * ε i + β * μL - if i ∈ M then β * (μL - μR) else 0 := by
      intro i
      split_ifs <;> ring
    simp only [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      sum_ite_mem]
    ring
  rw [coinWeight, ← hsum, exp_sum, ← prod_mul_prod_compl S fun i => 1 - p i, mul_right_comm,
    ← prod_mul_distrib, prod_congr rfl fun i _ => hratio i]

/-- The evolution of many fermions conserves their number and their energy. -/
private theorem energy_conserved (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    {S T : Finset ι} (h : exteriorMatrix u T S ≠ 0) :
    T.card = S.card ∧ ∑ i ∈ T, ε i = ∑ i ∈ S, ε i := by
  have hcard : S.card = T.card := by
    by_contra hc
    exact h (exteriorMatrix_apply_of_card_ne u hc)
  refine ⟨hcard.symm, ?_⟩
  set d : ι → ℂ := fun i => (exp (ε i) : ℂ) with hd
  have hud : u * diagonal d = diagonal d * u := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    have h' := congrFun (congrFun hu.eq i) j
    rw [mul_diagonal, diagonal_mul] at h'
    by_cases hij : u i j = 0
    · rw [hij, zero_mul, mul_zero]
    · have he : ε j = ε i := by
        rw [mul_comm] at h'
        exact_mod_cast mul_right_cancel₀ hij h'
      rw [hd]
      dsimp only
      rw [he, mul_comm]
  have hG := congrArg exteriorMatrix hud
  rw [exteriorMatrix_mul, exteriorMatrix_mul, exteriorMatrix_diagonal] at hG
  have h' := congrFun (congrFun hG T) S
  rw [mul_diagonal, diagonal_mul, mul_comm] at h'
  have he : ∏ i ∈ S, d i = ∏ i ∈ T, d i := mul_right_cancel₀ h h'
  have hr : exp (∑ i ∈ T, ε i) = exp (∑ i ∈ S, ε i) := by
    rw [exp_sum, exp_sum]
    simp only [hd, ← Complex.ofReal_prod, Complex.ofReal_inj] at he
    exact he.symm
  exact exp_injective hr

/-- The ratio of the weights of a process and of the initial state reversed. -/
private theorem pathWeight_eq_exp_mul (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    (x : Finset ι × Finset ι) :
    pathWeight (twoLeadFilling ε M β μL μR) u x
      = exp (β * (μL - μR) * transferredNumber M x)
        * (coinWeight (twoLeadFilling ε M β μL μR) x.2
          * Complex.normSq (exteriorMatrix u x.2 x.1)) := by
  rw [pathWeight]
  by_cases h : exteriorMatrix u x.2 x.1 = 0
  · rw [h, Complex.normSq_zero, mul_zero, mul_zero, mul_zero]
  obtain ⟨hcard, hen⟩ := energy_conserved hu h
  rw [← mul_assoc, coinWeight_twoLeadFilling, coinWeight_twoLeadFilling, hcard, hen,
    mul_left_comm (exp (β * (μL - μR) * _)), ← exp_add]
  congr 3
  rw [transferredNumber]
  push_cast
  ring

/-- **The integral fluctuation theorem** `⟨e^{-βVQ}⟩ = 1`. It needs no reversibility. -/
theorem sum_pathWeight_mul_exp_neg (huu : uᴴ * u = 1)
    (hu : Commute u (diagonal fun i => (ε i : ℂ))) :
    ∑ x, pathWeight (twoLeadFilling ε M β μL μR) u x
      * exp (-(β * (μL - μR) * transferredNumber M x)) = 1 := by
  set p := twoLeadFilling ε M β μL μR with hp
  have h : ∀ x, pathWeight p u x * exp (-(β * (μL - μR) * transferredNumber M x))
      = coinWeight p x.2 * Complex.normSq (exteriorMatrix u x.2 x.1) := by
    intro x
    rw [hp, pathWeight_eq_exp_mul hu, mul_right_comm, ← exp_add, add_neg_cancel, exp_zero,
      one_mul]
  have hrow : ∀ T : Finset ι, ∑ S, Complex.normSq (exteriorMatrix u T S) = 1 := by
    intro T
    have hG : exteriorMatrix u * (exteriorMatrix u)ᴴ = 1 := by
      rw [← exteriorMatrix_conjTranspose, ← exteriorMatrix_mul, mul_eq_one_comm.1 huu,
        exteriorMatrix_one]
    have h := congrFun (congrFun hG T) T
    rw [Matrix.mul_apply, one_apply_eq] at h
    have h' : ((∑ S, Complex.normSq (exteriorMatrix u T S) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← h]
      exact sum_congr rfl fun S _ => (Complex.mul_conj _).symm
    exact_mod_cast h'
  simp only [h]
  rw [Fintype.sum_prod_type_right]
  simp only [← mul_sum, hrow, mul_one, sum_coinWeight]

/-- **The second law**: the mean transfer is in the direction of the chemical potential
difference, `V ⟨Q⟩ ≥ 0`. -/
theorem mul_meanTransfer_nonneg (huu : uᴴ * u = 1)
    (hu : Commute u (diagonal fun i => (ε i : ℂ))) (hβ : 0 ≤ β) :
    0 ≤ (μL - μR) * ∑ x, pathWeight (twoLeadFilling ε M β μL μR) u x * transferredNumber M x := by
  -- at infinite temperature the inequality follows by continuity
  suffices hpos : ∀ b : ℝ, 0 < b → 0 ≤ (μL - μR)
      * ∑ x, pathWeight (twoLeadFilling ε M b μL μR) u x * transferredNumber M x by
    have hc : Continuous fun b => (μL - μR)
        * ∑ x, pathWeight (twoLeadFilling ε M b μL μR) u x * transferredNumber M x := by
      unfold pathWeight coinWeight twoLeadFilling fermi
      fun_prop (disch := intros; positivity)
    have h0 : Set.Ioi (0 : ℝ) ⊆ {b | 0 ≤ (μL - μR)
        * ∑ x, pathWeight (twoLeadFilling ε M b μL μR) u x * transferredNumber M x} := hpos
    have h1 := closure_minimal h0 (isClosed_le continuous_const hc)
    rw [closure_Ioi] at h1
    exact h1 hβ
  intro β hβ
  set P := pathWeight (twoLeadFilling ε M β μL μR) u with hP
  have hP0 : ∀ x, 0 ≤ P x := fun x =>
    pathWeight_nonneg twoLeadFilling_nonneg twoLeadFilling_le_one u x
  have h1 := sum_jointProbability huu (twoLeadFilling ε M β μL μR) M
  have hsum : ∑ x, P x = 1 := by
    have h := sum_jointProbability_mul (twoLeadFilling ε M β μL μR) u M fun _ _ => 1
    simp only [mul_one] at h
    rw [h1, ← Complex.ofReal_sum] at h
    exact_mod_cast h.symm
  have h : ∑ x, P x * (1 - β * (μL - μR) * transferredNumber M x)
      ≤ ∑ x, P x * exp (-(β * (μL - μR) * transferredNumber M x)) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (hP0 x)
  have hl : ∑ x, P x * (1 - β * (μL - μR) * transferredNumber M x)
      = 1 - β * ((μL - μR) * ∑ x, P x * transferredNumber M x) := by
    have e : ∑ x, P x * (1 - β * (μL - μR) * transferredNumber M x)
        = (∑ x, P x) - β * ((μL - μR) * ∑ x, P x * transferredNumber M x) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [e, hsum]
  rw [hl, sum_pathWeight_mul_exp_neg huu hu] at h
  exact nonneg_of_mul_nonneg_right (by linarith) hβ

/-- **The detailed fluctuation relation** for the two configurations, with reversibility. -/
theorem pathWeight_eq_exp_mul_swap (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    (hsymm : uᵀ = u) (x : Finset ι × Finset ι) :
    pathWeight (twoLeadFilling ε M β μL μR) u x
      = exp (β * (μL - μR) * transferredNumber M x)
        * pathWeight (twoLeadFilling ε M β μL μR) u x.swap := by
  rw [pathWeight_eq_exp_mul hu]
  have h : exteriorMatrix u x.1 x.2 = exteriorMatrix u x.2 x.1 := by
    conv_lhs => rw [← hsymm, exteriorMatrix_transpose, transpose_apply]
  rw [pathWeight, Prod.fst_swap, Prod.snd_swap, h]

/-- **The fluctuation relation** `P(Q) = e^{β(μ_L - μ_R)Q} P(-Q)` for the probability of the
difference `Q` of the two measured numbers. -/
theorem jointProbability_fluctuation (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    (hsymm : uᵀ = u) (Q : ℤ) :
    (∑ m ∈ range (Fintype.card ι + 1), ∑ m' ∈ range (Fintype.card ι + 1),
        jointProbability (twoLeadFilling ε M β μL μR) u M m m'
          * if (m' : ℤ) - m = Q then 1 else 0)
      = exp (β * (μL - μR) * Q)
        * ∑ m ∈ range (Fintype.card ι + 1), ∑ m' ∈ range (Fintype.card ι + 1),
          jointProbability (twoLeadFilling ε M β μL μR) u M m m'
            * if (m' : ℤ) - m = -Q then 1 else 0 := by
  rw [sum_jointProbability_mul, sum_jointProbability_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
  have hQ : transferredNumber M x.swap = -Q ↔ transferredNumber M x = Q := by
    rw [transferredNumber_swap, neg_inj]
  change (pathWeight _ u x : ℂ) * (if transferredNumber M x = Q then 1 else 0)
    = _ * ((pathWeight _ u x.swap : ℂ) * if transferredNumber M x.swap = -Q then 1 else 0)
  simp only [hQ]
  split_ifs with h
  · rw [pathWeight_eq_exp_mul_swap hu hsymm x, h, mul_one, mul_one, Complex.ofReal_mul]
  · rw [mul_zero, mul_zero, mul_zero]

/-- **The symmetry of the characteristic function**: `χ(z) = χ(e^{-βV} / z)`; with `z = e^{iλ}`
this is `χ(λ) = χ(-λ + iβV)`. -/
theorem countingDeterminant_symmetry (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    (hsymm : uᵀ = u) {z : ℂ} (hz : z ≠ 0) :
    (1 + fillingMatrix (twoLeadFilling ε M β μL μR)
        * (countingMatrix M z⁻¹ * uᴴ * countingMatrix M z * u - 1)).det
      = (1 + fillingMatrix (twoLeadFilling ε M β μL μR)
        * (countingMatrix M (exp (-(β * (μL - μR))) / z)⁻¹ * uᴴ
            * countingMatrix M (exp (-(β * (μL - μR))) / z) * u - 1)).det := by
  set p := twoLeadFilling ε M β μL μR with hp
  set w : ℂ := exp (-(β * (μL - μR))) / z with hw
  have hw0 : w ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos _).ne') hz
  have h : ∀ y : ℂ, y ≠ 0 → (1 + fillingMatrix p
        * (countingMatrix M y⁻¹ * uᴴ * countingMatrix M y * u - 1)).det
      = ∑ x, (pathWeight p u x : ℂ) * y ^ transferredNumber M x := by
    intro y hy
    rw [← sum_jointProbability_mul_zpow p u M hy]
    exact sum_jointProbability_mul p u M fun m m' => y ^ ((m' : ℤ) - m)
  rw [h z hz, h w hw0]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
  change _ = (pathWeight p u x.swap : ℂ) * w ^ transferredNumber M x.swap
  have he : ((exp (β * (μL - μR) * transferredNumber M x) : ℝ) : ℂ) * z ^ transferredNumber M x
      = w ^ (-transferredNumber M x) := by
    have h1 : ((exp (β * (μL - μR) * transferredNumber M x) : ℝ) : ℂ)
        = ((exp (-(β * (μL - μR))) : ℝ) : ℂ) ^ (-transferredNumber M x) := by
      rw [← Complex.ofReal_zpow, ← rpow_intCast, ← exp_mul]
      congr 2
      push_cast
      ring
    rw [h1, hw, div_zpow, zpow_neg z, div_inv_eq_mul]
  rw [transferredNumber_swap, ← he, hp, pathWeight_eq_exp_mul_swap hu hsymm x,
    Complex.ofReal_mul]
  ring

/-- **Noise and conductance**: at equilibrium, `d⟨Q⟩/dV = (β/2) ⟨Q²⟩`. -/
theorem hasDerivAt_meanTransfer (hu : Commute u (diagonal fun i => (ε i : ℂ)))
    (hsymm : uᵀ = u) (μ : ℝ) :
    HasDerivAt
      (fun V => ∑ x, pathWeight (twoLeadFilling ε M β (μ + V) μ) u x * transferredNumber M x)
      (β / 2 * ∑ x, pathWeight (twoLeadFilling ε M β μ μ) u x
        * (transferredNumber M x : ℝ) ^ 2) 0 := by
  set P : ℝ → Finset ι × Finset ι → ℝ := fun V x =>
    pathWeight (twoLeadFilling ε M β (μ + V) μ) u x with hP
  set Q : Finset ι × Finset ι → ℝ := fun x => (transferredNumber M x : ℝ) with hQ
  -- antisymmetrize with the reversed processes
  have hanti : ∀ V, ∑ x, P V x * Q x
      = 2⁻¹ * ∑ x, P V x * (Q x * (1 - exp (-(β * V * Q x)))) := by
    intro V
    have h : ∑ x, P V x * Q x = -∑ x, P V x * exp (-(β * V * Q x)) * Q x := by
      rw [← sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
      change P V x * Q x = -(P V x.swap * exp (-(β * V * Q x.swap)) * Q x.swap)
      have hQs : Q x.swap = -Q x := by
        simp only [hQ, transferredNumber_swap, Int.cast_neg]
      have hPs : P V x = exp (β * V * Q x) * P V x.swap := by
        simp only [hP, hQ]
        rw [pathWeight_eq_exp_mul_swap hu hsymm x, add_sub_cancel_left]
      rw [hPs, hQs, mul_neg (β * V), neg_neg]
      ring
    have h2 : ∑ x, P V x * (Q x * (1 - exp (-(β * V * Q x))))
        = (∑ x, P V x * Q x) - ∑ x, P V x * exp (-(β * V * Q x)) * Q x := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [h2]
    linear_combination (2⁻¹ : ℝ) * h
  have hPd : ∀ x, DifferentiableAt ℝ (fun V => P V x) 0 := by
    intro x
    have hf : ∀ i, DifferentiableAt ℝ (fun V => twoLeadFilling ε M β (μ + V) μ i) 0 := by
      intro i
      unfold twoLeadFilling
      refine (hasDerivAt_fermi _).differentiableAt.comp 0 ?_
      split_ifs <;> fun_prop
    simp only [hP, pathWeight, coinWeight]
    exact ((DifferentiableAt.fun_finsetProd fun i _ => hf i).mul
      (DifferentiableAt.fun_finsetProd fun i _ => (hf i).const_sub 1)).mul_const _
  have hterm : ∀ x, HasDerivAt (fun V => P V x * (Q x * (1 - exp (-(β * V * Q x)))))
      (β * (P 0 x * Q x ^ 2)) 0 := by
    intro x
    have he : HasDerivAt (fun V => Q x * (1 - exp (-(β * V * Q x)))) (β * Q x ^ 2) 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul β).mul_const (Q x)).neg.exp.const_sub
        1).const_mul (Q x)
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply, mul_zero, zero_mul, neg_zero, exp_zero]
      ring
    refine ((hPd x).hasDerivAt.mul he).congr_deriv ?_
    simp only [mul_zero, zero_mul, neg_zero, exp_zero, sub_self]
    ring
  have h := (HasDerivAt.fun_sum (u := univ) fun x _ => hterm x).const_mul (2⁻¹ : ℝ)
  have hval : (2⁻¹ : ℝ) * ∑ x, β * (P 0 x * Q x ^ 2)
      = β / 2 * ∑ x, pathWeight (twoLeadFilling ε M β μ μ) u x * Q x ^ 2 := by
    simp only [← mul_sum, hP, add_zero]
    ring
  rw [hval] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hanti)

end PhysicsMath.StatisticalMechanics.QuantumTransport
