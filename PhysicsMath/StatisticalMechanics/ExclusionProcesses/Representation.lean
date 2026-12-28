module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.MatrixAnsatz

/-!
# A representation of the matrix algebra, and the current for `α = β = 1`

On the finitely supported sequences the algebra `D E = D + E`, `D V = V/β`, `W E = W/α` has for all
`α` and `β` a representation with bidiagonal matrices: with `W = V = e₀`, `D` has the diagonal
`(1/β, 1, 1, …)` and the entries `(κ, 1, 1, …)` above it, `E` has the diagonal `(1/α, 1, 1, …)` and
the entries `1` below it, where `κ = 1/α + 1/β - 1/(αβ) = (α + β - 1)/(αβ)`. So the matrix solution
exists. For `α = β = 1` the partition function is the Catalan number `Z_L = C_{L+1}` and the current
is `(L + 2) / (2 (2L + 1)) → 1/4`.

## Physical assumptions
Those of `MatrixAnsatz.lean`.

## Main definitions
- `bidiagonalAnsatz α β`

## Main results
- `partition_one_one`: `Z_L = C_{L+1}`
- `current_one_one`, `tendsto_current_one_one`

## References
- B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion
  model using a matrix formulation*, J. Phys. A **26**, 1493 (1993)
-/

@[expose] public section

open Finsupp Filter
open scoped Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

/-- The columns of `D`. -/
noncomputable def bidiagonalD (α β : ℝ) : ℕ → ℕ →₀ ℝ
  | 0 => single 0 β⁻¹
  | 1 => single 1 1 + single 0 (α⁻¹ + β⁻¹ - α⁻¹ * β⁻¹)
  | m + 2 => single (m + 2) 1 + single (m + 1) 1

/-- The columns of `E`. -/
noncomputable def bidiagonalE (α : ℝ) : ℕ → ℕ →₀ ℝ
  | 0 => single 0 α⁻¹ + single 1 1
  | m + 1 => single (m + 1) 1 + single (m + 2) 1

/-- **The bidiagonal representation** of the algebra of Derrida, Evans, Hakim and Pasquier. -/
noncomputable def bidiagonalAnsatz (α β : ℝ) : MatrixAnsatz α β (ℕ →₀ ℝ) where
  D := linearCombination ℝ (bidiagonalD α β)
  E := linearCombination ℝ (bidiagonalE α)
  V := single 0 1
  W := FunLike.evalLinearMap ℝ (ℕ →₀ ℝ) 0
  mul_eq := by
    refine lhom_ext' fun m => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, mul_apply_eq_comp, LinearMap.add_apply,
      linearCombination_single, one_smul]
    cases m with
    | zero =>
      simp only [bidiagonalE, map_add, linearCombination_single, one_smul, bidiagonalD, smul_single,
        smul_eq_mul]
      have h : single (M := ℝ) 0 (α⁻¹ * β⁻¹) + single 0 (α⁻¹ + β⁻¹ - α⁻¹ * β⁻¹)
          = single 0 β⁻¹ + single 0 α⁻¹ := by
        rw [← single_add, ← single_add]
        congr 1
        ring
      rw [add_left_comm, h]
      abel
    | succ m =>
      simp only [bidiagonalE, map_add, linearCombination_single, one_smul]
      rw [show bidiagonalD α β (m + 2) = single (m + 2) 1 + single (m + 1) 1 from rfl]
      abel
  right_eq := by
    rw [linearCombination_single, one_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  left_eq x := by
    have h : FunLike.evalLinearMap ℝ (ℕ →₀ ℝ) 0 ∘ₗ linearCombination ℝ (bidiagonalE α)
        = α⁻¹ • FunLike.evalLinearMap ℝ (ℕ →₀ ℝ) 0 := by
      refine lhom_ext' fun m => LinearMap.ext_ring ?_
      cases m <;> simp [bidiagonalE]
    exact LinearMap.congr_fun h x
  pos := by simp

/-- The binomial coefficient with an integer lower index, `0` for a negative one. -/
private def intChoose (N : ℕ) (m : ℤ) : ℝ := if m < 0 then 0 else N.choose m.toNat

private theorem intChoose_succ (N : ℕ) (m : ℤ) :
    intChoose (N + 1) m = intChoose N m + intChoose N (m - 1) := by
  unfold intChoose
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by omega), add_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show ((k : ℤ) + 1 - 1).toNat = k by omega, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- The ballot numbers `binom(2n+1, n-k) - binom(2n+1, n-k-1)`. -/
private def ballot (n : ℕ) (k : ℤ) : ℝ :=
  intChoose (2 * n + 1) (n - k) - intChoose (2 * n + 1) (n - k - 1)

private theorem ballot_neg_one (n : ℕ) : ballot n (-1) = 0 := by
  have h : intChoose (2 * n + 1) (n - -1) = intChoose (2 * n + 1) (n - -1 - 1) := by
    rw [intChoose, intChoose, ite_eq_right (by omega), ite_eq_right (by omega),
      show ((n : ℤ) - -1).toNat = n + 1 by omega,
      show ((n : ℤ) - -1 - 1).toNat = n by omega, Nat.choose_symm_half]
  rw [ballot, h, sub_self]

private theorem ballot_succ (n : ℕ) (k : ℤ) :
    ballot (n + 1) k = ballot n (k - 1) + 2 * ballot n k + ballot n (k + 1) := by
  have two : ∀ m : ℤ, intChoose (2 * (n + 1) + 1) m
      = intChoose (2 * n + 1) m + 2 * intChoose (2 * n + 1) (m - 1)
        + intChoose (2 * n + 1) (m - 2) := fun m => by
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, intChoose_succ (2 * n + 1 + 1),
      intChoose_succ (2 * n + 1) m, intChoose_succ (2 * n + 1) (m - 1),
      show m - 1 - 1 = m - 2 by ring]
    ring
  simp only [ballot, two, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- The action of `D + E` for `α = β = 1`: `(C x) k = x (k-1) + 2 x k + x (k+1)`. -/
private theorem transfer_apply (x : ℕ →₀ ℝ) (k : ℕ) :
    ((bidiagonalAnsatz 1 1).D + (bidiagonalAnsatz 1 1).E) x k
      = (if k = 0 then 0 else x (k - 1)) + 2 * x k + x (k + 1) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, add_apply, hf, hg]
    split_ifs <;> ring
  | single m c =>
    have hc : single m c = c • single m (1 : ℝ) := by rw [smul_single, smul_eq_mul, mul_one]
    have h : ((bidiagonalAnsatz 1 1).D + (bidiagonalAnsatz 1 1).E) (single m 1)
        = (if m = 0 then 0 else single (m - 1) 1) + (2 : ℝ) • single m 1 + single (m + 1) 1 := by
      simp only [bidiagonalAnsatz, LinearMap.add_apply, linearCombination_single, one_smul,
        two_smul]
      rcases m with _ | _ | m
      · simp only [bidiagonalD, bidiagonalE, inv_one, ite_true, zero_add, add_assoc]
      · simp only [bidiagonalD, bidiagonalE, inv_one, one_ne_zero, ite_false, mul_one,
          add_sub_cancel_right, Nat.sub_self, zero_add]
        abel
      · simp only [bidiagonalD, bidiagonalE, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
        abel
    rw [hc, map_smul, h]
    have e1 : (if k = 0 then (0 : ℝ) else single m (1 : ℝ) (k - 1))
        = single (m + 1) (1 : ℝ) k := by
      rcases k with _ | k
      · rw [ite_eq_left rfl, single_eq_of_ne (Nat.succ_ne_zero m).symm]
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, single_apply,
          Nat.add_right_cancel_iff]
    have e2 : (if m = 0 then (0 : ℕ →₀ ℝ) else single (m - 1) 1) k
        = single m (1 : ℝ) (k + 1) := by
      rcases m with _ | m
      · rw [ite_eq_left rfl, zero_apply, single_eq_of_ne (Nat.succ_ne_zero k)]
      · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, single_apply,
          Nat.add_right_cancel_iff]
    have e3 : (if k = 0 then (0 : ℝ) else (c • single m (1 : ℝ)) (k - 1))
        = c * single (m + 1) (1 : ℝ) k := by
      rw [← e1, smul_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [e3]
    simp only [smul_apply, add_apply, smul_eq_mul, e2]
    ring

/-- The entries of `(D + E)^n e₀` are the ballot numbers. -/
private theorem transfer_pow_apply (n k : ℕ) :
    (((bidiagonalAnsatz 1 1).D + (bidiagonalAnsatz 1 1).E) ^ n) (single 0 1) k = ballot n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | k
    · simp [ballot, intChoose]
    · rw [pow_zero, one_apply_eq_self, single_eq_of_ne (Nat.succ_ne_zero k), ballot, intChoose,
        intChoose, ite_eq_left (by omega), ite_eq_left (by omega), sub_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, transfer_apply, ballot_succ]
    rcases k with _ | k
    · rw [ite_eq_left rfl, ih, ih, Nat.cast_zero, zero_sub, ballot_neg_one, zero_add, Nat.cast_add,
        Nat.cast_zero, Nat.cast_one]
    · rw [ite_eq_right (Nat.succ_ne_zero k), ih, ih, ih, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private theorem ballot_zero (n : ℕ) : ballot n 0 = catalan (n + 1) := by
  rcases n with _ | n
  · simp [ballot, intChoose, catalan_one]
  have h1 := succ_mul_catalan_eq_centralBinom (n + 2)
  have h2 : Nat.centralBinom (n + 2) = 2 * (2 * n + 3).choose (n + 1) := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 2) = 2 * n + 3 + 1 by ring,
      Nat.choose_succ_succ', show n + 1 + 1 = n + 2 by ring]
    have := Nat.choose_symm_half (n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at this
    rw [this]
    ring
  have h3 := Nat.choose_succ_right_eq (2 * n + 3) n
  rw [show 2 * n + 3 - n = n + 3 by omega] at h3
  have hb : ballot (n + 1) 0
      = ((2 * n + 3).choose (n + 1) : ℝ) - (2 * n + 3).choose n := by
    rw [ballot, intChoose, intChoose, ite_eq_right (by omega), ite_eq_right (by omega),
      show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
      show (((n + 1 : ℕ) : ℤ) - 0).toNat = n + 1 by omega,
      show (((n + 1 : ℕ) : ℤ) - 0 - 1).toNat = n by omega]
  have c1 := congrArg (fun m : ℕ => (m : ℝ)) (h1.trans h2)
  have c2 := congrArg (fun m : ℕ => (m : ℝ)) h3
  push_cast at c1 c2
  have hn : (n : ℝ) + 3 ≠ 0 := by positivity
  rw [hb]
  refine mul_left_cancel₀ hn ?_
  rw [show n + 1 + 1 = n + 2 by ring]
  linear_combination -c1 + c2

/-- **For `α = β = 1` the partition function is a Catalan number**, `Z_L = C_{L+1}`. -/
theorem partition_one_one (L : ℕ) : (bidiagonalAnsatz 1 1).partition L = catalan (L + 1) := by
  have hW : ∀ x, (bidiagonalAnsatz 1 1).W x = x 0 := fun x => by simp [bidiagonalAnsatz]
  have hV : (bidiagonalAnsatz 1 1).V = single 0 1 := by simp [bidiagonalAnsatz]
  rw [MatrixAnsatz.partition, hW, hV, transfer_pow_apply, Nat.cast_zero, ballot_zero]

/-- **The current for `α = β = 1`** on `L = n + 1` sites: `(L + 2) / (2 (2L + 1))`. -/
theorem current_one_one (n : ℕ) :
    (bidiagonalAnsatz 1 1).partition n / (bidiagonalAnsatz 1 1).partition (n + 1)
      = ((n : ℝ) + 3) / (2 * (2 * n + 3)) := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := succ_mul_catalan_eq_centralBinom (n + 2)
  have h3 := Nat.succ_mul_centralBinom_succ (n + 1)
  have key : (n + 2) * ((n + 3) * catalan (n + 2))
      = 2 * (2 * n + 3) * ((n + 2) * catalan (n + 1)) := by
    rw [h2, show n + 1 + 1 = n + 2 by ring, h1, h3]
    ring
  have c := congrArg (fun m : ℕ => (m : ℝ)) key
  push_cast at c
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hpos : (0 : ℝ) < catalan (n + 2) := by
    rw [partition_one_one (n + 1) |>.symm]
    exact (bidiagonalAnsatz 1 1).partition_pos one_pos one_pos _
  rw [partition_one_one, partition_one_one, show n + 1 + 1 = n + 2 by ring,
    div_eq_div_iff hpos.ne' (by positivity)]
  refine mul_left_cancel₀ hn ?_
  linear_combination -c

/-- For a long chain the current tends to `1/4`. -/
theorem tendsto_current_one_one :
    Tendsto (fun n => (bidiagonalAnsatz 1 1).partition n
      / (bidiagonalAnsatz 1 1).partition (n + 1)) atTop (𝓝 (1 / 4)) := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 4 + (3 / 4) / (2 * (n : ℝ) + 3)) atTop
      (𝓝 (1 / 4)) := by
    simpa using (tendsto_const_nhds.div_atTop (Tendsto.atTop_add
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos) tendsto_const_nhds)).const_add
        ((1 : ℝ) / 4)
  refine hlim.congr fun n => ?_
  have h : (2 : ℝ) * n + 3 ≠ 0 := by positivity
  rw [current_one_one]
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
