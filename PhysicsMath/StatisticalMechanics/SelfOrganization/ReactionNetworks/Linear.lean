module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.ComplexBalance
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary

/-!
# Linear networks: detailed balance excludes oscillations

A network with one molecule on each side of every reaction, `X_i → X_j` with rate constant
`r i j`, obeys the master equation by the law of mass action. A positive stationary distribution is
a complex balanced state. With **detailed balance** all eigenvalues of the generator are real and
not positive, so no relaxation mode oscillates. A cycle of three states with different rates in the
two directions has eigenvalues that are not real: oscillating relaxation needs broken detailed
balance.

## Physical assumptions
The law of mass action (`Postulates.lean`). The same equations are the master equation of a single
system that jumps between microstates (`StochasticThermodynamics`).

## Main definitions
- `linearNetwork r`, `IsEigenvalue r z`, `cycleRates a b`

## Main results
- `massActionField_linearNetwork`: mass action gives the master equation
- `isComplexBalanced_linearNetwork`
- `IsEigenvalue.real_of_detailedBalance`
- `isEigenvalue_cycleRates`, `not_detailedBalance_cycleRates`

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Complex ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open StochasticThermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π : ι → ℝ}

/-- The network `X_i → X_j`, with one reaction for every pair with a positive rate. -/
def linearNetwork (r : ι → ι → ℝ) : Network ι {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2} where
  reactant p := Pi.single p.1.1 1
  product p := Pi.single p.1.2 1
  rate p := r p.1.1 p.1.2
  rate_pos p := p.2.2

omit [DecidableEq ι] in
private theorem sum_reactions [DecidableEq ι] (hr : IsRateMatrix r)
    [Fintype {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}] (f : ι → ι → ℝ)
    (hf : ∀ i, f i i = 0) :
    ∑ p : {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}, r p.1.1 p.1.2 * f p.1.1 p.1.2
      = ∑ i, ∑ j, r i j * f i j := by
  classical
  rw [← Fintype.sum_prod_type', ← Finset.sum_subtype
    (Finset.univ.filter fun p : ι × ι => p.1 ≠ p.2 ∧ 0 < r p.1 p.2) (by simp)
    (fun p => r p.1 p.2 * f p.1 p.2)]
  refine Finset.sum_filter_of_ne fun p _ h => ?_
  have h1 : p.1 ≠ p.2 := fun h' => h (by rw [h', hf, mul_zero])
  exact ⟨h1, lt_of_le_of_ne (hr _ _ h1) fun h' => h (by rw [← h', zero_mul])⟩

variable [Fintype {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}]

omit [Fintype {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}] in
private theorem massActionRate_linearNetwork (c : ι → ℝ)
    (p : {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}) :
    (linearNetwork r).massActionRate c p = r p.1.1 p.1.2 * c p.1.1 := by
  have h : ∏ s, c s ^ (Pi.single p.1.1 1 : ι → ℕ) s = c p.1.1 := by
    rw [Finset.prod_eq_single p.1.1 (fun s _ hs => by rw [Pi.single_eq_of_ne hs, pow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, pow_one]
  exact congrArg (r p.1.1 p.1.2 * ·) h

/-- **Mass action for a linear network is the master equation.** -/
theorem massActionField_linearNetwork (hr : IsRateMatrix r) (c : ι → ℝ) :
    (linearNetwork r).massActionField c = masterRHS r c := by
  funext s
  set d : ι → ι → ℝ := fun i j => (if s = j then (1 : ℝ) else 0) - if s = i then 1 else 0 with hd
  have h1 : (linearNetwork r).massActionField c s
      = ∑ p : {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2},
        r p.1.1 p.1.2 * (c p.1.1 * d p.1.1 p.1.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [massActionRate_linearNetwork, mul_assoc]
    simp only [Network.reactionVector, linearNetwork, hd, Pi.single_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [h1, sum_reactions hr (fun i j => c i * d i j) fun i => by simp [hd]]
  have h2 : ∀ i j, r i j * (c i * d i j)
      = (if s = j then flux r c i j else 0) - if s = i then flux r c i j else 0 := fun i j => by
    rcases eq_or_ne i j with h | h
    · simp [hd, flux, h]
    · simp only [hd, flux, ite_eq_right_of_eq_false _ _ (eq_false h)]
      split_ifs <;> ring
  simp only [h2, Finset.sum_sub_distrib, masterRHS]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp

/-- A stationary distribution is a complex balanced state of the linear network. -/
theorem isComplexBalanced_linearNetwork (hr : IsRateMatrix r) (hπ : IsStationaryDistribution r π) :
    (linearNetwork r).IsComplexBalanced π := by
  classical
  intro z
  by_cases hz : ∃ s : ι, z = Pi.single s 1
  · obtain ⟨s, rfl⟩ := hz
    have hinj : ∀ a : ι, (Pi.single a 1 : ι → ℕ) = Pi.single s 1 ↔ a = s := fun a => by
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      by_contra ha
      have := congrFun h a
      rw [Pi.single_eq_same, Pi.single_eq_of_ne ha] at this
      exact one_ne_zero this
    have h := congrFun (massActionField_linearNetwork hr π) s
    rw [hπ s] at h
    simp only [Network.massActionField, Network.reactionVector, mul_sub,
      Finset.sum_sub_distrib] at h
    have key : ∀ y : {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2} → ι,
        ∑ p with (Pi.single (y p) 1 : ι → ℕ) = Pi.single s 1, (linearNetwork r).massActionRate π p
          = ∑ p, (linearNetwork r).massActionRate π p * ((Pi.single (y p) 1 : ι → ℕ) s : ℝ) := by
      intro y
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hinj]
      split_ifs with h'
      · rw [h', Pi.single_eq_same, Nat.cast_one, mul_one]
      · rw [Pi.single_eq_of_ne (Ne.symm h'), Nat.cast_zero, mul_zero]
    exact (key fun p => p.1.1).trans ((sub_eq_zero.mp h).symm.trans (key fun p => p.1.2).symm)
  · have h : ∀ y : {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2} → ι,
        ∑ p with (Pi.single (y p) 1 : ι → ℕ) = z, (linearNetwork r).massActionRate π p = 0 :=
      fun y => Finset.sum_eq_zero fun p hp =>
        absurd ⟨y p, (Finset.mem_filter.mp hp).2.symm⟩ hz
    exact (h fun p => p.1.1).trans (h fun p => p.1.2).symm

/-! ### The spectrum of the generator -/

/-- `z` is an **eigenvalue** of the generator of the master equation: there is a complex `v ≠ 0`
with `∑ j (v_j r_ji - v_i r_ij) = z v_i`, so `e^{zt} v` is a solution. -/
def IsEigenvalue (r : ι → ι → ℝ) (z : ℂ) : Prop :=
  ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ i, ∑ j, (v j * r j i - v i * r i j) = z * v i

omit [DecidableEq ι] in
private theorem sum_conj_mul_of_symmetric {f : ι → ι → ℝ} (hf : ∀ i j, f i j = f j i)
    (w : ι → ℂ) : ∑ i, ∑ j, (f i j : ℂ) * (conj (w i) * (w j - w i))
      = -(∑ i, ∑ j, f i j * normSq (w j - w i) : ℝ) / 2 := by
  have h : ∑ i, ∑ j, (f i j : ℂ) * (conj (w i) * (w j - w i))
      = ∑ i, ∑ j, (f i j : ℂ) * (conj (w j) * (w i - w j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf j i]
  have h2 : ∑ i, ∑ j, (f i j : ℂ) * (conj (w i) * (w j - w i))
      + ∑ i, ∑ j, (f i j : ℂ) * (conj (w j) * (w i - w j))
      = -((∑ i, ∑ j, f i j * normSq (w j - w i) : ℝ) : ℂ) := by
    simp only [ofReal_sum, ofReal_mul, normSq_eq_conj_mul_self, map_sub,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← h] at h2
  linear_combination h2 / 2

omit [DecidableEq ι] [Fintype {p : ι × ι // p.1 ≠ p.2 ∧ 0 < r p.1 p.2}] in
/-- **With detailed balance the eigenvalues of the generator are real and not positive.** -/
theorem IsEigenvalue.real_of_detailedBalance {z : ℂ} (h : IsEigenvalue r z) (hr : IsRateMatrix r)
    (hπ : ∀ i, 0 < π i) (hdb : ∀ i j, π i * r i j = π j * r j i) : z.im = 0 ∧ z.re ≤ 0 := by
  classical
  obtain ⟨v, hv, hz⟩ := h
  set w : ι → ℂ := fun i => v i / π i with hw
  have hvw : ∀ i, v i = π i * w i := fun i => by
    have : (π i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hπ i).ne'
    rw [hw, mul_div_cancel₀ _ this]
  set f : ι → ι → ℝ := fun i j => if i = j then 0 else π i * r i j with hf
  have hfs : ∀ i j, f i j = f j i := fun i j => by
    simp only [hf, eq_comm (a := j), hdb i j]
  set N : ℝ := ∑ i, π i * normSq (w i) with hN
  set D : ℝ := ∑ i, ∑ j, f i j * normSq (w j - w i) with hD
  have hN0 : 0 < N := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hπ j).le (normSq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hπ i) (normSq_pos.mpr ?_)⟩
    intro h'
    exact hi (by rw [hvw i, h', mul_zero, Pi.zero_apply])
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    refine mul_nonneg ?_ (normSq_nonneg _)
    simp only [hf]
    split_ifs with hij
    exacts [le_rfl, mul_nonneg (hπ i).le (hr i j hij)]
  have hflux : ∀ i j, v j * r j i - v i * r i j = f i j * (w j - w i) := fun i j => by
    rcases eq_or_ne i j with h' | h'
    · simp [hf, h']
    have hc : (π i : ℂ) * r i j = π j * r j i := by exact_mod_cast hdb i j
    simp only [hf, ite_eq_right_of_eq_false _ _ (eq_false h'), hvw, ofReal_mul]
    linear_combination -(w j) * hc
  have key : z * N = -(D : ℂ) / 2 := by
    rw [hD, ← sum_conj_mul_of_symmetric hfs w, hN, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : z * ((π i * normSq (w i) : ℝ) : ℂ) = conj (w i) * (z * v i) := by
      rw [ofReal_mul, normSq_eq_conj_mul_self, hvw]
      ring
    rw [h1, ← hz i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hflux]
      ring
  have h2 : z = ((-D / 2 / N : ℝ) : ℂ) := by
    have hNc : (N : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN0.ne'
    rw [ofReal_div, eq_div_iff hNc, key]
    push_cast
    ring
  rw [h2, ofReal_im, ofReal_re]
  exact ⟨rfl, div_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le⟩

/-! ### A driven cycle of three states -/

/-- Rates of a ring of three states: `a` for the steps `i → i + 1` and `b` for `i → i - 1`. -/
def cycleRates (a b : ℝ) (i j : Fin 3) : ℝ := if j = i + 1 then a else if j = i + 2 then b else 0

/-- **The driven cycle has the eigenvalue** `-3(a+b)/2 + i √3 (b-a)/2`, which is not real if
`a ≠ b`. -/
theorem isEigenvalue_cycleRates (a b : ℝ) :
    IsEigenvalue (cycleRates a b) ⟨-3 * (a + b) / 2, √3 * (b - a) / 2⟩ := by
  set ω : ℂ := ⟨-1 / 2, √3 / 2⟩ with hω
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : ω ^ 2 = ⟨-1 / 2, -(√3 / 2)⟩ := by
    refine Complex.ext ?_ ?_
    · simp only [hω, sq, mul_re]
      linear_combination -h3 / 4
    · simp only [hω, sq, mul_im]
      ring
  have h1 : ω ^ 3 = 1 := by
    rw [pow_succ, h2, hω]
    refine Complex.ext ?_ ?_
    · simp only [mul_re, one_re]
      linear_combination h3 / 4
    · simp only [mul_im, one_im]
      ring
  have hz : (⟨-3 * (a + b) / 2, √3 * (b - a) / 2⟩ : ℂ)
      = a * (ω ^ 2 - 1) + b * (ω - 1) := by
    rw [h2, hω]
    refine Complex.ext ?_ ?_
    · simp only [add_re, mul_re, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im]
      ring
    · simp only [add_im, mul_im, sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im]
      ring
  refine ⟨![1, ω, ω ^ 2], fun h => one_ne_zero (congrFun h 0), fun i => ?_⟩
  rw [hz]
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  have e3 : (1 : Fin 3) + 1 = 2 := rfl
  have e4 : (1 : Fin 3) + 2 = 0 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.sum_univ_three, cycleRates, e1, e2,
      e3, e4, e5, e6, Fin.reduceEq, ite_true, ite_false, ofReal_zero, mul_zero, sub_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · ring
  · linear_combination (-(a : ℂ)) * h1
  · linear_combination (-(a : ℂ) * ω - b) * h1

/-- **A driven cycle is not in detailed balance** with any distribution. -/
theorem not_detailedBalance_cycleRates {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b)
    {π : Fin 3 → ℝ} (hπ : ∀ i, 0 < π i) :
    ¬∀ i j, π i * cycleRates a b i j = π j * cycleRates a b j i := fun h => by
  have hr : IsRateMatrix (cycleRates a b) := fun i j _ => by
    unfold cycleRates
    split_ifs
    exacts [ha, hb, le_rfl]
  have h1 := ((isEigenvalue_cycleRates a b).real_of_detailedBalance hr hπ h).1
  have h2 : √3 ≠ 0 := by positivity
  exact mul_ne_zero h2 (sub_ne_zero.mpr hab.symm) (by linarith)

end PhysicsMath.StatisticalMechanics.SelfOrganization
