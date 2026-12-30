module

public import Mathlib.Basic.Real.Sign
public import PhysicsMath.StatisticalMechanics.NeuralNetworks.Capacity

/-!
# Mixtures: memories that nobody stored

With Hebb's rule, not only the stored patterns are stable. For three patterns in which all eight
combinations of signs occur equally often, the state `sign (ξ¹ + ξ² + ξ³)` is stable as well. It
agrees with each pattern on three neurons out of four, and its energy `-3N/8 + 3/2` lies above the
energy `-N/2 + 3/2` of a pattern.

## Physical assumptions
Those of `NeuralNetworks/Hebb.lean`. That the eight combinations occur equally often is a property
of the patterns that is assumed; random patterns have it only approximately.

## Main definitions
- `IsBalancedTriple ξ M`: each of the eight combinations of signs occurs at `M` neurons
- `mixture ξ`: the majority of the three patterns

## Main results
- `spin_mixture`: `mixture ξ` is the sign of the sum of the patterns
- `overlap_mixture`: the overlap with each pattern is `N/2`
- `isStrictlyStable_mixture`: the mixture is a stable state
- `isingEnergy_mixture`, `isingEnergy_pattern`: the energies

## References
- D. J. Amit, H. Gutfreund, H. Sompolinsky, *Spin-glass models of neural networks*, Phys. Rev. A
  **32**, 1007 (1985), doi 10.1103/PhysRevA.32.1007
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics OrderingDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each of the eight combinations of the signs of three patterns occurs at `M` neurons. -/
def IsBalancedTriple (ξ : Fin 3 → V → ℤˣ) (M : ℕ) : Prop :=
  ∀ t : Fin 3 → ℤˣ, (univ.filter fun i => (fun μ => ξ μ i) = t).card = M

/-- The majority of three patterns. -/
def mixture (ξ : Fin 3 → V → ℤˣ) (i : V) : ℤˣ := if ξ 0 i = ξ 1 i then ξ 0 i else ξ 2 i

/-- The `N = 8` neurons that are labelled by the combinations of signs give balanced patterns. -/
theorem isBalancedTriple_labels :
    IsBalancedTriple (fun μ (i : Fin 3 → ℤˣ) => i μ) 1 := fun t => by
  have h : (univ.filter fun i : Fin 3 → ℤˣ => (fun μ => i μ) = t) = {t} := by
    ext i
    simp
  rw [h, card_singleton]

variable {ξ : Fin 3 → V → ℤˣ} {M : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The majority is the sign of the sum of the three patterns. -/
theorem spin_mixture (ξ : Fin 3 → V → ℤˣ) (i : V) :
    spin (mixture ξ) i = Real.sign (∑ μ, spin (ξ μ) i) := by
  have h : spin (mixture ξ) i
      = signValue (if ξ 0 i = ξ 1 i then ξ 0 i else ξ 2 i) := rfl
  rw [h, Fin.sum_univ_three]
  unfold spin
  rcases Int.units_eq_one_or (ξ 0 i) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ξ 1 i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ξ 2 i) with h2 | h2 <;>
    rw [h0, h1, h2] <;>
    norm_num [show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide,
      Real.sign_of_pos, Real.sign_of_neg]

omit [DecidableEq V] in
/-- A sum over the neurons of a function of the three signs is a sum over the combinations. -/
private theorem sum_eq_sum_triples (h : IsBalancedTriple ξ M) (g : ℤˣ → ℤˣ → ℤˣ → ℝ) :
    ∑ i, g (ξ 0 i) (ξ 1 i) (ξ 2 i) = M * ∑ a, ∑ b, ∑ c, g a b c := by
  have h1 : ∑ i, g (ξ 0 i) (ξ 1 i) (ξ 2 i)
      = M * ∑ t : Fin 3 → ℤˣ, g (t 0) (t 1) (t 2) := by
    rw [← sum_fiberwise univ (fun i μ => ξ μ i), mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← h t, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.1 hi).2]
  rw [h1]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin 3 => ℤˣ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 2 => ℤˣ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => ℤˣ).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  rfl

omit [DecidableEq V] in
theorem card_of_isBalancedTriple (h : IsBalancedTriple ξ M) : Fintype.card V = 8 * M := by
  have h1 := sum_eq_sum_triples h fun _ _ _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_units_int] at h1
  norm_num at h1
  have : (Fintype.card V : ℝ) = 8 * M := by
    rw [h1]
    ring
  exact_mod_cast this

omit [DecidableEq V] in
/-- The patterns of a balanced triple are orthogonal. -/
theorem overlap_of_isBalancedTriple (h : IsBalancedTriple ξ M) (μ ν : Fin 3) (hμν : μ ≠ ν) :
    overlap (ξ μ) (ξ ν) = 0 := by
  have h01 := sum_eq_sum_triples h fun a b _ => signValue a * signValue b
  have h02 := sum_eq_sum_triples h fun a _ c => signValue a * signValue c
  have h12 := sum_eq_sum_triples h fun _ b c => signValue b * signValue c
  simp only [sum_units_int, signValue_one, signValue_neg_one] at h01 h02 h12
  norm_num at h01 h02 h12
  have hcomm : ∀ σ τ : V → ℤˣ, overlap σ τ = overlap τ σ := fun σ τ =>
    sum_congr rfl fun i _ => mul_comm _ _
  fin_cases μ <;> fin_cases ν <;> first
    | exact absurd rfl hμν
    | exact h01
    | exact h02
    | exact h12
    | exact (hcomm _ _).trans h01
    | exact (hcomm _ _).trans h02
    | exact (hcomm _ _).trans h12

omit [DecidableEq V] in
/-- The overlap of the mixture with each of the three patterns is `N/2`. -/
theorem overlap_mixture (h : IsBalancedTriple ξ M) (μ : Fin 3) :
    overlap (ξ μ) (mixture ξ) = Fintype.card V / 2 := by
  have hN := card_of_isBalancedTriple h
  have h0 := sum_eq_sum_triples h fun a b c =>
    signValue a * signValue (if a = b then a else c)
  have h1 := sum_eq_sum_triples h fun a b c =>
    signValue b * signValue (if a = b then a else c)
  have h2 := sum_eq_sum_triples h fun a b c =>
    signValue c * signValue (if a = b then a else c)
  simp only [sum_units_int, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide,
    ite_true, ite_false, signValue_one, signValue_neg_one] at h0 h1 h2
  norm_num at h0 h1 h2
  have e : (Fintype.card V : ℝ) / 2 = M * 4 := by
    rw [hN]
    push_cast
    ring
  rw [e]
  fin_cases μ
  exacts [h0, h1, h2]

/-- The field at the mixture. -/
private theorem spin_mul_localField_mixture (h : IsBalancedTriple ξ M) (i : V) :
    spin (mixture ξ) i * localField (hebb ξ) 0 (mixture ξ) i
      = ((Fintype.card V : ℝ) / 2 * (spin (mixture ξ) i * ∑ μ, spin (ξ μ) i) - 3)
        / Fintype.card V := by
  rw [localField_hebb, ← mul_div_assoc]
  congr 1
  have e : ∀ μ, spin (ξ μ) i * (overlap (ξ μ) (mixture ξ)
      - spin (ξ μ) i * spin (mixture ξ) i)
      = (Fintype.card V : ℝ) / 2 * spin (ξ μ) i - spin (mixture ξ) i := fun μ => by
    rw [overlap_mixture h, mul_sub, ← mul_assoc, spin_mul_self, one_mul, mul_comm]
  simp only [e, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination -3 * spin_mul_self (mixture ξ) i

omit [Fintype V] [DecidableEq V] in
private theorem one_le_spin_mixture_mul_sum (ξ : Fin 3 → V → ℤˣ) (i : V) :
    1 ≤ spin (mixture ξ) i * ∑ μ, spin (ξ μ) i := by
  have h : spin (mixture ξ) i
      = signValue (if ξ 0 i = ξ 1 i then ξ 0 i else ξ 2 i) := rfl
  rw [h, Fin.sum_univ_three]
  unfold spin
  rcases Int.units_eq_one_or (ξ 0 i) with h0 | h0 <;>
    rcases Int.units_eq_one_or (ξ 1 i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ξ 2 i) with h2 | h2 <;>
    rw [h0, h1, h2] <;>
    norm_num [show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]

/-- **The mixture of three patterns is a stable state**, although it was not stored. -/
theorem isStrictlyStable_mixture (h : IsBalancedTriple ξ M) :
    IsStrictlyStable (hebb ξ) (mixture ξ) := by
  intro i
  have hN := card_of_isBalancedTriple h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
  have h8 : (8 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 8 ≤ Fintype.card V by omega)
  rw [spin_mul_localField_mixture h]
  refine div_pos ?_ (by linarith)
  have := mul_le_mul_of_nonneg_left (one_le_spin_mixture_mul_sum ξ i)
    (show (0 : ℝ) ≤ Fintype.card V / 2 by positivity)
  linarith

/-- The energy of a network without external fields through the local fields. -/
private theorem isingEnergy_eq_sum_localField (J : V → V → ℝ) (σ : V → ℤˣ) :
    isingEnergy J 0 σ = -(1 / 2) * ∑ i, spin σ i * localField J 0 σ i := by
  simp only [isingEnergy, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero, localField,
    add_zero, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The energy of the mixture** is `-3N/8 + 3/2`. -/
theorem isingEnergy_mixture [Nonempty V] (h : IsBalancedTriple ξ M) :
    isingEnergy (hebb ξ) 0 (mixture ξ) = -(3 * Fintype.card V / 8) + 3 / 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ i, spin (mixture ξ) i * ∑ μ, spin (ξ μ) i = 3 * Fintype.card V / 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    have e : ∀ μ, ∑ i, spin (mixture ξ) i * spin (ξ μ) i = Fintype.card V / 2 := fun μ => by
      rw [← overlap_mixture h μ, overlap]
      exact sum_congr rfl fun i _ => mul_comm _ _
    simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [isingEnergy_eq_sum_localField]
  simp only [spin_mul_localField_mixture h, ← sum_div, sum_sub_distrib, ← mul_sum, hsum,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The energy of a stored pattern** is `-N/2 + 3/2`, below that of the mixture. -/
theorem isingEnergy_pattern [Nonempty V] (h : IsBalancedTriple ξ M) (μ : Fin 3) :
    isingEnergy (hebb ξ) 0 (ξ μ) = -((Fintype.card V : ℝ) / 2) + 3 / 2 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [isingEnergy_eq_sum_localField]
  simp only [spin_mul_localField_hebb_of_orthogonal (overlap_of_isBalancedTriple h),
    Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end PhysicsMath.StatisticalMechanics.NeuralNetworks
