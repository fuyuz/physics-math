module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.IntegralDomain
public import PhysicsMath.StatisticalMechanics.SpinGlasses.Nishimori

/-!
# Frustration

A closed loop of bonds whose couplings `J b = ±1` have the product `-1` cannot be satisfied: no
configuration of the spins has `J b σ_b = 1` for all its bonds. The system is *frustrated*. A
loop (cycle) is a set `γ` of bonds with `∏_{b ∈ γ} σ_b = 1` for every configuration, that is,
every site lies in an even number of its bonds.

The partition function depends on the couplings only through their products around the loops (the
high temperature expansion). On an open chain there is no loop, and the disorder can be removed by
a gauge transformation; on a ring there is one.

## Physical assumptions
No new postulate, see `Nishimori.lean`.

## Not covered
The free energy of random frustrated systems, ground states and their degeneracy.

## Main definitions
- `IsBondCycle`: a set of bonds in which every site occurs an even number of times
- `ringBonds`, `chainBonds`: the bonds of a ring and of an open chain

## Main results
- `not_exists_forall_satisfied`: a loop with `∏ J = -1` cannot be satisfied
- `partitionFunction_eq_sum_cycles`, `partitionFunction_congr_of_cycles`: `Z` depends only on the
  products of the couplings around the loops
- `partitionFunction_ring`: `Z = (2 cosh β)^N (1 + (∏ J) tanh^N β)`
- `exists_gaugeCoupling_chain_eq_one`, `partitionFunction_chain_eq`: on an open chain the free
  energy does not depend on the disorder

## References
- S. F. Edwards, P. W. Anderson, *Theory of spin glasses*, J. Phys. F: Met. Phys. **5**, 965
  (1975)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.SpinGlasses

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] {supp : B → Finset V}

/-- A set of bonds in which every site occurs an even number of times, so that the product of the
spins of its bonds is `1` in every configuration: a closed loop, or several of them. -/
def IsBondCycle (supp : B → Finset V) (γ : Finset B) : Prop :=
  ∀ σ : V → ℤˣ, ∏ b ∈ γ, setChar (supp b) σ = 1

omit [Fintype V] [DecidableEq V] [Fintype B] in
/-- **Frustration**: if the product of the couplings around a loop is `-1`, no configuration
satisfies all bonds of the loop. -/
theorem not_exists_forall_satisfied {γ : Finset B} (hγ : IsBondCycle supp γ) {J : B → ℤˣ}
    (hJ : ∏ b ∈ γ, J b = -1) : ¬∃ σ : V → ℤˣ, ∀ b ∈ γ, J b * setChar (supp b) σ = 1 := by
  rintro ⟨σ, hσ⟩
  have h := prod_congr rfl hσ
  rw [prod_mul_distrib, hJ, hγ σ, prod_const_one, mul_one] at h
  exact absurd h (by decide)

omit [Fintype B] in
private theorem sum_signValue_prod_setChar (γ : Finset B) [Decidable (IsBondCycle supp γ)] :
    ∑ σ : V → ℤˣ, ∏ b ∈ γ, signValue (setChar (supp b) σ)
      = if IsBondCycle supp γ then 2 ^ Fintype.card V else 0 := by
  set ψ : (V → ℤˣ) →* ℝ := signValue.comp (∏ b ∈ γ, setChar (supp b)) with hψ
  have h : ∀ σ, ∏ b ∈ γ, signValue (setChar (supp b) σ) = ψ σ := fun σ => by
    rw [hψ, MonoidHom.comp_apply, MonoidHom.finsetProd_apply, map_prod]
  simp only [h]
  split_ifs with hγ
  · have : ∀ σ, ψ σ = 1 := fun σ => by
      rw [hψ, MonoidHom.comp_apply, MonoidHom.finsetProd_apply, hγ σ, map_one]
    simp [this]
  · refine sum_hom_units_eq_zero ψ fun h1 => hγ fun σ => ?_
    have h2 := DFunLike.congr_fun h1 σ
    rw [hψ, MonoidHom.comp_apply, MonoidHom.finsetProd_apply, MonoidHom.one_apply] at h2
    rcases Int.units_eq_one_or (∏ b ∈ γ, setChar (supp b) σ) with h3 | h3
    · exact h3
    · rw [h3, signValue_neg_one] at h2
      norm_num at h2

open Classical in
/-- **The high temperature expansion**: the partition function is a sum over the loops. -/
theorem partitionFunction_eq_sum_cycles (J : B → ℤˣ) (β : ℝ) :
    partitionFunction (bondEnergy supp J) β
      = 2 ^ Fintype.card V * ∑ γ with IsBondCycle supp γ,
          (∏ b ∈ γ, signValue (J b)) * sinh β ^ γ.card
            * cosh β ^ (Fintype.card B - γ.card) := by
  have h : ∀ σ : V → ℤˣ, exp (-β * bondEnergy supp J σ)
      = ∑ γ : Finset B, (∏ b ∈ γ, signValue (J b)) * sinh β ^ γ.card
          * cosh β ^ (Fintype.card B - γ.card) * ∏ b ∈ γ, signValue (setChar (supp b) σ) := by
    intro σ
    have hb : ∀ b, exp (β * signValue (J b) * signValue (setChar (supp b) σ))
        = sinh β * (signValue (J b) * signValue (setChar (supp b) σ)) + cosh β := fun b => by
      rw [mul_assoc, ← map_mul, exp_mul_signValue, add_comm]
    rw [← characterWeight_eq_exp_bondEnergy, characterWeight, exp_sum]
    simp only [hb]
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun γ _ => ?_
    rw [prod_const, card_univ_sdiff, prod_mul_distrib, prod_const, prod_mul_distrib]
    ring
  unfold partitionFunction
  simp only [h]
  rw [sum_comm, mul_sum, sum_filter]
  refine sum_congr rfl fun γ _ => ?_
  rw [← mul_sum, sum_signValue_prod_setChar]
  split_ifs <;> ring

/-- **Only the products of the couplings around the loops matter**: two sets of couplings with the
same products have the same partition function at every temperature. -/
theorem partitionFunction_congr_of_cycles {J J' : B → ℤˣ}
    (h : ∀ γ, IsBondCycle supp γ → ∏ b ∈ γ, J b = ∏ b ∈ γ, J' b) (β : ℝ) :
    partitionFunction (bondEnergy supp J) β = partitionFunction (bondEnergy supp J') β := by
  classical
  rw [partitionFunction_eq_sum_cycles, partitionFunction_eq_sum_cycles]
  refine congrArg _ (sum_congr rfl fun γ hγ => ?_)
  rw [← map_prod, ← map_prod, h γ (mem_filter.1 hγ).2]

/-- The partition function is gauge invariant. -/
theorem partitionFunction_gauge (ε : V → ℤˣ) (J : B → ℤˣ) (β : ℝ) :
    partitionFunction (bondEnergy supp (gaugeCoupling supp ε J)) β
      = partitionFunction (bondEnergy supp J) β := by
  unfold partitionFunction
  rw [← Equiv.sum_comp (Equiv.mulRight ε)]
  simp only [Equiv.coe_mulRight, bondEnergy_gauge]

/-! ### The ring -/

/-- The bonds of a ring of `n + 2` sites: the bond `i` joins the sites `i` and `i + 1`. -/
def ringBonds (n : ℕ) (i : ZMod (n + 2)) : Finset (ZMod (n + 2)) := {i, i + 1}

/-- The only loops of a ring are the empty one and the whole ring. -/
theorem isBondCycle_ringBonds_iff {n : ℕ} (γ : Finset (ZMod (n + 2))) :
    IsBondCycle (ringBonds n) γ ↔ γ = ∅ ∨ γ = univ := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have hne : ∀ i : ZMod (n + 2), i ≠ i + 1 := fun i h =>
    one_ne_zero (α := ZMod (n + 2)) (by simpa using h.symm)
  have hpair : ∀ (i : ZMod (n + 2)) (σ : ZMod (n + 2) → ℤˣ),
      setChar (ringBonds n i) σ = σ i * σ (i + 1) := fun i σ => by
    rw [setChar_apply, ringBonds, prod_pair (hne i)]
  constructor
  · intro h
    -- flipping one spin shows that the two bonds at a site are both in `γ` or both not
    have hstep : ∀ i : ZMod (n + 2), i + 1 ∈ γ ↔ i ∈ γ := by
      intro i
      have h1 := h (Pi.mulSingle (i + 1) (-1))
      simp only [hpair, prod_mul_distrib] at h1
      have e : ∀ b : ZMod (n + 2), Pi.mulSingle (M := fun _ => ℤˣ) (i + 1) (-1) (b + 1)
          = Pi.mulSingle (M := fun _ => ℤˣ) i (-1) b := fun b => by
        simp only [Pi.mulSingle_apply, add_left_inj]
      simp only [e, prod_pi_mulSingle'] at h1
      split_ifs at h1 with h2 h3 h3
      · exact iff_of_true h2 h3
      · exact absurd h1 (by decide)
      · exact absurd h1 (by decide)
      · exact iff_of_false h2 h3
    have hall : ∀ i : ZMod (n + 2), i ∈ γ ↔ (0 : ZMod (n + 2)) ∈ γ := by
      have hk : ∀ k : ℕ, (k : ZMod (n + 2)) ∈ γ ↔ (0 : ZMod (n + 2)) ∈ γ := by
        intro k
        induction k with
        | zero => rw [Nat.cast_zero]
        | succ k ih => rw [Nat.cast_succ, hstep, ih]
      intro i
      rw [← ZMod.natCast_zmod_val i]
      exact hk _
    by_cases h0 : (0 : ZMod (n + 2)) ∈ γ
    · exact Or.inr (eq_univ_iff_forall.2 fun i => (hall i).2 h0)
    · exact Or.inl (eq_empty_iff_forall_notMem.2 fun i hi => h0 ((hall i).1 hi))
  · rintro (rfl | rfl) σ
    · exact prod_empty
    · have h1 : ∏ i, σ (i + 1) = ∏ i, σ i := Equiv.prod_comp (Equiv.addRight 1) σ
      simp only [hpair, prod_mul_distrib, h1, Int.units_mul_self]

/-- **The partition function of a ring** of `N = n + 2` spins:
`Z = (2 cosh β)^N (1 + (∏ J) tanh^N β)`, with `∏ J = ±1`. -/
theorem partitionFunction_ring (n : ℕ) (J : ZMod (n + 2) → ℤˣ) (β : ℝ) :
    partitionFunction (bondEnergy (ringBonds n) J) β
      = (2 * cosh β) ^ (n + 2) * (1 + signValue (∏ i, J i) * tanh β ^ (n + 2)) := by
  classical
  have h : univ.filter (IsBondCycle (ringBonds n)) = {∅, univ} := by
    ext γ
    simp [isBondCycle_ringBonds_iff]
  rw [partitionFunction_eq_sum_cycles, h, sum_pair univ_nonempty.ne_empty.symm]
  simp only [prod_empty, card_empty, pow_zero, mul_one, card_univ, ZMod.card,
    Nat.sub_zero, Nat.sub_self, ← map_prod, map_one, one_mul]
  have hc := (cosh_pos β).ne'
  rw [tanh_eq_sinh_div_cosh, div_pow, mul_pow]
  field_simp

/-! ### The open chain -/

/-- The bonds of an open chain of `n + 1` sites. -/
def chainBonds (n : ℕ) (i : Fin n) : Finset (Fin (n + 1)) := {i.castSucc, i.succ}

/-- **On an open chain the disorder can be gauged away.** -/
theorem exists_gaugeCoupling_chain_eq_one (n : ℕ) (J : Fin n → ℤˣ) :
    ∃ ε : Fin (n + 1) → ℤˣ, gaugeCoupling (chainBonds n) ε J = 1 := by
  set ε : Fin (n + 1) → ℤˣ := Fin.induction 1 (fun i e => J i * e) with hε
  refine ⟨ε, funext fun i => ?_⟩
  have h : ε i.succ = J i * ε i.castSucc := by
    simp only [hε, Fin.induction_succ]
  rw [gaugeCoupling, setChar_apply, chainBonds, prod_pair i.castSucc_lt_succ.ne, h,
    mul_left_comm (ε i.castSucc), ← mul_assoc, Int.units_mul_self, one_mul, Int.units_mul_self,
    Pi.one_apply]

/-- The free energy of an open chain does not depend on the disorder. -/
theorem partitionFunction_chain_eq (n : ℕ) (J J' : Fin n → ℤˣ) (β : ℝ) :
    partitionFunction (bondEnergy (chainBonds n) J) β
      = partitionFunction (bondEnergy (chainBonds n) J') β := by
  have h : ∀ J : Fin n → ℤˣ, partitionFunction (bondEnergy (chainBonds n) J) β
      = partitionFunction (bondEnergy (chainBonds n) 1) β := fun J => by
    obtain ⟨ε, hε⟩ := exists_gaugeCoupling_chain_eq_one n J
    rw [← hε, partitionFunction_gauge]
  rw [h J, h J']

end PhysicsMath.StatisticalMechanics.SpinGlasses
