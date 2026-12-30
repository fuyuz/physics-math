module

public import PhysicsMath.CondensedMatter.QuantumSpins.WeaklyCoupled.Examples.Rung

/-!
# The spin ladder with two legs has a gap

Two antiferromagnetic Heisenberg chains of spins ½, the legs, joined by antiferromagnetic bonds
`J_⊥` between the spins with the same position, the rungs:
`H = J_⊥ ∑_x S_(x,0) · S_(x,1) + J ∑_(x,a) S_(x,a) · S_(x+1,a)`, with `x ∈ ℤ/2L`.

**If `0 ≤ J ≤ J_⊥ / (4800 log 4800)`, every ladder of even length `2L ≥ 4` has a unique ground
state and a gap of at least `J_⊥ log 19 / log 4800`.** The constants are poor, but they do not
depend on the length. A leg alone cannot have both a unique ground state and a gap that stays
open, by the theorem of Lieb, Schultz and Mattis (`liebSchultzMattis`): the rungs open the gap.

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `ladderCoupling J_⊥ J`

## Main results
- `ladder_gap`

## Not covered
Ladders of odd length, open ladders, couplings of the legs comparable with those of the rungs
(for which numerical computations show a gap too).

## References
- E. Dagotto, T. M. Rice, Science 271, 618 (1996)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpins

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody

variable {L : ℕ} [NeZero L]

/-- The couplings of the ladder on the sites `(x, a)`: `J_⊥` on the rungs, `J` along the legs. -/
def ladderCoupling (Jr J : ℝ) (x y : ZMod (2 * L) × Fin 2) : ℝ :=
  (if y = (x.1, 1) ∧ x.2 = 0 then Jr else 0) + (if y = (x.1 + 1, x.2) then J else 0)

/-- The Hamiltonian of the ladder as a sum over the rungs and over the bonds of the legs. -/
theorem heisenberg_ladderCoupling (Jr J : ℝ) :
    heisenberg 1 (ladderCoupling (L := L) Jr J)
      = (Jr : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 0) (x, 1)
        + (J : ℂ) • ∑ x : ZMod (2 * L), ∑ a : Fin 2, spinDot 1 (x, a) (x + 1, a) := by
  have h : ∀ x : ZMod (2 * L) × Fin 2,
      ∑ y, (ladderCoupling Jr J x y : ℂ) • spinDot 1 x y
        = (if x.2 = 0 then (Jr : ℂ) • spinDot 1 x (x.1, 1) else 0)
          + (J : ℂ) • spinDot 1 x (x.1 + 1, x.2) := by
    intro x
    simp only [ladderCoupling, ofReal_add, add_smul, sum_add_distrib, ite_and, apply_ite ofReal,
      ofReal_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  simp only [heisenberg, h, sum_add_distrib]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero,
    ite_false, add_zero, smul_add, smul_sum, sum_add_distrib]

private theorem sum_rungs_eq (Jr c : ℝ) (hc : c = Jr * (3 / 2 * L)) :
    (Jr : ℂ) • ∑ j : ZMod L, ∑ b : Fin 2,
        (spinDot 1 (rungSites (j, b, 0)) (rungSites (j, b, 1)) + (3 / 4 : ℂ) • 1)
      = (Jr : ℂ) • ∑ x : ZMod (2 * L), spinDot 1 (x, 0) (x, 1) + (c : ℂ) • 1 := by
  have hconst : (Jr : ℂ) • ∑ _j : ZMod L, ∑ _b : Fin 2,
        (3 / 4 : ℂ) • (1 : SpinOp (ZMod (2 * L) × Fin 2) 1) = (c : ℂ) • 1 := by
    simp only [sum_const, card_univ, ZMod.card, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    congr 1
    rw [hc]
    push_cast
    ring
  have h := sum_ringSites (L := L) fun x => spinDot 1 (x, (0 : Fin 2)) (x, 1)
  refine Eq.trans ?_ (congrArg (fun S => (Jr : ℂ) • S + (c : ℂ) • 1) h.symm)
  rw [← hconst, ← smul_add]
  simp only [rungSites_apply, Fin.sum_univ_two (f := fun b : Fin 2 => _ + _),
    Fin.sum_univ_two (f := fun _ : Fin 2 => _), sum_add_distrib]
  congr 1
  abel

private theorem sum_legs_eq (J : ℝ) :
    (J : ℂ) • ∑ x : ZMod (2 * L), ∑ a : Fin 2, spinDot 1 (x, a) (x + 1, a)
      = (J : ℂ) • ∑ j : ZMod L, ∑ s : Fin 2,
          spinDot 1 (rungSites (j, 0, s)) (rungSites (j, 1, s))
        + (J : ℂ) • ∑ j : ZMod L, ∑ s : Fin 2,
          spinDot 1 (rungSites (j + 1, 0, s)) (rungSites (j, 1, s)) := by
  have h := sum_ringSites (L := L) fun x => ∑ a : Fin 2, spinDot 1 (x, a) (x + 1, a)
  have h0 : ∀ (j : ZMod L) (s : Fin 2),
      spinDot 1 (ringSites (j, 0), s) (ringSites (j, 0) + 1, s)
        = spinDot 1 (rungSites (j, 0, s)) (rungSites (j, 1, s)) := fun j s => by
    rw [ringSites_add_one_left, rungSites_apply, rungSites_apply]
  have h1 : ∀ (j : ZMod L) (s : Fin 2),
      spinDot 1 (ringSites (j, 1), s) (ringSites (j, 1) + 1, s)
        = spinDot 1 (rungSites (j + 1, 0, s)) (rungSites (j, 1, s)) := fun j s => by
    rw [ringSites_add_one_right, spinDot_comm, rungSites_apply, rungSites_apply]
  simp only [h0, h1] at h
  rw [h, smul_add]

/-- **The spin ladder has a gap**: for `0 ≤ J ≤ J_⊥ / (4800 log 4800)` every ladder of even length
`2L ≥ 4` has a unique ground state and a gap of at least `J_⊥ log 19 / log 4800`. -/
theorem ladder_gap {Jr J : ℝ} (hJr : 0 < Jr) (hJ : 0 ≤ J)
    (hweak : J ≤ Jr / (4800 * Real.log 4800)) (hL : 2 ≤ L) :
    ∃ E₀ ψ, IsGroundStateWithGap (heisenberg 1 (ladderCoupling (L := L) Jr J)) E₀
      (Jr * Real.log 19 / Real.log 4800) ψ := by
  have h := rungBonds_hamiltonian_submatrix (L := L) Jr (Equiv.refl _) univ univ hJ
  have hw : J * (3 * (2 : ℕ) / 4) ≤ Jr / (3200 * Real.log 4800) := by
    have e : Jr / (3200 * Real.log 4800) = Jr / (4800 * Real.log 4800) * (3 / 2) := by ring
    rw [e, Nat.cast_ofNat, show (3 : ℝ) * 2 / 4 = 3 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right hweak (by norm_num)
  obtain ⟨E₀, ψ, hg⟩ := exists_isGroundStateWithGap_rungBonds (L := L) hJr hJ (Equiv.refl _)
    (Se := univ) (So := univ) (m := 2) le_rfl le_rfl hw hL
  set c : ℝ := Jr * (3 / 2 * L) with hc
  have e : ((spinBonds 1 (rungTerm Jr) (isHermitian_rungTerm Jr) (Equiv.refl _) univ univ
        J).hamiltonian L).submatrix (pairConfig 1 rungSites) (pairConfig 1 rungSites)
      = heisenberg 1 (ladderCoupling (L := L) Jr J) + (c : ℂ) • 1 := by
    rw [h, heisenberg_ladderCoupling, sum_rungs_eq Jr c rfl, sum_legs_eq]
    simp only [Equiv.refl_apply]
    abel
  rw [e] at hg
  have h' := hg.add_smul_one (-c)
  rw [ofReal_neg, neg_smul, add_neg_cancel_right] at h'
  exact ⟨_, _, h'⟩

end PhysicsMath.CondensedMatter.QuantumSpins
