module

public import PhysicsMath.CondensedMatter.SpinIce.ResidualEntropy
public import PhysicsMath.Mathematics.OrientationPaths

/-!
# Spin ice: magnetic charges

The excitations of the ice states are tetrahedra which violate the ice rule. Their charge
`q = (number of spins in - number out)/2` is an integer in `{-2, …, 2}`, the exchange energy is a
constant plus `Δ ∑ q²` with `Δ = 2K/3`, and the charges add up to zero. Turning one spin of an ice
state makes a charge `+1` and a charge `-1` on the two tetrahedra which share it, at the cost `2Δ`.
Turning further spins along a directed path moves one of them away: **the energy does not depend on
the length or the course of the path**, the charges are deconfined (Castelnovo, Moessner, Sondhi
2008). Two states with the same charges differ by closed loops of spins which point in the same
sense along the loop; in particular every ice state is obtained from every other one by turning such
loops.

The ice rule is a law of Gauss: the spins crossing the boundary of any set of tetrahedra, counted
with their direction, add up to twice the charge inside (Henley 2010).

A spin is a magnetic dipole which points from one tetrahedron to the other, with its positive
magnetic pole at the side it points to; hence `q > 0` if more spins point into a tetrahedron than
out of it.

## Physical assumptions
Those of `ResidualEntropy.lean`. The distance of the charges is the distance in the graph; the
long-range dipolar force between them is treated in `Dumbbells.lean`.

## Main results
- `sum_charge_eq_zero`, `flux_eq_two_mul_sum_charge`: neutrality and Gauss's law
- `charge_reverse`, `energy_reverse_of_isIce`: a path of turned spins carries a charge `+1` at its
  start and `-1` at its end, at the energy `2Δ` whatever its length
- `charge_reverse_single`: turning one spin of an ice state
- `charge_eq_iff_reflTransGen`, `reflTransGen_of_isIce`: states with the same charges are connected
  by turning closed loops

## Not covered
Sectors of a crystal on a torus: the flux through a section is unchanged by turning loops which
can be contracted. The graph carries no geometry here. The dynamics of the charges.

## References
- C. Castelnovo, R. Moessner, S. L. Sondhi, *Magnetic monopoles in spin ice*, Nature **451**, 42
  (2008)
- C. L. Henley, *The "Coulomb phase" in frustrated systems*, Annu. Rev. Condens. Matter Phys. **1**,
  179 (2010)
-/

@[expose] public section

open Finset Equiv
open PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.SpinIce

variable {V : Type*} [DecidableEq V] (C : Crystal V)

/-- The state obtained from `s` by turning the spins of the list `p`. -/
def Crystal.reverse (s : C.State) (p : List (V × Fin 4)) : C.State :=
  ⟨reversePath C.bond s.1 p, isAlternating_reversePath C.isPairing s.2 p⟩

section Finite

variable [Fintype V]

/-- **The charges add up to zero** in every state. -/
theorem sum_charge_eq_zero (s : C.State) : ∑ a, charge s.1 a = 0 := by
  have h : ∑ a, netInflow Prod.fst s.1 a = ∑ x, spinSign (s.1 x) := by
    simp only [netInflow, spinSign]
    exact sum_fiberwise univ Prod.fst fun x => if s.1 x then (1 : ℤ) else -1
  have h0 : ∑ x, spinSign (s.1 x) = 0 := by
    have : ∑ x, spinSign (s.1 (C.bond x)) = ∑ x, spinSign (s.1 x) :=
      Equiv.sum_comp C.bond fun x => spinSign (s.1 x)
    simp only [s.2 _, spinSign_not, sum_neg_distrib] at this
    omega
  simp only [netInflow_eq_two_mul_charge, ← mul_sum, h0] at h
  omega

/-- The flux of spins into the set `A` of tetrahedra: the sum over the spins which leave `A`, seen
from inside, of `+1` if they point into `A` and `-1` if they point out of it. -/
def flux (A : Finset V) (s : V × Fin 4 → Bool) : ℤ :=
  ∑ x with x.1 ∈ A ∧ (C.bond x).1 ∉ A, spinSign (s x)

/-- **Gauss's law**: the flux into a set of tetrahedra is twice the charge inside. In an ice state
it vanishes for every set. -/
theorem flux_eq_two_mul_sum_charge (A : Finset V) (s : C.State) :
    flux C A s.1 = 2 * ∑ a ∈ A, charge s.1 a := by
  have h : ∑ x with x.1 ∈ A, spinSign (s.1 x) = 2 * ∑ a ∈ A, charge s.1 a := by
    rw [mul_sum, ← sum_fiberwise_of_maps_to (s := univ.filter fun x : V × Fin 4 => x.1 ∈ A)
      (t := A) (g := Prod.fst) fun x hx => (mem_filter.1 hx).2]
    refine sum_congr rfl fun a ha => ?_
    rw [← netInflow_eq_two_mul_charge, netInflow, filter_filter]
    exact sum_congr (filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ ha, h⟩⟩) fun _ _ => rfl
  -- the spins with both ends in `A` cancel
  have h0 : ∑ x with x.1 ∈ A ∧ (C.bond x).1 ∈ A, spinSign (s.1 x) = 0 := by
    have : ∑ x with x.1 ∈ A ∧ (C.bond x).1 ∈ A, spinSign (s.1 x)
        = ∑ x with x.1 ∈ A ∧ (C.bond x).1 ∈ A, -spinSign (s.1 x) := by
      refine sum_nbij' C.bond C.bond (fun x hx => ?_) (fun x hx => ?_)
        (fun x _ => C.isPairing.apply_apply x) (fun x _ => C.isPairing.apply_apply x)
        (fun x _ => by rw [s.2, spinSign_not, neg_neg])
      all_goals
        simp [C.isPairing.apply_apply] at hx ⊢
        exact hx.symm
    rw [sum_neg_distrib] at this
    omega
  rw [← h, ← sum_filter_add_sum_filter_not (univ.filter fun x : V × Fin 4 => x.1 ∈ A)
    (fun x => (C.bond x).1 ∈ A), filter_filter, filter_filter, h0, zero_add, flux]

end Finite

/-- **Turning the spins of a directed path** from `a` to `b` adds a charge `+1` at `a` and a charge
`-1` at `b`. -/
theorem charge_reverse [Fintype V] (s : C.State) {p : List (V × Fin 4)} {a b : V}
    (hd : DistinctEdges C.bond p) (hp : IsDirectedPath C.bond Prod.fst s.1 a b p) (c : V) :
    charge (C.reverse s p).1 c
      = charge s.1 c + ((if a = c then 1 else 0) - if b = c then 1 else 0) := by
  have h := netInflow_reversePath C.isPairing s.2 hd hp c
  rw [netInflow_eq_two_mul_charge, netInflow_eq_two_mul_charge] at h
  simp only [Crystal.reverse]
  omega

/-- **The energy of a pair of charges does not depend on their distance**: turning the spins of
any directed path between two different tetrahedra of an ice state costs `2Δ = 4K/3`. -/
theorem energy_reverse_of_isIce [Fintype V] (K : ℝ) {s : C.State} (hs : IsIce s.1)
    {p : List (V × Fin 4)} {a b : V} (hab : a ≠ b) (hd : DistinctEdges C.bond p)
    (hp : IsDirectedPath C.bond Prod.fst s.1 a b p) :
    energy C K (C.reverse s p) = energy C K s + 2 * (2 * K / 3) := by
  have hq : ∀ c, (charge (C.reverse s p).1 c : ℝ) ^ 2
      = (if a = c then 1 else 0) + if b = c then 1 else 0 := by
    intro c
    rw [charge_reverse C s hd hp, hs c]
    by_cases h1 : a = c
    · have h2 : b ≠ c := fun h2 => hab (h1.trans h2.symm)
      simp [h1, h2]
    · by_cases h2 : b = c <;> simp [h1, h2]
  have h0 : ∀ c, (charge s.1 c : ℝ) ^ 2 = 0 := fun c => by simp [hs c]
  rw [energy_eq, energy_eq, sum_congr rfl fun c _ => hq c, sum_congr rfl fun c _ => h0 c,
    sum_add_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _),
    sum_const_zero]
  ring

/-- **Turning one spin** of an ice state, which points from the tetrahedron `x.1` to another one,
makes a charge `+1` at `x.1` and a charge `-1` at the other. -/
theorem charge_reverse_single [Fintype V] {s : C.State} (hs : IsIce s.1) {x : V × Fin 4}
    (hx : s.1 x = false) (c : V) :
    charge (C.reverse s [x]).1 c
      = (if x.1 = c then 1 else 0) - if (C.bond x).1 = c then 1 else 0 := by
  rw [charge_reverse C s (a := x.1) (b := (C.bond x).1)
    (List.pairwise_singleton _ _) ⟨rfl, hx, rfl⟩, hs c, zero_add]

/-- Two states have the same charges if and only if one is obtained from the other by turning the
spins of directed closed paths, one after the other. -/
theorem charge_eq_iff_reflTransGen [Fintype V] (s t : C.State) :
    (∀ a, charge s.1 a = charge t.1 a)
      ↔ Relation.ReflTransGen (ReversesLoop C.bond Prod.fst) s.1 t.1 := by
  rw [← netInflow_eq_iff_reflTransGen C.isPairing s.2 t.2]
  refine forall_congr' fun a => ?_
  rw [netInflow_eq_two_mul_charge, netInflow_eq_two_mul_charge]
  omega

/-- **Every ice state can be reached from every other one** by turning closed loops along which the
spins point in the same sense. -/
theorem reflTransGen_of_isIce [Fintype V] {s t : C.State} (hs : IsIce s.1) (ht : IsIce t.1) :
    Relation.ReflTransGen (ReversesLoop C.bond Prod.fst) s.1 t.1 :=
  (charge_eq_iff_reflTransGen C s t).1 fun a => by rw [hs a, ht a]

end PhysicsMath.CondensedMatter.SpinIce
