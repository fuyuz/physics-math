module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-!
# Fermions on a ring with a filled sea

Fermions moving to the right on a ring of length `L` have the states `l ∈ ℤ` of momentum `2πl/L`.
In the model of Tomonaga and Luttinger their energy is linear, `v · 2πl/L`, without a lower bound,
and in the states of interest all levels `l ≤ 0` are filled up to finitely many exceptions.

This file describes such a system by annihilation operators `c l` and creation operators `c' l` on
a complex vector space, and collects what is needed to work with them: on every vector there is a
window `[-M, M]` of levels outside which everything is empty (above) or filled (below).

## Physical assumptions
- The canonical anticommutation relations, from quantum mechanics.
- The **filled sea**: on every vector the levels far above are empty and the levels far below are
  filled. This describes the states considered; it is an input. The linear dispersion, which enters
  through the energy in `NumberEnergy.lean`, is an approximation of a band near one of the two
  points of the Fermi surface.

## Main definitions
- `IsSeaFermions c c'`: the relations and the filled sea
- `IsFilledSea c c' Ω`: in addition `Ω` is the sea, and all vectors are made from it
- `IsWindow c c' v M`: outside `[-M, M]` the vector `v` looks like the sea

## Main results
- `IsSeaFermions.eventually_isWindow`: every vector has all large windows
- `IsSeaFermions.sum_occupation_eq`: the number of occupied levels in a large interval

## Not covered
Adjoints and the Hilbert space: `c' l` is a symbol of its own.

## References
- S. Tomonaga, *Remarks on Bloch's Method of Sound Waves applied to Many-Fermion Problems*,
  Prog. Theor. Phys. **5**, 544 (1950)
- J. M. Luttinger, *An Exactly Soluble Model of a Many-Fermion System*, J. Math. Phys. **4**,
  1154 (1963)
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
-/

@[expose] public section

open Filter Finset

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c c' : ℤ → Module.End ℂ V} {Ω v : V}
  {k l M a b : ℤ}

/-- Fermions with the levels `l ∈ ℤ` above a filled sea: annihilation operators `c l` and creation
operators `c' l` with the canonical anticommutation relations, such that every vector has no
particle far above and no hole far below. -/
structure IsSeaFermions (c c' : ℤ → Module.End ℂ V) : Prop where
  /-- `{c k, c l} = 0`. -/
  anticomm_c : ∀ k l, c k * c l + c l * c k = 0
  /-- `{c' k, c' l} = 0`. -/
  anticomm_c' : ∀ k l, c' k * c' l + c' l * c' k = 0
  /-- `{c k, c' l} = δ_{kl}`. -/
  anticomm : ∀ k l, c k * c' l + c' l * c k = if k = l then 1 else 0
  /-- Far above, all levels are empty. -/
  finite_above : ∀ v : V, ∀ᶠ l in atTop, c l v = 0
  /-- Far below, all levels are filled. -/
  finite_below : ∀ v : V, ∀ᶠ l in atBot, c' l v = 0

/-- Sea fermions with the filled sea `Ω` (all levels `l ≤ 0` occupied, all others empty), from which
all vectors are made. -/
structure IsFilledSea (c c' : ℤ → Module.End ℂ V) (Ω : V) : Prop extends IsSeaFermions c c' where
  /-- No level above zero is occupied in `Ω`. -/
  vacuum_c : ∀ l, 0 < l → c l Ω = 0
  /-- No level at or below zero is empty in `Ω`. -/
  vacuum_c' : ∀ l, l ≤ 0 → c' l Ω = 0
  /-- The only subspace that contains `Ω` and is invariant under all operators is everything. -/
  cyclic : ∀ W : Submodule ℂ V, Ω ∈ W → (∀ l, ∀ w ∈ W, c l w ∈ W) →
    (∀ l, ∀ w ∈ W, c' l w ∈ W) → W = ⊤

/-- Outside the window `[-M, M]` the vector `v` looks like the filled sea. -/
structure IsWindow (c c' : ℤ → Module.End ℂ V) (v : V) (M : ℤ) : Prop where
  /-- The levels above `M` are empty. -/
  above : ∀ l, M < l → c l v = 0
  /-- The levels below `-M` are filled. -/
  below : ∀ l, l < -M → c' l v = 0

/-- The occupation number `n_l = c'_l c_l` of the level `l`. -/
def occupation (c c' : ℤ → Module.End ℂ V) (l : ℤ) : Module.End ℂ V := c' l * c l

namespace IsSeaFermions

theorem c_c (h : IsSeaFermions c c') (k l : ℤ) (x : V) : c k (c l x) = -c l (c k x) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (h.anticomm_c k l) x)

theorem c'_c' (h : IsSeaFermions c c') (k l : ℤ) (x : V) : c' k (c' l x) = -c' l (c' k x) :=
  eq_neg_of_add_eq_zero_left (LinearMap.congr_fun (h.anticomm_c' k l) x)

theorem c_c' (h : IsSeaFermions c c') (k l : ℤ) (x : V) :
    c k (c' l x) = (if k = l then x else 0) - c' l (c k x) := by
  have e := LinearMap.congr_fun (h.anticomm k l) x
  rw [eq_sub_iff_add_eq]
  split_ifs at e ⊢ <;> exact e

/-- For different levels, `c'_l c_k = -c_k c'_l`. -/
theorem c'_c_of_ne (h : IsSeaFermions c c') (hkl : k ≠ l) (x : V)
    : c' l (c k x) = -c k (c' l x) := by
  rw [h.c_c', ite_eq_right hkl, zero_sub, neg_neg]

theorem c_self (h : IsSeaFermions c c') (k : ℤ) (x : V) : c k (c k x) = 0 := by
  have e := h.c_c k k x
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at e
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

theorem c'_self (h : IsSeaFermions c c') (k : ℤ) (x : V) : c' k (c' k x) = 0 := by
  have e := h.c'_c' k k x
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at e
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

/-- **Every vector has a window**, and every larger one is a window too. -/
theorem eventually_isWindow (h : IsSeaFermions c c') (v : V) :
    ∀ᶠ M in atTop, IsWindow c c' v M := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h.finite_above v)
  obtain ⟨B, hB⟩ := eventually_atBot.1 (h.finite_below v)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (-B)] with M h1 h2
  exact ⟨fun l hl => hA l (by omega), fun l hl => hB l (by omega)⟩

theorem occupation_of_c_eq_zero (hv : c l v = 0) : occupation c c' l v = 0 := by
  rw [occupation, mul_apply_eq_comp, hv, map_zero]

theorem occupation_of_c'_eq_zero (h : IsSeaFermions c c') (hv : c' l v = 0) :
    occupation c c' l v = v := by
  have e := h.c_c' l l v
  rw [ite_eq_left rfl, hv, map_zero, eq_comm, sub_eq_zero] at e
  exact e.symm

/-- The number of occupied levels of a large interval `[a, b]`: that of the window, plus one for
every level of the interval below the window. -/
theorem sum_occupation_eq (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hM : 0 ≤ M)
    (ha : a ≤ -M) (hb : M ≤ b) :
    ∑ l ∈ Icc a b, occupation c c' l v
      = (∑ l ∈ Icc (-M) M, occupation c c' l v) + ((-M - a : ℤ) : ℂ) • v := by
  have hsub : Icc (-M) M ⊆ Icc a b := Icc_subset_Icc ha hb
  rw [← sum_sdiff hsub, add_comm]
  congr 1
  have key : ∀ l ∈ Icc a b \ Icc (-M) M, occupation c c' l v = if l < -M then v else 0 := by
    intro l hl
    rw [Finset.mem_sdiff, mem_Icc, mem_Icc] at hl
    split_ifs with hlt
    · exact h.occupation_of_c'_eq_zero (hv.below l hlt)
    · exact occupation_of_c_eq_zero (hv.above l (by omega))
  have hf : (Icc a b \ Icc (-M) M).filter (· < -M) = Ico a (-M) := by
    ext l
    simp only [mem_filter, Finset.mem_sdiff, mem_Icc, mem_Ico]
    omega
  rw [sum_congr rfl key, sum_ite, sum_const_zero, add_zero, sum_const, hf, Int.card_Ico,
    ← Nat.cast_smul_eq_nsmul ℂ]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (show (0 : ℤ) ≤ -M - a by omega)

end IsSeaFermions

end PhysicsMath.CondensedMatter.LuttingerLiquid
