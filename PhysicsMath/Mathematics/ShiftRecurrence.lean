module

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Solutions of a linear recurrence that tend to zero

A linear recurrence with constant coefficients is `P(S) u = 0`, with the shift
`(S u) n = u (n + 1)` and a polynomial `P`. If `P` has no zero on the unit circle, the solutions
that tend to zero form a space whose dimension is the number of zeros of `P` in the open unit
disc, counted with multiplicity. Pure mathematics; no physical assumption is used.

## Main definitions
- `shiftEnd`: the shift of sequences
- `decayingSolutions P`

## Main results
- `aeval_shiftEnd_apply`: `(P(S) u) n = ∑ j, P_j u (n + j)`
- `finrank_decayingSolutions`
-/

@[expose] public section

open Filter Polynomial Module
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The shift `(S u) n = u (n + 1)` of sequences. -/
def shiftEnd : Module.End ℂ (ℕ → ℂ) := LinearMap.funLeft ℂ ℂ Nat.succ

theorem shiftEnd_pow_apply (j : ℕ) (u : ℕ → ℂ) (n : ℕ) : (shiftEnd ^ j) u n = u (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shiftEnd ^ j) u (n + 1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

theorem aeval_shiftEnd_apply (P : ℂ[X]) (u : ℕ → ℂ) (n : ℕ) :
    aeval shiftEnd P u n = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * u (n + j) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, shiftEnd_pow_apply, smul_eq_mul]

theorem tendsto_aeval_shiftEnd (P : ℂ[X]) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (aeval shiftEnd P u) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ =>
    (hu.comp (tendsto_add_atTop_nat j)).const_mul (P.coeff j)
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h.congr fun n => (aeval_shiftEnd_apply P u n).symm

/-- The solutions of `P(S) u = 0` that tend to zero. -/
def decayingSolutions (P : ℂ[X]) : Submodule ℂ (ℕ → ℂ) where
  carrier := {u | aeval shiftEnd P u = 0 ∧ Tendsto u atTop (𝓝 0)}
  add_mem' hu hv := ⟨by rw [map_add, hu.1, hv.1, add_zero], by
    have h := hu.2.add hv.2
    rw [add_zero] at h
    exact h⟩
  zero_mem' := ⟨map_zero _, tendsto_const_nhds⟩
  smul_mem' c u hu := ⟨by rw [map_smul, hu.1, smul_zero], by
    have h := hu.2.const_smul c
    rw [smul_zero] at h
    exact h⟩

/-- A forced recurrence `u (n+1) = a u n + v n` with `‖a‖ < 1` and `v → 0` has solutions that
tend to zero. -/
theorem tendsto_zero_of_forced_recurrence {a : ℂ} (ha : ‖a‖ < 1) {u v : ℕ → ℂ}
    (h : ∀ n, u (n + 1) = a * u n + v n) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : 0 < 1 - ‖a‖ := sub_pos.2 ha
  simp only [dist_zero_right]
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 hv (ε / 2 * (1 - ‖a‖)) (by positivity))
  have bound : ∀ m, ‖u (N + m)‖ ≤ ‖a‖ ^ m * ‖u N‖ + ε / 2 := by
    intro m
    induction m with
    | zero => simp [(half_pos hε).le]
    | succ m ih =>
      rw [← Nat.add_assoc, h]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, pow_succ']
      have h2 := mul_le_mul_of_nonneg_left ih (norm_nonneg a)
      have h3 := (hN (N + m) (Nat.le_add_right _ _)).le
      rw [dist_zero_right] at h3
      linear_combination h2 + h3
  have lim : Tendsto (fun m => ‖a‖ ^ m * ‖u N‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha).mul_const ‖u N‖
  obtain ⟨M, hM⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
  refine eventually_atTop.2 ⟨N + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
  have := hM m (by omega)
  have := bound m
  linarith

private theorem aeval_cons_apply (a : ℂ) (s : Multiset ℂ) (u : ℕ → ℂ) :
    aeval shiftEnd ((a ::ₘ s).map fun b => X - C b).prod u
      = aeval shiftEnd (s.map fun b => X - C b).prod (aeval shiftEnd (X - C a) u) := by
  rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, mul_apply_eq_comp]

private theorem aeval_X_sub_C_apply (a : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    aeval shiftEnd (X - C a) u n = u (n + 1) - a * u n := by
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Pi.sub_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- With all roots inside the unit circle every solution tends to zero. -/
private theorem tendsto_of_inside (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ < 1) (u : ℕ → ℂ)
    (h : aeval shiftEnd (s.map fun b => X - C b).prod u = 0) : Tendsto u atTop (𝓝 0) := by
  induction s using Multiset.induction generalizing u with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at h
    rw [h]
    exact tendsto_const_nhds
  | cons a s ih =>
    rw [aeval_cons_apply] at h
    have hv := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) _ h
    refine tendsto_zero_of_forced_recurrence (hs a (Multiset.mem_cons_self a s)) (fun n => ?_) hv
    rw [aeval_X_sub_C_apply]
    ring

/-- With all roots outside the unit circle only zero tends to zero. -/
private theorem eq_zero_of_outside (s : Multiset ℂ) (hs : ∀ a ∈ s, 1 ≤ ‖a‖) (u : ℕ → ℂ)
    (h : aeval shiftEnd (s.map fun b => X - C b).prod u = 0) (hu : Tendsto u atTop (𝓝 0)) :
    u = 0 := by
  induction s using Multiset.induction generalizing u with
  | empty =>
    rwa [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self] at h
  | cons a s ih =>
    rw [aeval_cons_apply] at h
    have hv := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) _ h
      (tendsto_aeval_shiftEnd _ hu)
    have step : ∀ n, u (n + 1) = a * u n := fun n => by
      have := congrFun hv n
      rwa [aeval_X_sub_C_apply, Pi.zero_apply, sub_eq_zero] at this
    have geo : ∀ n, u n = a ^ n * u 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [step, ih, pow_succ']; ring
    have h0 : ‖u 0‖ ≤ 0 := by
      refine ge_of_tendsto' (by simpa using hu.norm) fun n => ?_
      rw [geo n, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (one_le_pow₀ (hs a (Multiset.mem_cons_self a s)))
    funext n
    rw [geo n, norm_le_zero_iff.1 h0, mul_zero, Pi.zero_apply]

/-- The solutions of a recurrence with a monic polynomial form a space whose dimension is the
degree. -/
theorem finrank_ker_aeval_shiftEnd {Q : ℂ[X]} (hQ : Q.Monic) :
    finrank ℂ (LinearMap.ker (aeval shiftEnd Q)) = Q.natDegree := by
  let E : LinearRecurrence ℂ := ⟨Q.natDegree, fun i => -Q.coeff i⟩
  have e : LinearMap.ker (aeval shiftEnd Q) = E.solSpace := by
    ext u
    change aeval shiftEnd Q u = 0 ↔ ∀ n, u (n + Q.natDegree)
      = ∑ i : Fin Q.natDegree, -Q.coeff i * u (n + i)
    rw [funext_iff]
    refine forall_congr' fun n => ?_
    rw [aeval_shiftEnd_apply, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul, Pi.zero_apply,
      Fin.sum_univ_eq_sum_range (fun i => -Q.coeff i * u (n + i))]
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [add_comm, add_eq_zero_iff_eq_neg]
  rw [e, finrank, E.solSpace_rank, Cardinal.toNat_natCast]

/-- **The number of independent solutions that tend to zero** is the number of zeros of the
polynomial in the open unit disc, counted with multiplicity, if no zero is on the unit circle. -/
theorem finrank_decayingSolutions {P : ℂ[X]} (hP : P ≠ 0) (h : ∀ z ∈ P.roots, ‖z‖ ≠ 1) :
    finrank ℂ (decayingSolutions P) = P.roots.countP (‖·‖ < 1) := by
  set s := P.roots.filter (‖·‖ < 1) with hs
  set t := P.roots.filter (fun a => ¬‖a‖ < 1) with ht
  set Q := (s.map fun b => X - C b).prod with hQ
  set R := (t.map fun b => X - C b).prod with hR
  have hQm : Q.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have split : P = C P.leadingCoeff * (R * Q) := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    rw [hQ, hR, hs, ht, mul_comm (Multiset.prod _), ← Multiset.prod_add, ← Multiset.map_add,
      Multiset.filter_add_not]
  have app : ∀ u, aeval shiftEnd P u = P.leadingCoeff • aeval shiftEnd R (aeval shiftEnd Q u) := by
    intro u
    conv_lhs => rw [split]
    rw [map_mul, map_mul, aeval_C, mul_apply_eq_comp, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
  have e : decayingSolutions P = LinearMap.ker (aeval shiftEnd Q) := by
    ext u
    change aeval shiftEnd P u = 0 ∧ Tendsto u atTop (𝓝 0) ↔ aeval shiftEnd Q u = 0
    rw [app, smul_eq_zero, or_iff_right (leadingCoeff_ne_zero.2 hP)]
    constructor
    · rintro ⟨h1, h2⟩
      refine eq_zero_of_outside t (fun a ha => ?_) _ h1 (tendsto_aeval_shiftEnd _ h2)
      rw [ht, Multiset.mem_filter] at ha
      exact le_of_lt (lt_of_le_of_ne (not_lt.1 ha.2) (h a ha.1).symm)
    · intro h1
      refine ⟨by rw [h1, map_zero], tendsto_of_inside s (fun a ha => ?_) u h1⟩
      rw [hs, Multiset.mem_filter] at ha
      exact ha.2
  rw [e, finrank_ker_aeval_shiftEnd hQm, hQ, natDegree_multiset_prod_X_sub_C_eq_card, hs,
    Multiset.countP_eq_card_filter]

end PhysicsMath.Mathematics
