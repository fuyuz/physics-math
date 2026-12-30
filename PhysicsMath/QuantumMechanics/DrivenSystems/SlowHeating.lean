module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.QuantumMechanics.ManyBody.Interaction

/-!
# Exponentially slow heating: a local operator cannot connect distant energies

A finite lattice system with the Hamiltonian `H = ∑ Z, Φ Z`, whose terms act on at most `r` sites
and satisfy `∑_{Z ∋ x} ‖Φ Z‖ ≤ J` at every site, and an operator `A` supported on at most `r m`
sites. The `k`-fold commutator of `H` with `A` grows only like a factorial,

`‖ad_H^k A‖ ≤ ‖A‖ (2Jr)^k m (m+1) ⋯ (m+k-1)`,

and therefore the matrix elements of `A` between eigenstates of very different energies are
exponentially small, **uniformly in the size of the system**:

`|⟨E|A|E'⟩| ≤ ‖A‖ (1-x)^{-m} e^{-x|E-E'|/(2Jr)}`  for `0 ≤ x < 1`.

A local drive whose quanta `ħω` are much larger than `Jr` can therefore heat the system only very
slowly, see `Absorption.lean`.

## Physical assumptions
The interaction describes the system; it is an input. No time evolution is used here. The lattice
has any geometry: only the number of sites of a term matters, not its diameter.

## Main results
- `norm_ad_pow_le`: the nested commutators
- `norm_matrixElement_le`, `norm_matrixElement_le_half`: the matrix elements

## Not covered
The heating time itself, which needs the construction of an effective Hamiltonian by repeated
rotating frames (Abanin, De Roeck, Huveneers, Ho); interactions that act on arbitrarily many sites.

## References
- D. A. Abanin, W. De Roeck, F. Huveneers, *Exponentially Slow Heating in Periodically Driven
  Many-Body Systems*, Phys. Rev. Lett. **115**, 256803 (2015)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace Nat

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]
variable {Φ : Interaction Q} {J : ℝ} {r : ℕ}

/-- The terms that meet the set `X` have a total norm of at most `|X| J`. -/
theorem sum_norm_term_of_not_disjoint_le (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J)
    (X : Finset Λ) : ∑ Z with ¬Disjoint Z X, ‖Φ.term Z‖ ≤ X.card * J := by
  have h : ∀ Z ∈ univ.filter (fun Z => ¬Disjoint Z X),
      ‖Φ.term Z‖ ≤ ∑ x ∈ X, if x ∈ Z then ‖Φ.term Z‖ else 0 := fun Z hZ => by
    obtain ⟨x, hxZ, hxX⟩ := not_disjoint_iff.1 (mem_filter.1 hZ).2
    refine le_trans ?_ (single_le_sum (fun y _ => ?_) hxX)
    · rw [ite_eq_left hxZ]
    · split_ifs
      exacts [norm_nonneg _, le_rfl]
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun Z _ _ => sum_nonneg fun y _ => ?_).trans ?_)
  · split_ifs
    exacts [norm_nonneg _, le_rfl]
  rw [sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul X _ J fun x _ => ?_
  rw [← sum_filter]
  exact hJ x

/-- The commutator with `H` as a linear map, `ad_H A = H A - A H`. -/
noncomputable def commutatorMap (H : Op Q) : Op Q →ₗ[ℂ] Op Q :=
  LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H

theorem commutatorMap_apply (H A : Op Q) : commutatorMap H A = H * A - A * H := rfl

/-- Only the terms that meet the support of `A` contribute to `ad_H A`. -/
theorem commutatorMap_hamiltonian_eq_sum {X : Finset Λ} {A : Op Q} (hA : IsSupportedOn X A) :
    commutatorMap (Φ.hamiltonian : Op Q) A
      = ∑ Z with ¬Disjoint Z X, commutatorMap (Φ.term Z) A := by
  simp only [commutatorMap_apply]
  change (∑ Z, Φ.term Z) * A - A * ∑ Z, Φ.term Z = _
  rw [sum_mul, mul_sum, ← sum_sub_distrib, sum_filter_of_ne]
  intro Z _ hZ hd
  exact hZ (sub_eq_zero.2 ((Φ.supported Z).commute hA hd).eq)

/-- `‖ad_H A‖ ≤ 2 ‖H‖ ‖A‖`. -/
theorem norm_commutatorMap_le (H A : Op Q) : ‖commutatorMap H A‖ ≤ 2 * ‖H‖ * ‖A‖ := by
  rw [commutatorMap_apply]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le H A
  have h2 := norm_mul_le A H
  linarith

/-- **Nested commutators grow like a factorial**:
`‖ad_H^k A‖ ≤ ‖A‖ (2Jr)^k m (m+1) ⋯ (m+k-1)` if the terms act on at most `r` sites, with total
norm at most `J` at every site, and `A` is supported on at most `r m` sites. -/
theorem norm_ad_pow_le (hJ0 : 0 ≤ J) (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) (k : ℕ) {m : ℕ} {X : Finset Λ} {A : Op Q}
    (hA : IsSupportedOn X A) (hX : X.card ≤ r * m) :
    ‖(commutatorMap (Φ.hamiltonian : Op Q) ^ k) A‖
      ≤ ‖A‖ * (2 * J * r) ^ k * m.ascFactorial k := by
  induction k generalizing m X A with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, commutatorMap_hamiltonian_eq_sum hA, map_sum]
    set c : ℝ := 2 * ‖A‖ * ((2 * J * r) ^ k * (m + 1).ascFactorial k) with hc
    have hc0 : 0 ≤ c := by positivity
    have hterm : ∀ Z ∈ univ.filter (fun Z => ¬Disjoint Z X),
        ‖(commutatorMap (Φ.hamiltonian : Op Q) ^ k) (commutatorMap (Φ.term Z) A)‖
          ≤ ‖Φ.term Z‖ * c := by
      intro Z _
      rcases lt_or_ge r Z.card with hZ | hZ
      · rw [hr Z hZ, commutatorMap_apply, zero_mul, mul_zero, sub_zero, map_zero, norm_zero,
          zero_mul]
      have hsupp : IsSupportedOn (Z ∪ X) (commutatorMap (Φ.term Z) A) := by
        have h1 : IsSupportedOn (Z ∪ X) (Φ.term Z) := (Φ.supported Z).mono subset_union_left
        have h2 : IsSupportedOn (Z ∪ X) A := hA.mono subset_union_right
        rw [commutatorMap_apply, sub_eq_add_neg, ← neg_one_smul ℂ (A * Φ.term Z)]
        exact (h1.mul h2).add ((h2.mul h1).smul _)
      have hcard : (Z ∪ X).card ≤ r * (m + 1) := by
        refine (card_union_le _ _).trans ?_
        rw [Nat.mul_succ, add_comm (r * m)]
        exact Nat.add_le_add hZ hX
      refine (ih hsupp hcard).trans ?_
      rw [hc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (norm_commutatorMap_le _ _) (by positivity)) (Nat.cast_nonneg _)).trans_eq ?_
      ring
    have hsum : ∑ Z with ¬Disjoint Z X, ‖Φ.term Z‖ ≤ (r * m : ℕ) * J :=
      (sum_norm_term_of_not_disjoint_le hJ X).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hX) hJ0)
    refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right hsum hc0).trans_eq ?_
    have hf : (m : ℝ) * (m + 1).ascFactorial k = m.ascFactorial (k + 1) := by
      rw [Nat.ascFactorial_succ]
      exact_mod_cast Nat.succ_ascFactorial m k
    rw [hc, ← hf]
    push_cast
    ring

/-! ### Matrix elements between eigenstates -/

/-- `∑ₖ m (m+1) ⋯ (m+k-1) xᵏ / k! = (1-x)^{-m}`. -/
private theorem hasSum_ascFactorial (m : ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    HasSum (fun k => (m.ascFactorial k : ℝ) * x ^ k / k !) ((1 - x)⁻¹ ^ m) := by
  rcases m with _ | M
  · rw [pow_zero]
    refine (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun k => ?_
    rcases k with _ | k
    · simp
    · rw [Nat.zero_ascFactorial]
      simp
  have h := hasSum_choose_mul_geometric_of_norm_lt_one M hx
  rw [one_div, ← inv_pow] at h
  refine h.congr_fun fun k => ?_
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [Nat.ascFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add, add_comm M k]
  push_cast
  field_simp

/-- A matrix element of the commutator between eigenvectors is the difference of the energies
times the matrix element. -/
private theorem inner_ad_pow {H B : Op Q} (hH : IsSelfAdjoint H) {E E' : ℝ}
    {v w : EuclideanSpace ℂ (Config Q)}
    (hv : toEuclideanCLM (𝕜 := ℂ) H v = (E : ℂ) • v)
    (hw : toEuclideanCLM (𝕜 := ℂ) H w = (E' : ℂ) • w) (k : ℕ) :
    ⟪v, toEuclideanCLM (𝕜 := ℂ) ((commutatorMap H ^ k) B) w⟫_ℂ
      = ((E - E' : ℝ) : ℂ) ^ k * ⟪v, toEuclideanCLM (𝕜 := ℂ) B w⟫_ℂ := by
  have hs : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) H) := by
    rw [IsSelfAdjoint, ← map_star, hH.star_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, commutatorMap_apply, map_sub, map_mul,
      map_mul, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right, hw,
      map_smul, inner_smul_right]
    have h := hs.isSymmetric v
      (toEuclideanCLM (𝕜 := ℂ) ((commutatorMap H ^ k) B) w)
    rw [ContinuousLinearMap.coe_coe] at h
    rw [← h, hv, inner_smul_left, Complex.conj_ofReal, ih]
    push_cast
    ring

/-- **Matrix elements between distant energies are exponentially small**: for normalized
eigenvectors of `H` with the energies `E` and `E'`, and `0 ≤ x < 1`,
`|⟨v, A w⟩| ≤ ‖A‖ (1-x)^{-m} e^{-x |E-E'| / (2Jr)}`. The bound does not depend on the number of
sites of the system. -/
theorem norm_matrixElement_le (hJ0 : 0 ≤ J) (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) {m : ℕ} {X : Finset Λ} {A : Op Q}
    (hA : IsSupportedOn X A) (hX : X.card ≤ r * m) {E E' : ℝ}
    {v w : EuclideanSpace ℂ (Config Q)} (hvn : ‖v‖ = 1) (hwn : ‖w‖ = 1)
    (hv : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) v = (E : ℂ) • v)
    (hw : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) w = (E' : ℂ) • w)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ‖⟪v, toEuclideanCLM (𝕜 := ℂ) A w⟫_ℂ‖
      ≤ ‖A‖ * (1 - x)⁻¹ ^ m * Real.exp (-(x * |E - E'| / (2 * J * r))) := by
  set M := ‖⟪v, toEuclideanCLM (𝕜 := ℂ) A w⟫_ℂ‖ with hM
  have hbound : ∀ B : Op Q, ‖⟪v, toEuclideanCLM (𝕜 := ℂ) B w⟫_ℂ‖ ≤ ‖B‖ := fun B => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hvn, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [hwn, mul_one, ← cstar_norm_def]
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have h1x : 1 ≤ (1 - x)⁻¹ ^ m :=
    one_le_pow₀ ((one_le_inv₀ (sub_pos.2 hx1)).2 (sub_le_self 1 hx0))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases eq_or_ne (2 * J * r) 0 with h0 | h0
  · rw [h0, div_zero, Real.exp_zero, mul_one]
    exact (hbound A).trans (le_mul_of_one_le_right (norm_nonneg _) h1x)
  have hD : 0 < 2 * J * r := lt_of_le_of_ne (by positivity) h0.symm
  set y := x * |E - E'| / (2 * J * r) with hy
  have hsum : HasSum (fun k => M * (y ^ k / k !)) (M * Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp y).mul_left M
  refine hasSum_le (fun k => ?_) hsum ((hasSum_ascFactorial m hx).mul_left ‖A‖)
  have h1 : |E - E'| ^ k * M ≤ ‖A‖ * (2 * J * r) ^ k * m.ascFactorial k := by
    have h := (hbound ((commutatorMap (Φ.hamiltonian : Op Q) ^ k) A)).trans
      (norm_ad_pow_le hJ0 hr hJ k hA hX)
    rwa [inner_ad_pow Φ.hamiltonian.2 hv hw, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, ← hM] at h
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ x ^ k / (2 * J * r) ^ k / (k.factorial : ℝ) by positivity)
  have hD' : (2 * J * r) ^ k ≠ 0 := pow_ne_zero _ h0
  have e1 : M * (y ^ k / k !) = x ^ k / (2 * J * r) ^ k / k ! * (|E - E'| ^ k * M) := by
    rw [hy, div_pow, mul_pow]
    ring
  have e2 : ‖A‖ * ((m.ascFactorial k : ℝ) * x ^ k / k !)
      = x ^ k / (2 * J * r) ^ k / k ! * (‖A‖ * (2 * J * r) ^ k * m.ascFactorial k) := by
    field_simp
  rw [e1, e2]
  exact h2

/-- With `x = ½`: `|⟨E|A|E'⟩| ≤ 2^m ‖A‖ e^{-|E-E'|/(4Jr)}`. -/
theorem norm_matrixElement_le_half (hJ0 : 0 ≤ J) (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) {m : ℕ} {X : Finset Λ} {A : Op Q}
    (hA : IsSupportedOn X A) (hX : X.card ≤ r * m) {E E' : ℝ}
    {v w : EuclideanSpace ℂ (Config Q)} (hvn : ‖v‖ = 1) (hwn : ‖w‖ = 1)
    (hv : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) v = (E : ℂ) • v)
    (hw : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) w = (E' : ℂ) • w) :
    ‖⟪v, toEuclideanCLM (𝕜 := ℂ) A w⟫_ℂ‖
      ≤ 2 ^ m * ‖A‖ * Real.exp (-(|E - E'| / (4 * J * r))) := by
  refine (norm_matrixElement_le hJ0 hr hJ hA hX hvn hwn hv hw (x := 1 / 2) (by norm_num)
    (by norm_num)).trans_eq ?_
  rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num, mul_comm ‖A‖,
    show 1 / 2 * |E - E'| / (2 * J * r) = |E - E'| / (4 * J * r) by ring]

end PhysicsMath.QuantumMechanics.DrivenSystems
