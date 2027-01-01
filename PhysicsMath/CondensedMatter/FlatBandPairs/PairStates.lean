module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import PhysicsMath.CondensedMatter.FlatBandPairs.ProjectedOperators

/-!
# The states of many pairs: norms and long-range order

For the states `ψₘ = (η†)ᵐ Ω` of `ProjectedOperators.lean`, with `r = tr P` states in the band,

`|ψₘ₊₁|² = (m+1)(r - m) |ψₘ|²`,

so they do not vanish for `m ≤ r`. The correlation of the pairs `p_i = c̄_{i↓} c̄_{i↑}` at two
sites is

`⟨p_i† p_j⟩ = [m (r - m) P i i · P j j + m (m - 1) |P i j|²] / (r (r - 1))`.

The first term does not depend on the distance of the sites: **off-diagonal long-range order** for
`0 < m < r`.

## Physical assumptions
Those of `ProjectedOperators.lean`, with a vacuum.

## Main results
- `annihilate_spinUp_pairState`, `annihilate_pair_pairState`
- `inner_pairState_succ`, `pairState_ne_zero`
- `inner_pairState_pairOperator`, `inner_annihilatedPair`
- `inner_pairCorrelation`: **the correlation of the pairs**

## References
- J. Herzog-Arbeitman, A. Chew, K.-E. Huhtinen, P. Törmä, B. A. Bernevig, *Many-body
  superconductivity in topological flat bands*, arXiv:2209.00007 (2022)
- M. Tovmasyan, S. Peotta, P. Törmä, S. D. Huber, *Effective theory and emergent SU(2) symmetry in
  the flat bands of attractive Hubbard models*, Phys. Rev. B **94**, 245149 (2016)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset ContinuousLinearMap
open PhysicsMath.QuantumFieldTheory.FermionicFock
open scoped InnerProductSpace ComplexConjugate

variable {Λ : Type*} [Fintype Λ] {U ν : ℝ}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {a : EuclideanSpace ℂ (Λ × Fin 2) → (K →L[ℂ] K)} {P : Matrix Λ Λ ℂ} {Ω : K}

variable (h : IsCAR a) (hP : IsStarProjection P) (hΩ : ∀ f, a f Ω = 0)
include h hP hΩ

/-! ### The states do not vanish -/

/-- `c_{u↑} (η†)^{m+1} Ω = (m+1) (η†)^m c†_{conj u ↓} Ω`. -/
theorem annihilate_spinUp_pairState {u : Λ → ℂ} (hu : P *ᵥ u = u) (m : ℕ) :
    a (spinUp u) (pairState a P Ω (m + 1))
      = (m + 1 : ℂ) • (etaBand a P ^ m) (star (a (spinDown u)) Ω) := by
  have step : ∀ ψ, a (spinUp u) (etaBand a P ψ)
      = etaBand a P (a (spinUp u) ψ) + star (a (spinDown u)) ψ := fun ψ => by
    have := DFunLike.congr_fun (annihilate_up_eta h hP hu) ψ
    simpa only [mul_apply_eq_comp, _root_.add_apply] using this
  have move : ∀ n : ℕ, star (a (spinDown u)) (pairState a P Ω n)
      = (etaBand a P ^ n) (star (a (spinDown u)) Ω) := fun n => by
    have := DFunLike.congr_fun ((commute_star_eta (P := P) h (spinDown u)).pow_right n).eq Ω
    simpa only [mul_apply_eq_comp, pairState] using this
  induction m with
  | zero =>
    rw [pairState_succ, step]
    simp [pairState, hΩ]
  | succ m ih =>
    have p : etaBand a P ((etaBand a P ^ m) (star (a (spinDown u)) Ω))
        = (etaBand a P ^ (m + 1)) (star (a (spinDown u)) Ω) := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pairState_succ, step, ih, map_smul, p, move]
    conv_rhs => rw [show ((m + 1 : ℕ) : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) + 1 from rfl, add_smul,
      one_smul]
    rw [Nat.cast_add_one]

/-- Annihilating a pair of band states from `(η†)^{m+2} Ω`. -/
theorem annihilate_pair_pairState {u v : Λ → ℂ} (hu : P *ᵥ u = u) (hv : P *ᵥ v = v) (m : ℕ) :
    (star (pairOperator a u v)) (pairState a P Ω (m + 2))
      = ((m + 2) * (star u ⬝ᵥ v)) • pairState a P Ω (m + 1)
        - ((m + 2) * (m + 1) : ℂ) • pairOperator a v u (pairState a P Ω m) := by
  have e : star (pairOperator a u v) = a (spinDown v) * a (spinUp u) := by
    rw [pairOperator, star_mul, star_star, star_star]
  have step : ∀ ψ, a (spinDown v) (etaBand a P ψ)
      = etaBand a P (a (spinDown v) ψ) - star (a (spinUp v)) ψ := fun ψ => by
    have := DFunLike.congr_fun (annihilate_down_eta h hP hv) ψ
    simpa only [mul_apply_eq_comp, sub_apply] using this
  have move : ∀ (n : ℕ) (f : EuclideanSpace ℂ (Λ × Fin 2)) (ψ : K),
      star (a f) ((etaBand a P ^ n) ψ) = (etaBand a P ^ n) (star (a f) ψ) := fun n f ψ => by
    have := DFunLike.congr_fun ((commute_star_eta (P := P) h f).pow_right n).eq ψ
    simpa only [mul_apply_eq_comp] using this
  -- `c_{v↓}` through `(η†)^n`
  have down : ∀ (n : ℕ) (ψ : K), a (spinDown v) ((etaBand a P ^ (n + 1)) ψ)
      = (etaBand a P ^ (n + 1)) (a (spinDown v) ψ)
        - (n + 1 : ℂ) • (etaBand a P ^ n) (star (a (spinUp v)) ψ) := by
    intro n
    induction n with
    | zero => intro ψ; simp [step]
    | succ n ih =>
      intro ψ
      have s : ∀ (k : ℕ) (χ : K),
          etaBand a P ((etaBand a P ^ k) χ) = (etaBand a P ^ (k + 1)) χ := fun k χ => by
        rw [pow_succ', mul_apply_eq_comp]
      rw [← s (n + 1), step, ih, map_sub, map_smul, s, s, move, Nat.cast_add_one,
        add_smul ((n : ℂ) + 1), one_smul]
      abel
  have vac : a (spinDown v) (star (a (spinDown u)) Ω) = (star u ⬝ᵥ v) • Ω := by
    have := DFunLike.congr_fun (h.anticomm_star (spinDown v) (spinDown u)) Ω
    simpa only [_root_.add_apply, mul_apply_eq_comp, hΩ, map_zero, add_zero,
      _root_.smul_apply, one_apply_eq_self, inner_spinDown] using this
  rw [e, mul_apply_eq_comp, annihilate_spinUp_pairState h hP hΩ hu, map_smul,
    down, vac, map_smul, smul_sub, smul_smul, smul_smul, ← pairState]
  have last : (etaBand a P ^ m) (star (a (spinUp v)) (star (a (spinDown u)) Ω))
      = pairOperator a v u (pairState a P Ω m) := by
    have := DFunLike.congr_fun ((commute_pair_eta (P := P) h v u).pow_right m).eq Ω
    simpa only [mul_apply_eq_comp, pairState, pairOperator] using this.symm
  rw [last]
  push_cast
  ring_nf

/-- **The norms**: `|(η†)^{m+1} Ω|² = (m+1)(tr P - m) |(η†)^m Ω|²`. -/
theorem inner_pairState_succ (m : ℕ) :
    ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ
      = (m + 1) * (P.trace - m) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ := by
  have split : ∀ (n : ℕ) (χ : K), ⟪χ, pairState a P Ω (n + 1)⟫_ℂ
      = ∑ i, ⟪χ, pairOperator a (siteState P i) (siteState P i) (pairState a P Ω n)⟫_ℂ :=
    fun n χ => by rw [pairState_succ, etaBand, _root_.sum_apply, inner_sum]
  have adj : ∀ (X : K →L[ℂ] K) (x y : K), ⟪x, X y⟫_ℂ = ⟪(star X) x, y⟫_ℂ := fun X x y => by
    rw [star_eq_adjoint, adjoint_inner_left]
  have diag : ∀ i, star (siteState P i) ⬝ᵥ siteState P i = P i i := fun i =>
    dotProduct_siteState hP i i
  have real : ∀ i, conj (P i i) = P i i := fun i =>
    (show P.IsHermitian from hP.isSelfAdjoint).apply i i
  rw [split]
  rcases m with _ | m
  · have e : ∀ i, (star (pairOperator a (siteState P i) (siteState P i))) (pairState a P Ω 1)
        = P i i • pairState a P Ω 0 := fun i => by
      have e : star (pairOperator a (siteState P i) (siteState P i))
          = a (spinDown (siteState P i)) * a (spinUp (siteState P i)) := by
        rw [pairOperator, star_mul, star_star, star_star]
      have vac := DFunLike.congr_fun
        (h.anticomm_star (spinDown (siteState P i)) (spinDown (siteState P i))) Ω
      simp only [_root_.add_apply, mul_apply_eq_comp, hΩ, map_zero, add_zero,
        _root_.smul_apply, one_apply_eq_self, inner_spinDown, diag] at vac
      rw [e, mul_apply_eq_comp,
        annihilate_spinUp_pairState h hP hΩ (mulVec_siteState hP i), pow_zero]
      simpa [pairState] using vac
    simp only [adj, e, inner_smul_left, real, ← sum_mul, Nat.cast_zero, zero_add, sub_zero,
      one_mul]
    rfl
  · have e := fun i => annihilate_pair_pairState h hP hΩ (mulVec_siteState (P := P) hP i)
      (mulVec_siteState hP i) m
    have term : ∀ i, ⟪pairState a P Ω (m + 1 + 1),
          pairOperator a (siteState P i) (siteState P i) (pairState a P Ω (m + 1))⟫_ℂ
        = (m + 2) * P i i * ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ
          - (m + 2) * (m + 1) * ⟪pairOperator a (siteState P i) (siteState P i)
            (pairState a P Ω m), pairState a P Ω (m + 1)⟫_ℂ := fun i => by
      rw [adj, e, inner_sub_left, inner_smul_left, inner_smul_left, diag, map_mul, real]
      simp [map_ofNat]
    have total : ∑ i, ⟪pairOperator a (siteState P i) (siteState P i) (pairState a P Ω m),
          pairState a P Ω (m + 1)⟫_ℂ
        = ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ := by
      rw [← sum_inner, ← _root_.sum_apply, ← etaBand, ← pairState_succ]
    rw [sum_congr rfl fun i _ => term i, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
      total]
    have tr : ∑ i, P i i = P.trace := rfl
    rw [tr]
    push_cast
    ring

omit h hP hΩ in
/-- The trace of a projection is its rank. -/
private theorem trace_eq_rank (hP : IsStarProjection P) : P.trace = (P.rank : ℂ) := by
  classical
  have proj : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    refine ⟨fun x => LinearMap.mem_range_self _ _, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hP.isIdempotentElem.eq]
  rw [← trace_mulVecLin_eq, proj.trace, finrank_range_mulVecLin]

/-- **The states of `m ≤ rank P` pairs do not vanish.** -/
theorem pairState_ne_zero (hn : Ω ≠ 0) {m : ℕ} (hm : m ≤ P.rank) : pairState a P Ω m ≠ 0 := by
  have tr := trace_eq_rank hP
  induction m with
  | zero => simpa [pairState] using hn
  | succ m ih =>
    intro h0
    have e := inner_pairState_succ h hP hΩ m
    rw [h0, inner_zero_left, tr] at e
    have c1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    have c2 : (P.rank : ℂ) - m ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne (by omega))
    exact ih (by omega) (inner_self_eq_zero.1
      ((mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero c1 c2)))

/-! ### The correlation of the pairs -/

/-- Annihilating a pair of band states from `η† Ω`. -/
theorem annihilate_pair_pairState_one {u v : Λ → ℂ} (hu : P *ᵥ u = u) :
    (star (pairOperator a u v)) (pairState a P Ω 1) = (star u ⬝ᵥ v) • pairState a P Ω 0 := by
  have e : star (pairOperator a u v) = a (spinDown v) * a (spinUp u) := by
    rw [pairOperator, star_mul, star_star, star_star]
  have vac : a (spinDown v) (star (a (spinDown u)) Ω) = (star u ⬝ᵥ v) • Ω := by
    have := DFunLike.congr_fun (h.anticomm_star (spinDown v) (spinDown u)) Ω
    simpa only [_root_.add_apply, mul_apply_eq_comp, hΩ, map_zero, add_zero,
      _root_.smul_apply, one_apply_eq_self, inner_spinDown] using this
  rw [e, mul_apply_eq_comp, annihilate_spinUp_pairState h hP hΩ hu, map_smul, pow_zero,
    one_apply_eq_self, vac, Nat.cast_zero, zero_add, one_smul]
  rfl

omit h hΩ hP in
private theorem inner_star_apply (X : K →L[ℂ] K) (x y : K) :
    ⟪x, X y⟫_ℂ = ⟪(star X) x, y⟫_ℂ := by
  rw [star_eq_adjoint, adjoint_inner_left]

omit h hΩ in
private theorem conj_trace : conj P.trace = P.trace := by
  rw [starRingEnd_apply, ← trace_conjTranspose]
  exact congrArg trace (show P.IsHermitian from hP.isSelfAdjoint)

omit [CompleteSpace K] h hP hΩ in
private theorem conj_inner_self (x : K) : conj ⟪x, x⟫_ℂ = ⟪x, x⟫_ℂ := inner_conj_symm _ _

omit hP hΩ in
/-- A pair vanishes if the state of its spin-up electron does. -/
private theorem pairOperator_zero (v : Λ → ℂ) : pairOperator a 0 v = 0 := by
  have h0 : spinUp (0 : Λ → ℂ) = 0 := by
    ext p
    simp [spinUp]
  have : a 0 = 0 := by simpa using h.map_smul 0 (0 : EuclideanSpace ℂ (Λ × Fin 2))
  rw [pairOperator, h0, this, star_zero, zero_mul]

open scoped ComplexOrder in
omit h hΩ in
/-- A band without states: its trace vanishes only if it contains no vector. -/
private theorem eq_zero_of_trace_eq_zero (hr : P.trace = 0) {u : Λ → ℂ} (hu : P *ᵥ u = u) :
    u = 0 := by
  have h0 : P = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
    rwa [(show P.IsHermitian from hP.isSelfAdjoint).eq, hP.isIdempotentElem.eq]
  rw [← hu, h0, zero_mulVec]

/-- `⟨ψₘ₊₁, c†_{u↑} c†_{conj v ↓} ψₘ⟩ = ⟨v, u⟩ |ψₘ₊₁|² / r`. -/
theorem inner_pairState_pairOperator {u v : Λ → ℂ} (hu : P *ᵥ u = u)
    (hv : P *ᵥ v = v) (m : ℕ) :
    ⟪pairState a P Ω (m + 1), pairOperator a u v (pairState a P Ω m)⟫_ℂ
      = (star v ⬝ᵥ u) * ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ / P.trace := by
  have c : ∀ x y : Λ → ℂ, conj (star x ⬝ᵥ y) = star y ⬝ᵥ x := fun x y => by
    rw [starRingEnd_apply, star_dotProduct, star_star]
  rcases eq_or_ne P.trace 0 with hr | hr
  · rw [eq_zero_of_trace_eq_zero hP hr hu, pairOperator_zero h, hr, div_zero, zero_apply,
      inner_zero_right]
  induction m generalizing u v with
  | zero =>
    rw [inner_star_apply, annihilate_pair_pairState_one h hP hΩ hu, inner_smul_left, c,
      inner_pairState_succ h hP hΩ 0, Nat.cast_zero, zero_add, one_mul, sub_zero]
    field_simp
  | succ m ih =>
    have back : ⟪pairOperator a v u (pairState a P Ω m), pairState a P Ω (m + 1)⟫_ℂ
        = (star v ⬝ᵥ u) * ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ / P.trace := by
      rw [← inner_conj_symm, ih hv hu, map_div₀, map_mul, c, conj_trace hP, conj_inner_self]
    have step : ((m + 1 : ℕ) : ℂ) + 1 = m + 2 := by
      push_cast
      ring
    rw [inner_star_apply, annihilate_pair_pairState h hP hΩ hu hv, inner_sub_left,
      inner_smul_left, inner_smul_left, back, inner_pairState_succ h hP hΩ (m + 1), step,
      map_mul, map_mul, c]
    simp only [map_add, map_natCast, map_ofNat, map_one]
    field_simp
    push_cast
    ring

omit hP hΩ in
/-- Moving the annihilation of one pair past the creation of another. -/
private theorem pair_annihilate_create (u w : Λ → ℂ) :
    star (pairOperator a u u) * pairOperator a w w
      = pairOperator a w w * star (pairOperator a u u)
        + ((star u ⬝ᵥ w) * (star w ⬝ᵥ u)) • 1
        - (star u ⬝ᵥ w) • (star (a (spinDown w)) * a (spinDown u))
        - (star w ⬝ᵥ u) • (star (a (spinUp w)) * a (spinUp u)) := by
  have e : star (pairOperator a u u) = a (spinDown u) * a (spinUp u) := by
    rw [pairOperator, star_mul, star_star, star_star]
  have vac : a (spinDown u) * star (a (spinDown w))
      = (star w ⬝ᵥ u) • 1 - star (a (spinDown w)) * a (spinDown u) := by
    rw [annihilate_mul_create h, inner_spinDown]
  rw [e, mul_assoc, annihilate_up_pair h, mul_add, ← mul_assoc, annihilate_down_pair h,
    mul_smul_comm, vac, sub_mul, smul_mul_assoc, mul_assoc, smul_sub, smul_smul]
  abel

private theorem inner_annihilate_up {u w : Λ → ℂ} (hu : P *ᵥ u = u)
    (hw : P *ᵥ w = w) (m : ℕ) :
    ⟪a (spinUp w) (pairState a P Ω m), a (spinUp u) (pairState a P Ω m)⟫_ℂ
      = m * (star u ⬝ᵥ w) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ / P.trace := by
  rcases m with _ | m
  · simp [pairState, hΩ]
  have move : (etaBand a P ^ m) (star (a (spinDown u)) Ω)
      = star (a (spinDown u)) (pairState a P Ω m) := by
    have := DFunLike.congr_fun ((commute_star_eta (P := P) h (spinDown u)).pow_right m).eq Ω
    simpa only [mul_apply_eq_comp, pairState] using this.symm
  have back : ∀ x : K, ⟪a (spinUp w) (pairState a P Ω (m + 1)), x⟫_ℂ
      = ⟪pairState a P Ω (m + 1), star (a (spinUp w)) x⟫_ℂ := fun x => by
    rw [inner_star_apply (star (a (spinUp w))), star_star]
  have e : star (a (spinUp w)) (star (a (spinDown u)) (pairState a P Ω m))
      = pairOperator a w u (pairState a P Ω m) := rfl
  rw [annihilate_spinUp_pairState h hP hΩ hu, move, inner_smul_right, back, e,
    inner_pairState_pairOperator h hP hΩ hw hu]
  push_cast
  ring

private theorem inner_annihilate_down {u w : Λ → ℂ} (hu : P *ᵥ u = u)
    (hw : P *ᵥ w = w) (m : ℕ) :
    ⟪a (spinDown w) (pairState a P Ω m), a (spinDown u) (pairState a P Ω m)⟫_ℂ
      = m * (star w ⬝ᵥ u) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ / P.trace := by
  rcases m with _ | m
  · simp [pairState, hΩ]
  have key : ∀ {v : Λ → ℂ}, P *ᵥ v = v → a (spinDown v) (pairState a P Ω (m + 1))
      = -(m + 1 : ℂ) • star (a (spinUp v)) (pairState a P Ω m) := by
    intro v hv
    have step : ∀ ψ, a (spinDown v) (etaBand a P ψ)
        = etaBand a P (a (spinDown v) ψ) - star (a (spinUp v)) ψ := fun ψ => by
      have := DFunLike.congr_fun (annihilate_down_eta h hP hv) ψ
      simpa only [mul_apply_eq_comp, sub_apply] using this
    have move : ∀ n : ℕ, etaBand a P (star (a (spinUp v)) (pairState a P Ω n))
        = star (a (spinUp v)) (pairState a P Ω (n + 1)) := fun n => by
      have := DFunLike.congr_fun (commute_star_eta (P := P) h (spinUp v)).eq (pairState a P Ω n)
      rw [pairState_succ]
      simpa only [mul_apply_eq_comp] using this.symm
    have all : ∀ n : ℕ, a (spinDown v) (pairState a P Ω (n + 1))
        = -(n + 1 : ℂ) • star (a (spinUp v)) (pairState a P Ω n) := by
      intro n
      induction n with
      | zero =>
        rw [pairState_succ, step]
        simp [pairState, hΩ]
      | succ n ih =>
        rw [pairState_succ, step, ih, map_smul, move, Nat.cast_add_one]
        module
    exact all m
  have swap : star (a (spinDown u)) (star (a (spinUp w)) (pairState a P Ω m))
      = -pairOperator a w u (pairState a P Ω m) := by
    have := DFunLike.congr_fun (create_anticomm h (spinDown u) (spinUp w)) (pairState a P Ω m)
    simpa only [mul_apply_eq_comp, _root_.neg_apply, pairOperator] using this
  have back : ⟪pairOperator a w u (pairState a P Ω m), pairState a P Ω (m + 1)⟫_ℂ
      = (star w ⬝ᵥ u) * ⟪pairState a P Ω (m + 1), pairState a P Ω (m + 1)⟫_ℂ / P.trace := by
    rw [← inner_conj_symm, inner_pairState_pairOperator h hP hΩ hw hu, map_div₀, map_mul,
      conj_trace hP, conj_inner_self, starRingEnd_apply, star_dotProduct, star_star]
  have anti : ⟪star (a (spinUp w)) (pairState a P Ω m),
        a (spinDown u) (pairState a P Ω (m + 1))⟫_ℂ
      = -⟪pairOperator a w u (pairState a P Ω m), pairState a P Ω (m + 1)⟫_ℂ := by
    rw [inner_star_apply (a (spinDown u)), swap, inner_neg_left]
  rw [key hw, inner_smul_left, anti, back]
  simp only [map_neg, map_add, map_natCast, map_one]
  push_cast
  ring

/-- The inner product of two pairs added to `(η†)ᵐ Ω`, through the one of two pairs removed. -/
private theorem inner_pairOperator_pairOperator {u w : Λ → ℂ} (hu : P *ᵥ u = u)
    (hw : P *ᵥ w = w) (m : ℕ) :
    ⟪pairOperator a u u (pairState a P Ω m), pairOperator a w w (pairState a P Ω m)⟫_ℂ
      = (star u ⬝ᵥ w) * (star w ⬝ᵥ u) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ
          * (1 - 2 * m / P.trace)
        + ⟪(star (pairOperator a w w)) (pairState a P Ω m),
            (star (pairOperator a u u)) (pairState a P Ω m)⟫_ℂ := by
  set ψ := pairState a P Ω with hψ
  have e := DFunLike.congr_fun (pair_annihilate_create h u w) (ψ m)
  have adj : ∀ f g : EuclideanSpace ℂ (Λ × Fin 2),
      ⟪ψ m, (star (a f) * a g) (ψ m)⟫_ℂ = ⟪a f (ψ m), a g (ψ m)⟫_ℂ := fun f g => by
    rw [mul_apply_eq_comp, inner_star_apply (star (a f)), star_star]
  have last : ⟪ψ m, pairOperator a w w ((star (pairOperator a u u)) (ψ m))⟫_ℂ
      = ⟪(star (pairOperator a w w)) (ψ m), (star (pairOperator a u u)) (ψ m)⟫_ℂ :=
    inner_star_apply _ _ _
  have lhs : ⟪pairOperator a u u (ψ m), pairOperator a w w (ψ m)⟫_ℂ
      = ⟪ψ m, (star (pairOperator a u u) * pairOperator a w w) (ψ m)⟫_ℂ := by
    rw [mul_apply_eq_comp, inner_star_apply (star (pairOperator a u u)), star_star]
  rw [lhs, e, sub_apply, sub_apply, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, _root_.smul_apply, one_apply_eq_self, inner_sub_right,
    inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    adj, adj, mul_apply_eq_comp, last, hψ, inner_annihilate_down h hP hΩ hu hw,
    inner_annihilate_up h hP hΩ hu hw]
  ring

/-- **The correlation of the pairs of band states** `u` and `w` in the state of `m` pairs. -/
theorem inner_annihilatedPair (hr' : P.trace - 1 ≠ 0) {u w : Λ → ℂ}
    (hu : P *ᵥ u = u) (hw : P *ᵥ w = w) (m : ℕ) :
    ⟪(star (pairOperator a u u)) (pairState a P Ω m),
        (star (pairOperator a w w)) (pairState a P Ω m)⟫_ℂ
      = (m * (P.trace - m) * ((star u ⬝ᵥ u) * (star w ⬝ᵥ w))
          + m * (m - 1) * ((star u ⬝ᵥ w) * (star w ⬝ᵥ u)))
        / (P.trace * (P.trace - 1)) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ := by
  have zero : ∀ v : Λ → ℂ, (star (pairOperator a v v)) (pairState a P Ω 0) = 0 := fun v => by
    rw [pairOperator, star_mul, star_star, star_star, mul_apply_eq_comp]
    simp [pairState, hΩ]
  have real : ∀ v : Λ → ℂ, conj (star v ⬝ᵥ v) = star v ⬝ᵥ v := fun v =>
    (star_dotProduct v v).symm
  rcases eq_or_ne P.trace 0 with hr | hr
  · rw [eq_zero_of_trace_eq_zero hP hr hu, pairOperator_zero h, star_zero, zero_apply,
      inner_zero_left, star_zero, zero_dotProduct, zero_dotProduct, dotProduct_zero]
    simp only [zero_mul, mul_zero, add_zero, zero_div]
  induction m using Nat.twoStepInduction generalizing u w with
  | zero => simp [zero]
  | one =>
    rw [annihilate_pair_pairState_one h hP hΩ hu, annihilate_pair_pairState_one h hP hΩ hw,
      inner_smul_left, inner_smul_right, inner_pairState_succ h hP hΩ 0, real]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_zero, one_mul, sub_self, mul_zero,
      zero_mul, add_zero]
    field_simp
  | more m ih _ =>
    set ψ := pairState a P Ω with hψ
    have x : ∀ v : Λ → ℂ, P *ᵥ v = v → ⟪ψ (m + 1), pairOperator a v v (ψ m)⟫_ℂ
        = (star v ⬝ᵥ v) * ⟪ψ (m + 1), ψ (m + 1)⟫_ℂ / P.trace := fun v hv =>
      inner_pairState_pairOperator h hP hΩ hv hv m
    have x' : ⟪pairOperator a u u (ψ m), ψ (m + 1)⟫_ℂ
        = (star u ⬝ᵥ u) * ⟪ψ (m + 1), ψ (m + 1)⟫_ℂ / P.trace := by
      rw [← inner_conj_symm, x u hu, map_div₀, map_mul, real, conj_trace hP, conj_inner_self]
    have two := inner_pairOperator_pairOperator h hP hΩ hu hw m
    rw [← hψ] at two
    have step : ((m + 1 : ℕ) : ℂ) + 1 = m + 2 := by
      push_cast
      ring
    have N1 := inner_pairState_succ h hP hΩ m
    have N2 := inner_pairState_succ h hP hΩ (m + 1)
    rw [step] at N2
    rw [← hψ] at N1 N2
    rw [hψ, annihilate_pair_pairState h hP hΩ hu hu, annihilate_pair_pairState h hP hΩ hw hw,
      ← hψ]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul,
      map_add, map_natCast, map_ofNat, map_one, real]
    rw [x' , x w hw, two, ih hw hu, N2, N1]
    push_cast
    field_simp
    ring

/-- **Off-diagonal long-range order**: with the pairs `p_i = c̄_{i↓} c̄_{i↑}` and `r = tr P ≠ 1`,
`⟨p_i† p_j⟩ = (m (r - m) P i i · P j j + m (m - 1) |P i j|²) / (r (r - 1))` in the state of `m`
pairs (for `r = 0` both sides vanish). -/
theorem inner_pairCorrelation (hr : P.rank ≠ 1) (i j : Λ) (m : ℕ) :
    ⟪(a (spinDown (siteState P i)) * a (spinUp (siteState P i))) (pairState a P Ω m),
        (a (spinDown (siteState P j)) * a (spinUp (siteState P j))) (pairState a P Ω m)⟫_ℂ
      = (m * (P.rank - m) * (P i i * P j j) + m * (m - 1) * (‖P i j‖ : ℂ) ^ 2)
        / (P.rank * (P.rank - 1)) * ⟪pairState a P Ω m, pairState a P Ω m⟫_ℂ := by
  have tr := trace_eq_rank hP
  have r1 : (P.rank : ℂ) - 1 ≠ 0 := by rwa [sub_ne_zero, Ne, Nat.cast_eq_one]
  have e : ∀ l, a (spinDown (siteState P l)) * a (spinUp (siteState P l))
      = star (pairOperator a (siteState P l) (siteState P l)) := fun l => by
    rw [pairOperator, star_mul, star_star, star_star]
  have n : (P i j) * (P j i) = (‖P i j‖ : ℂ) ^ 2 := by
    rw [← (show P.IsHermitian from hP.isSelfAdjoint).apply j i, Complex.star_def, Complex.mul_conj']
  rw [e, e, inner_annihilatedPair h hP hΩ (tr ▸ r1) (mulVec_siteState hP i)
    (mulVec_siteState hP j), tr]
  simp only [dotProduct_siteState hP, n]

end PhysicsMath.CondensedMatter.FlatBandPairs
