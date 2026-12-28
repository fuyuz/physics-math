module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.Mathematics.GramIsometry

/-!
# The canonical anticommutation relations

Fermions are described by operators `a(f)` on a Hilbert space `K`, one for every single-particle
state `f ∈ L`, with `a(f)` conjugate-linear in `f` and

`{a(f), a(g)} = 0`, `{a(f), a(g)†} = ⟪f, g⟫`.

This file draws the consequences of these relations: Pauli's principle, the norm of `a(f)`, and,
if there is a vacuum `Ω` with `a(f) Ω = 0`, all inner products of the states
`a(f₁)† ⋯ a(fₙ)† Ω`, which are Slater determinants. So the representation with a cyclic vacuum is
unique up to unitary equivalence.

## Physical assumptions
- The canonical anticommutation relations `IsCAR a`, a definition of what a system of fermionic
  modes is. Existence is shown in `Space.lean`.

## Main definitions
- `IsCAR a`: the relations
- `Config L`: a finite list of single-particle states
- `created a Ω x`: the state `a(f₁)† ⋯ a(fₙ)† Ω`
- `slater x y`: `det ⟪fᵢ, gⱼ⟫`, and `0` for different numbers of particles
- `IsFockRepresentation a Ω`: the relations with a cyclic vacuum

## Main results
- `IsCAR.mul_self_eq_zero`, `IsCAR.adjoint_mul_self_eq_zero`: **Pauli's principle**
- `IsCAR.norm_eq`: `‖a(f)‖ = ‖f‖`
- `IsCAR.isStarProjection_occupation`: the occupation number of a state is `0` or `1`
- `IsCAR.inner_created`: the inner products are Slater determinants
- `IsFockRepresentation.exists_unitary`: **uniqueness** of the representation

## Not covered
Representations without a vacuum (states of infinitely many fermions, positive temperature or
density).

## References
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
-/

@[expose] public section

open ContinuousLinearMap Submodule Set Matrix PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The **canonical anticommutation relations** for the annihilation operators `a(f)`; the
creation operator is `a(f)† = star (a f)`. -/
structure IsCAR (a : L → (K →L[ℂ] K)) : Prop where
  /-- `a(f + g) = a(f) + a(g)`. -/
  map_add : ∀ f g, a (f + g) = a f + a g
  /-- `a(c f) = c̄ a(f)`. -/
  map_smul : ∀ (c : ℂ) f, a (c • f) = conj c • a f
  /-- `{a(f), a(g)} = 0`. -/
  anticomm : ∀ f g, a f * a g + a g * a f = 0
  /-- `{a(f), a(g)†} = ⟪f, g⟫`. -/
  anticomm_star : ∀ f g, a f * star (a g) + star (a g) * a f = ⟪f, g⟫_ℂ • 1

namespace IsCAR

variable {a : L → (K →L[ℂ] K)}

theorem map_zero (h : IsCAR a) : a 0 = 0 := by
  have := h.map_smul 0 0
  rwa [zero_smul, _root_.map_zero, zero_smul] at this

/-- `a(f)² = 0`. -/
theorem mul_self_eq_zero (h : IsCAR a) (f : L) : a f * a f = 0 := by
  have h2 := h.anticomm f f
  rw [← two_smul ℂ] at h2
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Pauli's principle**: `(a(f)†)² = 0`, no two fermions can be put into the same state. -/
theorem adjoint_mul_self_eq_zero (h : IsCAR a) (f : L) : star (a f) * star (a f) = 0 := by
  rw [← star_mul, h.mul_self_eq_zero, star_zero]

/-- `{a(f)†, a(g)†} = 0`. -/
theorem anticomm_star_star (h : IsCAR a) (f g : L) :
    star (a f) * star (a g) + star (a g) * star (a f) = 0 := by
  have h2 := congrArg star (h.anticomm g f)
  rwa [star_add, star_mul, star_mul, star_zero] at h2

/-- `(a†a)² = ‖f‖² a†a`. -/
theorem occupation_mul_self (h : IsCAR a) (f : L) :
    (star (a f) * a f) * (star (a f) * a f) = ⟪f, f⟫_ℂ • (star (a f) * a f) := by
  have h1 : a f * star (a f) = ⟪f, f⟫_ℂ • 1 - star (a f) * a f :=
    eq_sub_of_add_eq (h.anticomm_star f f)
  rw [mul_assoc, ← mul_assoc (a f), h1, sub_mul, mul_sub, smul_one_mul, mul_smul_comm,
    mul_assoc (star (a f)) (a f), h.mul_self_eq_zero, mul_zero, mul_zero, sub_zero]

/-- The square of `‖a(f)‖` is `0` or `‖f‖²`. -/
theorem norm_sq_eq_zero_or (h : IsCAR a) (f : L) : ‖a f‖ ^ 2 = 0 ∨ ‖a f‖ ^ 2 = ‖f‖ ^ 2 := by
  set x := star (a f) * a f with hx
  have hn : ‖x‖ = ‖a f‖ ^ 2 := by rw [hx, CStarRing.norm_star_mul_self, sq]
  have h1 : ‖x‖ * ‖x‖ = ‖f‖ ^ 2 * ‖x‖ := by
    have h2 : star x = x := by rw [hx, star_mul, star_star]
    rw [← CStarRing.norm_star_mul_self, h2, hx, h.occupation_mul_self, norm_smul,
      inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [hn] at h1
  rcases eq_or_ne (‖a f‖ ^ 2) 0 with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (mul_right_cancel₀ h0 h1)

/-- `‖a(f)‖ ≤ ‖f‖`. -/
theorem norm_le (h : IsCAR a) (f : L) : ‖a f‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rcases h.norm_sq_eq_zero_or f with h0 | h0
  · exact h0.trans_le (sq_nonneg _)
  · exact h0.le

/-- **`‖a(f)‖ = ‖f‖`**, on a space that is not zero. -/
theorem norm_eq [Nontrivial K] (h : IsCAR a) (f : L) : ‖a f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rcases h.norm_sq_eq_zero_or f with h0 | h0
  · have ha : a f = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    have h1 := h.anticomm_star f f
    rw [ha, star_zero, zero_mul, add_zero] at h1
    have h2 : ⟪f, f⟫_ℂ = 0 := (smul_eq_zero.1 h1.symm).resolve_right one_ne_zero
    rw [ha, inner_self_eq_zero.1 h2]
    simp
  · exact h0

/-- `f ↦ a(f)` as a continuous conjugate-linear map. -/
noncomputable def toCLM (h : IsCAR a) : L →L⋆[ℂ] (K →L[ℂ] K) :=
  LinearMap.mkContinuous
    { toFun := a, map_add' := h.map_add, map_smul' := h.map_smul } 1
    fun f => by simpa using h.norm_le f

@[simp]
theorem toCLM_apply (h : IsCAR a) (f : L) : h.toCLM f = a f := rfl

protected theorem continuous (h : IsCAR a) : Continuous a := h.toCLM.continuous

/-- **The occupation number** `N = a(f)† a(f)` of a normalized state is a projection: its values
are `0` and `1`. -/
theorem isStarProjection_occupation (h : IsCAR a) {f : L} (hf : ‖f‖ = 1) :
    IsStarProjection (star (a f) * a f) := by
  refine ⟨?_, IsSelfAdjoint.star_mul_self (a f)⟩
  rw [IsIdempotentElem, h.occupation_mul_self, inner_self_eq_norm_sq_to_K, hf]
  simp

/-- Composing with an isometry of the single-particle space preserves the relations. -/
theorem comp (h : IsCAR a) {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L']
    (V : L' →ₗᵢ[ℂ] L) : IsCAR fun f => a (V f) where
  map_add f g := by rw [_root_.map_add, h.map_add]
  map_smul c f := by rw [_root_.map_smul, h.map_smul]
  anticomm f g := h.anticomm _ _
  anticomm_star f g := by rw [h.anticomm_star, V.inner_map_map]

end IsCAR

/-! ### Slater determinants -/

/-- A finite list of single-particle states. -/
abbrev Config (L : Type*) := Σ n : ℕ, Fin n → L

/-- The list `f, f₁, …, fₙ`. -/
def Config.cons (f : L) (x : Config L) : Config L := ⟨x.1 + 1, Fin.cons f x.2⟩

/-- The **Slater determinant** `det ⟪fᵢ, gⱼ⟫` of two lists of states of equal length; `0` if the
lengths differ. -/
noncomputable def slater (x y : Config L) : ℂ :=
  if h : x.1 = y.1 then (of fun i j => ⟪x.2 i, y.2 (Fin.cast h j)⟫_ℂ).det else 0

theorem slater_mk (n : ℕ) (F G : Fin n → L) :
    slater ⟨n, F⟩ ⟨n, G⟩ = (of fun i j => ⟪F i, G j⟫_ℂ).det := by
  rw [slater, dite_eq_left rfl]
  rfl

theorem slater_of_ne {x y : Config L} (h : x.1 ≠ y.1) : slater x y = 0 := by
  rw [slater, dite_eq_right h]

theorem slater_zero (F G : Fin 0 → L) : slater ⟨0, F⟩ ⟨0, G⟩ = 1 := by
  rw [slater_mk, det_fin_zero]

theorem conj_slater (x y : Config L) : conj (slater x y) = slater y x := by
  obtain ⟨n, F⟩ := x
  obtain ⟨m, G⟩ := y
  rcases eq_or_ne n m with rfl | h
  · rw [slater_mk, slater_mk, starRingEnd_apply, ← det_conjTranspose]
    congr 1
    ext i j
    simp [← starRingEnd_apply, inner_conj_symm]
  · rw [slater_of_ne h, slater_of_ne h.symm, map_zero]

/-- Expansion of the determinant along the row of the first state. -/
theorem slater_cons_left (f : L) (x : Config L) (m : ℕ) (G : Fin (m + 1) → L) :
    slater (x.cons f) ⟨m + 1, G⟩
      = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * ⟪f, G j⟫_ℂ * slater x ⟨m, G ∘ j.succAbove⟩ := by
  obtain ⟨n, F⟩ := x
  rcases eq_or_ne n m with rfl | h
  · rw [Config.cons, slater_mk, det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [slater_mk]
    congr 1
  · rw [slater_of_ne (by simpa [Config.cons] using h)]
    exact (Finset.sum_eq_zero fun j _ => by rw [slater_of_ne h, mul_zero]).symm

/-! ### States over a vacuum -/

/-- The state `a(f₁)† ⋯ a(fₙ)† Ω`. -/
noncomputable def created (a : L → (K →L[ℂ] K)) (Ω : K) (x : Config L) : K :=
  (List.ofFn x.2).foldr (fun f ψ => star (a f) ψ) Ω

omit [NormedAddCommGroup L] [InnerProductSpace ℂ L] in
@[simp]
theorem created_zero (a : L → (K →L[ℂ] K)) (Ω : K) (F : Fin 0 → L) :
    created a Ω ⟨0, F⟩ = Ω := rfl

omit [NormedAddCommGroup L] [InnerProductSpace ℂ L] in
@[simp]
theorem created_cons (a : L → (K →L[ℂ] K)) (Ω : K) (f : L) (x : Config L) :
    created a Ω (x.cons f) = star (a f) (created a Ω x) := by
  simp [created, Config.cons]

omit [NormedAddCommGroup L] [InnerProductSpace ℂ L] in
theorem created_succ (a : L → (K →L[ℂ] K)) (Ω : K) {n : ℕ} (F : Fin (n + 1) → L) :
    created a Ω ⟨n + 1, F⟩ = star (a (F 0)) (created a Ω ⟨n, Fin.tail F⟩) := by
  simp [created, List.ofFn_succ]
  rfl

namespace IsCAR

variable {a : L → (K →L[ℂ] K)} {Ω : K}

/-- The annihilation operator on a state with `n + 1` particles. -/
theorem apply_created (h : IsCAR a) (hΩ : ∀ f, a f Ω = 0) (f : L) (n : ℕ)
    (G : Fin (n + 1) → L) :
    a f (created a Ω ⟨n + 1, G⟩)
      = ∑ j : Fin (n + 1), ((-1) ^ (j : ℕ) * ⟪f, G j⟫_ℂ)
          • created a Ω ⟨n, G ∘ j.succAbove⟩ := by
  have h1 : ∀ (g : L) (ψ : K), a f (star (a g) ψ) = ⟪f, g⟫_ℂ • ψ - star (a g) (a f ψ) := by
    intro g ψ
    exact eq_sub_of_add_eq (DFunLike.congr_fun (h.anticomm_star f g) ψ)
  induction n with
  | zero =>
    rw [created_succ, h1]
    simp [hΩ, Subsingleton.elim (Fin.tail G) (G ∘ (0 : Fin 1).succAbove)]
  | succ n ih =>
    have h2 : ∀ j : Fin (n + 1), created a Ω ⟨n + 1, G ∘ j.succ.succAbove⟩
        = star (a (G 0)) (created a Ω ⟨n, Fin.tail G ∘ j.succAbove⟩) := by
      intro j
      have e0 : (G ∘ j.succ.succAbove) 0 = G 0 := by simp
      have e1 : Fin.tail (G ∘ j.succ.succAbove) = Fin.tail G ∘ j.succAbove := by
        funext i
        simp [Fin.tail, Fin.succ_succAbove_succ]
      rw [created_succ, e0, e1]
    have h3 : G ∘ (0 : Fin (n + 2)).succAbove = Fin.tail G := by
      funext i
      simp [Fin.tail]
    rw [created_succ, h1, ih (Fin.tail G), Fin.sum_univ_succ (n := n + 1), h3, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul, h2, Fin.val_succ, pow_succ, ← neg_smul, Fin.tail]
      congr 1
      ring

/-- **The inner products of the states over a vacuum are Slater determinants**: they are
determined by the relations. -/
theorem inner_created (h : IsCAR a) (hΩ : ∀ f, a f Ω = 0) (hn : ‖Ω‖ = 1) (x y : Config L) :
    ⟪created a Ω x, created a Ω y⟫_ℂ = slater x y := by
  have h0 : ∀ (g : L) (ψ : K), ⟪Ω, star (a g) ψ⟫_ℂ = 0 := by
    intro g ψ
    rw [star_eq_adjoint, adjoint_inner_right, hΩ, inner_zero_left]
  obtain ⟨n, F⟩ := x
  induction n generalizing y with
  | zero =>
    obtain ⟨m, G⟩ := y
    cases m with
    | zero =>
      rw [slater_zero, created_zero, created_zero, inner_self_eq_norm_sq_to_K, hn]
      simp
    | succ m =>
      rw [slater_of_ne (by simp), created_zero, created_succ, h0]
  | succ n ih =>
    obtain ⟨m, G⟩ := y
    rw [created_succ, star_eq_adjoint, adjoint_inner_left]
    cases m with
    | zero => rw [slater_of_ne (by simp), created_zero, hΩ, inner_zero_right]
    | succ m =>
      have e : (⟨n + 1, F⟩ : Config L) = Config.cons (F 0) ⟨n, Fin.tail F⟩ := by
        simp [Config.cons]
      rw [h.apply_created hΩ, inner_sum, e, slater_cons_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, ih]

end IsCAR

/-! ### Uniqueness -/

/-- A representation of the relations with a **cyclic vacuum**: `‖Ω‖ = 1`, `a(f) Ω = 0`, and the
states `a(f₁)† ⋯ a(fₙ)† Ω` span a dense subspace. -/
structure IsFockRepresentation (a : L → (K →L[ℂ] K)) (Ω : K) : Prop extends IsCAR a where
  /-- The vacuum is a state. -/
  norm_vacuum : ‖Ω‖ = 1
  /-- The vacuum contains no particle. -/
  apply_vacuum : ∀ f, a f Ω = 0
  /-- The vacuum is cyclic. -/
  dense : Dense (span ℂ (range (created a Ω)) : Set K)

namespace IsFockRepresentation

variable {a : L → (K →L[ℂ] K)} {Ω : K} {K' : Type*} [NormedAddCommGroup K']
  [InnerProductSpace ℂ K'] [CompleteSpace K'] {a' : L → (K' →L[ℂ] K')} {Ω' : K'}

theorem inner_created (h : IsFockRepresentation a Ω) (x y : Config L) :
    ⟪created a Ω x, created a Ω y⟫_ℂ = slater x y :=
  h.toIsCAR.inner_created h.apply_vacuum h.norm_vacuum x y

/-- **Uniqueness**: two representations with a cyclic vacuum are unitarily equivalent, with the
vacua and the operators corresponding to each other. -/
theorem exists_unitary (h : IsFockRepresentation a Ω) (h' : IsFockRepresentation a' Ω') :
    ∃ U : K ≃ₗᵢ[ℂ] K', U Ω = Ω' ∧ (∀ x, U (created a Ω x) = created a' Ω' x)
      ∧ (∀ f ψ, U (a f ψ) = a' f (U ψ)) ∧ ∀ f ψ, U (star (a f) ψ) = star (a' f) (U ψ) := by
  set U := unitaryOfInnerEq (w := created a' Ω') h.dense h'.dense
    (fun x y => by rw [h.inner_created, h'.inner_created]) with hU
  have hc : ∀ x, U (created a Ω x) = created a' Ω' x := fun x =>
    unitaryOfInnerEq_apply _ _ _ x
  have hs : ∀ f ψ, U (star (a f) ψ) = star (a' f) (U ψ) := by
    intro f ψ
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on h.dense
      (f := U.toLinearIsometry.toContinuousLinearMap ∘L star (a f))
      (g := star (a' f) ∘L U.toLinearIsometry.toContinuousLinearMap) ?_) ψ
    rintro _ ⟨x, rfl⟩
    change U (star (a f) (created a Ω x)) = star (a' f) (U (created a Ω x))
    rw [hc, ← created_cons, ← created_cons, hc]
  refine ⟨U, hc ⟨0, Fin.elim0⟩, hc, fun f ψ => ?_, hs⟩
  refine ext_inner_left ℂ fun χ => ?_
  obtain ⟨φ, rfl⟩ := U.surjective χ
  rw [U.inner_map_map, ← adjoint_inner_left, ← adjoint_inner_left (a' f), ← star_eq_adjoint,
    ← star_eq_adjoint, ← hs, U.inner_map_map]

end IsFockRepresentation

end PhysicsMath.QuantumFieldTheory.FermionicFock
