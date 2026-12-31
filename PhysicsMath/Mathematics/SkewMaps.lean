module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Skew-adjoint linear maps of a Euclidean space

The linear maps `Ω` with `⟪Ω x, y⟫ = -⟪x, Ω y⟫` form a space of dimension `d (d - 1) / 2`, where
`d` is the dimension of the space. Pure mathematics; no physical assumption is used.

## Main results
- `finrank_skewMaps`: the dimension is `d.choose 2`
- `eq_zero_of_mem_skewMaps_of_apply_eq_zero`: in the plane, a skew map with a nonzero vector in its
  kernel vanishes
-/

@[expose] public section

open Module
open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The skew-adjoint linear maps of `E`. -/
def skewMaps : Submodule ℝ (E →ₗ[ℝ] E) where
  carrier := {Ω | ∀ x y, ⟪Ω x, y⟫_ℝ = -⟪x, Ω y⟫_ℝ}
  add_mem' hA hB x y := by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hA x y, hB x y]
    ring
  zero_mem' := by simp
  smul_mem' c A hA x y := by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hA x y]
    ring

variable {E}

theorem mem_skewMaps {Ω : E →ₗ[ℝ] E} :
    Ω ∈ skewMaps E ↔ ∀ x y, ⟪Ω x, y⟫_ℝ = -⟪x, Ω y⟫_ℝ := Iff.rfl

/-- `⟪x, Ω x⟫ = 0` for a skew map. -/
theorem inner_apply_self_of_mem_skewMaps {Ω : E →ₗ[ℝ] E} (hΩ : Ω ∈ skewMaps E) (x : E) :
    ⟪x, Ω x⟫_ℝ = 0 := by
  have h := hΩ x x
  rw [real_inner_comm] at h
  linarith

private theorem card_lt_pairs (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d.choose 2 := by
  have e : {p : Fin d × Fin d // p.1 < p.2} ≃ Σ j : Fin d, Fin j :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun q => ⟨(⟨q.2, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id, Nat.choose_two_right]

variable [FiniteDimensional ℝ E]

/-- **The dimension of the skew maps** of a `d`-dimensional space is `d (d - 1) / 2`. -/
theorem finrank_skewMaps : finrank ℝ (skewMaps E) = (finrank ℝ E).choose 2 := by
  classical
  set d := finrank ℝ E with hd
  let e : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let Φ : skewMaps E →ₗ[ℝ] ({p : Fin d × Fin d // p.1 < p.2} → ℝ) :=
    { toFun := fun Ω p => ⟪e p.1.1, Ω.1 (e p.1.2)⟫_ℝ
      map_add' := fun A B => by
        ext p
        simp [inner_add_right]
      map_smul' := fun c A => by
        ext p
        simp [real_inner_smul_right] }
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Ω h
    have h0 : ∀ i j, ⟪e i, Ω.1 (e j)⟫_ℝ = 0 := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact congrFun h ⟨(i, j), hij⟩
      · exact inner_apply_self_of_mem_skewMaps Ω.2 _
      · have h1 := Ω.2 (e j) (e i)
        have h2 : ⟪e j, Ω.1 (e i)⟫_ℝ = 0 := congrFun h ⟨(j, i), hij⟩
        rw [h2, neg_zero, real_inner_comm] at h1
        exact h1
    refine Subtype.ext (e.toBasis.ext fun j => ?_)
    rw [OrthonormalBasis.coe_toBasis, ZeroMemClass.coe_zero, LinearMap.zero_apply,
      ← e.sum_repr' (Ω.1 (e j))]
    simp [h0]
  have surj : Function.Surjective Φ := by
    intro c
    let A : Matrix (Fin d) (Fin d) ℝ := fun i j =>
      if h : i < j then c ⟨(i, j), h⟩ else if h : j < i then -c ⟨(j, i), h⟩ else 0
    have hA : ∀ i j, A i j = -A j i := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hij
      · simp [A, hij, hij.not_gt]
      · simp [A]
      · simp [A, hij, hij.not_gt]
    let Ω : E →ₗ[ℝ] E := Matrix.toLin e.toBasis e.toBasis A
    have hΩ : ∀ i j, ⟪e i, Ω (e j)⟫_ℝ = A i j := by
      intro i j
      have : Ω (e j) = ∑ k, A k j • e k := by
        simpa using Matrix.toLin_self e.toBasis e.toBasis A j
      rw [this, e.orthonormal.inner_right_fintype]
    have mem : Ω ∈ skewMaps E := by
      have h : ((innerₗ E) ∘ₗ Ω) = -((innerₗ E).compl₂ Ω) := by
        refine e.toBasis.ext fun i => e.toBasis.ext fun j => ?_
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.compl₂_apply,
          innerₗ_apply_apply, OrthonormalBasis.coe_toBasis]
        rw [real_inner_comm, hΩ, hΩ, hA]
      intro x y
      exact LinearMap.congr_fun₂ h x y
    refine ⟨⟨Ω, mem⟩, funext fun p => ?_⟩
    change ⟪e p.1.1, Ω (e p.1.2)⟫_ℝ = c p
    rw [hΩ]
    exact dite_eq_left p.2
  rw [(LinearEquiv.ofBijective Φ ⟨inj, surj⟩).finrank_eq, finrank_pi, card_lt_pairs]

/-- In the plane a skew map that kills a nonzero vector vanishes. -/
theorem eq_zero_of_mem_skewMaps_of_apply_eq_zero (h2 : finrank ℝ E = 2) {Ω : E →ₗ[ℝ] E}
    (hΩ : Ω ∈ skewMaps E) {v : E} (hv : v ≠ 0) (h : Ω v = 0) : Ω = 0 := by
  have h1 : finrank ℝ (ℝ ∙ v)ᗮ = 1 := by
    have h3 := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv, h2] at h3
    omega
  obtain ⟨⟨w, hw⟩, hw0, -⟩ := finrank_eq_one_iff'.1 h1
  have hw0' : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hvw : ⟪v, w⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw
  have hli : LinearIndependent ℝ ![v, w] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i <;> simpa
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp [h2])
  have hΩw : Ω w = 0 := by
    have key : ∀ x ∈ Submodule.span ℝ (Set.range ![v, w]), ⟪x, Ω w⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        fin_cases i
        · have := hΩ v w
          rw [h, inner_zero_left] at this
          simpa using this.symm
        · simpa using inner_apply_self_of_mem_skewMaps hΩ w
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
      | smul a x _ hx => simp [real_inner_smul_left, hx]
    exact inner_self_eq_zero.1 (key _ (htop ▸ Submodule.mem_top))
  refine LinearMap.ext_on_range htop fun i => ?_
  fin_cases i <;> simpa

end PhysicsMath.Mathematics
