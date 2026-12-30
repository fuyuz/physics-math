module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import PhysicsMath.Mathematics.PerronGroundState
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# The ground state of a sector whose off-diagonal entries are nonpositive after a change of signs

A Hermitian matrix that preserves a set `p` of basis states, and whose entries between different
states of `p` are nonpositive after the basis states have been multiplied by signs `s i = ±1`,
has on `p` a lowest eigenvalue with a single eigenvector, whose amplitudes times the signs are
positive, if every state of `p` is reached from every other one. Also: what overlaps with such
eigenvectors say about a commuting Hermitian matrix. Pure linear algebra.

## Main results
- `exists_gauged_ground`
- `mulVec_eq_smul_of_unique_of_overlap`
- `exists_eigenvector_of_invariant_overlap`
- `exists_abs_quadForm_le`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset PerronFrobenius
open scoped ComplexOrder

variable {m : Type*} [Fintype m] {p : m → Prop} {H A : Matrix m m ℂ}

/-- **The ground state of a sector**: it is unique, and its amplitudes have the signs `s`. -/
theorem exists_gauged_ground [DecidableEq m] (hH : H.IsHermitian) (hp : PreservesSupport p H)
    (hne : ∃ i, p i) (s : m → ℝ) (hs : ∀ i, s i * s i = 1)
    (hoff : ∀ i j, p i → p j → i ≠ j → (s i : ℂ) * H i j * s j ≤ 0)
    (hconn : ∀ i j, p i → p j →
      Relation.ReflTransGen (fun a b => p a ∧ p b ∧ a ≠ b ∧ H a b ≠ 0) i j) :
    ∃ (E : ℝ) (ψ : m → ℂ), IsLeastEnergy H p E ∧ IsSupported p ψ ∧ H *ᵥ ψ = (E : ℂ) • ψ ∧
      (∀ i, p i → 0 < (s i : ℂ) * ψ i) ∧
      ∀ φ, IsSupported p φ → H *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have : Nonempty {i // p i} := ⟨⟨i₀, hi₀⟩⟩
  set M : Matrix {i // p i} {i // p i} ℝ :=
    Matrix.of fun i j => ((s i : ℂ) * H i j * s j).re with hM
  have hss : ∀ i, (s i : ℂ) * s i = 1 := fun i => by exact_mod_cast hs i
  -- the gauged entries are real
  have hreal : ∀ i j : {i // p i}, (M i j : ℂ) = (s i : ℂ) * H i j * s j := by
    intro i j
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im]
    rcases eq_or_ne i j with rfl | hij
    · have h := hH.coe_re_apply_self i.1
      have h' : (H i.1 i.1).im = 0 := by
        rw [← h]
        exact Complex.ofReal_im _
      simp [Complex.mul_im, h']
    · exact ((Complex.nonpos_iff.1 (hoff i j i.2 j.2 (Subtype.coe_injective.ne hij))).2).symm
  have hsymm : M.IsSymm := by
    ext i j
    refine Complex.ofReal_injective ?_
    rw [transpose_apply, hreal]
    have h : (M i j : ℂ) = star (M i j : ℂ) := (Complex.conj_ofReal _).symm
    rw [h, hreal, star_mul', star_mul', hH.apply, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring
  have hirr : IsIrreducibleMetzler (-M) := by
    refine ⟨fun i j hij => ?_, fun i j => ?_⟩
    · have h := hoff i j i.2 j.2 (Subtype.coe_injective.ne hij)
      rw [← hreal] at h
      rw [Matrix.neg_apply, neg_nonneg]
      exact_mod_cast h
    · have key : ∀ b, Relation.ReflTransGen
          (fun a b => p a ∧ p b ∧ a ≠ b ∧ H a b ≠ 0) i.1 b → ∀ hb : p b,
          Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < (-M) a b) i ⟨b, hb⟩ := by
        intro b h
        induction h with
        | refl => exact fun _ => .refl
        | @tail b c _ hbc ih =>
          intro hc
          obtain ⟨hb, -, hne, h0⟩ := hbc
          have hne' : (⟨b, hb⟩ : {i // p i}) ≠ ⟨c, hc⟩ := fun e => hne (Subtype.ext_iff.1 e)
          refine (ih hb).tail ⟨hne', ?_⟩
          have h1 := hoff b c hb hc hne
          have h2 := hreal ⟨b, hb⟩ ⟨c, hc⟩
          rw [← h2] at h1
          rw [Matrix.neg_apply, neg_pos]
          refine lt_of_le_of_ne (by exact_mod_cast h1) fun e => ?_
          rw [e, Complex.ofReal_zero] at h2
          have hs0 : ∀ i, (s i : ℂ) ≠ 0 := fun i => left_ne_zero_of_mul_eq_one (hss i)
          exact mul_ne_zero (mul_ne_zero (hs0 b) h0) (hs0 c) h2.symm
      exact key j.1 (hconn i j i.2 j.2) j.2
  obtain ⟨E, v, hv, hMv, hpsd, huniq⟩ := exists_pos_eigenvector_smallest hsymm hirr
  set ψ : m → ℂ := fun i => if h : p i then (s i : ℂ) * v ⟨i, h⟩ else 0 with hψ
  have hψs : IsSupported p ψ := fun i hi => dite_eq_right hi
  have hψp : ∀ i : {i // p i}, ψ i = (s i : ℂ) * v i := fun i => dite_eq_left i.2
  -- `H` on a supported vector in terms of `M`
  have hHM : ∀ φ, IsSupported p φ → ∀ i : {i // p i},
      (s i : ℂ) * (H *ᵥ φ) i
        = (M.map Complex.ofReal *ᵥ fun j : {i // p i} => (s j : ℂ) * φ j) i := by
    intro φ hφ i
    simp only [mulVec, dotProduct, map_apply, hreal, mul_sum]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    rw [sum_eq_zero (s := (univ : Finset {i // ¬p i})) fun j _ => by
      rw [hφ j j.2, mul_zero, mul_zero], add_zero]
    refine sum_congr rfl fun j _ => ?_
    linear_combination (-((s i : ℂ) * H i j * φ j)) * hss j
  have hgauge : ∀ φ, IsSupported p φ → H *ᵥ φ = (E : ℂ) • φ →
      M.map Complex.ofReal *ᵥ (fun j : {i // p i} => (s j : ℂ) * φ j)
        = (E : ℂ) • fun j : {i // p i} => (s j : ℂ) * φ j := by
    intro φ hφ h
    funext i
    rw [← hHM φ hφ, h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hHψ : H *ᵥ ψ = (E : ℂ) • ψ := by
    funext i
    by_cases hi : p i
    swap
    · rw [hp.mulVec hψs i hi, Pi.smul_apply, hψs i hi, smul_zero]
    have h := hHM ψ hψs ⟨i, hi⟩
    have e : (fun j : {i // p i} => (s j : ℂ) * ψ j) = fun j => (v j : ℂ) := by
      funext j
      rw [hψp, ← mul_assoc, hss, one_mul]
    have h2 : (M.map Complex.ofReal *ᵥ fun j => (v j : ℂ)) ⟨i, hi⟩ = (E : ℂ) * v ⟨i, hi⟩ := by
      have := congrArg (fun r : ℝ => (r : ℂ)) (congrFun hMv ⟨i, hi⟩)
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
        Complex.ofReal_mul] at this
      exact this
    rw [e, h2] at h
    rw [Pi.smul_apply, smul_eq_mul, hψp ⟨i, hi⟩]
    linear_combination (s i : ℂ) * h - ((H *ᵥ ψ) i) * hss i
  have huniqH : ∀ φ, IsSupported p φ → H *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
    intro φ hφ h
    obtain ⟨c, hc⟩ := huniq _ (hgauge φ hφ h)
    refine ⟨c, funext fun i => ?_⟩
    by_cases hi : p i
    · have h1 := congrFun hc ⟨i, hi⟩
      rw [Pi.smul_apply, smul_eq_mul] at h1
      rw [Pi.smul_apply, smul_eq_mul, hψp ⟨i, hi⟩]
      linear_combination (s i : ℂ) * h1 - φ i * hss i
    · rw [hφ i hi, Pi.smul_apply, hψs i hi, smul_zero]
  have hpos : ∀ i, p i → 0 < (s i : ℂ) * ψ i := by
    intro i hi
    rw [hψp ⟨i, hi⟩, ← mul_assoc, hss, one_mul]
    exact_mod_cast hv ⟨i, hi⟩
  have hψ0 : ψ ≠ 0 := fun h => by
    have := hpos i₀ hi₀
    rw [h, Pi.zero_apply, mul_zero] at this
    exact lt_irrefl _ this
  have hle : ∀ φ, IsSupported p φ → E * sqNorm φ ≤ quadForm H φ := by
    intro φ hφ
    set g : {i // p i} → ℂ := fun j => (s j : ℂ) * φ j with hg
    have hdot : ∀ u : m → ℂ,
        star g ⬝ᵥ (fun i : {i // p i} => (s i : ℂ) * u i) = star φ ⬝ᵥ u := by
      intro u
      simp only [dotProduct, Pi.star_apply, hg, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [← Fintype.sum_subtype_add_sum_subtype p fun i => (starRingEnd ℂ) (φ i) * u i,
        sum_eq_zero (s := (univ : Finset {i // ¬p i})) fun j _ => by
          rw [hφ j j.2, map_zero, zero_mul], add_zero]
      exact sum_congr rfl fun j _ => by
        linear_combination ((starRingEnd ℂ) (φ j) * u j) * hss j
    have hMg : M.map Complex.ofReal *ᵥ g = fun i : {i // p i} => (s i : ℂ) * (H *ᵥ φ) i :=
      funext fun i => (hHM φ hφ i).symm
    have h := hpsd.re_dotProduct_nonneg g
    rw [sub_mulVec, smul_mulVec, one_mulVec, hMg, dotProduct_sub, dotProduct_smul, hdot, hdot,
      smul_eq_mul, map_sub, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul,
      sub_nonneg] at h
    exact h
  exact ⟨E, ψ, ⟨⟨ψ, hψ0, hψs, hHψ⟩, hle⟩, hψs, hHψ, hpos, huniqH⟩

/-- A Hermitian matrix that commutes with `H` acts on an eigenvector that is the only one in its
sector, and overlaps with an eigenvector of `A`, by the eigenvalue of that one. -/
theorem mulVec_eq_smul_of_unique_of_overlap {E a : ℝ} {ψ φ : m → ℂ} (hA : A.IsHermitian)
    (hAp : PreservesSupport p A) (hc : Commute H A) (hψ : IsSupported p ψ)
    (hHψ : H *ᵥ ψ = (E : ℂ) • ψ)
    (huniq : ∀ u, IsSupported p u → H *ᵥ u = (E : ℂ) • u → ∃ c : ℂ, u = c • ψ)
    (hAφ : A *ᵥ φ = (a : ℂ) • φ) (h : star φ ⬝ᵥ ψ ≠ 0) : A *ᵥ ψ = (a : ℂ) • ψ := by
  obtain ⟨c, hcψ⟩ := huniq (A *ᵥ ψ) (hAp.mulVec hψ)
    (by rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hHψ, mulVec_smul])
  have h0 : star φ ⬝ᵥ (A *ᵥ ψ) = (a : ℂ) * (star φ ⬝ᵥ ψ) := by
    have : star φ ᵥ* A = star (A *ᵥ φ) := by rw [star_mulVec, hA.eq]
    rw [dotProduct_mulVec, this, hAφ, star_smul, smul_dotProduct, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
  rw [hcψ, dotProduct_smul, smul_eq_mul] at h0
  rw [hcψ, mul_right_cancel₀ h h0]

/-- **Projecting an eigenvector**: if a Hermitian matrix `A` maps a subspace `V` into itself and
some vector of `V` overlaps with an eigenvector of `A`, then `V` contains an eigenvector of `A`
with that eigenvalue. -/
theorem exists_eigenvector_of_invariant_overlap (hA : A.IsHermitian) (V : Submodule ℂ (m → ℂ))
    (hV : ∀ v ∈ V, A *ᵥ v ∈ V) {a : ℝ} {φ u : m → ℂ} (hAφ : A *ᵥ φ = (a : ℂ) • φ) (hu : u ∈ V)
    (h : star φ ⬝ᵥ u ≠ 0) : ∃ v ∈ V, v ≠ 0 ∧ A *ᵥ v = (a : ℂ) • v := by
  set e : (m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ m := (WithLp.linearEquiv 2 ℂ (m → ℂ)).symm with he
  set W : Submodule ℂ (EuclideanSpace ℂ m) := V.map e.toLinearMap with hW
  have hmem : ∀ x : EuclideanSpace ℂ m, x ∈ W ↔ x.ofLp ∈ V := by
    intro x
    rw [hW, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x.ofLp, hx, rfl⟩⟩
  have hin : ∀ x y : m → ℂ, inner ℂ (e x) (e y) = star x ⬝ᵥ y := fun x y => by
    rw [dotProduct_comm]
    rfl
  set v := W.starProjection (e φ) with hv
  have hvV : v.ofLp ∈ V := (hmem v).1 (W.starProjection_apply_mem _)
  have hproj : ∀ w ∈ V, star v.ofLp ⬝ᵥ w = star φ ⬝ᵥ w := by
    intro w hw
    have h1 := W.starProjection_inner_eq_zero (e φ) (e w) ((hmem _).2 hw)
    rw [← hv, inner_sub_left, sub_eq_zero, hin] at h1
    exact ((hin v.ofLp w).symm.trans h1.symm)
  refine ⟨v.ofLp, hvV, fun h0 => h ?_, ?_⟩
  · rw [← hproj u hu, h0, star_zero, zero_dotProduct]
  have hsymm : ∀ x y : m → ℂ, star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := fun x y => by
    rw [star_mulVec, hA.eq, dotProduct_mulVec]
  set r := A *ᵥ v.ofLp - (a : ℂ) • v.ofLp with hr
  have hrV : r ∈ V := V.sub_mem (hV _ hvV) (V.smul_mem _ hvV)
  have h0 : ∀ w ∈ V, star r ⬝ᵥ w = 0 := by
    intro w hw
    rw [hr, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hsymm, hproj _ (hV w hw),
      hproj w hw, ← hsymm, hAφ, star_smul, smul_dotProduct, sub_self]
  exact sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 (h0 r hrV))

/-- Every matrix has a bound `|⟨φ, X φ⟩| ≤ C ⟨φ, φ⟩`. -/
theorem exists_abs_quadForm_le (X : Matrix m m ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, |quadForm X φ| ≤ C * sqNorm φ := by
  refine ⟨∑ i, ∑ j, ‖X i j‖, sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _,
    fun φ => ?_⟩
  have hn : ∀ i, ‖φ i‖ ^ 2 ≤ sqNorm φ := fun i => by
    rw [sqNorm_eq_sum, ← Complex.normSq_eq_norm_sq]
    exact single_le_sum (f := fun i => Complex.normSq (φ i))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  have h1 : ‖star φ ⬝ᵥ (X *ᵥ φ)‖ ≤ ∑ i, ∑ j, ‖X i j‖ * sqNorm φ := by
    simp only [dotProduct, mulVec, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_mul, norm_star, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [hn i, hn j, two_mul_le_add_sq ‖φ i‖ ‖φ j‖]
  simp only [sum_mul]
  exact (Complex.abs_re_le_norm _).trans h1

end PhysicsMath.Mathematics
