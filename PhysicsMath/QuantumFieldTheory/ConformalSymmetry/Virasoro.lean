module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.Witt
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Complex.Basic

/-!
# Virasoro's algebra and its representations

The central extension of Witt's algebra (`Witt.lean`) with the central term
`(c/12)(m³ - m) δ_(m+n,0)`, where `c` is the central charge, and the operators that satisfy its
relations.

## Physical assumptions
None: these are statements about Lie algebras.

## Main definitions
- `Virasoro K`: Virasoro's algebra, the central extension with the central charge as a basis element
- `VirasoroRep V c`: operators `L n` on `V` with the relations of Virasoro's algebra

## Main results
- `Virasoro.lie_gen`, `Virasoro.lie_charge`
- `VirasoroRep.toLieHom`: a `VirasoroRep` is a representation of Virasoro's algebra
- `VirasoroRep.add`, `VirasoroRep.sum`: commuting representations add, and so do their charges

## Not covered
Verma modules.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970), doi 10.1103/PhysRevD.1.2933
- A. A. Belavin, A. M. Polyakov, A. B. Zamolodchikov, *Infinite conformal symmetry in
  two-dimensional quantum field theory*, Nucl. Phys. B **241**, 333 (1984),
  doi 10.1016/0550-3213(84)90052-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open Finsupp LieModule.Cohomology LieAlgebra

variable (K : Type*) [Field K]

/-! ### Virasoro's algebra -/

section Virasoro

variable [CharZero K]

/-- Virasoro's central term with `c = 1` as a bilinear form on Witt's algebra. -/
def virasoroForm :
    Witt K →ₗ[K] Witt K →ₗ[K] TrivialLieModule K (Witt K) K :=
  wittLift K fun m => wittLift K fun n =>
    (TrivialLieModule.equiv K (Witt K) K).symm (virasoroCocycle 1 m n)

omit [CharZero K] in
theorem virasoroForm_basis (m n : ℤ) :
    virasoroForm K (wittBasis K m) (wittBasis K n)
      = (TrivialLieModule.equiv K (Witt K) K).symm (virasoroCocycle 1 m n) := by
  rw [virasoroForm, wittLift_basis, wittLift_basis]

theorem virasoroForm_skew : (virasoroForm K).flip = -virasoroForm K := by
  refine wittHom_ext K fun n => wittHom_ext K fun m => ?_
  rw [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply, virasoroForm_basis,
    virasoroForm_basis, (isWittCocycle_virasoroCocycle 1).antisymm n m, map_neg]

/-- Virasoro's central term as a 2-cocycle of Witt's algebra. -/
def virasoroTwoCocycle :
    twoCocycle K (Witt K) (TrivialLieModule K (Witt K) K) := by
  refine ⟨⟨virasoroForm K, fun x => ?_⟩, ?_⟩
  · have h : virasoroForm K x x = -virasoroForm K x x :=
      LinearMap.congr_fun₂ (virasoroForm_skew K) x x
    have h2 : (2 : K) • virasoroForm K x x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    -- the identity is trilinear, so it suffices to check it on the basis
    change virasoroForm K x ⁅y, z⁆
      = virasoroForm K ⁅x, y⁆ z + virasoroForm K y ⁅x, z⁆
    set B := virasoroForm K with hB
    have key : ∀ i j k : ℤ, B (wittBasis K i) ⁅wittBasis K j, wittBasis K k⁆
        = B ⁅wittBasis K i, wittBasis K j⁆ (wittBasis K k)
          + B (wittBasis K j) ⁅wittBasis K i, wittBasis K k⁆ := by
      intro i j k
      simp only [lie_wittBasis, map_smul, LinearMap.smul_apply, hB, virasoroForm_basis]
      simp only [← map_smul, ← map_add]
      refine congrArg _ ?_
      have h := (isWittCocycle_virasoroCocycle (1 : K)).jacobi i j k
      have s1 := (isWittCocycle_virasoroCocycle (1 : K)).antisymm i (j + k)
      have s2 := (isWittCocycle_virasoroCocycle (1 : K)).antisymm j (k + i)
      rw [add_comm i k]
      simp only [smul_eq_mul]
      linear_combination -h + ((j : K) - k) * s1 + ((k : K) - i) * s2
    have hx : ∀ i j : ℤ, ∀ z : Witt K, B (wittBasis K i) ⁅wittBasis K j, z⁆
        = B ⁅wittBasis K i, wittBasis K j⁆ z + B (wittBasis K j) ⁅wittBasis K i, z⁆ := by
      intro i j z
      induction z using wittInduction with
      | zero => simp only [lie_zero, map_zero, add_zero]
      | add a b ha hb =>
        simp only [lie_add, map_add, ha, hb]
        abel
      | basis k t =>
        simp only [lie_smul, map_smul]
        rw [key i j k, smul_add]
    have hy : ∀ i : ℤ, ∀ y z : Witt K, B (wittBasis K i) ⁅y, z⁆
        = B ⁅wittBasis K i, y⁆ z + B y ⁅wittBasis K i, z⁆ := by
      intro i y z
      induction y using wittInduction with
      | zero => simp only [zero_lie, lie_zero, map_zero, LinearMap.zero_apply, add_zero]
      | add a b ha hb =>
        simp only [add_lie, lie_add, map_add, LinearMap.add_apply, ha, hb]
        abel
      | basis j t =>
        simp only [smul_lie, lie_smul, map_smul, LinearMap.smul_apply, hx i j, smul_add]
    induction x using wittInduction with
    | zero => simp only [zero_lie, map_zero, LinearMap.zero_apply, add_zero]
    | add a b ha hb =>
      simp only [add_lie, map_add, LinearMap.add_apply, ha, hb]
      abel
    | basis i t =>
      simp only [smul_lie, map_smul, LinearMap.smul_apply, hy i y z, smul_add]

/-- **Virasoro's algebra**: the central extension of Witt's algebra. -/
abbrev Virasoro := ofTwoCocycle (virasoroTwoCocycle K)

namespace Virasoro

/-- The element of `Virasoro K` with the given components along Witt's algebra and the centre. -/
def mk (x : Witt K) (a : K) : Virasoro K :=
  ofProd (virasoroTwoCocycle K) (x, (TrivialLieModule.equiv K (Witt K) K).symm a)

/-- The generator `L_m`. -/
def gen (m : ℤ) : Virasoro K := mk K (wittBasis K m) 0

/-- The central element. Its value in a representation is the central charge. -/
def charge : Virasoro K := mk K 0 1

variable {K}

theorem lie_mk (x y : Witt K) (a b : K) :
    ⁅mk K x a, mk K y b⁆
      = mk K ⁅x, y⁆ ((TrivialLieModule.equiv K (Witt K) K) (virasoroForm K x y)) := by
  rw [mk, mk, bracket_ofTwoCocycle]
  simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero, mk,
    LinearEquiv.symm_apply_apply]
  rfl

/-- `[L_m, L_n] = (m - n) L_(m+n) + (C/12)(m³ - m) δ_(m+n,0)`. -/
theorem lie_gen (m n : ℤ) :
    ⁅gen K m, gen K n⁆
      = ((m : K) - n) • gen K (m + n) + virasoroCocycle (1 : K) m n • charge K := by
  rw [gen, gen, lie_mk, lie_wittBasis, virasoroForm_basis, LinearEquiv.apply_symm_apply]
  unfold gen charge mk
  rw [← of_smul, ← of_smul, ← of_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd, ← map_smul, ← map_add]
    exact congrArg _ (by simp)

/-- The central element commutes with everything. -/
theorem lie_charge (x : Virasoro K) : ⁅charge K, x⁆ = 0 := by
  obtain ⟨⟨y, b⟩, rfl⟩ := (ofProd (virasoroTwoCocycle K)).surjective x
  have h : ofProd (virasoroTwoCocycle K) (y, b)
      = mk K y ((TrivialLieModule.equiv K (Witt K) K) b) := by
    rw [mk, LinearEquiv.symm_apply_apply]
  rw [h, charge, lie_mk, zero_lie, map_zero, LinearMap.zero_apply, map_zero, mk, map_zero]
  exact of_zero _

end Virasoro

end Virasoro

/-! ### Representations -/

/-- A **representation of Virasoro's algebra** with central charge `c` on a complex vector space:
operators `L n` with `[L m, L n] = (m - n) L (m+n) + (c/12)(m³ - m) δ_(m+n,0)`. -/
structure VirasoroRep (V : Type*) [AddCommGroup V] [Module ℂ V] (c : ℂ) where
  /-- The generators `L_n`. -/
  L : ℤ → Module.End ℂ V
  /-- The relations of Virasoro's algebra. -/
  comm : ∀ m n, L m * L n - L n * L m
    = ((m : ℂ) - n) • L (m + n) + virasoroCocycle c m n • 1

namespace VirasoroRep

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℂ}

/-- The relation applied to a vector. -/
theorem comm_apply (R : VirasoroRep V c) (m n : ℤ) (v : V) :
    R.L m (R.L n v) = R.L n (R.L m v) + ((m : ℂ) - n) • R.L (m + n) v
      + virasoroCocycle c m n • v := by
  have h := LinearMap.congr_fun (R.comm m n) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self] at h
  rw [add_assoc, ← h, add_sub_cancel]

attribute [local instance] LieRing.ofAssociativeRing in
/-- A representation in this sense is a representation of Virasoro's algebra, in which the central
element acts by `c`. -/
def toLieHom (R : VirasoroRep V c) : Virasoro ℂ →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun x :=
    wittLift ℂ R.L ((ofProd _).symm x).1
      + ((TrivialLieModule.equiv ℂ (Witt ℂ) ℂ) ((ofProd _).symm x).2 * c) • 1
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, add_mul, add_smul]
    abel
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul,
      mul_assoc, RingHom.id_apply, smul_add, mul_smul]
  map_lie' {x y} := by
    have key : ∀ a b : Witt ℂ, wittLift ℂ R.L ⁅a, b⁆
        + ((TrivialLieModule.equiv ℂ (Witt ℂ) ℂ) (virasoroForm ℂ a b) * c) • 1
          = wittLift ℂ R.L a * wittLift ℂ R.L b - wittLift ℂ R.L b * wittLift ℂ R.L a := by
      intro a b
      have h : (wittBracket ℂ).compr₂ (wittLift ℂ R.L)
          + ((virasoroForm ℂ).compr₂ (TrivialLieModule.equiv ℂ (Witt ℂ) ℂ).toLinearMap).compr₂
            (LinearMap.toSpanSingleton ℂ (Module.End ℂ V) (c • 1))
          = (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (wittLift ℂ R.L) (wittLift ℂ R.L)
            - ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (wittLift ℂ R.L)
              (wittLift ℂ R.L)).flip := by
        refine wittHom_ext ℂ fun m => wittHom_ext ℂ fun n => ?_
        simp only [LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.sub_apply,
          LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply', wittBracket,
          virasoroForm_basis, wittLift_basis, map_smul, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply, LinearMap.toSpanSingleton_apply, R.comm, smul_smul]
        congr 2
        unfold virasoroCocycle
        split_ifs <;> ring
      have := LinearMap.congr_fun₂ h a b
      simp only [LinearMap.add_apply, LinearMap.compr₂_apply, LinearMap.sub_apply,
        LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearEquiv.coe_toLinearMap, LinearMap.toSpanSingleton_apply, smul_smul] at this
      exact this
    have comm_one : ∀ (A B : Module.End ℂ V) (s t : ℂ),
        ⁅A + s • 1, B + t • 1⁆ = A * B - B * A := by
      intro A B s t
      rw [Ring.lie_def]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
        smul_smul, mul_comm s t]
      abel
    rw [comm_one, ← key, bracket_ofTwoCocycle]
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero]
    rfl

/-- Commuting representations add, and so do their central charges. -/
def add {c' : ℂ} (R : VirasoroRep V c) (R' : VirasoroRep V c')
    (h : ∀ m n, Commute (R.L m) (R'.L n)) : VirasoroRep V (c + c') where
  L n := R.L n + R'.L n
  comm m n := by
    have e : virasoroCocycle (c + c') m n = virasoroCocycle c m n + virasoroCocycle c' m n := by
      unfold virasoroCocycle
      split_ifs <;> ring
    have expand : (R.L m + R'.L m) * (R.L n + R'.L n) - (R.L n + R'.L n) * (R.L m + R'.L m)
        = (R.L m * R.L n - R.L n * R.L m) + (R'.L m * R'.L n - R'.L n * R'.L m) := by
      simp only [add_mul, mul_add, (h m n).eq, (h n m).eq]
      abel
    rw [expand, R.comm, R'.comm, e, smul_add, add_smul]
    abel

/-- The sum of finitely many commuting representations. -/
def sum {ι : Type*} {c : ι → ℂ} (s : Finset ι) (R : ∀ i, VirasoroRep V (c i))
    (h : ∀ i j, i ≠ j → ∀ m n, Commute ((R i).L m) ((R j).L n)) :
    VirasoroRep V (∑ i ∈ s, c i) where
  L n := ∑ i ∈ s, (R i).L n
  comm m n := by
    classical
    have e : virasoroCocycle (∑ i ∈ s, c i) m n = ∑ i ∈ s, virasoroCocycle (c i) m n := by
      unfold virasoroCocycle
      split_ifs
      · rw [Finset.sum_div, Finset.sum_mul]
      · rw [Finset.sum_const_zero]
    have diag : (∑ i ∈ s, (R i).L m) * (∑ j ∈ s, (R j).L n)
        - (∑ j ∈ s, (R j).L n) * (∑ i ∈ s, (R i).L m)
        = ∑ i ∈ s, ((R i).L m * (R i).L n - (R i).L n * (R i).L m) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
        Finset.sum_comm (f := fun j i => (R j).L n * (R i).L m), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single_of_mem i hi fun j _ hj => ?_
      rw [(h i j hj.symm m n).eq, sub_self]
    rw [diag, e, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (R i).comm m n

end VirasoroRep

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
