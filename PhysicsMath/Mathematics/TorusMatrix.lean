module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PhysicsMath.Mathematics.TorusTranslation

/-!
# Integer matrices acting on a torus

An integer matrix `M` maps the torus `(ℝ/ℤ)^d` to itself. Pure mathematics; no physical
assumption is used.

## Main definitions
- `torusMap`: the map `θ ↦ M θ`

## Main results
- `mFourier_torusMap`: a character composed with `M` is the character of `Mᵀ n`
- `measurePreserving_torusMap`: invertible integer matrices preserve the measure
- `natCard_ker_torusMap`: the kernel has `|det M|` elements
-/

@[expose] public section

open MeasureTheory Matrix UnitAddTorus

namespace PhysicsMath.Mathematics

variable {d : Type*} [Fintype d]

/-- The action of an integer matrix on the torus. -/
def torusMap (M : Matrix d d ℤ) : UnitAddTorus d →+ UnitAddTorus d where
  toFun θ i := ∑ j, M i j • θ j
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem torusMap_apply (M : Matrix d d ℤ) (θ : UnitAddTorus d) (i : d) :
    torusMap M θ i = ∑ j, M i j • θ j := rfl

theorem continuous_torusMap (M : Matrix d d ℤ) : Continuous (torusMap M) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul _

theorem torusMap_mul (M N : Matrix d d ℤ) (θ : UnitAddTorus d) :
    torusMap (M * N) θ = torusMap M (torusMap N θ) := by
  funext i
  simp only [torusMap_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable [DecidableEq d]

@[simp]
theorem torusMap_one (θ : UnitAddTorus d) : torusMap (1 : Matrix d d ℤ) θ = θ := by
  funext i
  simp [torusMap_apply, Matrix.one_apply, ite_smul]

theorem iterate_torusMap (M : Matrix d d ℤ) (n : ℕ) (θ : UnitAddTorus d) :
    (torusMap M)^[n] θ = torusMap (M ^ n) θ := by
  induction n generalizing θ with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, pow_succ, torusMap_mul]

omit [DecidableEq d] in
/-- The action on the class of a real vector. -/
theorem torusMap_coe (M : Matrix d d ℤ) (x : d → ℝ) :
    torusMap M (fun i => (x i : UnitAddCircle))
      = fun i => (((M.map (Int.castRingHom ℝ)) *ᵥ x) i : UnitAddCircle) := by
  funext i
  have h : ((∑ j, M i j • x j : ℝ) : UnitAddCircle) = ∑ j, M i j • (x j : UnitAddCircle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (fun j => M i j • x j) _
  simp only [torusMap_apply, ← h, mulVec, dotProduct, map_apply, eq_intCast, zsmul_eq_mul]

omit [DecidableEq d] in
/-- A character composed with the action of `M` is the character of `Mᵀ n`. -/
theorem mFourier_torusMap (M : Matrix d d ℤ) (n : d → ℤ) (θ : UnitAddTorus d) :
    mFourier n (torusMap M θ) = mFourier (Mᵀ *ᵥ n) θ := by
  obtain ⟨x, rfl⟩ : ∃ x : d → ℝ, (fun i => (x i : UnitAddCircle)) = θ := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (θ i)
    exact ⟨x, funext hx⟩
  rw [torusMap_coe, mFourier_apply_coe, mFourier_apply_coe]
  have h : ∑ i, (n i : ℝ) * ((M.map (Int.castRingHom ℝ)) *ᵥ x) i
      = ∑ i, ((Mᵀ *ᵥ n) i : ℝ) * x i := by
    simp only [mulVec, dotProduct, map_apply, eq_intCast, transpose_apply, Finset.mul_sum,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h' ⊢
  rw [h']

/-- **An invertible integer matrix preserves the measure** of the torus. -/
theorem measurePreserving_torusMap {M : Matrix d d ℤ} (hM : IsUnit M.det) :
    MeasurePreserving (torusMap M) volume volume := by
  refine AddMonoidHom.measurePreserving (continuous_torusMap M) (fun θ => ?_) rfl
  exact ⟨torusMap M⁻¹ θ, by rw [← torusMap_mul, mul_nonsing_inv M hM, torusMap_one]⟩

omit [Fintype d] [DecidableEq d] in
private theorem coe_eq_zero_iff_intCast (x : d → ℝ) :
    (fun i => (x i : UnitAddCircle)) = 0 ↔ ∃ v : d → ℤ, x = fun i => (v i : ℝ) := by
  have h : ∀ i, (x i : UnitAddCircle) = 0 ↔ ∃ v : ℤ, x i = v := fun i => by
    rw [AddCircle.coe_eq_zero_iff]
    simp only [zsmul_one, eq_comm]
  simp only [funext_iff, Pi.zero_apply, h]
  exact Classical.skolem

/-- **The kernel** of an integer matrix with `det M ≠ 0` on the torus has `|det M|` elements. -/
theorem natCard_ker_torusMap {M : Matrix d d ℤ} (hM : M.det ≠ 0) :
    Nat.card (torusMap M).ker = M.det.natAbs := by
  set R : Matrix d d ℝ := M.map (Int.castRingHom ℝ) with hR
  have hRdet : IsUnit R.det := by
    have : R.det = (M.det : ℝ) := by
      rw [hR, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
    rw [this]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hM)
  have hcast : ∀ w : d → ℤ, (fun i => (((M *ᵥ w) i : ℤ) : ℝ)) = R *ᵥ fun i => (w i : ℝ) :=
    fun w => funext fun i => by
      simp only [hR, mulVec, dotProduct, map_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
  -- the points of the kernel are the classes of `M⁻¹ v` for integer vectors `v`
  set f : (d → ℤ) →+ UnitAddTorus d :=
    { toFun := fun v i => ((R⁻¹ *ᵥ fun j => (v j : ℝ)) i : UnitAddCircle)
      map_zero' := by
        have h0 : (fun j : d => (((0 : d → ℤ) j : ℤ) : ℝ)) = 0 := funext fun j => by simp
        funext i
        rw [h0, mulVec_zero]
        rfl
      map_add' := fun v w => by
        have h0 : (fun j => (((v + w) j : ℤ) : ℝ))
            = (fun j => (v j : ℝ)) + fun j => (w j : ℝ) := funext fun j => by simp
        funext i
        rw [h0, mulVec_add]
        rfl } with hf
  have hrange : f.range = (torusMap M).ker := by
    ext θ
    obtain ⟨x, rfl⟩ : ∃ x : d → ℝ, (fun i => (x i : UnitAddCircle)) = θ := by
      choose x hx using fun i => QuotientAddGroup.mk_surjective (θ i)
      exact ⟨x, funext hx⟩
    rw [AddMonoidHom.mem_ker, torusMap_coe, coe_eq_zero_iff_intCast]
    constructor
    · rintro ⟨v, hv⟩
      have h0 : (fun i => (((R⁻¹ *ᵥ fun j => (v j : ℝ)) i - x i : ℝ) : UnitAddCircle)) = 0 :=
        funext fun i => by
          rw [AddCircle.coe_sub, Pi.zero_apply, sub_eq_zero]
          exact congrFun hv i
      obtain ⟨w, hw⟩ := (coe_eq_zero_iff_intCast _).1 h0
      have hx : x = (R⁻¹ *ᵥ fun j => (v j : ℝ)) - fun i => (w i : ℝ) := by
        funext i
        have := congrFun hw i
        simp only [Pi.sub_apply]
        linarith
      refine ⟨v - M *ᵥ w, ?_⟩
      have h1 : (fun i => (((v - M *ᵥ w) i : ℤ) : ℝ))
          = (fun i => (v i : ℝ)) - fun i => (((M *ᵥ w) i : ℤ) : ℝ) := funext fun i => by simp
      rw [← hR, h1, hcast, hx, mulVec_sub, mulVec_mulVec, mul_nonsing_inv R hRdet, one_mulVec]
    · rintro ⟨v, hv⟩
      refine ⟨v, funext fun i => ?_⟩
      have : (R⁻¹ *ᵥ fun j => (v j : ℝ)) = x := by
        rw [← hv, ← hR, mulVec_mulVec, nonsing_inv_mul R hRdet, one_mulVec]
      exact congrArg _ (congrFun this i)
  -- two integer vectors give the same point if they differ by `M w`
  set L : (d → ℤ) →ₗ[ℤ] (d → ℤ) := M.mulVecLin with hL
  have hker : f.ker = (LinearMap.range L).toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    refine (coe_eq_zero_iff_intCast _).trans (exists_congr fun w => ?_)
    rw [hL, mulVecLin_apply]
    constructor
    · intro h
      have h1 : (fun j => (v j : ℝ)) = fun i => (((M *ᵥ w) i : ℤ) : ℝ) := by
        rw [hcast, ← h, mulVec_mulVec, mul_nonsing_inv R hRdet, one_mulVec]
      exact funext fun i => (Int.cast_injective (congrFun h1 i)).symm
    · rintro rfl
      rw [hcast, mulVec_mulVec, nonsing_inv_mul R hRdet, one_mulVec]
  have hinj : Function.Injective L := by
    rw [hL]
    intro a b hab
    rw [mulVecLin_apply, mulVecLin_apply, ← sub_eq_zero, ← mulVec_sub] at hab
    exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM hab)
  set b := Pi.basisFun ℤ d with hb
  set bN := b.map (LinearEquiv.ofInjective L hinj) with hbN
  have hdet : b.det ((↑) ∘ bN) = M.det := by
    have : ((↑) ∘ bN : d → d → ℤ) = L ∘ b := by
      funext i
      simp [hbN, LinearEquiv.ofInjective_apply]
    rw [this, Module.Basis.det_comp, Module.Basis.det_self, mul_one, hL, Matrix.det_mulVecLin]
  have hcard := Submodule.natAbs_det_basis_change b (LinearMap.range L) bN
  rw [hdet] at hcard
  rw [hcard, ← hrange]
  refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv).symm.trans ?_
  rw [hker]
  rfl

end PhysicsMath.Mathematics
