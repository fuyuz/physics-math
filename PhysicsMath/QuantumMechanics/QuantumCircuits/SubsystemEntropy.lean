module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import PhysicsMath.Mathematics.MatrixPartialTraces
public import PhysicsMath.QuantumMechanics.Entropy.Isometry
public import PhysicsMath.QuantumMechanics.Entropy.Pure
public import PhysicsMath.QuantumMechanics.ManyBody.ReducedState

/-!
# The entanglement entropy when one site is added to a region

The reduced state of the sites of `X ∪ {x}` of a lattice system is a state of two parts, the sites
of `X` and the site `x`. Subadditivity and the inequality of Araki and Lieb then bound the change
of the entanglement entropy: `|S(X ∪ {x}) - S(X)| ≤ log d`. The largest increase `log d` is
attained if no observable that is traceless on the site `x` has a mean value. No new physical
assumption is used.

## Main definitions
- `ofMatrix M`: the density operator of a positive semidefinite matrix of trace one

## Main results
- `vonNeumannEntropy_ofMatrix_le_add`, `vonNeumannEntropy_ofMatrix_traceSnd_le`: subadditivity and
  Araki–Lieb for matrices over a product
- `abs_entanglementEntropy_insert_sub_le`: `|S(X ∪ {x}) - S(X)| ≤ log d`
- `entanglementEntropy_insert_of_forall`: `S(X ∪ {x}) = S(X) + log d`
- `entanglementEntropy_eq_of_forall`: if all traceless observables of `X` have the mean zero, the
  entropy of `X` is `|X| log d`

## Not covered
Rényi entropies and strong subadditivity.

## References
- H. Araki, E. H. Lieb, *Entropy inequalities*, Commun. Math. Phys. **18**, 160 (1970)
-/

@[expose] public section

open Matrix Finset Real
open scoped Kronecker TensorProduct ComplexOrder InnerProductSpace

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Foundations MixedStates MixedStates.DensityOperator Entropy ManyBody Mathematics

/-! ### Density matrices -/

section Matrices

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The density operator of a positive semidefinite matrix of trace one. -/
noncomputable def ofMatrix (M : Matrix m m ℂ) (hM : M.PosSemidef) (htr : M.trace = 1) :
    DensityOperator (EuclideanSpace ℂ m) where
  op := toEuclideanCLM (𝕜 := ℂ) M
  isPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact hM
  tr_op := by rw [tr_toEuclideanCLM, htr]

/-- The entropy does not depend on the names of the basis states. -/
theorem vonNeumannEntropy_ofMatrix_submatrix (e : n ≃ m) (M : Matrix m m ℂ) (hM : M.PosSemidef)
    (htr : M.trace = 1) (hM' : (M.submatrix e e).PosSemidef) (htr' : (M.submatrix e e).trace = 1) :
    vonNeumannEntropy (ofMatrix (M.submatrix e e) hM' htr')
      = vonNeumannEntropy (ofMatrix M hM htr) := by
  set U : EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm with hU
  have h : ofMatrix (M.submatrix e e) hM' htr' = unitaryTransform U (ofMatrix M hM htr) := by
    refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
    have hU₁ : ∀ (x : EuclideanSpace ℂ m) i, U x i = x (e i) := fun _ _ => rfl
    have hU₂ : ∀ (x : EuclideanSpace ℂ n) j, U.symm x j = x (e.symm j) := fun _ _ => by
      rw [hU, LinearIsometryEquiv.piLpCongrLeft_symm]
      rfl
    rw [unitaryTransform_apply]
    refine PiLp.ext fun i => ?_
    rw [hU₁]
    change ((M.submatrix e e) *ᵥ ⇑v) i = (M *ᵥ ⇑(U.symm v)) (e i)
    simp only [mulVec, dotProduct, submatrix_apply, hU₂]
    exact Fintype.sum_equiv e _ _ fun j => by rw [e.symm_apply_apply]
  rw [h, vonNeumannEntropy_unitaryTransform]

/-- The entropy does not change under a unitary matrix. -/
theorem vonNeumannEntropy_ofMatrix_conj (w : Matrix m m ℂ) (hw : wᴴ * w = 1) (M : Matrix m m ℂ)
    (hM : M.PosSemidef) (htr : M.trace = 1) (hM' : (w * M * wᴴ).PosSemidef)
    (htr' : (w * M * wᴴ).trace = 1) :
    vonNeumannEntropy (ofMatrix (w * M * wᴴ) hM' htr')
      = vonNeumannEntropy (ofMatrix M hM htr) := by
  have hadj : (toEuclideanCLM (𝕜 := ℂ) w).adjoint = toEuclideanCLM (𝕜 := ℂ) wᴴ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_eq_conjTranspose]
  have hW : (toEuclideanCLM (𝕜 := ℂ) w).adjoint ∘L toEuclideanCLM (𝕜 := ℂ) w = 1 := by
    rw [hadj]
    change toEuclideanCLM (𝕜 := ℂ) wᴴ * toEuclideanCLM (𝕜 := ℂ) w = 1
    rw [← map_mul, hw, map_one]
  have h : ofMatrix (w * M * wᴴ) hM' htr'
      = isometryTransform (toEuclideanCLM (𝕜 := ℂ) w) hW (ofMatrix M hM htr) := by
    refine DensityOperator.ext ?_
    change toEuclideanCLM (𝕜 := ℂ) (w * M * wᴴ)
      = toEuclideanCLM (𝕜 := ℂ) w ∘L toEuclideanCLM (𝕜 := ℂ) M
        ∘L (toEuclideanCLM (𝕜 := ℂ) w).adjoint
    rw [hadj, map_mul, map_mul, mul_assoc]
    rfl
  rw [h, vonNeumannEntropy_isometryTransform]

/-- The maximally mixed state has the entropy `log d`. -/
theorem vonNeumannEntropy_ofMatrix_maximallyMixed [Nonempty m] (M : Matrix m m ℂ)
    (hM : M.PosSemidef) (htr : M.trace = 1) (h : M = (Fintype.card m : ℂ)⁻¹ • 1) :
    vonNeumannEntropy (ofMatrix M hM htr) = log (Fintype.card m) := by
  rw [← finrank_euclideanSpace (𝕜 := ℂ) (ι := m), vonNeumannEntropy_eq_log_finrank_iff,
    finrank_euclideanSpace]
  change toEuclideanCLM (𝕜 := ℂ) M = _
  rw [h, map_smul, map_one]

/-! ### Two parts -/

/-- The identification of the space of a product of index sets with the tensor product. -/
private noncomputable def prodIsometry :
    EuclideanSpace ℂ (m × n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ m ⊗[ℂ] EuclideanSpace ℂ n :=
  ((EuclideanSpace.basisFun m ℂ).tensorProduct (EuclideanSpace.basisFun n ℂ)).repr.symm

private theorem prodIsometry_single (i : m) (j : n) :
    prodIsometry (EuclideanSpace.single (i, j) (1 : ℂ))
      = EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ) := by
  rw [prodIsometry, OrthonormalBasis.repr_symm_single, OrthonormalBasis.tensorProduct_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]

private theorem toEuclideanCLM_single {k : Type*} [Fintype k] [DecidableEq k] (a : Matrix k k ℂ)
    (i : k) : toEuclideanCLM (𝕜 := ℂ) a (EuclideanSpace.single i (1 : ℂ))
      = ∑ i', a i' i • EuclideanSpace.single i' (1 : ℂ) := by
  refine PiLp.ext fun r => ?_
  change (a *ᵥ Pi.single i 1) r = _
  rw [mulVec_single_one, WithLp.ofLp_sum, Finset.sum_apply]
  simp

variable (M : Matrix (m × n) (m × n) ℂ) (hM : M.PosSemidef) (htr : M.trace = 1)

private theorem rTensor_prodIsometry (a : Matrix m m ℂ) (v : EuclideanSpace ℂ (m × n)) :
    toEuclideanCLM (𝕜 := ℂ) (a ⊗ₖ (1 : Matrix n n ℂ)) v
      = prodIsometry.symm
        ((toEuclideanCLM (𝕜 := ℂ) a).rTensor (EuclideanSpace ℂ n) (prodIsometry v)) := by
  refine prodIsometry.injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h : (prodIsometry (m := m) (n := n)).toLinearEquiv.toLinearMap
        ∘ₗ (toEuclideanCLM (𝕜 := ℂ) (a ⊗ₖ (1 : Matrix n n ℂ))).toLinearMap
      = ((toEuclideanCLM (𝕜 := ℂ) a).rTensor (EuclideanSpace ℂ n)).toLinearMap
        ∘ₗ (prodIsometry (m := m) (n := n)).toLinearEquiv.toLinearMap := by
    refine (EuclideanSpace.basisFun (m × n) ℂ).toBasis.ext fun ⟨i, j⟩ => ?_
    change prodIsometry (toEuclideanCLM (𝕜 := ℂ) (a ⊗ₖ (1 : Matrix n n ℂ))
        ((EuclideanSpace.basisFun (m × n) ℂ).toBasis (i, j)))
      = (toEuclideanCLM (𝕜 := ℂ) a).rTensor (EuclideanSpace ℂ n)
        (prodIsometry ((EuclideanSpace.basisFun (m × n) ℂ).toBasis (i, j)))
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, prodIsometry_single,
      ContinuousLinearMap.rTensor_tmul, toEuclideanCLM_single, toEuclideanCLM_single,
      map_sum, TensorProduct.sum_tmul, Fintype.sum_prod_type]
    refine sum_congr rfl fun i' _ => ?_
    rw [sum_eq_single j]
    · rw [map_smul, prodIsometry_single, TensorProduct.smul_tmul']
      simp
    · intro j' _ hj
      simp [hj]
    · simp
  exact LinearMap.congr_fun h v

private theorem lTensor_prodIsometry (b : Matrix n n ℂ) (v : EuclideanSpace ℂ (m × n)) :
    toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ b) v
      = prodIsometry.symm
        ((toEuclideanCLM (𝕜 := ℂ) b).lTensor (EuclideanSpace ℂ m) (prodIsometry v)) := by
  refine prodIsometry.injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h : (prodIsometry (m := m) (n := n)).toLinearEquiv.toLinearMap
        ∘ₗ (toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ b)).toLinearMap
      = ((toEuclideanCLM (𝕜 := ℂ) b).lTensor (EuclideanSpace ℂ m)).toLinearMap
        ∘ₗ (prodIsometry (m := m) (n := n)).toLinearEquiv.toLinearMap := by
    refine (EuclideanSpace.basisFun (m × n) ℂ).toBasis.ext fun ⟨i, j⟩ => ?_
    change prodIsometry (toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ b)
        ((EuclideanSpace.basisFun (m × n) ℂ).toBasis (i, j)))
      = (toEuclideanCLM (𝕜 := ℂ) b).lTensor (EuclideanSpace ℂ m)
        (prodIsometry ((EuclideanSpace.basisFun (m × n) ℂ).toBasis (i, j)))
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, prodIsometry_single,
      ContinuousLinearMap.lTensor_tmul, toEuclideanCLM_single, toEuclideanCLM_single,
      map_sum, TensorProduct.tmul_sum, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j' _ => ?_
    rw [sum_eq_single i]
    · rw [map_smul, prodIsometry_single, TensorProduct.tmul_smul]
      simp
    · intro i' _ hi
      simp [hi]
    · simp
  exact LinearMap.congr_fun h v

include hM htr in
private theorem reducedFst_prodIsometry (h1 : (traceSnd M).PosSemidef)
    (h2 : (traceSnd M).trace = 1) :
    (unitaryTransform prodIsometry (ofMatrix M hM htr)).reducedFst
      = ofMatrix (traceSnd M) h1 h2 := by
  refine (reducedFst_unique _ _ fun A => ?_).symm
  obtain ⟨a, rfl⟩ := (toEuclideanCLM (n := m) (𝕜 := ℂ)).surjective A
  rw [tr_unitaryTransform_mul _ _ _ _ (rTensor_prodIsometry a)]
  change tr (toEuclideanCLM (𝕜 := ℂ) (traceSnd M) * toEuclideanCLM (𝕜 := ℂ) a)
    = tr (toEuclideanCLM (𝕜 := ℂ) M * toEuclideanCLM (𝕜 := ℂ) (a ⊗ₖ (1 : Matrix n n ℂ)))
  rw [← map_mul, ← map_mul, tr_toEuclideanCLM, tr_toEuclideanCLM, trace_traceSnd_mul]

include hM htr in
private theorem reducedSnd_prodIsometry (h1 : (traceFst M).PosSemidef)
    (h2 : (traceFst M).trace = 1) :
    (unitaryTransform prodIsometry (ofMatrix M hM htr)).reducedSnd
      = ofMatrix (traceFst M) h1 h2 := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun A => ?_)
  obtain ⟨b, rfl⟩ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).surjective A
  rw [tr_reducedSnd_mul, tr_unitaryTransform_mul _ _ _ _ (lTensor_prodIsometry b)]
  change tr (toEuclideanCLM (𝕜 := ℂ) M * toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ b))
    = tr (toEuclideanCLM (𝕜 := ℂ) (traceFst M) * toEuclideanCLM (𝕜 := ℂ) b)
  rw [← map_mul, ← map_mul, tr_toEuclideanCLM, tr_toEuclideanCLM, trace_traceFst_mul]

variable (h1 : (traceSnd M).PosSemidef) (h2 : (traceSnd M).trace = 1)
  (h3 : (traceFst M).PosSemidef) (h4 : (traceFst M).trace = 1)

/-- **Subadditivity** for a density matrix of two parts. -/
theorem vonNeumannEntropy_ofMatrix_le_add :
    vonNeumannEntropy (ofMatrix M hM htr)
      ≤ vonNeumannEntropy (ofMatrix (traceSnd M) h1 h2)
        + vonNeumannEntropy (ofMatrix (traceFst M) h3 h4) := by
  have h := vonNeumannEntropy_le_add (unitaryTransform prodIsometry (ofMatrix M hM htr))
  rwa [vonNeumannEntropy_unitaryTransform, reducedFst_prodIsometry M hM htr h1 h2,
    reducedSnd_prodIsometry M hM htr h3 h4] at h

/-- **Araki–Lieb** for a density matrix of two parts: `S(A) ≤ S(B) + S(AB)`. -/
theorem vonNeumannEntropy_ofMatrix_traceSnd_le :
    vonNeumannEntropy (ofMatrix (traceSnd M) h1 h2)
      ≤ vonNeumannEntropy (ofMatrix (traceFst M) h3 h4)
        + vonNeumannEntropy (ofMatrix M hM htr) := by
  have h := vonNeumannEntropy_reducedFst_le (unitaryTransform prodIsometry (ofMatrix M hM htr))
  rwa [vonNeumannEntropy_unitaryTransform, reducedFst_prodIsometry M hM htr h1 h2,
    reducedSnd_prodIsometry M hM htr h3 h4] at h

/-- If the second part is maximally mixed and independent of the first, its entropy `log d` adds
to that of the first. -/
theorem vonNeumannEntropy_ofMatrix_of_eq_kronecker [Nonempty n]
    (h : M = traceSnd M ⊗ₖ ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ))) :
    vonNeumannEntropy (ofMatrix M hM htr)
      = vonNeumannEntropy (ofMatrix (traceSnd M) h1 h2) + log (Fintype.card n) := by
  have hτ : ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  have hτ1 : ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)).trace = 1 := by
    rw [trace_smul, trace_one, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  set ρ := unitaryTransform prodIsometry (ofMatrix M hM htr) with hρ
  have hprod : ρ = tprod (ofMatrix (traceSnd M) h1 h2) (ofMatrix _ hτ hτ1) := by
    refine DensityOperator.ext (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := prodIsometry.surjective v
    rw [hρ, unitaryTransform_apply, LinearIsometryEquiv.symm_apply_apply, tprod_op]
    change prodIsometry (toEuclideanCLM (𝕜 := ℂ) M w)
      = TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (traceSnd M))
        (toEuclideanCLM (𝕜 := ℂ) ((Fintype.card n : ℂ)⁻¹ • 1)) (prodIsometry w)
    have hsplit : toEuclideanCLM (𝕜 := ℂ) M
        = (Fintype.card n : ℂ)⁻¹ • toEuclideanCLM (𝕜 := ℂ) (traceSnd M ⊗ₖ 1) := by
      conv_lhs => rw [h]
      rw [kronecker_smul, map_smul]
    have hmap : TensorProduct.mapL (toEuclideanCLM (𝕜 := ℂ) (traceSnd M))
          (toEuclideanCLM (𝕜 := ℂ) ((Fintype.card n : ℂ)⁻¹ • 1))
        = (Fintype.card n : ℂ)⁻¹
          • (toEuclideanCLM (𝕜 := ℂ) (traceSnd M)).rTensor (EuclideanSpace ℂ n) := by
      rw [map_smul, map_one]
      refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
      simp [TensorProduct.tmul_smul]
    rw [hsplit, hmap, _root_.smul_apply, _root_.smul_apply, map_smul,
      rTensor_prodIsometry, LinearIsometryEquiv.apply_symm_apply]
  have hS := congrArg vonNeumannEntropy hprod
  rw [hρ, vonNeumannEntropy_unitaryTransform, vonNeumannEntropy_tprod,
    vonNeumannEntropy_ofMatrix_maximallyMixed _ hτ hτ1 rfl] at hS
  exact hS

end Matrices

/-! ### Adding one site to a region -/

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]
variable (χ : State (EuclideanSpace ℂ (Config fun _ : Λ => α)))

omit [DecidableEq α] in
/-- The reduced density matrix of a state is positive semidefinite. -/
theorem posSemidef_reducedMatrix (ψ : (Λ → α) → ℂ) (X : Finset Λ) :
    (reducedMatrix (Q := fun _ : Λ => α) ψ X).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

/-- The reduced state is the density operator of the reduced matrix. -/
theorem reducedState_eq_ofMatrix (X : Finset Λ) :
    reducedState χ X = ofMatrix (reducedMatrix (⇑χ.vec) X) (posSemidef_reducedMatrix _ X)
      (trace_reducedMatrix χ X) :=
  DensityOperator.ext rfl

/-- The configurations of `X ∪ {x}` are pairs of a configuration of `X` and a state of `x`. -/
def siteSplit {x : Λ} {X : Finset Λ} (hx : x ∉ X) :
    Inside (fun _ : Λ => α) (insert x X) ≃ Inside (fun _ : Λ => α) X × α where
  toFun f := (fun z => f ⟨z.1, mem_insert_of_mem z.2⟩, f ⟨x, mem_insert_self _ _⟩)
  invFun p z := if h : z.1 ∈ X then p.1 ⟨z.1, h⟩ else p.2
  left_inv f := by
    funext ⟨z, hz⟩
    by_cases h : z ∈ X
    · simp [h]
    · obtain rfl : z = x := (mem_insert.1 hz).resolve_right h
      simp [h]
  right_inv p := by
    refine Prod.ext (funext fun z => ?_) ?_
    · simp [z.2]
    · simp [hx]

/-- `m ⊗ b` on `X ∪ {x}` is the product of `m` on `X` and `b` on the site `x`. -/
theorem onSites_insert_kronecker {x : Λ} {X : Finset Λ} (hx : x ∉ X)
    (m : Matrix (Inside (fun _ : Λ => α) X) (Inside (fun _ : Λ => α) X) ℂ) (b : Matrix α α ℂ) :
    onSites (insert x X) ((m ⊗ₖ b).submatrix (siteSplit hx) (siteSplit hx))
      = onSites X m * onSite (Q := fun _ : Λ => α) x b := by
  obtain ⟨c, hc⟩ := exists_onSite_of_isSupportedOn
    (isSupportedOn_onSite (Q := fun _ : Λ => α) x b)
  ext σ τ
  have hd : Disjoint X {x} := disjoint_singleton_right.2 hx
  have hb : onSite (Q := fun _ : Λ => α) x b
      = onSites {x} (Matrix.of fun i j => b (i ⟨x, mem_singleton_self x⟩)
          (j ⟨x, mem_singleton_self x⟩)) := by
    ext σ' τ'
    rw [onSite_apply, onSites_apply]
    simp only [mem_singleton, of_apply]
  rw [hb, onSites_mul_onSites_apply hd, onSites_apply]
  have e : (∀ z ∉ insert x X, σ z = τ z) ↔ ∀ z ∉ X, z ∉ ({x} : Finset Λ) → σ z = τ z := by
    simp only [mem_insert, mem_singleton, not_or, and_imp]
    exact forall_congr' fun z => ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩
  simp only [e]
  rfl

variable {x : Λ} {X : Finset Λ} (hx : x ∉ X)

/-- The reduced matrix of `X ∪ {x}` with the indices (configuration of `X`, state of `x`). -/
private def pairMatrix (ψ : (Λ → α) → ℂ) :
    Matrix (Inside (fun _ : Λ => α) X × α) (Inside (fun _ : Λ => α) X × α) ℂ :=
  (reducedMatrix (Q := fun _ : Λ => α) ψ (insert x X)).submatrix (siteSplit hx).symm
    (siteSplit hx).symm

private theorem trace_pairMatrix_mul (ψ : (Λ → α) → ℂ)
    (N : Matrix (Inside (fun _ : Λ => α) X × α) (Inside (fun _ : Λ => α) X × α) ℂ) :
    (pairMatrix hx ψ * N).trace
      = star ψ ⬝ᵥ (onSites (Q := fun _ : Λ => α) (insert x X)
          (N.submatrix (siteSplit hx) (siteSplit hx)) *ᵥ ψ) := by
  rw [dotProduct_onSites_mulVec]
  have h : N = (N.submatrix (siteSplit hx) (siteSplit hx)).submatrix (siteSplit hx).symm
      (siteSplit hx).symm := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  conv_lhs => rw [pairMatrix, h, submatrix_mul_equiv]
  exact Equiv.sum_comp (siteSplit hx).symm fun i =>
    (reducedMatrix (Q := fun _ : Λ => α) ψ (insert x X)
      * N.submatrix (siteSplit hx) (siteSplit hx)) i i

private theorem traceSnd_pairMatrix (ψ : (Λ → α) → ℂ) :
    traceSnd (pairMatrix hx ψ) = reducedMatrix (Q := fun _ : Λ => α) ψ X := by
  refine ext_iff_trace_mul_right.2 fun m => ?_
  rw [trace_traceSnd_mul, trace_pairMatrix_mul, onSites_insert_kronecker, map_one, mul_one,
    dotProduct_onSites_mulVec]

omit [DecidableEq α] in
private theorem posSemidef_pairMatrix (ψ : (Λ → α) → ℂ) : (pairMatrix hx ψ).PosSemidef :=
  (posSemidef_reducedMatrix ψ _).submatrix _

include hx in
/-- The two-part form of the entropy of `X ∪ {x}`: its first part has the entropy of `X`, its
second part an entropy between `0` and `log d`. -/
private theorem entropy_pair :
    ∃ (h3 : (traceFst (pairMatrix hx ⇑χ.vec)).PosSemidef)
      (h4 : (traceFst (pairMatrix hx ⇑χ.vec)).trace = 1)
      (h : (pairMatrix hx ⇑χ.vec).PosSemidef) (h' : (pairMatrix hx ⇑χ.vec).trace = 1),
      entanglementEntropy χ (insert x X) = vonNeumannEntropy (ofMatrix _ h h')
      ∧ vonNeumannEntropy (ofMatrix _ h h')
          ≤ entanglementEntropy χ X + vonNeumannEntropy (ofMatrix _ h3 h4)
      ∧ entanglementEntropy χ X
          ≤ vonNeumannEntropy (ofMatrix _ h3 h4) + vonNeumannEntropy (ofMatrix _ h h') := by
  have hpos := posSemidef_pairMatrix hx ⇑χ.vec
  have htr : (pairMatrix hx ⇑χ.vec).trace = 1 := by
    rw [← trace_traceSnd, traceSnd_pairMatrix, trace_reducedMatrix]
  have h3 : (traceFst (pairMatrix hx ⇑χ.vec)).PosSemidef := by
    have : traceFst (pairMatrix hx ⇑χ.vec)
        = ∑ i, (pairMatrix hx ⇑χ.vec).submatrix (Prod.mk i) (Prod.mk i) := by
      ext a b
      simp only [traceFst_apply, Matrix.sum_apply, submatrix_apply]
    rw [this]
    exact posSemidef_sum _ fun i _ => hpos.submatrix _
  have h4 : (traceFst (pairMatrix hx ⇑χ.vec)).trace = 1 := by rw [trace_traceFst, htr]
  have h1 : (traceSnd (pairMatrix hx ⇑χ.vec)).PosSemidef := by
    rw [traceSnd_pairMatrix]
    exact posSemidef_reducedMatrix _ _
  have h2 : (traceSnd (pairMatrix hx ⇑χ.vec)).trace = 1 := by rw [trace_traceSnd, htr]
  have hX : vonNeumannEntropy (ofMatrix _ h1 h2) = entanglementEntropy χ X := by
    rw [entanglementEntropy, reducedState_eq_ofMatrix]
    congr 1
    refine DensityOperator.ext ?_
    change toEuclideanCLM (𝕜 := ℂ) (traceSnd (pairMatrix hx ⇑χ.vec))
      = toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)
    rw [traceSnd_pairMatrix]
  refine ⟨h3, h4, hpos, htr, ?_, ?_, ?_⟩
  · rw [entanglementEntropy, reducedState_eq_ofMatrix]
    exact (vonNeumannEntropy_ofMatrix_submatrix (siteSplit hx).symm
      (reducedMatrix (⇑χ.vec) (insert x X)) (posSemidef_reducedMatrix _ _)
      (trace_reducedMatrix χ _) hpos htr).symm
  · rw [← hX]
    exact vonNeumannEntropy_ofMatrix_le_add _ _ _ h1 h2 h3 h4
  · rw [← hX]
    exact vonNeumannEntropy_ofMatrix_traceSnd_le _ _ _ h1 h2 h3 h4

include hx in
/-- **One site changes the entanglement entropy by at most `log d`.** -/
theorem abs_entanglementEntropy_insert_sub_le :
    |entanglementEntropy χ (insert x X) - entanglementEntropy χ X|
      ≤ log (Fintype.card α) := by
  obtain ⟨h3, h4, h, h', e, hle, hge⟩ := entropy_pair χ hx
  have hd := vonNeumannEntropy_le_log_finrank (ofMatrix _ h3 h4)
  rw [finrank_euclideanSpace] at hd
  rw [e, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

include hx in
/-- **If no observable that is traceless on the site `x` has a mean value, then the site `x` adds
the full amount `log d` to the entropy.** -/
theorem entanglementEntropy_insert_of_forall [Nonempty α]
    (H : ∀ N : Matrix (Inside (fun _ : Λ => α) X × α) (Inside (fun _ : Λ => α) X × α) ℂ,
      traceSnd N = 0 → star (⇑χ.vec) ⬝ᵥ (onSites (Q := fun _ : Λ => α) (insert x X)
        (N.submatrix (siteSplit hx) (siteSplit hx)) *ᵥ ⇑χ.vec) = 0) :
    entanglementEntropy χ (insert x X)
      = entanglementEntropy χ X + log (Fintype.card α) := by
  obtain ⟨-, -, h, h', e, -, -⟩ := entropy_pair χ hx
  set M := pairMatrix hx ⇑χ.vec with hM
  have h1 : (traceSnd M).PosSemidef := by
    rw [hM, traceSnd_pairMatrix]
    exact posSemidef_reducedMatrix _ _
  have h2 : (traceSnd M).trace = 1 := by rw [trace_traceSnd, h']
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hMeq : M = traceSnd M ⊗ₖ ((Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) := by
    refine ext_iff_trace_mul_right.2 fun N => ?_
    set N₀ := traceSnd N ⊗ₖ ((Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) with hN₀
    have h0 : traceSnd (N - N₀) = 0 := by
      have : traceSnd N₀ = traceSnd N := by
        rw [hN₀, traceSnd_kronecker, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ hd,
          one_smul]
      ext i j
      have hij := congrFun (congrFun this i) j
      rw [traceSnd_apply, traceSnd_apply] at hij
      simp only [traceSnd_apply, Matrix.sub_apply, sum_sub_distrib, hij, sub_self,
        Matrix.zero_apply]
    have hz : (M * (N - N₀)).trace = 0 := by rw [hM, trace_pairMatrix_mul]; exact H _ h0
    rw [mul_sub, trace_sub, sub_eq_zero] at hz
    rw [hz, hN₀, kronecker_smul, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
      trace_smul, ← trace_traceSnd_mul]
    congr 1
    rw [trace_mul_comm (traceSnd M ⊗ₖ 1), ← trace_traceSnd_mul, trace_mul_comm]
  rw [e, vonNeumannEntropy_ofMatrix_of_eq_kronecker M h h' h1 h2 hMeq, entanglementEntropy,
    reducedState_eq_ofMatrix]
  congr 2
  refine DensityOperator.ext ?_
  change toEuclideanCLM (𝕜 := ℂ) (traceSnd M) = toEuclideanCLM (𝕜 := ℂ) (reducedMatrix (⇑χ.vec) X)
  rw [hM, traceSnd_pairMatrix]

/-- **A region without any mean value is maximally mixed**: if all traceless operators of the
sites in `X` have the mean value zero, the reduced matrix is `1/d^ℓ`. -/
theorem reducedMatrix_eq_of_forall [Nonempty α] (X : Finset Λ)
    (H : ∀ m : Matrix (Inside (fun _ : Λ => α) X) (Inside (fun _ : Λ => α) X) ℂ,
      m.trace = 0 → star (⇑χ.vec) ⬝ᵥ (onSites (Q := fun _ : Λ => α) X m *ᵥ ⇑χ.vec) = 0) :
    reducedMatrix (Q := fun _ : Λ => α) ⇑χ.vec X
      = (Fintype.card (Inside (fun _ : Λ => α) X) : ℂ)⁻¹ • 1 := by
  set D := Fintype.card (Inside (fun _ : Λ => α) X) with hD
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ext_iff_trace_mul_right.2 fun m => ?_
  have h0 : (m - ((D : ℂ)⁻¹ * m.trace) • (1 : Matrix (Inside (fun _ : Λ => α) X) _ ℂ)).trace
      = 0 := by
    rw [trace_sub, trace_smul, trace_one, ← hD, smul_eq_mul, mul_comm (D : ℂ)⁻¹, mul_assoc,
      inv_mul_cancel₀ hD0, mul_one, sub_self]
  have h := H _ h0
  rw [dotProduct_onSites_mulVec, mul_sub, trace_sub, sub_eq_zero, Matrix.mul_smul, mul_one,
    trace_smul, trace_reducedMatrix] at h
  rw [h, Matrix.smul_mul, one_mul, trace_smul]
  simp

/-- The entropy of a region of `ℓ` sites without any mean value is `ℓ log d`. -/
theorem entanglementEntropy_eq_of_forall [Nonempty α] (X : Finset Λ)
    (H : ∀ m : Matrix (Inside (fun _ : Λ => α) X) (Inside (fun _ : Λ => α) X) ℂ,
      m.trace = 0 → star (⇑χ.vec) ⬝ᵥ (onSites (Q := fun _ : Λ => α) X m *ᵥ ⇑χ.vec) = 0) :
    entanglementEntropy χ X = X.card * log (Fintype.card α) := by
  rw [entanglementEntropy, reducedState_eq_ofMatrix,
    vonNeumannEntropy_ofMatrix_maximallyMixed _ _ _ (reducedMatrix_eq_of_forall χ X H)]
  have h : Fintype.card (Inside (fun _ : Λ => α) X) = Fintype.card α ^ X.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  rw [h, Nat.cast_pow, log_pow]

end PhysicsMath.QuantumMechanics.QuantumCircuits
