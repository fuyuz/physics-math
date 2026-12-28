module

public import PhysicsMath.Mathematics.ColourDecompositions

/-!
# The two octets in `3 ⊗ 3 ⊗ 3`

The tensors with three indices of mixed symmetry are two copies of the adjoint representation of
`SU(3)`: both are isomorphic to the traceless matrices, so both are irreducible and have dimension
eight. Pure mathematics; no physical assumption is used.

## Main definitions
- `octetTensor Y`: the tensor `∑_d ε_{abd} Y_{cd}`
- `toMixedSymm`, `ofMixedSymm`: the isomorphism of the two octets

## Main results
- `tensorPow_mulVec_octetTensor`: `octetTensor` turns `g Y g†` into `g ⊗ g ⊗ g`
- `map_octetTensor_tracelessMatrices`: its image is one of the octets
- `eq_mixedAltTensors_of_le`, `eq_mixedSymmTensors_of_le`: both octets are irreducible
- `finrank_mixedAltTensors`, `finrank_mixedSymmTensors`: both have dimension eight
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

/-- The tensor with three indices `∑_d ε_{abd} Y_{cd}` made from a matrix `Y`. -/
noncomputable def octetTensor : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ((Fin 3 → Fin 3) → ℂ) where
  toFun Y a := ∑ d, leviCivita ![a 0, a 1, d] * Y (a 2) d
  map_add' X Y := funext fun a => by
    simp only [Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Y := funext fun a => by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_left_comm]

theorem octetTensor_vec (Y : Matrix (Fin 3) (Fin 3) ℂ) (x y z : Fin 3) :
    octetTensor Y ![x, y, z] = ∑ d, leviCivita ![x, y, d] * Y z d := rfl

/-- **The octet tensors transform in the adjoint representation.** -/
theorem tensorPow_mulVec_octetTensor {g : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    tensorPow (Fin 3) g *ᵥ octetTensor Y = octetTensor (g * Y * gᴴ) := by
  funext a
  rw [eq_vec_three a]
  have key : (tensorPow (Fin 3) g *ᵥ octetTensor Y) ![a 0, a 1, a 2]
      = ∑ z, ∑ d, g (a 2) z * Y z d
          * ∑ x, ∑ y, g (a 0) x * g (a 1) y * leviCivita ![x, y, d] := by
    rw [mulVec, dotProduct, sum_fin_three_words]
    simp only [tensorPow_apply, octetTensor_vec, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three]
    ring
  rw [key, octetTensor_vec, Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun d _ => by
    rw [sum_mul_mul_leviCivita hg]]
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Fin.sum_univ_three]
  ring

/-- The sum of an octet tensor over the cyclic permutations of its indices is the trace. -/
theorem octetTensor_cyclic (Y : Matrix (Fin 3) (Fin 3) ℂ) (x y z : Fin 3) :
    octetTensor Y ![x, y, z] + octetTensor Y ![y, z, x] + octetTensor Y ![z, x, y]
      = leviCivita ![x, y, z] * trace Y := by
  simp only [octetTensor_vec, trace_fin_three, Fin.sum_univ_three, leviCivita_three]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp <;> ring

theorem octetTensor_swap (Y : Matrix (Fin 3) (Fin 3) ℂ) (x y z : Fin 3) :
    octetTensor Y ![y, x, z] = -octetTensor Y ![x, y, z] := by
  have h : ∀ d, (leviCivita ![y, x, d] : ℂ) = -leviCivita ![x, y, d] := by
    intro d
    rw [leviCivita_three, leviCivita_three]
    push_cast
    ring
  simp only [octetTensor_vec, h, neg_mul, Finset.sum_neg_distrib]

theorem octetTensor_mem {Y : Matrix (Fin 3) (Fin 3) ℂ} (hY : Y ∈ tracelessMatrices (Fin 3)) :
    octetTensor Y ∈ mixedAltTensors (Fin 3) :=
  mem_mixedAltTensors.2 fun x y z => ⟨octetTensor_swap Y x y z, by
    rw [octetTensor_cyclic, mem_tracelessMatrices.1 hY, mul_zero]⟩

theorem octetTensor_injective : Function.Injective octetTensor := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Y hY
  ext c e
  have key : ∀ x y : Fin 3, ∑ d, (leviCivita ![x, y, d] : ℂ) * Y c d = 0 :=
    fun x y => congrFun hY ![x, y, c]
  have h0 := key 1 2
  have h1 := key 2 0
  have h2 := key 0 1
  norm_num [Fin.sum_univ_three, leviCivita_three] at h0 h1 h2
  fin_cases e <;> assumption

/-- **The traceless matrices are one of the two octets** of three indices. -/
theorem map_octetTensor_tracelessMatrices :
    (tracelessMatrices (Fin 3)).map octetTensor = mixedAltTensors (Fin 3) := by
  refine le_antisymm ?_ fun T hT => ?_
  · rintro _ ⟨Y, hY, rfl⟩
    exact octetTensor_mem hY
  have hT' := mem_mixedAltTensors.1 hT
  set Y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun c d => T ![d + 1, d + 2, c] with hY
  have h0 : ∀ x z : Fin 3, T ![x, x, z] = 0 := fun x z =>
    CharZero.eq_neg_self_iff.1 (hT' x x z).1
  have hTY : ∀ x y z : Fin 3, octetTensor Y ![x, y, z] = T ![x, y, z] := by
    intro x y z
    have h1 := (hT' 1 0 z).1
    have h2 := (hT' 2 1 z).1
    have h3 := (hT' 0 2 z).1
    rw [octetTensor_vec, Fin.sum_univ_three, leviCivita_three, leviCivita_three,
      leviCivita_three]
    fin_cases x <;> fin_cases y <;> simp [hY, h0, h1, h2, h3]
  have htr : Y ∈ tracelessMatrices (Fin 3) := by
    rw [mem_tracelessMatrices, trace_fin_three]
    exact (hT' 1 2 0).2 ▸ by
      simp only [hY, Matrix.of_apply, Fin.reduceAdd]
  refine ⟨Y, htr, funext fun a => ?_⟩
  rw [eq_vec_three a, hTY]

/-- **The octet `8_A` is irreducible**: the tensors of mixed symmetry that are antisymmetric in
the first two indices. -/
theorem eq_mixedAltTensors_of_le {W : Submodule ℂ ((Fin 3 → Fin 3) → ℂ)}
    (hW : W ≤ mixedAltTensors (Fin 3)) (hinv : IsTensorInvariant W) (h0 : W ≠ ⊥) :
    W = mixedAltTensors (Fin 3) := by
  set V := W.comap octetTensor ⊓ tracelessMatrices (Fin 3) with hV
  have hmap : V.map octetTensor = W := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun T hT => ?_
    obtain ⟨Y, hY, rfl⟩ : T ∈ (tracelessMatrices (Fin 3)).map octetTensor :=
      map_octetTensor_tracelessMatrices ▸ hW hT
    exact ⟨Y, ⟨hT, hY⟩, rfl⟩
  have hVinv : IsConjInvariant V := by
    intro g hg Y hY
    refine ⟨?_, isConjInvariant_tracelessMatrices g hg Y hY.2⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← tensorPow_mulVec_octetTensor hg]
    exact hinv g hg _ hY.1
  have hV0 : V ≠ ⊥ := fun h => h0 (hmap.symm.trans (by rw [h, Submodule.map_bot]))
  exact hmap.symm.trans (by
    rw [eq_tracelessMatrices_of_le (W := V) inf_le_right hVinv hV0,
      map_octetTensor_tracelessMatrices])

theorem finrank_mixedAltTensors : Module.finrank ℂ (mixedAltTensors (Fin 3)) = 8 := by
  rw [← map_octetTensor_tracelessMatrices, ← LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective octetTensor octetTensor_injective _),
    finrank_tracelessMatrices]
  rfl

/-! ### The second octet -/

/-- The map from `8_A` to `8_S`: `T ↦ T_{acb} + T_{bca}`. -/
def toMixedSymm : ((Fin 3 → Fin 3) → ℂ) →ₗ[ℂ] ((Fin 3 → Fin 3) → ℂ) where
  toFun T a := T ![a 0, a 2, a 1] + T ![a 1, a 2, a 0]
  map_add' S T := funext fun a => by simp only [Pi.add_apply]; ring
  map_smul' c T := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]

/-- The inverse map: `S ↦ (S_{acb} - S_{bca}) / 3`. -/
noncomputable def ofMixedSymm : ((Fin 3 → Fin 3) → ℂ) →ₗ[ℂ] ((Fin 3 → Fin 3) → ℂ) where
  toFun S a := (S ![a 0, a 2, a 1] - S ![a 1, a 2, a 0]) / 3
  map_add' S T := funext fun a => by simp only [Pi.add_apply]; ring
  map_smul' c T := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem toMixedSymm_vec (T : (Fin 3 → Fin 3) → ℂ) (x y z : Fin 3) :
    toMixedSymm T ![x, y, z] = T ![x, z, y] + T ![y, z, x] := rfl

theorem ofMixedSymm_vec (S : (Fin 3 → Fin 3) → ℂ) (x y z : Fin 3) :
    ofMixedSymm S ![x, y, z] = (S ![x, z, y] - S ![y, z, x]) / 3 := rfl

theorem toMixedSymm_mem {T : (Fin 3 → Fin 3) → ℂ} (hT : T ∈ mixedAltTensors (Fin 3)) :
    toMixedSymm T ∈ mixedSymmTensors (Fin 3) := by
  have h := mem_mixedAltTensors.1 hT
  refine mem_mixedSymmTensors.2 fun x y z => ⟨?_, ?_⟩
  · rw [toMixedSymm_vec, toMixedSymm_vec, add_comm]
  · simp only [toMixedSymm_vec]
    linear_combination (h x y z).1 + (h z x y).1 + (h y z x).1

theorem ofMixedSymm_mem {S : (Fin 3 → Fin 3) → ℂ} (hS : S ∈ mixedSymmTensors (Fin 3)) :
    ofMixedSymm S ∈ mixedAltTensors (Fin 3) := by
  have h := mem_mixedSymmTensors.1 hS
  refine mem_mixedAltTensors.2 fun x y z => ⟨?_, ?_⟩
  · simp only [ofMixedSymm_vec]
    ring
  · simp only [ofMixedSymm_vec]
    linear_combination (1 / 3 : ℂ) * ((h z x y).1 + (h x y z).1 + (h y z x).1)

theorem ofMixedSymm_toMixedSymm {T : (Fin 3 → Fin 3) → ℂ}
    (hT : T ∈ mixedAltTensors (Fin 3)) : ofMixedSymm (toMixedSymm T) = T := by
  have h := mem_mixedAltTensors.1 hT
  funext a
  rw [eq_vec_three a, ofMixedSymm_vec, toMixedSymm_vec, toMixedSymm_vec]
  generalize a 0 = x, a 1 = y, a 2 = z
  linear_combination (1 / 3 : ℂ) * ((h y z x).1 - (h x y z).1 - (h x y z).2)

theorem toMixedSymm_ofMixedSymm {S : (Fin 3 → Fin 3) → ℂ}
    (hS : S ∈ mixedSymmTensors (Fin 3)) : toMixedSymm (ofMixedSymm S) = S := by
  have h := mem_mixedSymmTensors.1 hS
  funext a
  rw [eq_vec_three a, toMixedSymm_vec, ofMixedSymm_vec, ofMixedSymm_vec]
  generalize a 0 = x, a 1 = y, a 2 = z
  linear_combination (1 / 3 : ℂ) * ((h x y z).1 - (h y z x).1 - (h x y z).2)

/-- The isomorphism of the two octets commutes with `SU(3)`. -/
theorem tensorPow_mulVec_toMixedSymm (g : Matrix (Fin 3) (Fin 3) ℂ)
    (T : (Fin 3 → Fin 3) → ℂ) :
    tensorPow (Fin 3) g *ᵥ toMixedSymm T = toMixedSymm (tensorPow (Fin 3) g *ᵥ T) := by
  set π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  set ρ : Equiv.Perm (Fin 3) := finRotate 3
  have hπ : ∀ a : Fin 3 → Fin 3, a ∘ π = ![a 0, a 2, a 1] := fun a => by
    funext i
    fin_cases i <;> rfl
  have hρ : ∀ a : Fin 3 → Fin 3, a ∘ ρ = ![a 1, a 2, a 0] := fun a => by
    funext i
    fin_cases i <;> rfl
  have hdef : ∀ S : (Fin 3 → Fin 3) → ℂ,
      toMixedSymm S = (fun b => S (b ∘ π)) + fun b => S (b ∘ ρ) := fun S => by
    funext a
    rw [Pi.add_apply, hπ, hρ]
    rfl
  rw [hdef, hdef, mulVec_add]
  funext a
  rw [Pi.add_apply, Pi.add_apply, tensorPow_mulVec_comp_perm, tensorPow_mulVec_comp_perm]

/-- **The octet `8_S` is irreducible**: the tensors of mixed symmetry that are symmetric in the
first two indices. -/
theorem eq_mixedSymmTensors_of_le {W : Submodule ℂ ((Fin 3 → Fin 3) → ℂ)}
    (hW : W ≤ mixedSymmTensors (Fin 3)) (hinv : IsTensorInvariant W) (h0 : W ≠ ⊥) :
    W = mixedSymmTensors (Fin 3) := by
  set V := W.comap toMixedSymm ⊓ mixedAltTensors (Fin 3) with hV
  have hmap : V.map toMixedSymm = W := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun S hS => ?_
    refine ⟨ofMixedSymm S, ⟨?_, ofMixedSymm_mem (hW hS)⟩, toMixedSymm_ofMixedSymm (hW hS)⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, toMixedSymm_ofMixedSymm (hW hS)]
    exact hS
  have hVinv : IsTensorInvariant V := by
    intro g hg T hT
    refine ⟨?_, isTensorInvariant_mixedAltTensors g hg T hT.2⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← tensorPow_mulVec_toMixedSymm]
    exact hinv g hg _ hT.1
  have hV0 : V ≠ ⊥ := fun h => h0 (hmap.symm.trans (by rw [h, Submodule.map_bot]))
  refine hmap.symm.trans ?_
  rw [eq_mixedAltTensors_of_le (W := V) inf_le_right hVinv hV0]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun T hT => toMixedSymm_mem hT)
    fun S hS => ⟨ofMixedSymm S, ofMixedSymm_mem hS, toMixedSymm_ofMixedSymm hS⟩

theorem finrank_mixedSymmTensors : Module.finrank ℂ (mixedSymmTensors (Fin 3)) = 8 := by
  have e : mixedAltTensors (Fin 3) ≃ₗ[ℂ] mixedSymmTensors (Fin 3) :=
    { toFun := fun T => ⟨toMixedSymm T, toMixedSymm_mem T.2⟩
      map_add' := fun S T => Subtype.ext (map_add toMixedSymm (S : (Fin 3 → Fin 3) → ℂ) T)
      map_smul' := fun c T => Subtype.ext (map_smul toMixedSymm c (T : (Fin 3 → Fin 3) → ℂ))
      invFun := fun S => ⟨ofMixedSymm S, ofMixedSymm_mem S.2⟩
      left_inv := fun T => Subtype.ext (ofMixedSymm_toMixedSymm T.2)
      right_inv := fun S => Subtype.ext (toMixedSymm_ofMixedSymm S.2) }
  rw [← e.finrank_eq, finrank_mixedAltTensors]

end PhysicsMath.Mathematics
