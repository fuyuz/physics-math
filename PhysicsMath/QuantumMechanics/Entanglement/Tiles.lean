module

public import PhysicsMath.QuantumMechanics.Entanglement.Separable

/-!
# An entangled state that Peres' criterion does not detect

The five product vectors ("tiles") of `ℂ³ ⊗ ℂ³` of Bennett, DiVincenzo, Mor, Shor, Smolin and
Terhal are orthonormal, and no product vector other than zero is orthogonal to all of them. So the
state `(1 - ∑ i, |tᵢ⟩⟨tᵢ|)/4` on the orthogonal complement is not a mixture of product states,
although its partial transpose is positive: all the vectors are real, and the partial transpose
does not change the state.

## Physical assumptions
None beyond the postulates of quantum mechanics and the composition postulate.

## Main definitions
- `tileFst i`, `tileSnd i`: the factors of the five product vectors
- `tileState`

## Main results
- `orthonormal_tile`: the five vectors are orthonormal
- `eq_zero_of_orthogonal_tiles`: no product vector other than zero is orthogonal to all of them
- `isPositive_partialTranspose_tileState`: the partial transpose is positive
- `not_isSeparable_tileState`: **the state is entangled**

## Not covered
That no entanglement can be distilled from such states (bound entanglement).

## References
- C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin, B. M. Terhal, *Unextendible
  Product Bases and Bound Entanglement*, Phys. Rev. Lett. 82, 5385 (1999),
  doi 10.1103/PhysRevLett.82.5385
- P. Horodecki, *Separability criterion and inseparable mixed states with positive partial
  transposition*, Phys. Lett. A 232, 333 (1997), doi 10.1016/S0375-9601(97)00416-7
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Composite MixedStates MixedStates.DensityOperator Channels InnerProductSpace

/-- The Hilbert space `ℂ³` of one of the two parts. -/
abbrev Qutrit := EuclideanSpace ℂ (Fin 3)

/-- The components, before normalization, of the first factors `|0⟩`, `|2⟩`, `|0⟩ - |1⟩`,
`|1⟩ - |2⟩`, `|0⟩ + |1⟩ + |2⟩`. -/
def tileCompFst : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 1], ![1, -1, 0], ![0, 1, -1], ![1, 1, 1]]

/-- The components, before normalization, of the second factors `|0⟩ - |1⟩`, `|1⟩ - |2⟩`, `|2⟩`,
`|0⟩`, `|0⟩ + |1⟩ + |2⟩`. -/
def tileCompSnd : Fin 5 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1], ![1, 0, 0], ![1, 1, 1]]

/-- The normalization of the first factors. -/
noncomputable def tileNormFst : Fin 5 → ℝ := ![1, 1, (√2)⁻¹, (√2)⁻¹, (√3)⁻¹]

/-- The normalization of the second factors. -/
noncomputable def tileNormSnd : Fin 5 → ℝ := ![(√2)⁻¹, (√2)⁻¹, 1, 1, (√3)⁻¹]

/-- The first factor of the product vector number `i`. -/
noncomputable def tileFst (i : Fin 5) : Qutrit :=
  WithLp.toLp 2 fun k => ((tileNormFst i * tileCompFst i k : ℝ) : ℂ)

/-- The second factor of the product vector number `i`. -/
noncomputable def tileSnd (i : Fin 5) : Qutrit :=
  WithLp.toLp 2 fun k => ((tileNormSnd i * tileCompSnd i k : ℝ) : ℂ)

/-- The product vector number `i`. -/
noncomputable def tile (i : Fin 5) : Qutrit ⊗[ℂ] Qutrit := tileFst i ⊗ₜ[ℂ] tileSnd i

/-- The inner product of two of the first factors. -/
private theorem inner_tileFst (i j : Fin 5) :
    ⟪tileFst i, tileFst j⟫_ℂ
      = ((tileNormFst i * tileNormFst j * ∑ k, tileCompFst i k * tileCompFst j k : ℝ) : ℂ) := by
  rw [Finset.mul_sum, Complex.ofReal_sum, tileFst, tileFst, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  ring

/-- The inner product of two of the second factors. -/
private theorem inner_tileSnd (i j : Fin 5) :
    ⟪tileSnd i, tileSnd j⟫_ℂ
      = ((tileNormSnd i * tileNormSnd j * ∑ k, tileCompSnd i k * tileCompSnd j k : ℝ) : ℂ) := by
  rw [Finset.mul_sum, Complex.ofReal_sum, tileSnd, tileSnd, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  ring

/-- **The five product vectors are orthonormal.** -/
theorem orthonormal_tile : Orthonormal ℂ tile := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt two_pos.le]
  have h3 : (√3)⁻¹ * (√3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [orthonormal_iff_ite]
  intro i j
  rw [tile, tile, TensorProduct.inner_tmul, inner_tileFst, inner_tileSnd, ← Complex.ofReal_mul]
  have key : tileNormFst i * tileNormFst j * (∑ k, tileCompFst i k * tileCompFst j k)
      * (tileNormSnd i * tileNormSnd j * ∑ k, tileCompSnd i k * tileCompSnd j k)
      = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [tileNormFst, tileNormSnd, tileCompFst, tileCompSnd, Fin.sum_univ_three, h2, h3,
        one_add_one_eq_two, two_add_one_eq_three]
  rw [key]
  split <;> simp

/-- The inner products of `v` with the unnormalized first factors. -/
private theorem inner_tileFst_eq_zero (i : Fin 5) (v : Qutrit) (h : ⟪tileFst i, v⟫_ℂ = 0) :
    ∑ k, (tileCompFst i k : ℂ) * v k = 0 := by
  have hn : (tileNormFst i : ℂ) ≠ 0 := by
    fin_cases i <;> simp [tileNormFst]
  have h1 : ⟪tileFst i, v⟫_ℂ = tileNormFst i * ∑ k, (tileCompFst i k : ℂ) * v k := by
    rw [tileFst, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  exact (mul_eq_zero.mp (h1.symm.trans h)).resolve_left hn

/-- The inner products of `v` with the unnormalized second factors. -/
private theorem inner_tileSnd_eq_zero (i : Fin 5) (v : Qutrit) (h : ⟪tileSnd i, v⟫_ℂ = 0) :
    ∑ k, (tileCompSnd i k : ℂ) * v k = 0 := by
  have hn : (tileNormSnd i : ℂ) ≠ 0 := by
    fin_cases i <;> simp [tileNormSnd]
  have h1 : ⟪tileSnd i, v⟫_ℂ = tileNormSnd i * ∑ k, (tileCompSnd i k : ℂ) * v k := by
    rw [tileSnd, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  exact (mul_eq_zero.mp (h1.symm.trans h)).resolve_left hn

/-- **No product vector other than zero is orthogonal to all five**: any three of the first
factors, and any three of the second, span `ℂ³`. -/
theorem eq_zero_of_orthogonal_tiles (a b : Qutrit) (h : ∀ i, ⟪tile i, a ⊗ₜ[ℂ] b⟫_ℂ = 0) :
    a = 0 ∨ b = 0 := by
  have hor : ∀ i, (∑ k, (tileCompFst i k : ℂ) * a k) = 0
      ∨ (∑ k, (tileCompSnd i k : ℂ) * b k) = 0 := fun i => by
    have h1 := h i
    rw [tile, TensorProduct.inner_tmul, mul_eq_zero] at h1
    exact h1.imp (inner_tileFst_eq_zero i a) (inner_tileSnd_eq_zero i b)
  have hzero : ∀ v : Qutrit, v 0 = 0 → v 1 = 0 → v 2 = 0 → v = 0 := fun v h0 h1 h2 => by
    ext k
    fin_cases k <;> simpa
  have key : (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0) ∨ (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0) := by
    have h0 := hor 0
    have h1 := hor 1
    have h2 := hor 2
    have h3 := hor 3
    have h4 := hor 4
    simp [tileCompFst, tileCompSnd, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> grind
  exact key.imp (fun k => hzero a k.1 k.2.1 k.2.2) (fun k => hzero b k.1 k.2.1 k.2.2)

/-- The projection onto the span of the five product vectors. -/
noncomputable def tileProj : Qutrit ⊗[ℂ] Qutrit →L[ℂ] Qutrit ⊗[ℂ] Qutrit :=
  ∑ i, rankOne ℂ (tile i) (tile i)

/-- `tileProj` is an orthogonal projection. -/
theorem isStarProjection_tileProj : IsStarProjection tileProj := by
  refine ⟨?_, ?_⟩
  · have h := orthonormal_iff_ite.mp orthonormal_tile
    rw [IsIdempotentElem, tileProj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, h, ite_eq_left rfl, one_smul]
    · intro j _ hj
      rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, h, ite_eq_right (Ne.symm hj)]
      exact zero_smul ℂ (rankOne ℂ (tile i) (tile j))
    · simp
  · exact (ContinuousLinearMap.isPositive_sum _ fun i _ =>
      isPositive_rankOne_self (tile i)).isSelfAdjoint

/-- `tileProj` keeps each of the five vectors. -/
theorem tileProj_tile (j : Fin 5) : tileProj (tile j) = tile j := by
  have h := orthonormal_iff_ite.mp orthonormal_tile
  rw [tileProj, _root_.sum_apply, Finset.sum_eq_single j]
  · rw [rankOne_apply, h, ite_eq_left rfl, one_smul]
  · intro i _ hi
    rw [rankOne_apply, h, ite_eq_right hi]
    exact zero_smul ℂ (tile i)
  · simp

/-- The state `(1 - ∑ i, |tᵢ⟩⟨tᵢ|)/4`. -/
noncomputable def tileState : DensityOperator (Qutrit ⊗[ℂ] Qutrit) where
  op := (4⁻¹ : ℂ) • (1 - tileProj)
  isPositive := by
    refine (ContinuousLinearMap.IsPositive.of_isStarProjection
      isStarProjection_tileProj.one_sub).smul_of_nonneg ?_
    rw [show (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by norm_num)
  tr_op := by
    have h1 : tr (1 : Qutrit ⊗[ℂ] Qutrit →L[ℂ] Qutrit ⊗[ℂ] Qutrit) = 9 := by
      change LinearMap.trace ℂ (Qutrit ⊗[ℂ] Qutrit) LinearMap.id = 9
      rw [LinearMap.trace_id, Module.finrank_tensorProduct, finrank_euclideanSpace_fin]
      norm_num
    have h2 : tr tileProj = 5 := by
      rw [tileProj, tr_sum]
      simp only [tr_rankOne, inner_self_eq_norm_sq_to_K, orthonormal_tile.norm_eq_one]
      norm_num
    have hsub : ∀ S T : Qutrit ⊗[ℂ] Qutrit →L[ℂ] Qutrit ⊗[ℂ] Qutrit,
        tr (S - T) = tr S - tr T := fun S T => by
      simp [tr]
    rw [tr_smul, hsub, h1, h2]
    norm_num

/-- **The partial transpose of `tileState` is positive**: it is `tileState` itself, since all the
vectors are real. -/
theorem partialTranspose_tileState :
    ampl Qutrit (transposeMap (EuclideanSpace.basisFun (Fin 3) ℂ)) tileState.op
      = tileState.op := by
  set T := transposeMap (EuclideanSpace.basisFun (Fin 3) ℂ) with hT
  have hreal : ∀ c : Fin 3 → ℝ, T (rankOne ℂ (WithLp.toLp 2 fun k => (c k : ℂ))
      (WithLp.toLp 2 fun k => (c k : ℂ)))
      = rankOne ℂ (WithLp.toLp 2 fun k => (c k : ℂ)) (WithLp.toLp 2 fun k => (c k : ℂ)) := by
    intro c
    set v : Qutrit := WithLp.toLp 2 fun k => (c k : ℂ) with hv
    set b := EuclideanSpace.basisFun (Fin 3) ℂ with hb
    have h : ∀ i j, ⟪b i, rankOne ℂ v v (b j)⟫_ℂ = (c i : ℂ) * c j := fun i j => by
      rw [rankOne_apply, inner_smul_right, hb, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right]
      simp [hv, mul_comm]
    have hsum : v = ∑ i, (c i : ℂ) • b i := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb, EuclideanSpace.basisFun_repr]
    change ∑ i, ∑ j, ⟪b i, rankOne ℂ v v (b j)⟫_ℂ • rankOne ℂ (b j) (b i) = _
    simp only [h]
    refine ContinuousLinearMap.ext fun x => ?_
    have hx : ⟪v, x⟫_ℂ = ∑ i, (c i : ℂ) * ⟪b i, x⟫_ℂ := by
      conv_lhs => rw [hsum]
      simp only [sum_inner, inner_smul_left, Complex.conj_ofReal]
    conv_rhs => rw [rankOne_apply, hx, hsum, Finset.sum_smul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have hone : T 1 = 1 := by
    set b := EuclideanSpace.basisFun (Fin 3) ℂ with hb
    change ∑ i, ∑ j, ⟪b i, b j⟫_ℂ • rankOne ℂ (b j) (b i) = 1
    simp only [b.inner_eq_ite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact b.sum_rankOne_eq_id
  have h11 : TensorProduct.mapL (1 : Qutrit →L[ℂ] Qutrit) (1 : Qutrit →L[ℂ] Qutrit) = 1 :=
    TensorProduct.mapL_id_id
  have htile : ∀ i, ampl Qutrit T (rankOne ℂ (tile i) (tile i))
      = rankOne ℂ (tile i) (tile i) := fun i => by
    rw [tile, ← mapL_rankOne, ampl_mapL]
    exact congrArg (TensorProduct.mapL · _) (hreal _)
  have hid : ampl Qutrit T 1 = 1 := by
    conv_lhs => rw [← h11]
    rw [ampl_mapL, hone, h11]
  change ampl Qutrit T ((4⁻¹ : ℂ) • (1 - tileProj)) = (4⁻¹ : ℂ) • (1 - tileProj)
  rw [map_smul, map_sub, hid, tileProj, map_sum]
  simp only [htile]

/-- The partial transpose of `tileState` is positive: Peres' criterion does not show that it is
entangled. -/
theorem isPositive_partialTranspose_tileState :
    (ampl Qutrit (transposeMap (EuclideanSpace.basisFun (Fin 3) ℂ)) tileState.op).IsPositive := by
  rw [partialTranspose_tileState]
  exact tileState.isPositive

/-- **`tileState` is entangled**: it is not a mixture of product states. -/
theorem not_isSeparable_tileState : ¬ IsSeparable tileState := by
  intro h
  obtain ⟨ι, _, u, v, huv⟩ := exists_eq_sum_rankOne_of_isSeparable h
  have hzero : ∀ j i, ⟪tile j, u i ⊗ₜ[ℂ] v i⟫_ℂ = 0 := fun j i => by
    have h0 : tileState.op (tile j) = 0 := by
      change (4⁻¹ : ℂ) • (tile j - tileProj (tile j)) = 0
      rw [tileProj_tile, sub_self, smul_zero]
    have hsum : ∑ i, ‖⟪tile j, u i ⊗ₜ[ℂ] v i⟫_ℂ‖ ^ 2 = 0 := by
      refine Complex.ofReal_injective ?_
      have h1 := congrArg (fun x => ⟪tile j, x⟫_ℂ) h0
      simp only [huv, _root_.sum_apply, inner_zero_right] at h1
      rw [Complex.ofReal_sum, Complex.ofReal_zero, ← h1]
      have hsum' : ∀ f : ι → Qutrit ⊗[ℂ] Qutrit, ⟪tile j, ∑ i, f i⟫_ℂ
          = ∑ i, ⟪tile j, f i⟫_ℂ := fun f =>
        inner_sum (𝕜 := ℂ) (E := Qutrit ⊗[ℂ] Qutrit) _ f (tile j)
      rw [hsum']
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsm : ∀ (c : ℂ) (y : Qutrit ⊗[ℂ] Qutrit), ⟪tile j, c • y⟫_ℂ = c * ⟪tile j, y⟫_ℂ :=
        fun c y => inner_smul_right (𝕜 := ℂ) (E := Qutrit ⊗[ℂ] Qutrit) (tile j) y c
      have hsymm : ⟪u i ⊗ₜ[ℂ] v i, tile j⟫_ℂ = conj ⟪tile j, u i ⊗ₜ[ℂ] v i⟫_ℂ :=
        (inner_conj_symm (𝕜 := ℂ) (E := Qutrit ⊗[ℂ] Qutrit) _ _).symm
      rw [rankOne_apply, hsm, hsymm, Complex.ofReal_pow, Complex.conj_mul']
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsum i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  have hop : tileState.op = 0 := by
    rw [huv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : u i ⊗ₜ[ℂ] v i = 0 := by
      rcases eq_zero_of_orthogonal_tiles (u i) (v i) fun j => hzero j i with h | h
      · rw [h, TensorProduct.zero_tmul]
      · rw [h, TensorProduct.tmul_zero]
    rw [h0, map_zero]
  have h1 := tileState.tr_op
  rw [hop] at h1
  simp [tr] at h1

end PhysicsMath.QuantumMechanics.Entanglement
