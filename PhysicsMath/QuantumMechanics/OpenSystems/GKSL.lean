module

public import PhysicsMath.QuantumMechanics.Channels.Dilation
public import PhysicsMath.QuantumMechanics.OpenSystems.LindbladForm

/-!
# The theorem of Gorini, Kossakowski, Sudarshan and Lindblad

The generator of an evolution without memory of a `d`-dimensional system has the Lindblad form
`𝓛 X = -i [K, X] + ∑ k, (L k X (L k)† - ½ {(L k)† L k, X})` with a self-adjoint `K` and at most
`d² - 1` jump operators `L k` with `Tr (L k) = 0`.

The proof uses the Choi operator `C t = (exp (t 𝓛) ⊗ id) |Ω⟩⟨Ω|`. It is positive for `t ≥ 0`,
and `C 0 = |Ω⟩⟨Ω|`. So its derivative is positive on the orthogonal complement of `Ω`
("conditional complete positivity"), and this part gives the jump operators.

## Main results
- `exists_lindbladian_of_isChannel`: a semigroup of channels has a generator of Lindblad form
- `IsMemorylessEvolution.exists_lindbladian`: **the theorem of Gorini, Kossakowski, Sudarshan and
  Lindblad**
- `lindbladian_eq_lindbladian_iff_of_tr_eq_zero`: with `Tr (L k) = 0` the two parts of the
  generator are unique, `K` up to a constant

## References
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976)
- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976)
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.2
-/

@[expose] public section

open NormedSpace Filter Set InnerProductSpace
open scoped Topology NNReal TensorProduct InnerProductSpace ComplexOrder

namespace PhysicsMath.QuantumMechanics.OpenSystems

open Composite MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {f : ℝ≥0 → DensityOperator H → DensityOperator H} {L : SuperOp H H}
variable {ι : Type*} [Fintype ι]

/-! ### The Choi operator -/

/-- The vector `(A ⊗ 1) Ω`. -/
noncomputable def choiVectorOf (A : Op H) : H ⊗[ℂ] Anc (Module.finrank ℂ H) :=
  TensorProduct.mapL A 1 (choiVector H)

/-- The Choi operator of `X ↦ A X B†` is `|(A ⊗ 1) Ω⟩⟨(B ⊗ 1) Ω|`. -/
theorem choiOperator_sandwich (A B : Op H) :
    choiOperator (sandwich A B) = rankOne ℂ (choiVectorOf A) (choiVectorOf B) := by
  have h : ampl (Anc (Module.finrank ℂ H)) (sandwich A B)
      = sandwich (TensorProduct.mapL A 1) (TensorProduct.mapL B 1) := by
    refine superOp_mapL_ext fun C D => ?_
    have h1 : (1 : Op (Anc (Module.finrank ℂ H))).adjoint = 1 :=
      star_one (Op (Anc (Module.finrank ℂ H)))
    rw [ampl_mapL]
    simp only [sandwich_apply, ContinuousLinearMap.star_eq_adjoint, TensorProduct.adjoint_mapL,
      h1, ContinuousLinearMap.mul_def, ← TensorProduct.mapL_comp]
    rfl
  rw [choiOperator, h, sandwich_apply, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- A linear map is determined by its Choi operator. -/
theorem choiOperator_injective {Φ Ψ : SuperOp H H} (h : choiOperator Φ = choiOperator Ψ) :
    Φ = Ψ := by
  set b := stdOrthonormalBasis ℂ H
  have hunit : ∀ a c, Φ (rankOne ℂ (b a) (b c)) = Ψ (rankOne ℂ (b a) (b c)) := fun a c => by
    rw [← choiOperator_block, ← choiOperator_block, h]
  refine LinearMap.ext fun X => ?_
  have hX : X = ∑ c, ∑ a, ⟪b a, X (b c)⟫_ℂ • rankOne ℂ (b a) (b c) := by
    conv_lhs => rw [← sum_rankOne_apply b X]
    refine Finset.sum_congr rfl fun c _ => ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [rankOne_apply, ← b.sum_repr' (X (b c)), Finset.smul_sum]
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply]
    exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
  rw [hX]
  simp only [map_sum, map_smul, hunit]

/-- The operator `A` with `(A ⊗ 1) Ω = v`. -/
noncomputable def operatorOfVector (v : H ⊗[ℂ] Anc (Module.finrank ℂ H)) : Op H :=
  ∑ i, rankOne ℂ ((tmulRight (EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ i)).adjoint v)
    (stdOrthonormalBasis ℂ H i)

theorem choiVectorOf_operatorOfVector (v : H ⊗[ℂ] Anc (Module.finrank ℂ H)) :
    choiVectorOf (operatorOfVector v) = v := by
  set b := stdOrthonormalBasis ℂ H
  set e := EuclideanSpace.basisFun (Fin (Module.finrank ℂ H)) ℂ
  have h : ∀ i, operatorOfVector v (b i) = (tmulRight (e i)).adjoint v := fun i => by
    simp only [operatorOfVector, ← show b = stdOrthonormalBasis ℂ H from rfl,
      _root_.sum_apply, rankOne_apply, b.inner_eq_ite, ite_smul, one_smul, zero_smul]
    simp [e]
  have h1 := congrArg (fun T : Op _ => T v) (sum_tmulRight_comp_adjoint (H := H) e)
  simp only [_root_.sum_apply, one_apply_eq_self] at h1
  conv_rhs => rw [← h1]
  rw [choiVectorOf, choiVector, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.mapL_tmul, one_apply_eq_self, h]
  rfl

omit [CompleteSpace H] in
/-- `⟨Ω, (A ⊗ 1) Ω⟩ = Tr A`. -/
theorem inner_choiVector_choiVectorOf (A : Op H) :
    ⟪choiVector H, choiVectorOf A⟫_ℂ = tr A := by
  rw [tr, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H), choiVectorOf, choiVector,
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_sum, TensorProduct.inner_tmul, EuclideanSpace.inner_single_left]

omit [CompleteSpace H] in
theorem choiVectorOf_one : choiVectorOf (1 : Op H) = choiVector H := by
  rw [choiVectorOf, show (TensorProduct.mapL (1 : Op H) (1 : Op (Anc (Module.finrank ℂ H))))
    = 1 from ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => rfl),
    one_apply_eq_self]

omit [CompleteSpace H] in
theorem choiVector_ne_zero [Nontrivial H] : choiVector H ≠ 0 := fun h => by
  have h1 := inner_choiVector_choiVectorOf (1 : Op H)
  rw [h, inner_zero_left, tr, show ((1 : Op H) : H →ₗ[ℂ] H) = 1 from rfl,
    LinearMap.trace_one] at h1
  exact Module.finrank_pos.ne' (Nat.cast_eq_zero.mp h1.symm)

/-- The Choi operator of `X ↦ ∑ V X V† + G X + X G†`. -/
theorem choiOperator_krausMap_add (V : ι → Op H) (G : Op H) :
    choiOperator (krausMap V + sandwich G 1 + sandwich 1 G)
      = ∑ k, rankOne ℂ (choiVectorOf (V k)) (choiVectorOf (V k))
        + rankOne ℂ (choiVectorOf G) (choiVector H)
        + rankOne ℂ (choiVector H) (choiVectorOf G) := by
  have h : krausMap V = ∑ k, sandwich (V k) (V k) := LinearMap.ext fun X => by
    simp only [krausMap_apply_mul, LinearMap.sum_apply, sandwich_apply]
  have hadd : ∀ Φ Ψ : SuperOp H H, choiOperator (Φ + Ψ) = choiOperator Φ + choiOperator Ψ :=
    fun Φ Ψ => map_add (choiLinear (H := H)) (toCLM Φ) (toCLM Ψ)
  have hsum : choiOperator (∑ k, sandwich (V k) (V k))
      = ∑ k, choiOperator (sandwich (V k) (V k)) := by
    refine (congrArg (choiLinear (H := H)) (map_sum
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Op H) (F' := Op H))
      (fun k => sandwich (V k) (V k)) Finset.univ)).trans ?_
    exact map_sum (choiLinear (H := H)) _ _
  rw [h, hadd, hadd, hsum]
  simp only [choiOperator_sandwich, choiVectorOf_one]

/-- **A generator is determined by the compression of its Choi operator**, up to the terms
`G X + X G†`. -/
theorem exists_eq_of_choiOperator {C : Op (H ⊗[ℂ] Anc (Module.finrank ℂ H))}
    (hC : choiOperator L = C) (hsa : IsSelfAdjoint C) {v : ι → H ⊗[ℂ] Anc (Module.finrank ℂ H)}
    (hv : complementProjection (choiVector H) * C * complementProjection (choiVector H)
      = ∑ k, rankOne ℂ (v k) (v k)) :
    ∃ G : Op H, L = krausMap (fun k => operatorOfVector (v k)) + sandwich G 1 + sandwich 1 G := by
  obtain ⟨x, hx⟩ := exists_eq_compression_add hsa (choiVector H)
  refine ⟨operatorOfVector x, choiOperator_injective ?_⟩
  rw [choiOperator_krausMap_add]
  simp only [choiVectorOf_operatorOfVector]
  rw [← hv, hC]
  exact hx

/-! ### The theorem -/

/-- The Choi operator of `exp (t 𝓛)` has the derivative `(𝓛 ⊗ id) |Ω⟩⟨Ω|` at `t = 0`. -/
theorem hasDerivAt_choiOperator_expMap (L : SuperOp H H) :
    HasDerivAt (fun t : ℝ => choiOperator (expMap L t)) (choiOperator L) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (exp (t • toCLM L) : Op H →L[ℂ] Op H)) (toCLM L) 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (toCLM L) (0 : ℝ)
    rwa [zero_smul ℝ (toCLM L), exp_zero, one_mul] at h
  have h2 := ((LinearMap.toContinuousLinearMap (choiLinear (H := H))).restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change choiOperator (expMap L t) = choiOperator (exp (t • toCLM L) : Op H →L[ℂ] Op H).toLinearMap
  rw [expMap, ofReal_smul_clm]

/-- **A semigroup of channels has a generator of Lindblad form**, with at most `d² - 1` jump
operators of vanishing trace. -/
theorem exists_lindbladian_of_isChannel (h : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t)) :
    ∃ K : Op H, IsSelfAdjoint K ∧ ∃ n ≤ Module.finrank ℂ H ^ 2 - 1, ∃ V : Fin n → Op H,
      (∀ k, tr (V k) = 0) ∧ L = lindbladian K V := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨0, IsSelfAdjoint.zero _, 0, Nat.zero_le _, Fin.elim0, fun k => k.elim0,
      LinearMap.ext fun X => Subsingleton.elim _ _⟩
  set C := fun t : ℝ => choiOperator (expMap L t) with hCdef
  set C' := choiOperator L with hC'
  have hd : HasDerivWithinAt C C' (Ici 0) 0 := (hasDerivAt_choiOperator_expMap L).hasDerivWithinAt
  have hpos : ∀ t, 0 ≤ t → (C t).IsPositive := fun t ht =>
    (isCompletelyPositive_iff_choiOperator _).mp (h t ht).completelyPositive
  have h0 : C 0 = rankOne ℂ (choiVector H) (choiVector H) := by
    have e : expMap L 0 = sandwich 1 1 := LinearMap.ext fun X => by simp
    rw [hCdef]
    simp only [e, choiOperator_sandwich, choiVectorOf_one]
  obtain ⟨hsa, hApos, hAw⟩ := isPositive_compression_of_hasDerivWithinAt hd hpos
    (choiVector_ne_zero (H := H)) h0
  obtain ⟨n, hn, v, horth, hv⟩ := exists_sum_rankOne_of_isPositive hApos
    choiVector_ne_zero hAw
  have hrank : Module.finrank ℂ (H ⊗[ℂ] Anc (Module.finrank ℂ H)) = Module.finrank ℂ H ^ 2 := by
    rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin, sq]
  obtain ⟨G, hG⟩ := exists_eq_of_choiOperator hC'.symm hsa hv
  set V := fun k => operatorOfVector (v k) with hV
  have htrV : ∀ k, tr (V k) = 0 := fun k => by
    rw [← inner_choiVector_choiVectorOf, hV]
    simpa only [choiVectorOf_operatorOfVector] using horth k
  -- the trace is preserved
  have htr : ∀ X, tr (L X) = 0 := fun X => by
    have h1 := (traceCLM.restrictScalars ℝ :
      Op H →L[ℝ] ℂ)
      |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_expMap L X 0)
    rw [expMap_zero] at h1
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (tr X)).congr
        (fun t ht => (h t ht).tracePreserving X) ((h 0 le_rfl).tracePreserving X))
  set W := ∑ k, star (V k) * V k with hW
  have hsum : W + star G + G = 0 := by
    refine eq_of_tr_mul_eq fun X => ?_
    have h1 : tr (L X) = tr ((W + star G + G) * X) := by
      have hadd : ∀ a b : Op H, tr (a + b) = tr a + tr b := fun a b => by simp [tr]
      have hk : tr (krausMap V X) = tr (W * X) := tr_krausMap V X
      rw [hG]
      simp only [LinearMap.add_apply, sandwich_apply, star_one, mul_one, one_mul, add_mul, hadd,
        hk, tr_mul_comm X (star G)]
      ring
    rw [zero_mul, ← h1, htr]
    simp [tr]
  set K := Complex.I • (G + (1 / 2 : ℂ) • W) with hK
  have hWs : star W = W := by simp only [hW, star_sum, star_mul, star_star]
  have hKsa : IsSelfAdjoint K := by
    have h1 : star G = -G - W := by
      rw [← sub_eq_zero, ← hsum]
      abel
    rw [IsSelfAdjoint, hK, star_smul, star_add, star_smul, hWs, h1]
    simp only [Complex.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
    module
  have hGK : driftOperator K V = G := by
    have h1 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [driftOperator, ← hW, hK, smul_smul, h1, one_smul, add_sub_cancel_right]
  refine ⟨K, hKsa, n, by omega, V, htrV, ?_⟩
  rw [lindbladian_eq hKsa, hGK, hG]

/-- **The theorem of Gorini, Kossakowski, Sudarshan and Lindblad**: the generator of an evolution
without memory of a `d`-dimensional system has the Lindblad form, with at most `d² - 1` jump
operators of vanishing trace. -/
theorem IsMemorylessEvolution.exists_lindbladian (hf : IsMemorylessEvolution f) :
    ∃ K : Op H, IsSelfAdjoint K ∧ ∃ n ≤ Module.finrank ℂ H ^ 2 - 1, ∃ V : Fin n → Op H,
      (∀ k, tr (V k) = 0) ∧ IsGenerator f (lindbladian K V) := by
  obtain ⟨L, hL, -⟩ := hf.existsUnique_generator
  have h : ∀ t : ℝ, 0 ≤ t → IsChannel (expMap L t) := fun t ht => by
    obtain ⟨Φ, hΦ, hf'⟩ := (isPhysicalOperation_iff _).mp (hf.physical t.toNNReal)
    have e : Φ = expMap L t :=
      ext_densityOperator fun ρ => by rw [← hf', hL, Real.coe_toNNReal t ht]
    exact e ▸ hΦ
  obtain ⟨K, hK, n, hn, V, htr, rfl⟩ := exists_lindbladian_of_isChannel h
  exact ⟨K, hK, n, hn, V, htr, hL⟩

/-! ### Uniqueness -/

/-- With jump operators of vanishing trace, the compression of the Choi operator of the generator
is the Choi operator of `X ↦ ∑ L X L†`. -/
theorem compression_choiOperator [Nontrivial H] {V : ι → Op H}
    (hV : ∀ k, tr (V k) = 0) (G : Op H) :
    complementProjection (choiVector H)
        * choiOperator (krausMap V + sandwich G 1 + sandwich 1 G)
        * complementProjection (choiVector H) = choiOperator (krausMap V) := by
  have h1 : choiOperator (krausMap V)
      = ∑ k, rankOne ℂ (choiVectorOf (V k)) (choiVectorOf (V k)) := by
    have h := choiOperator_krausMap_add V 0
    have e : sandwich (0 : Op H) 1 = 0 := LinearMap.ext fun X => by simp
    have e' : sandwich 1 (0 : Op H) = 0 := LinearMap.ext fun X => by simp
    have e0 : choiVectorOf (0 : Op H) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), choiVectorOf, show TensorProduct.mapL (0 : Op H)
        (1 : Op (Anc (Module.finrank ℂ H))) = 0 from ContinuousLinearMap.coe_inj.mp
          (TensorProduct.ext' fun x y => by simp), zero_apply, inner_zero_left]
    simpa [e, e', e0] using h
  have h2 : ∀ k, complementProjection (choiVector H) (choiVectorOf (V k))
      = choiVectorOf (V k) := fun k =>
    complementProjection_apply_of_inner_eq_zero (by rw [inner_choiVector_choiVectorOf, hV])
  have hP : (complementProjection (choiVector H)).adjoint
      = complementProjection (choiVector H) :=
    (isSelfAdjoint_complementProjection _).adjoint_eq
  rw [h1, choiOperator_krausMap_add]
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, ContinuousLinearMap.mul_def,
    rankOne_comp, hP, comp_rankOne, h2,
    complementProjection_self choiVector_ne_zero, map_zero, zero_apply, add_zero]

/-- **Uniqueness**: with jump operators of vanishing trace, two Lindblad forms give the same
generator exactly if they have the same map `X ↦ ∑ L X L†` and Hamiltonians that differ by a
constant. -/
theorem lindbladian_eq_lindbladian_iff_of_tr_eq_zero [Nontrivial H] {κ : Type*} [Fintype κ]
    {K K' : Op H} (hK : IsSelfAdjoint K) (hK' : IsSelfAdjoint K') {V : ι → Op H}
    {V' : κ → Op H} (hV : ∀ k, tr (V k) = 0) (hV' : ∀ k, tr (V' k) = 0) :
    lindbladian K V = lindbladian K' V' ↔
      krausMap V = krausMap V' ∧ ∃ c : ℝ, K' = K + (c : ℂ) • 1 := by
  have hW : krausMap V = krausMap V' → ∑ k, star (V k) * V k = ∑ k, star (V' k) * V' k :=
    fun h => eq_of_tr_mul_eq fun X => by
      have h1 : tr (krausMap V X) = tr ((∑ k, star (V k) * V k) * X) := tr_krausMap V X
      have h2 : tr (krausMap V' X) = tr ((∑ k, star (V' k) * V' k) * X) := tr_krausMap V' X
      rw [← h1, ← h2, h]
  constructor
  · intro h
    have hkr : krausMap V = krausMap V' := by
      refine choiOperator_injective ?_
      rw [← compression_choiOperator hV (driftOperator K V),
        ← compression_choiOperator hV' (driftOperator K' V'), ← lindbladian_eq hK,
        ← lindbladian_eq hK', h]
    refine ⟨hkr, ?_⟩
    set D := K' - K with hD
    have hcomm : ∀ X : Op H, D * X = X * D := fun X => by
      have h1 := LinearMap.congr_fun h X
      have h2 : ∑ k, V k * X * star (V k) = ∑ k, V' k * X * star (V' k) :=
        LinearMap.congr_fun hkr X
      simp only [lindbladian_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h2, hW hkr] at h1
      have h3 := smul_right_injective (Op H) (neg_ne_zero.mpr Complex.I_ne_zero)
        (add_right_cancel h1)
      rw [hD, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, ← h3]
    obtain ⟨y, hy⟩ := exists_ne (0 : H)
    set c := ⟪y, D y⟫_ℂ / ⟪y, y⟫_ℂ with hc
    have hDc : D = c • 1 := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h1 := congrArg (fun T : Op H => T y) (hcomm (rankOne ℂ x y))
      simp only [mul_apply_eq_comp, rankOne_apply, map_smul] at h1
      rw [_root_.smul_apply, one_apply_eq_self, hc, div_eq_inv_mul, ← smul_smul, ← h1,
        inv_smul_smul₀ (inner_self_ne_zero.mpr hy)]
    have hreal : (c.re : ℂ) = c := by
      have h1 : IsSelfAdjoint D := hK'.sub hK
      refine Complex.conj_eq_iff_re.mp ?_
      rw [hc, map_div₀, inner_conj_symm, inner_conj_symm]
      exact congrArg (· / ⟪y, y⟫_ℂ) (h1.isSymmetric y y)
    refine ⟨c.re, ?_⟩
    rw [hreal, ← hDc, hD, add_sub_cancel]
  · rintro ⟨h, c, rfl⟩
    refine LinearMap.ext fun X => ?_
    have h2 : ∑ k, V k * X * star (V k) = ∑ k, V' k * X * star (V' k) :=
      LinearMap.congr_fun h X
    have h3 : (K + (c : ℂ) • 1) * X - X * (K + (c : ℂ) • 1) = K * X - X * K := by
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        add_sub_add_right_eq_sub]
    simp only [lindbladian_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h2, hW h, h3]

end PhysicsMath.QuantumMechanics.OpenSystems
