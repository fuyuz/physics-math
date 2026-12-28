module

public import PhysicsMath.QuantumMechanics.Channels.Postulates

/-!
# Linearity of operations is a theorem

A map of density operators that respects mixtures is the restriction of exactly one linear map on
all operators. That map is positive and preserves the trace. Conversely every positive
trace-preserving linear map defines a map of density operators that respects mixtures. So the
superposition of density operators, unlike that of state vectors, needs no assumption about
dynamics: it follows from the meaning of probability.

## Main results
- `IsPhysicalOperation.respectsMixtures`: that an operation can be performed on a part of a larger
  system implies that it respects mixtures itself
- `exists_unique_linearMap`: the unique linear extension
- `isPositiveMap_of_extends`, `isTracePreserving_of_extends`: its properties
- `respectsMixtures_iff`: maps that respect mixtures are exactly the positive trace-preserving
  linear maps

## References
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §8.2.4
- T. Heinosaari, M. Ziman, *The Mathematical Language of Quantum Theory* (2012), §4.1
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- Mixtures over any finite set of labels are respected. -/
theorem RespectsMixtures.map_mix {f : DensityOperator H → DensityOperator K}
    (hf : RespectsMixtures f) {κ : Type*} [Fintype κ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) (ρ : κ → DensityOperator H) :
    (f (mix w hw hsum ρ)).op = ∑ k, (w k : ℂ) • (f (ρ k)).op := by
  set e := (Fintype.equivFin κ).symm
  have hsum' : ∑ k, w (e k) = 1 := by rw [e.sum_comp w, hsum]
  have h : mix w hw hsum ρ = mix (w ∘ e) (fun k => hw _) hsum' (ρ ∘ e) :=
    DensityOperator.ext (e.sum_comp fun k => (w k : ℂ) • (ρ k).op).symm
  rw [h, hf _ (w ∘ e)]
  exact e.sum_comp fun k => (w k : ℂ) • (f (ρ k)).op

omit [CompleteSpace H] [CompleteSpace K] in
/-- A map that can be performed on one part of a larger system, by a map that respects mixtures,
respects mixtures itself. One ancilla is enough, here a one-dimensional one. -/
theorem respectsMixtures_of_extends {f : DensityOperator H → DensityOperator K}
    (h : ∃ g : DensityOperator (H ⊗[ℂ] Anc 1) → DensityOperator (K ⊗[ℂ] Anc 1),
      RespectsMixtures g ∧ ∀ (ρ : DensityOperator H) (σ : DensityOperator (Anc 1)),
        g (ρ.tmul σ) = (f ρ).tmul σ) : RespectsMixtures f := by
  intro n w hw hsum ρ
  obtain ⟨g, hg, hgf⟩ := h
  set e : State (Anc 1) := ⟨EuclideanSpace.single 0 1, by simp⟩ with he
  set σ := ofState e with hσ
  have htmul : (f (mix w hw hsum ρ)).tmul σ = (mix w hw hsum fun k => f (ρ k)).tmul σ := by
    rw [← hgf, mix_tmul, hg, mix_tmul]
    simp only [hgf]
  -- the product with `σ` determines the state
  refine DensityOperator.ext (ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_)
  have h1 : ⟪e.vec, σ.op e.vec⟫_ℂ = 1 := by
    have h2 : ⟪e.vec, e.vec⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, e.norm_vec]
      simp
    rw [hσ, ofState, rankOne_apply, inner_smul_right, h2, mul_one]
  have h3 := congrArg (fun τ => ⟪x ⊗ₜ[ℂ] e.vec, τ.op (y ⊗ₜ[ℂ] e.vec)⟫_ℂ) htmul
  simpa only [DensityOperator.tmul, TensorProduct.mapL_tmul, TensorProduct.inner_tmul, h1,
    mul_one] using h3

omit [CompleteSpace H] [CompleteSpace K] in
/-- **Physical operations respect mixtures.** -/
theorem IsPhysicalOperation.respectsMixtures {f : DensityOperator H → DensityOperator K}
    (hf : IsPhysicalOperation f) : RespectsMixtures f :=
  respectsMixtures_of_extends (hf.extends_to_composite 1)

/-- Splitting a real linear relation `x = ∑ aᵢ yᵢ` with `∑ aᵢ = 1` into its positive and
negative parts gives an equality of two mixtures. -/
private theorem affine_iff_mix {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*} [Fintype ι]
    (a p q : ι → ℝ) (hpq : ∀ i, a i = p i - q i) {t : ℝ} (ht : t ≠ 0) (x : M) (y : ι → M) :
    x = ∑ i, (a i : ℂ) • y i ↔
      ∑ o : Option ι, ((o.elim 1 q / t : ℝ) : ℂ) • o.elim x y
        = ∑ i, ((p i / t : ℝ) : ℂ) • y i := by
  have hL : ∑ o : Option ι, ((o.elim 1 q / t : ℝ) : ℂ) • o.elim x y
      = (t : ℂ)⁻¹ • (x + ∑ i, (q i : ℂ) • y i) := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_add,
      Finset.smul_sum, smul_smul]
    simp [div_eq_inv_mul]
  have hR : ∑ i, ((p i / t : ℝ) : ℂ) • y i = (t : ℂ)⁻¹ • ∑ i, (p i : ℂ) • y i := by
    simp only [Finset.smul_sum, smul_smul]
    simp [div_eq_inv_mul]
  have ha' : ∑ i, (a i : ℂ) • y i = ∑ i, (p i : ℂ) • y i - ∑ i, (q i : ℂ) • y i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hpq i, Complex.ofReal_sub, sub_smul]
  have htc : (t : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  rw [hL, hR, ha', (smul_right_injective M htc).eq_iff, eq_sub_iff_add_eq]

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- A map that respects mixtures is compatible with every real linear relation
`ρ = ∑ aᵢ σᵢ` with `∑ aᵢ = 1`, also when some of the `aᵢ` are negative. -/
theorem RespectsMixtures.map_affine {f : DensityOperator H → DensityOperator K}
    (hf : RespectsMixtures f) {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∑ i, a i = 1)
    (σ : ι → DensityOperator H) (ρ : DensityOperator H) (hρ : ρ.op = ∑ i, (a i : ℂ) • (σ i).op) :
    (f ρ).op = ∑ i, (a i : ℂ) • (f (σ i)).op := by
  set p : ι → ℝ := fun i => max (a i) 0 with hp
  set q : ι → ℝ := fun i => max (-a i) 0 with hq
  have hpq : ∀ i, a i = p i - q i := fun i => (max_zero_sub_max_neg_zero_eq_self (a i)).symm
  set t : ℝ := ∑ i, p i with ht
  have htq : 1 + ∑ i, q i = t := by
    rw [← ha, ht, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hpq i]; ring
  have hq0 : ∀ i, 0 ≤ q i := fun i => le_max_right _ _
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have htpos : 0 < t := by
    rw [← htq]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hq0 i)
  -- Both sides of `ρ + ∑ qᵢ σᵢ = ∑ pᵢ σᵢ`, divided by `t`, are mixtures.
  set w₁ : Option ι → ℝ := fun o => o.elim 1 q / t with hw₁
  set ρ₁ : Option ι → DensityOperator H := fun o => o.elim ρ σ with hρ₁
  set w₂ : ι → ℝ := fun i => p i / t with hw₂
  have h1 : ∀ o, 0 ≤ w₁ o := fun o => by
    cases o
    exacts [div_nonneg zero_le_one htpos.le, div_nonneg (hq0 _) htpos.le]
  have h1s : ∑ o, w₁ o = 1 := by
    simp only [hw₁, ← Finset.sum_div, Fintype.sum_option, Option.elim_none, Option.elim_some]
    rw [htq, div_self htpos.ne']
  have h2 : ∀ i, 0 ≤ w₂ i := fun i => div_nonneg (hp0 _) htpos.le
  have h2s : ∑ i, w₂ i = 1 := by
    simp only [hw₂, ← Finset.sum_div]
    exact div_self htpos.ne'
  have hmix : mix w₁ h1 h1s ρ₁ = mix w₂ h2 h2s σ := by
    refine DensityOperator.ext ?_
    have := (affine_iff_mix a p q hpq htpos.ne' ρ.op fun i => (σ i).op).mp hρ
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) this
    cases o <;> rfl
  refine (affine_iff_mix a p q hpq htpos.ne' (f ρ).op fun i => (f (σ i)).op).mpr ?_
  have := congrArg (fun τ => (f τ).op) hmix
  simp only [hf.map_mix] at this
  refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) this
  cases o <;> rfl

omit [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- **An operation that respects mixtures is linear**: there is exactly one linear map on all
operators that agrees with `f` on density operators. -/
theorem exists_unique_linearMap {f : DensityOperator H → DensityOperator K}
    (hf : RespectsMixtures f) :
    ∃! Φ : SuperOp H K, ∀ ρ : DensityOperator H, Φ ρ.op = (f ρ).op := by
  suffices h : ∃ Φ : SuperOp H K, ∀ ρ : DensityOperator H, Φ ρ.op = (f ρ).op by
    obtain ⟨Φ, hΦ⟩ := h
    exact ⟨Φ, hΦ, fun Ψ hΨ => ext_densityOperator fun ρ => by rw [hΨ, hΦ]⟩
  -- a basis of the operators that consists of density operators
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ
    (Set.range (DensityOperator.op : DensityOperator H → Op H))
  rw [span_densityOperator] at hspan
  let b : Module.Basis s ℂ (Op H) := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  have : Finite s := Module.Finite.finite_basis b
  have : Fintype s := Fintype.ofFinite s
  have hσ : ∀ i : s, ∃ σ : DensityOperator H, σ.op = b i := fun i => by
    rw [Module.Basis.mk_apply]
    exact hs i.2
  choose σ hσ using hσ
  refine ⟨b.constr ℂ fun i => (f (σ i)).op, fun ρ => ?_⟩
  set c := b.repr ρ.op with hc
  have hρ : ρ.op = ∑ i, c i • (σ i).op := by
    simp only [hσ, hc, b.sum_repr]
  -- the coefficients are real, because all operators involved are self-adjoint
  have hsa : ∀ i, star (b i) = b i := fun i => by
    rw [← hσ]
    exact (σ i).isPositive.isSelfAdjoint.star_eq
  have hreal : ∀ i, conj (c i) = c i := by
    have hstar : ρ.op = ∑ i, conj (c i) • b i := by
      conv_lhs => rw [← ρ.isPositive.isSelfAdjoint.star_eq, hρ]
      simp only [hσ, star_sum, star_smul, hsa, RCLike.star_def]
    intro i
    have := congrArg (fun x => b.repr x i) hstar
    simp only [b.repr_sum_self] at this
    exact this.symm
  have hre : ∀ i, ((c i).re : ℂ) = c i := fun i => Complex.conj_eq_iff_re.mp (hreal i)
  have htr : ∑ i, (c i).re = 1 := by
    have := congrArg tr hρ
    simp only [tr_sum, tr_smul, DensityOperator.tr_op, mul_one] at this
    rw [← Complex.re_sum, ← this, Complex.one_re]
  rw [hf.map_affine (fun i => (c i).re) htr σ ρ (by simpa only [hre] using hρ),
    b.constr_apply_fintype ℂ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hre, Module.Basis.equivFun_apply]

omit [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- The linear map of a map that respects mixtures preserves the trace. -/
theorem isTracePreserving_of_extends {f : DensityOperator H → DensityOperator K}
    {Φ : SuperOp H K} (hΦ : ∀ ρ : DensityOperator H, Φ ρ.op = (f ρ).op) :
    IsTracePreserving Φ := by
  have h : (LinearMap.trace ℂ K ∘ₗ ContinuousLinearMap.coeLM ℂ) ∘ₗ Φ
      = LinearMap.trace ℂ H ∘ₗ ContinuousLinearMap.coeLM ℂ :=
    ext_densityOperator fun ρ => by
      change tr (Φ ρ.op) = tr ρ.op
      rw [hΦ, (f ρ).tr_op, ρ.tr_op]
  exact fun X => LinearMap.congr_fun h X

omit [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- The linear map of a map that respects mixtures is positive. -/
theorem isPositiveMap_of_extends {f : DensityOperator H → DensityOperator K}
    {Φ : SuperOp H K} (hΦ : ∀ ρ : DensityOperator H, Φ ρ.op = (f ρ).op) :
    IsPositiveMap Φ := by
  intro X hX
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hX
  rw [hu, map_sum]
  refine ContinuousLinearMap.isPositive_sum _ fun i _ => ?_
  by_cases hv : u i = 0
  · rw [hv]
    simp
  let ψ : State H := ⟨(‖u i‖ : ℂ)⁻¹ • u i, by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (by simpa using hv)]⟩
  have h : rankOne ℂ (u i) (u i) = ((‖u i‖ : ℂ) * ‖u i‖) • (ofState ψ).op := by
    have hn : (‖u i‖ : ℂ) ≠ 0 := by simpa using hv
    have hv' : u i = (‖u i‖ : ℂ) • ψ.vec := by simp [ψ, smul_smul, hn]
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [hv']
    simp only [ofState, _root_.smul_apply, rankOne_apply, inner_smul_left, Complex.conj_ofReal,
      smul_smul]
    congr 1
    ring
  rw [h, map_smul, hΦ]
  refine (f _).isPositive.smul_of_nonneg ?_
  rw [← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The map of density operators given by a positive trace-preserving linear map. -/
noncomputable def applyMap (Φ : SuperOp H K) (hpos : IsPositiveMap Φ)
    (htr : IsTracePreserving Φ) (ρ : DensityOperator H) : DensityOperator K where
  op := Φ ρ.op
  isPositive := hpos _ ρ.isPositive
  tr_op := by rw [htr, ρ.tr_op]

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- A positive trace-preserving linear map respects mixtures. -/
theorem respectsMixtures_applyMap (Φ : SuperOp H K) (hpos : IsPositiveMap Φ)
    (htr : IsTracePreserving Φ) : RespectsMixtures (applyMap Φ hpos htr) := by
  intro n w hw hsum ρ
  refine DensityOperator.ext ?_
  simp only [applyMap, mix, map_sum, map_smul]

omit [FiniteDimensional ℂ K] [CompleteSpace K] in
/-- **The maps of density operators that respect mixtures are exactly the positive
trace-preserving linear maps.** -/
theorem respectsMixtures_iff (f : DensityOperator H → DensityOperator K) :
    RespectsMixtures f ↔ ∃ Φ : SuperOp H K, IsPositiveMap Φ ∧ IsTracePreserving Φ ∧
      ∀ ρ : DensityOperator H, (f ρ).op = Φ ρ.op := by
  constructor
  · intro hf
    obtain ⟨Φ, hΦ, -⟩ := exists_unique_linearMap hf
    exact ⟨Φ, isPositiveMap_of_extends hΦ, isTracePreserving_of_extends hΦ,
      fun ρ => (hΦ ρ).symm⟩
  · rintro ⟨Φ, hpos, htr, hΦ⟩
    have h : f = applyMap Φ hpos htr := funext fun ρ => DensityOperator.ext (hΦ ρ)
    rw [h]
    exact respectsMixtures_applyMap Φ hpos htr

end PhysicsMath.QuantumMechanics.Channels
