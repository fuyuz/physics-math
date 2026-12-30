module

public import PhysicsMath.QuantumMechanics.Information.MutualInformation
public import PhysicsMath.QuantumMechanics.Metrology.Unitary

/-!
# Convexity, channels and independent systems

Since the quantum Fisher information `F` is the largest classical Fisher information over all
measurements, it is convex in the state, and it does not grow under a channel: a measurement after
the channel is a measurement before it. For independent systems it adds up.

## Physical assumptions
Those of `Metrology/QuantumFisher`. The channels are arbitrary completely positive trace-preserving
maps (`QuantumMechanics/Channels`) that do not depend on the parameter.

## Main results
- `IsTangent.mix`, `quantumFisher_mix_le`: convexity
- `IsTangent.apply_channel`, `quantumFisher_channel_le`: monotonicity
- `quantumFisher_tmul`, `quantumFisher_tmul_rotation`: additivity

## Not covered
Channels that depend on the parameter; strong superadditivity (false in general).

## References
- S. L. Braunstein, C. M. Caves, *Statistical distance and the geometry of quantum states*,
  Phys. Rev. Lett. 72, 3439 (1994)
-/

@[expose] public section

open Finset InnerProductSpace
open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Composite Mathematics MixedStates MixedStates.DensityOperator Channels
  Information Entropy

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] [CompleteSpace K]

omit [FiniteDimensional ℂ H] in
/-- The derivative that belongs to a symmetric logarithmic derivative is self-adjoint. -/
theorem IsSLD.isSelfAdjoint_deriv {ρ : DensityOperator H} {D L : Op H} (h : IsSLD ρ D L) :
    IsSelfAdjoint D := by
  have hρ := ρ.isPositive.isSelfAdjoint.star_eq
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
  rw [IsSelfAdjoint, h.eq, star_smul, star_add, star_mul, star_mul, h.isSelfAdjoint.star_eq,
    hρ, h2, add_comm]

omit [FiniteDimensional ℂ H] in
/-- `⟨L⟩ = tr D`: the mean of a symmetric logarithmic derivative vanishes, because a state has
always the trace one. -/
theorem IsSLD.tr_op_mul {ρ : DensityOperator H} {D L : Op H} (h : IsSLD ρ D L) :
    tr (ρ.op * L) = tr D := by
  have hadd : tr (L * ρ.op + ρ.op * L) = tr (L * ρ.op) + tr (ρ.op * L) := by simp [tr]
  rw [h.eq, tr_smul, hadd, tr_mul_comm L, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]

/-! ### Convexity -/

section Mix

variable {κ : Type*} [Fintype κ] {w : κ → ℝ} {hw : ∀ k, 0 ≤ w k} {hsum : ∑ k, w k = 1}
  {ρ : κ → DensityOperator H} {D : κ → Op H}

/-- The derivative of a mixture with constant weights is a tangent. -/
theorem IsTangent.mix (h : ∀ k, IsTangent (ρ k) (D k)) :
    IsTangent (DensityOperator.mix w hw hsum ρ) (∑ k, (w k : ℂ) • D k) := by
  choose L hL using fun k => (h k).exists_isSLD
  refine ⟨exists_isSLD_of_kernel ?_ fun v u hv hu => ?_, ?_⟩
  · exact isSelfAdjoint_sum _ fun k _ =>
      IsSelfAdjoint.smul (Complex.conj_ofReal _) (hL k).isSelfAdjoint_deriv
  · have hker : ∀ x, (DensityOperator.mix w hw hsum ρ).op x = 0 →
        ∀ k, w k ≠ 0 → (ρ k).op x = 0 := by
      intro x hx k hk
      have h0 : ∑ k, w k * (⟪x, (ρ k).op x⟫_ℂ).re = 0 := by
        have h1 := congrArg (fun y => (⟪x, y⟫_ℂ).re) hx
        simpa only [DensityOperator.mix, _root_.sum_apply, _root_.smul_apply, inner_sum,
          inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul, inner_zero_right,
          Complex.zero_re] using h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw j) ((ρ j).isPositive.re_inner_nonneg_right x)).mp h0 k (mem_univ k)
      exact apply_eq_zero_of_re_inner_eq_zero (ρ k) ((mul_eq_zero.mp h2).resolve_left hk)
    rw [_root_.sum_apply, inner_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases eq_or_ne (w k) 0 with hk | hk
    · simp [hk]
    have h1 : ⟪v, D k u⟫_ℂ = 0 := by
      have h2 : ⟪(ρ k).op v, L k u⟫_ℂ = ⟪v, (ρ k).op (L k u)⟫_ℂ :=
        (ρ k).isPositive.isSymmetric v (L k u)
      rw [(hL k).eq, _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        inner_smul_right, inner_add_right, ← h2, hker u hu k hk, hker v hv k hk, map_zero,
        inner_zero_right, inner_zero_left, add_zero, mul_zero]
    rw [_root_.smul_apply, inner_smul_right, h1, mul_zero]
  · simp only [tr_sum, tr_smul, (h _).tr_eq_zero, mul_zero, sum_const_zero]

/-- **The quantum Fisher information is convex**: mixing does not increase it. -/
theorem quantumFisher_mix_le (h : ∀ k, IsTangent (ρ k) (D k)) :
    quantumFisher (DensityOperator.mix w hw hsum ρ) (∑ k, (w k : ℂ) • D k)
      ≤ ∑ k, w k * quantumFisher (ρ k) (D k) := by
  obtain ⟨M, hM⟩ :=
    (IsTangent.mix (hw := hw) (hsum := hsum) h).exists_fisherInformation_eq
  have hp : M.prob (DensityOperator.mix w hw hsum ρ) = fun y => ∑ k, w k * M.prob (ρ k) y := by
    funext y
    simp only [EffectMeasurement.prob, DensityOperator.mix, sum_mul, smul_mul_assoc, tr_sum,
      tr_smul, Complex.re_sum, Complex.re_ofReal_mul]
  have hdp : effectDeriv M (∑ k, (w k : ℂ) • D k)
      = fun y => ∑ k, w k * effectDeriv M (D k) y := by
    funext y
    simp only [effectDeriv, sum_mul, smul_mul_assoc, tr_sum, tr_smul, Complex.re_sum,
      Complex.re_ofReal_mul]
  rw [← hM, hp, hdp]
  refine (fisherInformation_mix_le hw fun k => (h k).isFisherTangent M).trans ?_
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((h k).fisherInformation_le M) (hw k)

end Mix

/-! ### Channels -/

/-- A channel maps a tangent to a tangent. -/
theorem IsTangent.apply_channel {Φ : SuperOp H K} (hΦ : IsChannel Φ) {ρ : DensityOperator H}
    {D : Op H} (h : IsTangent ρ D) : IsTangent (hΦ.apply ρ) (Φ D) := by
  obtain ⟨L, hL⟩ := h.exists_isSLD
  have htr : tr (Φ D) = 0 := by rw [hΦ.tracePreserving, h.tr_eq_zero]
  obtain ⟨n, V, hV, hK⟩ := (isChannel_iff_kraus Φ).mp hΦ
  have hop : (hΦ.apply ρ).op = Φ ρ.op := rfl
  refine ⟨exists_isSLD_of_kernel ?_ fun v u hv hu => ?_, htr⟩
  · rw [hK, krausMap_apply]
    refine isSelfAdjoint_sum _ fun k _ => ?_
    exact hL.isSelfAdjoint_deriv.conj_adjoint (V k)
  have hconj : ∀ (X : Op H) (x y : K), ⟪x, Φ X y⟫_ℂ
      = ∑ k, ⟪(V k).adjoint x, X ((V k).adjoint y)⟫_ℂ := by
    intro X x y
    rw [hK, krausMap_apply, _root_.sum_apply, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hker : ∀ x, (hΦ.apply ρ).op x = 0 → ∀ k, ρ.op ((V k).adjoint x) = 0 := by
    intro x hx k
    have h0 : ∑ k, (⟪(V k).adjoint x, ρ.op ((V k).adjoint x)⟫_ℂ).re = 0 := by
      rw [← Complex.re_sum, ← hconj, ← hop, hx, inner_zero_right, Complex.zero_re]
    exact apply_eq_zero_of_re_inner_eq_zero ρ ((sum_eq_zero_iff_of_nonneg fun j _ =>
      ρ.isPositive.re_inner_nonneg_right _).mp h0 k (mem_univ k))
  rw [hconj]
  refine sum_eq_zero fun k _ => ?_
  have h2 : ⟪ρ.op ((V k).adjoint v), L ((V k).adjoint u)⟫_ℂ
      = ⟪(V k).adjoint v, ρ.op (L ((V k).adjoint u))⟫_ℂ := ρ.isPositive.isSymmetric _ _
  rw [hL.eq, _root_.smul_apply, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    inner_smul_right, inner_add_right, ← h2, hker u hu k, hker v hv k, map_zero,
    inner_zero_right, inner_zero_left, add_zero, mul_zero]

/-- **The quantum Fisher information does not grow under a channel.** -/
theorem quantumFisher_channel_le {Φ : SuperOp H K} (hΦ : IsChannel Φ) {ρ : DensityOperator H}
    {D : Op H} (h : IsTangent ρ D) :
    quantumFisher (hΦ.apply ρ) (Φ D) ≤ quantumFisher ρ D := by
  obtain ⟨M, hM⟩ := (h.apply_channel hΦ).exists_fisherInformation_eq
  obtain ⟨M', hM'⟩ := exists_effectMeasurement_pullback hΦ M
  have hp : M.prob (hΦ.apply ρ) = M'.prob ρ := by
    funext y
    exact (congrArg Complex.re (hM' ρ.op y)).symm
  have hdp : effectDeriv M (Φ D) = effectDeriv M' D := by
    funext y
    exact (congrArg Complex.re (hM' D y)).symm
  rw [← hM, hp, hdp]
  exact h.fisherInformation_le M'

/-! ### Independent systems -/

section Tmul

variable {ρ₁ : DensityOperator H} {ρ₂ : DensityOperator K} {D₁ : Op H} {D₂ : Op K}

omit [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ K] [CompleteSpace K] in
private theorem mapL_mul_mapL (A C : Op H) (B E : Op K) :
    TensorProduct.mapL A B * TensorProduct.mapL C E = TensorProduct.mapL (A * C) (B * E) :=
  (TensorProduct.mapL_comp A C B E).symm

/-- The derivative of a product state is a tangent, and the quantum Fisher informations add up. -/
theorem quantumFisher_tmul (h₁ : IsTangent ρ₁ D₁) (h₂ : IsTangent ρ₂ D₂) :
    IsTangent (ρ₁.tmul ρ₂) (TensorProduct.mapL D₁ ρ₂.op + TensorProduct.mapL ρ₁.op D₂) ∧
      quantumFisher (ρ₁.tmul ρ₂)
          (TensorProduct.mapL D₁ ρ₂.op + TensorProduct.mapL ρ₁.op D₂)
        = quantumFisher ρ₁ D₁ + quantumFisher ρ₂ D₂ := by
  obtain ⟨L₁, hL₁⟩ := h₁.exists_isSLD
  obtain ⟨L₂, hL₂⟩ := h₂.exists_isSLD
  set L : Op (H ⊗[ℂ] K) := TensorProduct.mapL L₁ 1 + TensorProduct.mapL 1 L₂ with hLdef
  have hρ : (ρ₁.tmul ρ₂).op = TensorProduct.mapL ρ₁.op ρ₂.op := rfl
  have hLsa : IsSelfAdjoint L := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, hLdef, map_add,
      TensorProduct.adjoint_mapL, TensorProduct.adjoint_mapL]
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_one, hL₁.isSelfAdjoint.star_eq,
      hL₂.isSelfAdjoint.star_eq]
  have hsld : IsSLD (ρ₁.tmul ρ₂)
      (TensorProduct.mapL D₁ ρ₂.op + TensorProduct.mapL ρ₁.op D₂) L := by
    refine ⟨hLsa, ?_⟩
    rw [hρ, hLdef, add_mul, mul_add]
    simp only [mapL_mul_mapL, one_mul, mul_one]
    conv_lhs => rw [hL₁.eq, hL₂.eq]
    simp only [TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right,
      TensorProduct.mapL_add_left, TensorProduct.mapL_add_right]
    module
  have htr : tr (TensorProduct.mapL D₁ ρ₂.op + TensorProduct.mapL ρ₁.op D₂) = 0 := by
    have hadd : ∀ X Y : Op (H ⊗[ℂ] K), tr (X + Y) = tr X + tr Y := fun X Y => by simp [tr]
    rw [hadd, tr_mapL, tr_mapL, h₁.tr_eq_zero, h₂.tr_eq_zero, zero_mul, mul_zero, add_zero]
  refine ⟨⟨⟨L, hsld⟩, htr⟩, ?_⟩
  have hsq : L * L = TensorProduct.mapL (L₁ * L₁) 1 + TensorProduct.mapL 1 (L₂ * L₂)
      + (2 : ℂ) • TensorProduct.mapL L₁ L₂ := by
    rw [hLdef, add_mul, mul_add, mul_add]
    simp only [mapL_mul_mapL, one_mul, mul_one]
    module
  have hadd : ∀ X Y : Op (H ⊗[ℂ] K), tr (X + Y) = tr X + tr Y := fun X Y => by simp [tr]
  rw [← hsld.expectation_mul_self, ← hL₁.expectation_mul_self, ← hL₂.expectation_mul_self,
    DensityOperator.expectation, DensityOperator.expectation, DensityOperator.expectation, hρ,
    hsq, mul_add, mul_add, hadd, hadd, mul_smul_comm, tr_smul]
  simp only [mapL_mul_mapL, tr_mapL, mul_one, ρ₁.tr_op, ρ₂.tr_op, one_mul,
    hL₁.tr_op_mul, h₁.tr_eq_zero, zero_mul, mul_zero, add_zero, Complex.add_re]

/-- **For independent systems rotated by `G₁ ⊗ 1 + 1 ⊗ G₂`** the quantum Fisher information is the
sum of those of the two systems. -/
theorem quantumFisher_tmul_rotation (ρ₁ : DensityOperator H) (ρ₂ : DensityOperator K)
    (G₁ : Observable H) (G₂ : Observable K) :
    quantumFisher (ρ₁.tmul ρ₂) (rotationDeriv (ρ₁.tmul ρ₂)
        (TensorProduct.mapL (G₁ : Op H) 1 + TensorProduct.mapL 1 (G₂ : Op K)))
      = quantumFisher ρ₁ (rotationDeriv ρ₁ G₁) + quantumFisher ρ₂ (rotationDeriv ρ₂ G₂) := by
  have h : rotationDeriv (ρ₁.tmul ρ₂)
        (TensorProduct.mapL (G₁ : Op H) 1 + TensorProduct.mapL 1 (G₂ : Op K))
      = TensorProduct.mapL (rotationDeriv ρ₁ G₁) ρ₂.op
        + TensorProduct.mapL ρ₁.op (rotationDeriv ρ₂ G₂) := by
    have hρ : (ρ₁.tmul ρ₂).op = TensorProduct.mapL ρ₁.op ρ₂.op := rfl
    have hsubl : ∀ (A B : Op H) (C : Op K), TensorProduct.mapL (A - B) C
        = TensorProduct.mapL A C - TensorProduct.mapL B C := fun A B C => by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_left, sub_add_cancel]
    have hsubr : ∀ (C : Op H) (A B : Op K), TensorProduct.mapL C (A - B)
        = TensorProduct.mapL C A - TensorProduct.mapL C B := fun C A B => by
      rw [eq_sub_iff_add_eq, ← TensorProduct.mapL_add_right, sub_add_cancel]
    simp only [rotationDeriv, hρ, add_mul, mul_add, mapL_mul_mapL, one_mul, mul_one,
      TensorProduct.mapL_smul_left, TensorProduct.mapL_smul_right, hsubl, hsubr]
    module
  rw [h]
  exact (quantumFisher_tmul (isTangent_rotationDeriv ρ₁ G₁) (isTangent_rotationDeriv ρ₂ G₂)).2

end Tmul

end PhysicsMath.QuantumMechanics.Metrology
