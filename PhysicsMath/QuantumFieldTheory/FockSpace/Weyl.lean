module

public import PhysicsMath.QuantumFieldTheory.FockSpace.Basic

/-!
# Weyl operators and second quantization

The unitary operators on Fock space that are built from a vector or from a unitary operator of
the single-particle space. All of them are determined by their values on exponential vectors.

The Weyl operator `W(f)` displaces coherent states. In terms of the field of `Field.lean` it is
`W(i f) = e^{i Φ(f)}`, so the Weyl relations are the canonical commutation relations in a form
with bounded operators.

## Physical assumptions
- None.

## Main definitions
- `weyl f`: the Weyl operator `W(f)`, unitary
- `secondQuant`: `U ↦ Γ(U)`, the second quantization of unitary operators

## Main results
- `weyl_expVec`: `W(f) e(g) = e^{-‖f‖²/2 - ⟪f, g⟫} e(f + g)`
- `weyl_weyl`: `W(f) W(g) = e^{-i Im⟪f, g⟫} W(f + g)`
- `weyl_commute_iff`: `W(f)` and `W(g)` commute iff `Im⟪f, g⟫ ∈ πℤ`
- `continuous_weyl`: strong continuity
- `weyl_vacuum`: `W(f) Ω = e^{-‖f‖²/2} e(f)`
- `inner_weyl_secondQuant`: `⟨W(f)Ω, Γ(U) W(f)Ω⟩ = e^{⟨f, Uf⟩ - ‖f‖²}`
- `inner_vacuum_weyl_vacuum`: `⟪Ω, W(f) Ω⟫ = e^{-‖f‖²/2}`
- `secondQuant_weyl`: `Γ(U) W(f) = W(U f) Γ(U)`
- `continuous_secondQuant`

## References
- H. Weyl, *Quantenmechanik und Gruppentheorie*, Z. Phys. **46**, 1 (1927)
- I. E. Segal, *Tensor algebras over Hilbert spaces. I*, Trans. Am. Math. Soc. **81**, 106 (1956)
-/

@[expose] public section

open ContinuousLinearMap Submodule Set PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Real

namespace PhysicsMath.QuantumFieldTheory.FockSpace

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The factor `e^{-‖f‖²/2 - ⟪f, g⟫}` in `W(f) e(g)`. -/
noncomputable def weylFactor (f g : 𝓗) : ℂ :=
  Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2) - ⟪f, g⟫_ℂ)

theorem inner_weylFactor_smul (f g h : 𝓗) :
    ⟪weylFactor f g • expVec (f + g), weylFactor f h • expVec (f + h)⟫_ℂ
      = ⟪expVec g, expVec h⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, inner_expVec, inner_expVec, weylFactor, weylFactor,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat,
    inner_conj_symm, inner_add_left, inner_add_right]
  rw [show ((‖f‖ : ℂ)) ^ 2 = ⟪f, f⟫_ℂ from (inner_self_eq_norm_sq_to_K f).symm]
  ring

theorem dense_span_weylFactor_smul (f : 𝓗) :
    Dense (span ℂ (range fun g => weylFactor f g • expVec (f + g)) : Set (Fock 𝓗)) := by
  refine (dense_span_expVec 𝓗).mono (span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  have h0 : weylFactor f (g - f) ≠ 0 := Complex.exp_ne_zero _
  have h : expVec g = (weylFactor f (g - f))⁻¹ • (weylFactor f (g - f) • expVec (f + (g - f))) := by
    rw [smul_smul, inv_mul_cancel₀ h0, one_smul, add_sub_cancel]
  rw [h]
  exact smul_mem _ _ (subset_span (mem_range_self (g - f)))

/-- The **Weyl operator** `W(f)`. -/
noncomputable def weyl (f : 𝓗) : Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗 :=
  unitaryOfInnerEq (dense_span_expVec 𝓗) (dense_span_weylFactor_smul f)
    (inner_weylFactor_smul f)

/-- `W(f) e(g) = e^{-‖f‖²/2 - ⟪f, g⟫} e(f + g)`. -/
theorem weyl_expVec (f g : 𝓗) : weyl f (expVec g) = weylFactor f g • expVec (f + g) :=
  unitaryOfInnerEq_apply _ _ _ g

/-- The Weyl operator as a bounded operator. -/
noncomputable def weylOp (f : 𝓗) : Fock 𝓗 →L[ℂ] Fock 𝓗 :=
  (weyl f).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem weylOp_apply (f : 𝓗) (ψ : Fock 𝓗) : weylOp f ψ = weyl f ψ := rfl

theorem norm_weylOp_le (f : 𝓗) : ‖weylOp f‖ ≤ 1 :=
  (weyl f).toLinearIsometry.norm_toContinuousLinearMap_le

/-- **The Weyl relations**: `W(f) W(g) = e^{-i Im⟪f, g⟫} W(f + g)`. -/
theorem weyl_weyl (f g : 𝓗) (ψ : Fock 𝓗) :
    weyl f (weyl g ψ) = Complex.exp (-((⟪f, g⟫_ℂ).im * Complex.I)) • weyl (f + g) ψ := by
  refine DFunLike.congr_fun (ext_expVec (A := weylOp f ∘L weylOp g)
    (B := Complex.exp (-((⟪f, g⟫_ℂ).im * Complex.I)) • weylOp (f + g)) fun h => ?_) ψ
  simp only [comp_apply, _root_.smul_apply, weylOp_apply, weyl_expVec, map_smul, smul_smul,
    ← add_assoc]
  congr 1
  rw [weylFactor, weylFactor, weylFactor, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h2 : ((‖f + g‖ : ℂ)) ^ 2
      = (‖f‖ : ℂ) ^ 2 + (‖g‖ : ℂ) ^ 2 + ⟪f, g⟫_ℂ + conj ⟪f, g⟫_ℂ := by
    have e : ∀ x : 𝓗, ((‖x‖ : ℂ)) ^ 2 = ⟪x, x⟫_ℂ := fun x => (inner_self_eq_norm_sq_to_K x).symm
    rw [e, e, e, inner_conj_symm, inner_add_add_self]
    ring
  rw [h2, inner_add_right, inner_add_left]
  have h3 : ⟪f, g⟫_ℂ + conj ⟪f, g⟫_ℂ = 2 * (⟪f, g⟫_ℂ - (⟪f, g⟫_ℂ).im * Complex.I) := by
    rw [Complex.add_conj]
    nth_rw 2 [← Complex.re_add_im ⟪f, g⟫_ℂ]
    push_cast
    ring
  linear_combination h3 / 2

@[simp]
theorem weyl_zero_apply (ψ : Fock 𝓗) : weyl (0 : 𝓗) ψ = ψ := by
  refine DFunLike.congr_fun (ext_expVec (A := weylOp (0 : 𝓗))
    (B := ContinuousLinearMap.id ℂ _) fun g => ?_) ψ
  simp [weyl_expVec, weylFactor]

theorem weyl_apply_weyl_neg (f : 𝓗) (ψ : Fock 𝓗) : weyl f (weyl (-f) ψ) = ψ := by
  have h : (⟪f, -f⟫_ℂ).im = 0 := by
    rw [inner_neg_right, Complex.neg_im, ← RCLike.im_to_complex, inner_self_im, neg_zero]
  rw [weyl_weyl, h, add_neg_cancel, weyl_zero_apply]
  simp

/-- `W(f)⁻¹ = W(-f)`. -/
theorem weyl_symm (f : 𝓗) : (weyl f).symm = weyl (-f) :=
  LinearIsometryEquiv.ext fun ψ => (weyl f).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, weyl_apply_weyl_neg])

/-- `W(f)† = W(-f)`. -/
theorem star_weylOp (f : 𝓗) : star (weylOp f) = weylOp (-f) := by
  rw [star_eq_adjoint]
  refine ((eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [weylOp_apply, weylOp_apply, ← weyl_symm,
    ← (weyl f).inner_map_map ((weyl f).symm x), LinearIsometryEquiv.apply_symm_apply]

/-- `W(f) W(g) = e^{-2i Im⟪f, g⟫} W(g) W(f)`. -/
theorem weyl_comm (f g : 𝓗) (ψ : Fock 𝓗) :
    weyl f (weyl g ψ)
      = Complex.exp (-(2 * (⟪f, g⟫_ℂ).im * Complex.I)) • weyl g (weyl f ψ) := by
  have h : (⟪g, f⟫_ℂ).im = -(⟪f, g⟫_ℂ).im := by
    rw [← inner_conj_symm, Complex.conj_im]
  rw [weyl_weyl, weyl_weyl g f, smul_smul, ← Complex.exp_add, add_comm g f, h]
  congr 2
  push_cast
  ring

/-- **Weyl operators commute exactly if `Im⟪f, g⟫ ∈ πℤ`.** -/
theorem weyl_commute_iff (f g : 𝓗) :
    Commute (weylOp f) (weylOp g) ↔ ∃ n : ℤ, (⟪f, g⟫_ℂ).im = n * π := by
  have key : Commute (weylOp f) (weylOp g)
      ↔ Complex.exp (-(2 * (⟪f, g⟫_ℂ).im * Complex.I)) = 1 := by
    constructor
    · intro h
      have h1 : weyl f (weyl g (vacuum 𝓗)) = weyl g (weyl f (vacuum 𝓗)) :=
        DFunLike.congr_fun h.eq (vacuum 𝓗)
      have h0 : weyl g (weyl f (vacuum 𝓗)) ≠ 0 := by
        rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          norm_vacuum]
        exact one_ne_zero
      rw [weyl_comm] at h1
      exact smul_left_injective ℂ h0 (h1.trans (one_smul ℂ _).symm)
    · intro h
      refine ContinuousLinearMap.ext fun ψ => ?_
      change weyl f (weyl g ψ) = weyl g (weyl f ψ)
      rw [weyl_comm, h, one_smul]
  rw [key, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    push_cast
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]
    push_cast
    ring

/-- If `W(f)` commutes with `W(g)`, so does `W(-f) = W(f)*`. -/
theorem commute_weylOp_neg {f g : 𝓗} (h : Commute (weylOp f) (weylOp g)) :
    Commute (weylOp (-f)) (weylOp g) := by
  obtain ⟨n, hn⟩ := (weyl_commute_iff f g).1 h
  refine (weyl_commute_iff _ _).2 ⟨-n, ?_⟩
  rw [inner_neg_left, Complex.neg_im, hn, Int.cast_neg, neg_mul]

/-- `f ↦ W(f) ψ` is continuous: the Weyl operators are **strongly continuous**. -/
theorem continuous_weyl (ψ : Fock 𝓗) : Continuous fun f : 𝓗 => weyl f ψ := by
  refine continuous_apply_of_dense_span (A := weylOp) norm_weylOp_le (dense_span_expVec 𝓗) ?_ ψ
  rintro _ ⟨g, rfl⟩
  simp only [weylOp_apply, weyl_expVec]
  have h : Continuous fun f : 𝓗 => weylFactor f g := by
    unfold weylFactor
    fun_prop
  exact h.smul (continuous_expVec.comp (continuous_add_const g))

/-- **The displaced vacuum is a coherent state**: `W(f) Ω = e^{-‖f‖²/2} e(f)`. -/
theorem weyl_vacuum (f : 𝓗) :
    weyl f (vacuum 𝓗) = Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2)) • expVec f := by
  rw [vacuum, weyl_expVec, weylFactor, inner_zero_right, sub_zero, add_zero]

/-- `⟪Ω, W(f) Ω⟫ = e^{-‖f‖²/2}`. -/
theorem inner_vacuum_weyl_vacuum (f : 𝓗) :
    ⟪vacuum 𝓗, weyl f (vacuum 𝓗)⟫_ℂ = Complex.exp (-((‖f‖ : ℂ) ^ 2 / 2)) := by
  rw [weyl_vacuum, inner_smul_right, inner_vacuum_expVec, mul_one]

/-! ### Second quantization -/

theorem dense_span_expVec_comp (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) :
    Dense (span ℂ (range fun g => expVec (U g)) : Set (Fock 𝓗)) := by
  rw [show (range fun g => expVec (U g)) = range (expVec (𝓗 := 𝓗)) from
    U.surjective.range_comp expVec]
  exact dense_span_expVec 𝓗

/-- The second quantization of one unitary operator. -/
noncomputable def secondQuantEquiv (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) : Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗 :=
  unitaryOfInnerEq (dense_span_expVec 𝓗) (dense_span_expVec_comp U)
    (fun f g => by rw [inner_expVec, inner_expVec, U.inner_map_map])

theorem secondQuantEquiv_expVec (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) :
    secondQuantEquiv U (expVec f) = expVec (U f) :=
  unitaryOfInnerEq_apply _ _ _ f

/-- **Second quantization** `U ↦ Γ(U)`, a unitary representation on Fock space of the group of
unitary operators of the single-particle space. -/
noncomputable def secondQuant : (𝓗 ≃ₗᵢ[ℂ] 𝓗) →* (Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗) :=
  .mk' secondQuantEquiv fun U V => ext_expVec_equiv fun f => by
    simp [secondQuantEquiv_expVec]

/-- `Γ(U) e(f) = e(U f)`. -/
@[simp]
theorem secondQuant_expVec (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) :
    secondQuant U (expVec f) = expVec (U f) :=
  secondQuantEquiv_expVec U f

/-- `⟨W(f)Ω, Γ(U) W(f)Ω⟩ = e^{⟨f, Uf⟩ - ‖f‖²}`: the amplitude of a coherent state after a time
evolution `U`. -/
theorem inner_weyl_secondQuant (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) :
    ⟪weyl f (vacuum 𝓗), secondQuant U (weyl f (vacuum 𝓗))⟫_ℂ
      = Complex.exp (⟪f, U f⟫_ℂ - (‖f‖ : ℂ) ^ 2) := by
  rw [weyl_vacuum, map_smul, secondQuant_expVec, inner_smul_left, inner_smul_right, inner_expVec,
    ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [map_neg, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  ring

/-- `Γ(U) Ω = Ω`. -/
@[simp]
theorem secondQuant_vacuum (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) : secondQuant U (vacuum 𝓗) = vacuum 𝓗 := by
  rw [vacuum, secondQuant_expVec, map_zero]

/-- `Γ(U) W(f) = W(U f) Γ(U)`. -/
theorem secondQuant_weyl (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) (ψ : Fock 𝓗) :
    secondQuant U (weyl f ψ) = weyl (U f) (secondQuant U ψ) := by
  refine DFunLike.congr_fun (ext_expVec
    (A := (secondQuant U).toLinearIsometry.toContinuousLinearMap ∘L weylOp f)
    (B := weylOp (U f) ∘L (secondQuant U).toLinearIsometry.toContinuousLinearMap)
    fun g => ?_) ψ
  change secondQuant U (weyl f (expVec g)) = weyl (U f) (secondQuant U (expVec g))
  rw [weyl_expVec, map_smul, secondQuant_expVec, secondQuant_expVec, weyl_expVec, map_add,
    weylFactor, weylFactor, U.norm_map, U.inner_map_map]

/-- `Γ(U) W(f) Γ(U)⁻¹ = W(U f)`. -/
theorem secondQuant_weyl_secondQuant_symm (U : 𝓗 ≃ₗᵢ[ℂ] 𝓗) (f : 𝓗) (ψ : Fock 𝓗) :
    secondQuant U (weyl f ((secondQuant U).symm ψ)) = weyl (U f) ψ := by
  rw [secondQuant_weyl, LinearIsometryEquiv.apply_symm_apply]

/-- If `U` is strongly continuous, then so is `Γ(U)`. In particular the second quantization of a
strongly continuous unitary group is one. -/
theorem continuous_secondQuant {T : Type*} [TopologicalSpace T] {U : T → 𝓗 ≃ₗᵢ[ℂ] 𝓗}
    (hU : ∀ f, Continuous fun t => U t f) (ψ : Fock 𝓗) :
    Continuous fun t => secondQuant (U t) ψ := by
  refine continuous_apply_of_dense_span
    (A := fun t => (secondQuant (U t)).toLinearIsometry.toContinuousLinearMap)
    (fun t => (secondQuant (U t)).toLinearIsometry.norm_toContinuousLinearMap_le)
    (dense_span_expVec 𝓗) ?_ ψ
  rintro _ ⟨g, rfl⟩
  change Continuous fun t => secondQuant (U t) (expVec g)
  simp only [secondQuant_expVec]
  exact continuous_expVec.comp (hU g)

end PhysicsMath.QuantumFieldTheory.FockSpace
