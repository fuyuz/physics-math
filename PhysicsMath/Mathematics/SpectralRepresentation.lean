module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import PhysicsMath.Mathematics.ProjectionValuedIntegral
public import PhysicsMath.Mathematics.Yosida

/-!
# The operator of a projection-valued measure on `ℝ`

The resolvents `(A ± i)⁻¹` of a self-adjoint operator, and the operator `∫ x dE(x)` of a
projection-valued measure `E`, which determines `E`. This is the easy half of the spectral theorem;
existence is in `SpectralTheorem.lean`. Pure mathematics; no physical assumption is used.

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate Topology ENNReal CompactlySupported

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H}

/-- A self-adjoint operator has no proper self-adjoint extension. -/
theorem eq_of_le_of_isSelfAdjoint {S T : H →ₗ.[ℂ] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) (h : S ≤ T) : S = T := by
  have hge : T ≤ S := by
    have h1 := LinearPMap.IsFormalAdjoint.le_adjoint (T := S) (S := T) hS.dense_domain
      (fun x y => by
        have e : S x = T ⟨x, h.1 x.2⟩ := h.2 rfl
        rw [e]
        exact isFormalAdjoint_of_isSelfAdjoint hT ⟨x, h.1 x.2⟩ y)
    rwa [LinearPMap.isSelfAdjoint_def.mp hS] at h1
  exact le_antisymm h hge

/-- The function `x ↦ (x + i)⁻¹`. -/
noncomputable def resolventFun (x : ℝ) : ℂ := ((x : ℂ) + Complex.I)⁻¹

/-- `x + i ≠ 0` for real `x`. -/
theorem ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

/-- `x ↦ (x + i)⁻¹` is continuous. -/
theorem continuous_resolventFun : Continuous resolventFun :=
  (Complex.continuous_ofReal.add continuous_const).inv₀ ofReal_add_I_ne_zero

/-- `‖(x + i)⁻¹‖ ≤ 1`. -/
theorem norm_resolventFun_le (x : ℝ) : ‖resolventFun x‖ ≤ 1 := by
  rw [resolventFun, norm_inv]
  refine inv_le_one_of_one_le₀ (le_trans ?_ (Complex.abs_im_le_norm _))
  simp

/-- `x ↦ (x + i)⁻¹` is bounded and measurable. -/
theorem isBddMeasurable_resolventFun : IsBddMeasurable resolventFun :=
  ⟨continuous_resolventFun.measurable, 1, norm_resolventFun_le⟩

/-- `x (x + i)⁻¹ = 1 - i (x + i)⁻¹`. -/
theorem ofReal_mul_resolventFun :
    (fun x : ℝ => (x : ℂ)) * resolventFun = 1 - Complex.I • resolventFun := by
  funext x
  have := ofReal_add_I_ne_zero x
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, resolventFun]
  field_simp
  ring

/-- The resolvent `(A + i)⁻¹`. -/
noncomputable def resolventI (hA : IsSelfAdjoint A) : H →L[ℂ] H :=
  resolventCLM hA (a := -1) (neg_ne_zero.mpr one_ne_zero)

/-- `(A + i)⁻¹ χ` is in the domain and `(A + i)(A + i)⁻¹ χ = χ`. -/
theorem resolventI_spec (hA : IsSelfAdjoint A) (χ : H) :
    ∃ h : resolventI hA χ ∈ A.domain,
      A ⟨resolventI hA χ, h⟩ + Complex.I • resolventI hA χ = χ := by
  refine ⟨(resolventPreimage hA (neg_ne_zero.mpr one_ne_zero) χ).2, ?_⟩
  have h := resolventPreimage_spec hA (neg_ne_zero.mpr one_ne_zero) χ
  rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_smul, sub_neg_eq_add] at h
  exact h

/-- `(A + i)⁻¹ (A + i) ψ = ψ`. -/
theorem resolventI_add (hA : IsSelfAdjoint A) (ψ : A.domain) :
    resolventI hA (A ψ + Complex.I • (ψ : H)) = ψ := by
  refine congrArg Subtype.val (resolventPreimage_eq hA (neg_ne_zero.mpr one_ne_zero) (x := ψ) ?_)
  rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_smul, sub_neg_eq_add]

section Representation

variable (F : ProjectionValuedMeasure ℝ H)

/-- The operator `∫ x dF(x)`. -/
noncomputable abbrev positionIntegral : H →ₗ.[ℂ] H :=
  F.integralPMap (fun x : ℝ => (x : ℂ)) Complex.measurable_ofReal

/-- `∫ x dF(x)` is self-adjoint. -/
theorem isSelfAdjoint_positionIntegral : IsSelfAdjoint (positionIntegral F) :=
  F.isSelfAdjoint_integralPMap _ fun _ => Complex.conj_ofReal _

/-- `(∫x dF)(∫(x+i)⁻¹ dF) χ = χ - i ∫(x+i)⁻¹ dF χ`. -/
theorem positionIntegral_resolvent (χ : H) :
    ∃ h : F.integral resolventFun χ ∈ (positionIntegral F).domain,
      positionIntegral F ⟨_, h⟩ = χ - Complex.I • F.integral resolventFun χ := by
  have hr := isBddMeasurable_resolventFun
  have hx : IsBddMeasurable ((fun x : ℝ => (x : ℂ)) * resolventFun) := by
    rw [ofReal_mul_resolventFun]
    exact IsBddMeasurable.one.sub (hr.smul _)
  obtain ⟨h, e⟩ := F.integralPMap_integral Complex.measurable_ofReal hr hx χ
  refine ⟨h, ?_⟩
  rw [e, ofReal_mul_resolventFun, F.integral_sub IsBddMeasurable.one (hr.smul _),
    F.integral_one, F.integral_smul _ hr]
  rfl

/-- If `∫(x+i)⁻¹ dF = (A+i)⁻¹`, then `A = ∫ x dF(x)`. -/
theorem positionIntegral_eq_of_integral_resolventFun (hA : IsSelfAdjoint A)
    (h : F.integral resolventFun = resolventI hA) : positionIntegral F = A := by
  have key : ∀ ψ : A.domain, ∃ hψ : (ψ : H) ∈ (positionIntegral F).domain,
      positionIntegral F ⟨ψ, hψ⟩ = A ψ := by
    intro ψ
    obtain ⟨hm, e⟩ := positionIntegral_resolvent F (A ψ + Complex.I • (ψ : H))
    have e1 : F.integral resolventFun (A ψ + Complex.I • (ψ : H)) = ψ := by
      rw [h, resolventI_add]
    have hψ : (ψ : H) ∈ (positionIntegral F).domain := e1 ▸ hm
    refine ⟨hψ, ?_⟩
    have e2 : (⟨(ψ : H), hψ⟩ : (positionIntegral F).domain) = ⟨_, hm⟩ := Subtype.ext e1.symm
    rw [e2, e, e1, add_sub_cancel_right]
  refine (eq_of_le_of_isSelfAdjoint hA (isSelfAdjoint_positionIntegral F)
    ⟨fun ψ hψ => (key ⟨ψ, hψ⟩).1, fun x y hxy => ?_⟩).symm
  obtain ⟨hm, e⟩ := key x
  rw [← e]
  exact congrArg _ (Subtype.ext hxy)

/-- If `A = ∫ x dF(x)`, then `∫(x+i)⁻¹ dF = (A+i)⁻¹`. -/
theorem integral_resolventFun_of_positionIntegral_eq (hA : IsSelfAdjoint A)
    (h : positionIntegral F = A) : F.integral resolventFun = resolventI hA := by
  subst h
  refine ContinuousLinearMap.ext fun χ => ?_
  obtain ⟨hm, e⟩ := positionIntegral_resolvent F χ
  have := resolventI_add hA ⟨_, hm⟩
  rw [e, sub_add_cancel] at this
  exact this.symm

/-- A projection-valued measure on `ℝ` is determined by `∫(x+i)⁻¹ dF`. -/
theorem eq_of_integral_resolventFun_eq {F G : ProjectionValuedMeasure ℝ H}
    (h : F.integral resolventFun = G.integral resolventFun) : F = G := by
  set r : BoundedContinuousFunction ℝ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    resolventFun continuous_resolventFun 1 norm_resolventFun_le with hr
  set S := StarAlgebra.adjoin ℂ ({r} : Set (BoundedContinuousFunction ℝ ℂ)) with hS
  have hbdd : ∀ g : BoundedContinuousFunction ℝ ℂ, IsBddMeasurable g := fun g =>
    ⟨g.continuous.measurable, ‖g‖, g.norm_coe_le_norm⟩
  have hint : ∀ g ∈ S, F.integral g = G.integral g := by
    intro g hg
    induction hg using StarAlgebra.adjoin_induction with
    | mem x hx =>
      rw [mem_singleton_iff.mp hx]
      exact h
    | algebraMap a =>
      have e : ⇑(algebraMap ℂ (BoundedContinuousFunction ℝ ℂ) a) = a • (1 : ℝ → ℂ) := by
        funext x
        simp [Algebra.algebraMap_eq_smul_one]
      rw [e, F.integral_smul a IsBddMeasurable.one, G.integral_smul a IsBddMeasurable.one,
        F.integral_one, G.integral_one]
    | add x y _ _ hx hy =>
      rw [FunLike.coe_add, F.integral_add (hbdd x) (hbdd y),
        G.integral_add (hbdd x) (hbdd y), hx, hy]
    | mul x y _ _ hx hy =>
      rw [FunLike.coe_mul, F.integral_mul (hbdd x) (hbdd y),
        G.integral_mul (hbdd x) (hbdd y), hx, hy]
    | star x _ hx =>
      have e : ⇑(star x) = fun t => conj (x t) := rfl
      rw [e, ← F.adjoint_integral (hbdd x), ← G.adjoint_integral (hbdd x), hx]
  have hmeas : ∀ ψ, F.measure ψ = G.measure ψ := by
    intro ψ
    refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
      (𝕜 := ℂ) (A := S) ?_ fun g hg => ?_
    · intro x y hxy
      refine ⟨_, ⟨_, ⟨r, StarAlgebra.self_mem_adjoin_singleton ℂ r, rfl⟩, rfl⟩, fun e => hxy ?_⟩
      have := inv_injective e
      exact Complex.ofReal_injective (add_right_cancel this)
    · rw [← F.inner_integral_self (hbdd g), ← G.inner_integral_self (hbdd g), hint g hg]
  refine ProjectionValuedMeasure.ext_of_measurable fun s hs => ?_
  refine clm_ext_inner_self fun ψ => ?_
  rw [F.inner_proj_eq_measure ψ hs, G.inner_proj_eq_measure ψ hs, hmeas]

end Representation

end PhysicsMath.Mathematics
