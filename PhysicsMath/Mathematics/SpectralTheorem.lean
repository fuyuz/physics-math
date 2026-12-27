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
# The spectral theorem for unbounded self-adjoint operators

For every self-adjoint operator `A` on a complex Hilbert space there is exactly one
projection-valued measure `E` on `ℝ` with `A = ∫ x dE(x)`. Pure mathematics; no physical assumption
is used.

The proof uses the Cayley transform `V = (A - i)(A + i)⁻¹ = 1 - 2i(A + i)⁻¹`, a unitary operator.
Its continuous functional calculus and the Riesz–Markov–Kakutani theorem give the measures `μ_ψ` on
the spectrum of `V`. Since `1` is not an eigenvalue of `V`, they can be moved to `ℝ` with
`z ↦ i(1 + z)/(1 - z)`.

## Main definitions
- `spectralMeasure hA`: the projection-valued measure of the self-adjoint operator `A`

## Main results
- `integralPMap_spectralMeasure`: `A = ∫ x dE(x)`, domain included
- `existsUnique_spectralMeasure`: **the spectral theorem**
- `eq_spectralMeasure_of_inner`: `E` is determined by the domain and the numbers `⟪ψ, A ψ⟫`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.3
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*, Ch. II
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

/-! ### Existence -/

namespace SpectralConstruction

variable (hA : IsSelfAdjoint A)

/-- `(A - i)ψ` and `(A + i)ψ` have the same norm. -/
theorem norm_sub_I_eq (hA : IsSelfAdjoint A) (ψ : A.domain) :
    ‖A ψ - Complex.I • (ψ : H)‖ = ‖A ψ + Complex.I • (ψ : H)‖ := by
  have h1 := norm_sq_sub_smul hA 1 ψ
  have h2 := norm_sq_sub_smul hA (-1) ψ
  rw [Complex.ofReal_one, mul_one] at h1
  rw [Complex.ofReal_neg, Complex.ofReal_one, mul_neg_one, neg_smul, sub_neg_eq_add, neg_sq]
    at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- The Cayley transform `V = (A - i)(A + i)⁻¹ = 1 - 2i (A + i)⁻¹`. -/
noncomputable def cayley : H →L[ℂ] H := 1 - (2 * Complex.I) • resolventI hA

/-- `V (A + i)ψ = (A - i)ψ`. -/
theorem cayley_add (ψ : A.domain) :
    cayley hA (A ψ + Complex.I • (ψ : H)) = A ψ - Complex.I • (ψ : H) := by
  rw [cayley, sub_apply, one_apply_eq_self, FunLike.coe_smul, Pi.smul_apply, resolventI_add]
  module

/-- The Cayley transform is unitary. -/
theorem cayley_mem_unitary : cayley hA ∈ unitary (H →L[ℂ] H) := by
  have hnorm : ∀ χ, ‖cayley hA χ‖ = ‖χ‖ := by
    intro χ
    obtain ⟨hm, e⟩ := resolventI_spec hA χ
    conv_lhs => rw [← e, cayley_add hA ⟨_, hm⟩]
    rw [norm_sub_I_eq hA ⟨_, hm⟩, e]
  have hsurj : Function.Surjective (cayley hA) := by
    intro η
    have h := resolventPreimage_spec hA (one_ne_zero (α := ℝ)) η
    rw [Complex.ofReal_one, mul_one] at h
    exact ⟨_, (cayley_add hA _).trans h⟩
  set W : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective
    ⟨(cayley hA : H →ₗ[ℂ] H), hnorm⟩ hsurj with hW
  have e : cayley hA = (Unitary.linearIsometryEquiv.symm W : H →L[ℂ] H) := rfl
  rw [e]
  exact (Unitary.linearIsometryEquiv.symm W).2

/-- The Cayley transform is normal. -/
theorem isStarNormal_cayley : IsStarNormal (cayley hA) :=
  ⟨by
    have h := cayley_mem_unitary hA
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h]⟩

/-- The continuous functional calculus of the Cayley transform. -/
noncomputable def calculus : C(spectrum ℂ (cayley hA), ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  cfcHom (isStarNormal_cayley hA)

/-- The functional calculus of the identity is `V`. -/
theorem calculus_id :
    calculus hA ((ContinuousMap.id ℂ).restrict (spectrum ℂ (cayley hA))) = cayley hA :=
  cfcHom_id _

/-- The functional calculus is isometric. -/
theorem norm_calculus (f : C(spectrum ℂ (cayley hA), ℂ)) : ‖calculus hA f‖ = ‖f‖ :=
  (AddMonoidHomClass.isometry_iff_norm (calculus hA)).mp
    (isometry_cfcHom (cayley hA) (isStarNormal_cayley hA)) f

/-- A real function on the spectrum, as a complex one. -/
noncomputable def complexify (g : C(spectrum ℂ (cayley hA), ℝ)) :
    C(spectrum ℂ (cayley hA), ℂ) := ⟨fun z => (g z : ℂ), by fun_prop⟩

/-- A real function gives a self-adjoint operator: its quadratic form is real. -/
theorem inner_calculus_complexify (g : C(spectrum ℂ (cayley hA), ℝ)) (ψ : H) :
    ((⟪ψ, calculus hA (complexify hA g) ψ⟫_ℂ).re : ℂ) = ⟪ψ, calculus hA (complexify hA g) ψ⟫_ℂ := by
  have h : IsSelfAdjoint (calculus hA (complexify hA g)) := by
    have e : star (complexify hA g) = complexify hA g := by
      ext z
      exact Complex.conj_ofReal _
    rw [IsSelfAdjoint, ← map_star, e]
  exact h.isSymmetric.coe_re_inner_self_apply ψ

/-- The positive linear functional `g ↦ ⟪ψ, g(V) ψ⟫`. -/
noncomputable def functional (ψ : H) : C_c(spectrum ℂ (cayley hA), ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun g => (⟪ψ, calculus hA (complexify hA g.toContinuousMap) ψ⟫_ℂ).re
      map_add' := fun f g => by
        have e : complexify hA (f + g).toContinuousMap
            = complexify hA f.toContinuousMap + complexify hA g.toContinuousMap := by
          ext z
          exact Complex.ofReal_add _ _
        rw [e, map_add, add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun a g => by
        have e : complexify hA (a • g).toContinuousMap
            = (a : ℂ) • complexify hA g.toContinuousMap := by
          ext z
          exact Complex.ofReal_mul _ _
        rw [e, map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
        rfl }
    fun g hg => by
      set k : C(spectrum ℂ (cayley hA), ℝ) := ⟨fun z => Real.sqrt (g z), by fun_prop⟩ with hk
      have e : complexify hA g.toContinuousMap = star (complexify hA k) * complexify hA k := by
        ext z
        change (g z : ℂ) = conj (Real.sqrt (g z) : ℂ) * (Real.sqrt (g z) : ℂ)
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg z)]
      change 0 ≤ (⟪ψ, calculus hA (complexify hA g.toContinuousMap) ψ⟫_ℂ).re
      rw [e, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_nonneg (𝕜 := ℂ)

/-- The measure of `ψ` on the spectrum of `V`. -/
noncomputable def circleMeasure (ψ : H) : Measure (spectrum ℂ (cayley hA)) :=
  RealRMK.rieszMeasure (functional hA ψ)

instance (ψ : H) : IsFiniteMeasure (circleMeasure hA ψ) := by
  unfold circleMeasure
  infer_instance

/-- `∫ f dν_ψ = ⟪ψ, f(V) ψ⟫`. -/
theorem integral_circleMeasure (f : C(spectrum ℂ (cayley hA), ℂ)) (ψ : H) :
    ∫ z, f z ∂circleMeasure hA ψ = ⟪ψ, calculus hA f ψ⟫_ℂ := by
  have real : ∀ g : C(spectrum ℂ (cayley hA), ℝ),
      ∫ z, (g z : ℂ) ∂circleMeasure hA ψ = ⟪ψ, calculus hA (complexify hA g) ψ⟫_ℂ := by
    intro g
    rw [integral_complex_ofReal, ← inner_calculus_complexify]
    exact congrArg _ (RealRMK.integral_rieszMeasure (functional hA ψ)
      ⟨g, HasCompactSupport.of_compactSpace g⟩)
  set u : C(spectrum ℂ (cayley hA), ℝ) := ⟨fun z => (f z).re, by fun_prop⟩ with hu
  set v : C(spectrum ℂ (cayley hA), ℝ) := ⟨fun z => (f z).im, by fun_prop⟩ with hv
  have e : f = complexify hA u + Complex.I • complexify hA v := by
    ext z
    change f z = ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have hi : ∀ g : C(spectrum ℂ (cayley hA), ℝ),
      Integrable (fun z => (g z : ℂ)) (circleMeasure hA ψ) := fun g =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  conv_rhs => rw [e, map_add, map_smul, add_apply, inner_add_right, FunLike.coe_smul,
    Pi.smul_apply, inner_smul_right, ← real u, ← real v, ← integral_const_mul,
    ← integral_add (hi u) ((hi v).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact DFunLike.congr_fun e z

/-- The total mass of `ν_ψ` is `‖ψ‖²`. -/
theorem real_circleMeasure_univ (ψ : H) : (circleMeasure hA ψ).real univ = ‖ψ‖ ^ 2 := by
  have h := integral_circleMeasure hA 1 ψ
  rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
  simp only [one_apply, integral_const, Complex.real_smul, mul_one] at h
  exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)

/-- `1` is not an eigenvalue of `V`: in a strong sense, the functions concentrating at `1` go to
zero. -/
theorem circleMeasure_one (ψ : H) :
    circleMeasure hA ψ {z : spectrum ℂ (cayley hA) | (z : ℂ) = 1} = 0 := by
  set f : ℕ → C(spectrum ℂ (cayley hA), ℂ) := fun n =>
    ⟨fun z => ((max 0 (1 - n * ‖(z : ℂ) - 1‖) : ℝ) : ℂ), by fun_prop⟩ with hf
  have hle : ∀ n z, ‖f n z‖ ≤ 1 := by
    intro n z
    change ‖((max 0 (1 - n * ‖(z : ℂ) - 1‖) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hnorm : ∀ n, ‖calculus hA (f n)‖ ≤ 1 := fun n => by
    rw [norm_calculus]
    exact (ContinuousMap.norm_le _ zero_le_one).mpr (hle n)
  -- On the range of `V - 1` the operators `f n (V)` go to zero.
  set id' := (ContinuousMap.id ℂ).restrict (spectrum ℂ (cayley hA)) with hid
  have hsmall : ∀ n : ℕ, 0 < n → ‖calculus hA (f n * (id' - 1))‖ ≤ (n : ℝ)⁻¹ := by
    intro n hn
    rw [norm_calculus]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
    change ‖((max 0 (1 - n * ‖(z : ℂ) - 1‖) : ℝ) : ℂ) * ((z : ℂ) - 1)‖ ≤ (n : ℝ)⁻¹
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rcases le_total (1 - n * ‖(z : ℂ) - 1‖) 0 with h | h
    · rw [max_eq_left h, zero_mul]
      positivity
    · rw [max_eq_right h]
      have h1 : ‖(z : ℂ) - 1‖ ≤ (n : ℝ)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hn', mul_comm]
        linarith
      refine le_trans ?_ h1
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
  have hdense : Dense (range fun χ => (cayley hA - 1) χ) := by
    refine hA.dense_domain.mono fun x hx => ?_
    refine ⟨(-(2 * Complex.I))⁻¹ • (A ⟨x, hx⟩ + Complex.I • x), ?_⟩
    have h2 : (-(2 * Complex.I)) ≠ 0 := by simp
    change (cayley hA - 1) _ = x
    rw [map_smul, cayley, sub_sub_cancel_left, neg_apply, FunLike.coe_smul, Pi.smul_apply,
      resolventI_add hA ⟨x, hx⟩, ← neg_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hzero : ∀ χ, Tendsto (fun n => calculus hA (f n) χ) atTop (𝓝 0) := by
    intro χ
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨_, ⟨η, rfl⟩, hη⟩ := hdense.exists_dist_lt χ (half_pos hε)
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖η‖) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖η‖
    filter_upwards [h1.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n hn hn0
    have e : calculus hA (f n) ((cayley hA - 1) η) = calculus hA (f n * (id' - 1)) η := by
      rw [map_mul, map_sub, map_one, hid, calculus_id, mul_apply_eq_comp]
    have h2 : ‖calculus hA (f n) ((cayley hA - 1) η)‖ ≤ (n : ℝ)⁻¹ * ‖η‖ := by
      rw [e]
      exact (calculus hA _).le_of_opNorm_le (hsmall n hn0) η
    have h3 : ‖calculus hA (f n) (χ - (cayley hA - 1) η)‖ ≤ ‖χ - (cayley hA - 1) η‖ := by
      simpa using (calculus hA (f n)).le_of_opNorm_le (hnorm n) (χ - (cayley hA - 1) η)
    rw [dist_eq_norm] at hη
    have h4 := norm_add_le (calculus hA (f n) (χ - (cayley hA - 1) η))
      (calculus hA (f n) ((cayley hA - 1) η))
    rw [← map_add, sub_add_cancel] at h4
    linarith
  have hm : MeasurableSet {z : spectrum ℂ (cayley hA) | (z : ℂ) = 1} :=
    measurableSet_eq_fun measurable_subtypeVal measurable_const
  have h1 : Tendsto (fun n => ∫ z, f n z ∂circleMeasure hA ψ) atTop
      (𝓝 (∫ z, {z : spectrum ℂ (cayley hA) | (z : ℂ) = 1}.indicator 1 z ∂circleMeasure hA ψ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (hle n)) (Eventually.of_forall fun z => ?_)
    by_cases hz : (z : ℂ) = 1
    · rw [indicator_of_mem (s := {z : spectrum ℂ (cayley hA) | (z : ℂ) = 1}) hz]
      refine tendsto_const_nhds.congr fun n => ?_
      change _ = ((max 0 (1 - n * ‖(z : ℂ) - 1‖) : ℝ) : ℂ)
      simp [hz]
    · rw [indicator_of_notMem (s := {z : spectrum ℂ (cayley hA) | (z : ℂ) = 1}) hz]
      have hpos : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      obtain ⟨N, hN⟩ := exists_nat_ge ‖(z : ℂ) - 1‖⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : 1 ≤ (n : ℝ) * ‖(z : ℂ) - 1‖ := by
        have h := mul_le_mul_of_nonneg_right (hN.trans (Nat.cast_le.mpr hn)) hpos.le
        rwa [inv_mul_cancel₀ hpos.ne'] at h
      change _ = ((max 0 (1 - n * ‖(z : ℂ) - 1‖) : ℝ) : ℂ)
      rw [max_eq_left (by linarith), Complex.ofReal_zero]
  have h2 : Tendsto (fun n => ∫ z, f n z ∂circleMeasure hA ψ) atTop (𝓝 0) := by
    simp only [integral_circleMeasure]
    simpa using (tendsto_const_nhds (x := ψ)).inner (hzero ψ)
  have h3 := tendsto_nhds_unique h1 h2
  rw [integral_indicator_one_complex _ hm, Complex.ofReal_eq_zero] at h3
  exact (measureReal_eq_zero_iff).mp h3

/-- Almost every point of the spectrum differs from `1`. -/
theorem ae_ne_one (ψ : H) : ∀ᵐ z : spectrum ℂ (cayley hA) ∂circleMeasure hA ψ, (z : ℂ) ≠ 1 := by
  rw [ae_iff]
  simpa using circleMeasure_one hA ψ

/-- The inverse of the Cayley map `x ↦ (x - i)/(x + i)`. -/
noncomputable def toReal (z : spectrum ℂ (cayley hA)) : ℝ :=
  (Complex.I * (1 + (z : ℂ)) / (1 - z)).re

/-- The inverse Cayley map is measurable. -/
theorem measurable_toReal : Measurable (toReal hA) := by
  unfold toReal
  fun_prop

/-- The spectral measure of `ψ` on `ℝ`. -/
noncomputable def lineMeasure (ψ : H) : Measure ℝ := (circleMeasure hA ψ).map (toReal hA)

instance (ψ : H) : IsFiniteMeasure (lineMeasure hA ψ) := by
  unfold lineMeasure
  infer_instance

/-- Points of the spectrum of `V` lie on the unit circle. -/
theorem norm_coe_spectrum (z : spectrum ℂ (cayley hA)) : ‖(z : ℂ)‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (cayley_mem_unitary hA) z.2

/-- On the unit circle without `1`, `i(1+z)/(1-z)` is real. -/
theorem ofReal_toReal {z : spectrum ℂ (cayley hA)} (hz : (z : ℂ) ≠ 1) :
    (toReal hA z : ℂ) = Complex.I * (1 + (z : ℂ)) / (1 - z) := by
  refine Complex.conj_eq_iff_re.mp ?_
  have h0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_coe_spectrum]; exact one_ne_zero)
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h2 : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I,
    ← Complex.inv_eq_conj (norm_coe_spectrum hA z)]
  field_simp
  ring

/-- The extension by zero of `g ∘ toReal` is continuous for `g` with compact support. -/
theorem exists_continuousMap_comp {g : ℝ → ℂ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∃ G : C(spectrum ℂ (cayley hA), ℂ),
      ∀ z : spectrum ℂ (cayley hA), (z : ℂ) ≠ 1 → G z = g (toReal hA z) := by
  classical
  set G : spectrum ℂ (cayley hA) → ℂ := fun z => if (z : ℂ) = 1 then 0 else g (toReal hA z) with hG
  have hc : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    by_cases hw : (w : ℂ) = 1
    · obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, M < ‖x‖ → g x = 0 := by
        obtain ⟨M, hM⟩ := hgs.isCompact.isBounded.exists_norm_le
        refine ⟨max M 0 + 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport
          fun h => ?_⟩
        have := hM x h
        have := le_max_left M 0
        linarith
      have hev : ∀ᶠ z : spectrum ℂ (cayley hA) in 𝓝 w, G z = 0 := by
        have hopen : ∀ᶠ z : spectrum ℂ (cayley hA) in 𝓝 w, ‖(z : ℂ) - 1‖ < (M + 1)⁻¹ := by
          have : Tendsto (fun z : spectrum ℂ (cayley hA) => ‖(z : ℂ) - 1‖) (𝓝 w) (𝓝 0) := by
            have h := ((continuous_subtypeVal.sub continuous_const).norm).tendsto w
              (f := fun z : spectrum ℂ (cayley hA) => ‖(z : ℂ) - 1‖)
            simpa [hw] using h
          exact this.eventually_lt_const (by positivity)
        filter_upwards [hopen] with z hz
        by_cases hz1 : (z : ℂ) = 1
        · simp [hG, hz1]
        simp only [hG, ite_eq_right hz1]
        refine hM _ ?_
        have hpos : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
        have hsmall : ‖(z : ℂ) - 1‖ < 1 :=
          hz.trans_le (inv_le_one_of_one_le₀ (by linarith))
        have htop : 1 ≤ ‖1 + (z : ℂ)‖ := by
          have h := norm_sub_norm_le (2 : ℂ) (1 - z)
          rw [show (2 : ℂ) - (1 - z) = 1 + z by ring, norm_sub_rev, Complex.norm_ofNat] at h
          linarith
        have hn : ‖toReal hA z‖ = ‖1 + (z : ℂ)‖ / ‖(z : ℂ) - 1‖ := by
          rw [← Complex.norm_real, ofReal_toReal hA hz1, norm_div, norm_mul, Complex.norm_I,
            one_mul, norm_sub_rev]
        rw [hn, lt_div_iff₀ hpos]
        have h1 : ‖(z : ℂ) - 1‖ * (M + 1) < 1 := by
          have := mul_lt_mul_of_pos_right hz (show 0 < M + 1 by linarith)
          rwa [inv_mul_cancel₀ (by linarith : M + 1 ≠ 0)] at this
        nlinarith
      exact (continuousAt_const (y := (0 : ℂ))).congr (hev.mono fun _ h => h.symm)
    · have hev : G =ᶠ[𝓝 w] fun z => g (toReal hA z) := by
        have : ∀ᶠ z : spectrum ℂ (cayley hA) in 𝓝 w, (z : ℂ) ≠ 1 :=
          (isOpen_ne_fun continuous_subtypeVal continuous_const).mem_nhds hw
        filter_upwards [this] with z hz
        simp [hG, hz]
      refine ContinuousAt.congr ?_ hev.symm
      refine hg.continuousAt.comp ?_
      unfold toReal
      refine Complex.continuous_re.continuousAt.comp (ContinuousAt.div ?_ ?_ ?_)
      · fun_prop
      · fun_prop
      · exact sub_ne_zero.mpr (Ne.symm hw)
  exact ⟨⟨G, hc⟩, fun z hz => ite_eq_right hz⟩

/-- `∫ g dμ_ψ = ⟪ψ, G(V) ψ⟫`, if `G = g ∘ toReal` away from `1`. -/
theorem integral_lineMeasure {g : ℝ → ℂ} (hg : Measurable g)
    {G : C(spectrum ℂ (cayley hA), ℂ)}
    (hG : ∀ z : spectrum ℂ (cayley hA), (z : ℂ) ≠ 1 → G z = g (toReal hA z)) (ψ : H) :
    ∫ x, g x ∂lineMeasure hA ψ = ⟪ψ, calculus hA G ψ⟫_ℂ := by
  rw [lineMeasure, integral_map (measurable_toReal hA).aemeasurable hg.aestronglyMeasurable,
    ← integral_circleMeasure]
  exact integral_congr_ae ((ae_ne_one hA ψ).mono fun z hz => (hG z hz).symm)

/-- The total mass of `μ_ψ` is `‖ψ‖²`. -/
theorem real_lineMeasure_univ (ψ : H) : (lineMeasure hA ψ).real univ = ‖ψ‖ ^ 2 := by
  rw [lineMeasure, map_measureReal_apply (measurable_toReal hA) MeasurableSet.univ,
    preimage_univ, real_circleMeasure_univ]

/-- The measures `μ_ψ` satisfy the linear identities of quadratic forms. -/
noncomputable def quadraticMeasures : QuadraticMeasures ℝ H where
  measure := lineMeasure hA
  isFiniteMeasure _ := inferInstance
  real_univ := real_lineMeasure_univ hA
  compat n c χ h s hs := by
    have := sum_integral_indicator_eq_zero_of_compactSupport (fun j => lineMeasure hA (χ j)) c
      (fun _ => 1) (fun _ => IsBddMeasurable.one) (fun g hg hgs => by
        obtain ⟨G, hG⟩ := exists_continuousMap_comp hA hg hgs
        simp only [Pi.one_apply, mul_one, integral_lineMeasure hA hg.measurable hG]
        exact h _) hs
    simpa using this

/-- The integrals against `μ` are multiplicative. -/
theorem op_mul (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (quadraticMeasures hA).op (s.indicator 1 * t.indicator 1)
      = (quadraticMeasures hA).op (s.indicator 1) * (quadraticMeasures hA).op (t.indicator 1) := by
  set μ := quadraticMeasures hA with hμ
  have hbdd : ∀ g : ℝ → ℂ, Continuous g ∧ HasCompactSupport g → IsBddMeasurable g := by
    rintro g ⟨hg, hgs⟩
    exact ⟨hg.measurable, hgs.exists_bound_of_continuous hg⟩
  have hop : ∀ (g : ℝ → ℂ), IsBddMeasurable g → ∀ G : C(spectrum ℂ (cayley hA), ℂ),
      (∀ z : spectrum ℂ (cayley hA), (z : ℂ) ≠ 1 → G z = g (toReal hA z)) →
      μ.op g = calculus hA G := by
    intro g hg G hG
    refine clm_ext_inner_self fun ψ => ?_
    rw [μ.inner_op_self hg]
    exact integral_lineMeasure hA hg.measurable hG ψ
  refine μ.op_mul_of_class (fun p => Continuous p ∧ HasCompactSupport p) hbdd ?_ ?_
    (IsBddMeasurable.indicator hs) (IsBddMeasurable.indicator ht)
  · intro n χ c h hh H0 f hf
    refine sum_integral_eq_zero_of_indicator (fun j => μ.measure (χ j)) c h hh (fun u hu => ?_) hf
    have : ∀ j, (μ.measure (χ j)).Regular := fun j => by
      have : IsFiniteMeasure (μ.measure (χ j)) := inferInstance
      infer_instance
    exact sum_integral_indicator_eq_zero_of_compactSupport (fun j => μ.measure (χ j)) c h hh
      (fun g hg hgs => H0 g ⟨hg, hgs⟩) hu
  · intro p q hp hq
    obtain ⟨P, hP⟩ := exists_continuousMap_comp hA hp.1 hp.2
    obtain ⟨Q, hQ⟩ := exists_continuousMap_comp hA hq.1 hq.2
    rw [hop p (hbdd p hp) P hP, hop q (hbdd q hq) Q hQ,
      hop (p * q) ((hbdd p hp).mul (hbdd q hq)) (P * Q)
        (fun z hz => by rw [mul_apply, hP z hz, hQ z hz]; rfl),
      map_mul]

/-- The projection-valued measure obtained from the Cayley transform. -/
noncomputable def pvm : ProjectionValuedMeasure ℝ H := (quadraticMeasures hA).toPVM (op_mul hA)

/-- `∫ (x + i)⁻¹ dE = (A + i)⁻¹`. -/
theorem integral_resolventFun : (pvm hA).integral resolventFun = resolventI hA := by
  refine clm_ext_inner_self fun ψ => ?_
  set id' := (ContinuousMap.id ℂ).restrict (spectrum ℂ (cayley hA)) with hid
  set G : C(spectrum ℂ (cayley hA), ℂ) := (2 * Complex.I)⁻¹ • (1 - id') with hG
  have hGz : ∀ z : spectrum ℂ (cayley hA), (z : ℂ) ≠ 1 → G z = resolventFun (toReal hA z) := by
    intro z hz
    have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have e : (toReal hA z : ℂ) + Complex.I = 2 * Complex.I / (1 - z) := by
      rw [ofReal_toReal hA hz]
      field_simp
      ring
    change (2 * Complex.I)⁻¹ * (1 - (z : ℂ)) = ((toReal hA z : ℂ) + Complex.I)⁻¹
    rw [e, inv_div, div_eq_inv_mul]
  have hcalc : calculus hA G = resolventI hA := by
    have h2 : (2 * Complex.I) ≠ 0 := by simp
    rw [hG, map_smul, map_sub, map_one, hid, calculus_id, cayley, sub_sub_cancel, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  rw [pvm, QuadraticMeasures.integral_toPVM _ _ isBddMeasurable_resolventFun,
    (quadraticMeasures hA).inner_op_self isBddMeasurable_resolventFun, ← hcalc]
  exact integral_lineMeasure hA continuous_resolventFun.measurable hGz ψ

end SpectralConstruction

/-! ### The spectral theorem -/

/-- **The spectral measure** of a self-adjoint operator. -/
noncomputable def spectralMeasure (hA : IsSelfAdjoint A) : ProjectionValuedMeasure ℝ H :=
  SpectralConstruction.pvm hA

/-- `∫ (x + i)⁻¹ dE = (A + i)⁻¹`. -/
theorem integral_resolventFun_spectralMeasure (hA : IsSelfAdjoint A) :
    (spectralMeasure hA).integral resolventFun = resolventI hA :=
  SpectralConstruction.integral_resolventFun hA

/-- **`A = ∫ x dE(x)`**, with equality of the domains. -/
theorem positionIntegral_spectralMeasure (hA : IsSelfAdjoint A) :
    positionIntegral (spectralMeasure hA) = A :=
  positionIntegral_eq_of_integral_resolventFun _ hA (integral_resolventFun_spectralMeasure hA)

/-- A projection-valued measure with `A = ∫ x dF(x)` is the spectral measure of `A`. -/
theorem eq_spectralMeasure (hA : IsSelfAdjoint A) {F : ProjectionValuedMeasure ℝ H}
    (h : positionIntegral F = A) : F = spectralMeasure hA :=
  eq_of_integral_resolventFun_eq ((integral_resolventFun_of_positionIntegral_eq F hA h).trans
    (integral_resolventFun_spectralMeasure hA).symm)

/-- **The spectral theorem**: for a self-adjoint operator `A` there is exactly one
projection-valued measure `E` with `A = ∫ x dE(x)`. -/
theorem existsUnique_spectralMeasure (hA : IsSelfAdjoint A) :
    ∃! E : ProjectionValuedMeasure ℝ H, positionIntegral E = A :=
  ⟨spectralMeasure hA, positionIntegral_spectralMeasure hA, fun _ h => eq_spectralMeasure hA h⟩

/-- The spectral measure of `∫ x dF(x)` is `F`. -/
theorem spectralMeasure_positionIntegral (F : ProjectionValuedMeasure ℝ H) :
    spectralMeasure (isSelfAdjoint_positionIntegral F) = F :=
  (eq_spectralMeasure _ rfl).symm

/-- The domain of `A` consists of the vectors with `∫ x² dμ_ψ < ∞`. -/
theorem mem_domain_iff_integrable_sq (hA : IsSelfAdjoint A) (ψ : H) :
    ψ ∈ A.domain ↔ Integrable (fun x => x ^ 2) ((spectralMeasure hA).measure ψ) := by
  have h := (spectralMeasure hA).mem_domain_iff_integrable Complex.measurable_ofReal (ψ := ψ)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  conv_lhs => rw [← positionIntegral_spectralMeasure hA]
  exact h

/-- `⟪ψ, A ψ⟫ = ∫ x dμ_ψ` for `ψ` in the domain. -/
theorem inner_apply_eq_integral (hA : IsSelfAdjoint A) (ψ : A.domain) :
    ⟪(ψ : H), A ψ⟫_ℂ = ((∫ x, x ∂(spectralMeasure hA).measure ψ : ℝ) : ℂ) := by
  have key : ∀ (B : H →ₗ.[ℂ] H) (_ : positionIntegral (spectralMeasure hA) = B) (ψ : B.domain),
      ⟪(ψ : H), B ψ⟫_ℂ = ∫ x, (x : ℂ) ∂(spectralMeasure hA).measure ψ := by
    rintro B rfl ψ
    exact (spectralMeasure hA).inner_integralPMap_self Complex.measurable_ofReal ψ
  rw [key A (positionIntegral_spectralMeasure hA), integral_complex_ofReal]

/-- `‖A ψ‖² = ∫ x² dμ_ψ` for `ψ` in the domain. -/
theorem norm_sq_apply_eq_integral (hA : IsSelfAdjoint A) (ψ : A.domain) :
    ‖A ψ‖ ^ 2 = ∫ x, x ^ 2 ∂(spectralMeasure hA).measure ψ := by
  have key : ∀ (B : H →ₗ.[ℂ] H) (_ : positionIntegral (spectralMeasure hA) = B) (ψ : B.domain),
      ‖B ψ‖ ^ 2 = ∫ x, ‖(x : ℂ)‖ ^ 2 ∂(spectralMeasure hA).measure ψ := by
    rintro B rfl ψ
    exact (spectralMeasure hA).norm_sq_integralPMap Complex.measurable_ofReal ψ
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    using key A (positionIntegral_spectralMeasure hA) ψ

/-- **Uniqueness from the quadratic forms**: a projection-valued measure `F` with
`D(A) = {ψ | ∫ x² dF_ψ < ∞}` and `⟪ψ, A ψ⟫ = ∫ x dF_ψ` is the spectral measure of `A`. -/
theorem eq_spectralMeasure_of_inner (hA : IsSelfAdjoint A) {F : ProjectionValuedMeasure ℝ H}
    (hdom : ∀ ψ, ψ ∈ A.domain ↔ Integrable (fun x => x ^ 2) (F.measure ψ))
    (hinner : ∀ ψ : A.domain, ⟪(ψ : H), A ψ⟫_ℂ = ∫ x, (x : ℂ) ∂F.measure ψ) :
    F = spectralMeasure hA := by
  have hd : A.domain = (positionIntegral F).domain := by
    ext ψ
    rw [hdom]
    have h := F.mem_domain_iff_integrable Complex.measurable_ofReal (ψ := ψ)
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  refine eq_spectralMeasure hA ?_
  -- The difference of the two operators has a vanishing quadratic form on the domain.
  set D : A.domain →ₗ[ℂ] H := (positionIntegral F).toFun.comp
    (LinearEquiv.ofEq _ _ hd).toLinearMap - A.toFun with hD
  have hD0 : ∀ ψ : A.domain, ⟪(ψ : H), D ψ⟫_ℂ = 0 := by
    intro ψ
    change ⟪(ψ : H), positionIntegral F ⟨(ψ : H), hd ▸ ψ.2⟩ - A ψ⟫_ℂ = 0
    rw [inner_sub_right, hinner]
    exact sub_eq_zero.mpr (F.inner_integralPMap_self Complex.measurable_ofReal
      ⟨(ψ : H), hd ▸ ψ.2⟩)
  have hzero : ∀ ψ : A.domain, D ψ = 0 := by
    intro ψ
    refine hA.dense_domain.eq_zero_of_inner_right ℂ fun φ hφ => ?_
    have h1 := hD0 (⟨φ, hφ⟩ + ψ)
    have h2 := hD0 (⟨φ, hφ⟩ + Complex.I • ψ)
    have h0 := hD0 ⟨φ, hφ⟩
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, hD0, h0, Complex.conj_I, mul_zero,
      zero_add, add_zero] at h1 h2
    have h3 : (2 * Complex.I) * ⟪(φ : H), D ψ⟫_ℂ = 0 := by
      linear_combination h2 + Complex.I * h1
    exact (mul_eq_zero.mp h3).resolve_left (by simp)
  refine LinearPMap.ext hd.symm fun x hx hx' => ?_
  have := hzero ⟨x, hx'⟩
  exact sub_eq_zero.mp this

end PhysicsMath.Mathematics
