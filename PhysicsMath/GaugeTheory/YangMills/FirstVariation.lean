module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.GaugeTheory.YangMills.FieldEquations
public import PhysicsMath.GaugeTheory.YangMills.Postulates
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# The first variation of the Yang–Mills action

Differentiates `∫ (ℒ(A + ε a) - ℒ(A)) d⁴x` with respect to `ε`. No physical assumption is used.
Since `ℒ` is a polynomial of degree four in `A` and its derivatives, the change of the action is a
polynomial of degree four in `ε`.

## Main results
- `hasDerivAt_actionChange`: the derivative at `ε = 0`
- `integral_linearVariation`: after integration by parts it is
  `∫ ∑_ν Re tr ((J^ν - 2c D_μ F^μν) a_ν) d⁴x`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.2
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {A a : Potential n} {J : Current n} {c : ℝ}

/-- The part of `F_μν(A + ε a)` linear in `ε`: `D_μ a_ν - D_ν a_μ`. -/
noncomputable def linearFieldStrength (A a : Potential n) (x : FourVector) (μ ν : Fin 4) :
    CMatrix n :=
  covAdj A (fun y => a y ν) x μ - covAdj A (fun y => a y μ) x ν

theorem fieldStrength_add_smul (hA : Differentiable ℝ A) (ha : Differentiable ℝ a) (ε : ℝ)
    (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (A + ε • a) x μ ν
      = fieldStrength A x μ ν + ε • linearFieldStrength A a x μ ν
        + ε ^ 2 • ⁅a x μ, a x ν⁆ := by
  have h : ∀ α β : Fin 4, partialDeriv α (fun y => (A + ε • a) y β) x
      = partialDeriv α (fun y => A y β) x + ε • partialDeriv α (fun y => a y β) x := by
    intro α β
    have haβ : DifferentiableAt ℝ (fun y => a y β) x := differentiable_component ha β x
    have h1 : partialDeriv α (fun y => ε • a y β) x = ε • partialDeriv α (fun y => a y β) x :=
      partialDeriv_linearMap (ε • LinearMap.id) haβ
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [partialDeriv_add (differentiable_component hA β x) (haβ.fun_const_smul ε), h1]
  simp only [fieldStrength, linearFieldStrength, covAdj, h]
  simp only [Pi.add_apply, Pi.smul_apply, Ring.lie_def, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, sq]
  abel

/-- The coefficient of `ε` in `ℒ(A + ε a) - ℒ(A)`. -/
noncomputable def linearVariation (c : ℝ) (A a : Potential n) (J : Current n) (x : FourVector) :
    ℝ :=
  c * contract (fieldStrength A x) (linearFieldStrength A a x)
    + ∑ μ, traceForm n (J x μ) (a x μ)

/-- The coefficient of `ε²`. -/
noncomputable def quadraticVariation (c : ℝ) (A a : Potential n) (x : FourVector) : ℝ :=
  c / 2 * contract (linearFieldStrength A a x) (linearFieldStrength A a x)
    + c * contract (fieldStrength A x) (fun μ ν => ⁅a x μ, a x ν⁆)

/-- The coefficient of `ε³`. -/
noncomputable def cubicVariation (c : ℝ) (A a : Potential n) (x : FourVector) : ℝ :=
  c * contract (linearFieldStrength A a x) (fun μ ν => ⁅a x μ, a x ν⁆)

/-- The coefficient of `ε⁴`. -/
noncomputable def quarticVariation (c : ℝ) (a : Potential n) (x : FourVector) : ℝ :=
  c / 2 * contract (fun μ ν => ⁅a x μ, a x ν⁆) (fun μ ν => ⁅a x μ, a x ν⁆)

theorem lagrangianDensity_add_smul_sub (hA : Differentiable ℝ A) (ha : Differentiable ℝ a)
    (ε : ℝ) (x : FourVector) :
    lagrangianDensity c (A + ε • a) J x - lagrangianDensity c A J x
      = ε * linearVariation c A a J x + ε ^ 2 * quadraticVariation c A a x
        + ε ^ 3 * cubicVariation c A a x + ε ^ 4 * quarticVariation c a x := by
  have hF : fieldStrength (A + ε • a) x
      = fun μ ν => fieldStrength A x μ ν + ε • linearFieldStrength A a x μ ν
        + ε ^ 2 • ⁅a x μ, a x ν⁆ :=
    funext fun μ => funext fun ν => fieldStrength_add_smul hA ha ε x μ ν
  have hsym : ∀ X Y : Fin 4 → Fin 4 → CMatrix n, contract X Y = contract Y X := fun X Y => by
    simp only [contract, traceForm_comm]
  have hexp : ∀ X Y Z : Fin 4 → Fin 4 → CMatrix n,
      contract (fun μ ν => X μ ν + ε • Y μ ν + ε ^ 2 • Z μ ν)
          (fun μ ν => X μ ν + ε • Y μ ν + ε ^ 2 • Z μ ν)
        = contract X X + ε * (2 * contract X Y) + ε ^ 2 * (contract Y Y + 2 * contract X Z)
          + ε ^ 3 * (2 * contract Y Z) + ε ^ 4 * contract Z Z := by
    intro X Y Z
    have h : contract (fun μ ν => X μ ν + ε • Y μ ν + ε ^ 2 • Z μ ν)
          (fun μ ν => X μ ν + ε • Y μ ν + ε ^ 2 • Z μ ν)
        = contract X X + ε * (contract X Y + contract Y X)
          + ε ^ 2 * (contract Y Y + (contract X Z + contract Z X))
          + ε ^ 3 * (contract Y Z + contract Z Y) + ε ^ 4 * contract Z Z := by
      simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [h, hsym Y X, hsym Z X, hsym Z Y]
    ring
  have hJ : ∑ μ, traceForm n (J x μ) ((A + ε • a) x μ)
      = ∑ μ, traceForm n (J x μ) (A x μ) + ε * ∑ μ, traceForm n (J x μ) (a x μ) := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
  simp only [lagrangianDensity, fieldLagrangian, linearVariation, quadraticVariation,
    cubicVariation, quarticVariation, hF, hJ, hexp]
  ring

/-! ### Integrability -/

theorem continuous_linearFieldStrength (hA : Continuous A) (ha : ContDiff ℝ 1 a)
    (μ ν : Fin 4) : Continuous fun x => linearFieldStrength A a x μ ν := by
  have h : ∀ α β : Fin 4, Continuous fun x => covAdj A (fun y => a y β) x α := by
    intro α β
    simp only [covAdj, Ring.lie_def]
    have hAα : Continuous fun x => A x α := (continuous_apply α).comp hA
    have haβ := (contDiff_component ha β).continuous
    exact (continuous_partialDeriv (contDiff_component ha β)).add
      ((hAα.mul haβ).sub (haβ.mul hAα))
  exact (h μ ν).sub (h ν μ)

theorem continuous_contract {X Y : FourVector → Fin 4 → Fin 4 → CMatrix n}
    (hX : ∀ μ ν, Continuous fun x => X x μ ν) (hY : ∀ μ ν, Continuous fun x => Y x μ ν) :
    Continuous fun x => contract (X x) (Y x) :=
  continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
    continuous_const.mul (continuous_traceForm (hX μ ν) (hY μ ν))

/-- Outside the support of the variation `a`, the terms of the variation vanish. -/
theorem linearFieldStrength_eq_zero {x : FourVector} (hx : x ∉ tsupport a) (A : Potential n)
    (μ ν : Fin 4) : linearFieldStrength A a x μ ν = 0 := by
  have h0 : a x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h : ∀ α β : Fin 4, covAdj A (fun y => a y β) x α = 0 := fun α β => by
    have hβ : x ∉ tsupport fun y => a y β := fun hc =>
      hx (tsupport_comp_subset (g := fun v : Fin 4 → CMatrix n => v β) rfl a hc)
    have hd : partialDeriv α (fun y => a y β) x = 0 :=
      congrArg (fun T : FourVector →L[ℝ] CMatrix n => T (Pi.single α 1))
        (fderiv_of_notMem_tsupport ℝ hβ)
    simp [covAdj, hd, h0, Ring.lie_def]
  rw [linearFieldStrength, h, h, sub_zero]

theorem integrable_variations (hA : ContDiff ℝ 2 A) (hJ : Continuous J) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    Integrable (linearVariation c A a J) ∧ Integrable (quadraticVariation c A a)
      ∧ Integrable (cubicVariation c A a) ∧ Integrable (quarticVariation c a) := by
  have hF : ∀ μ ν, Continuous fun x => fieldStrength A x μ ν := fun μ ν =>
    (contDiff_fieldStrength (m := 1) hA μ ν).continuous
  have hG := continuous_linearFieldStrength hA.continuous ha
  have haμ : ∀ μ, Continuous fun x => a x μ := fun μ => (contDiff_component ha μ).continuous
  have hH : ∀ μ ν, Continuous fun x => ⁅a x μ, a x ν⁆ := fun μ ν => by
    simp only [Ring.lie_def]
    exact ((haμ μ).mul (haμ ν)).sub ((haμ ν).mul (haμ μ))
  have hzero : ∀ x ∉ tsupport a, a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hsupp : ∀ f : FourVector → ℝ, Continuous f → (∀ x ∉ tsupport a, f x = 0) →
      Integrable f := fun f hf h =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro has h)
  have hJa : Continuous fun x => ∑ μ, traceForm n (J x μ) (a x μ) :=
    continuous_finsetSum _ fun μ _ => continuous_traceForm ((continuous_apply μ).comp hJ) (haμ μ)
  refine ⟨hsupp _ ?_ fun x hx => ?_, hsupp _ ?_ fun x hx => ?_, hsupp _ ?_ fun x hx => ?_,
    hsupp _ ?_ fun x hx => ?_⟩
  · exact (continuous_const.mul (continuous_contract hF hG)).add hJa
  · simp [linearVariation, contract, linearFieldStrength_eq_zero hx, hzero x hx]
  · exact (continuous_const.mul (continuous_contract hG hG)).add
      (continuous_const.mul (continuous_contract hF hH))
  · simp [quadraticVariation, contract, linearFieldStrength_eq_zero hx, hzero x hx, Ring.lie_def]
  · exact continuous_const.mul (continuous_contract hG hH)
  · simp [cubicVariation, contract, linearFieldStrength_eq_zero hx]
  · exact continuous_const.mul (continuous_contract hH hH)
  · simp [quarticVariation, contract, hzero x hx, Ring.lie_def]

/-- **First variation of the action**: the derivative of `ε ↦ ∫ (ℒ(A + ε a) - ℒ(A))` at `ε = 0`
is the integral of the term of `ℒ(A + ε a) - ℒ(A)` that is linear in `ε`. -/
theorem hasDerivAt_actionChange (hA : ContDiff ℝ 2 A) (hJ : Continuous J) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    HasDerivAt (fun ε : ℝ => ∫ x, (lagrangianDensity c (A + ε • a) J x
        - lagrangianDensity c A J x))
      (∫ x, linearVariation c A a J x) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := integrable_variations (c := c) hA hJ ha has
  have hfun : (fun ε : ℝ => ∫ x, (lagrangianDensity c (A + ε • a) J x
        - lagrangianDensity c A J x))
      = fun ε => ε * (∫ x, linearVariation c A a J x)
        + ε ^ 2 * (∫ x, quadraticVariation c A a x) + ε ^ 3 * (∫ x, cubicVariation c A a x)
        + ε ^ 4 * ∫ x, quarticVariation c a x := by
    funext ε
    simp only [lagrangianDensity_add_smul_sub (hA.differentiable two_ne_zero)
      (ha.differentiable one_ne_zero)]
    have e1 := h1.const_mul ε
    have e2 := h2.const_mul (ε ^ 2)
    have e3 := h3.const_mul (ε ^ 3)
    have e4 := h4.const_mul (ε ^ 4)
    rw [integral_add (by exact (e1.add e2).add e3) e4, integral_add (by exact e1.add e2) e3,
      integral_add e1 e2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [hfun]
  have h := (((((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, linearVariation c A a J x)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, quadraticVariation c A a x))).fun_add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x, cubicVariation c A a x))).fun_add
    ((hasDerivAt_pow 4 (0 : ℝ)).mul_const (∫ x, quarticVariation c a x)))
  simpa using h

/-! ### Integration by parts -/

/-- By the antisymmetry of `F^μν`, the linear term is
`∑_ν (2c ∑_μ ⟨F^μν, D_μ a_ν⟩ + ⟨J^ν, a_ν⟩)`. -/
theorem linearVariation_eq_sum (c : ℝ) (A a : Potential n) (J : Current n) (x : FourVector) :
    linearVariation c A a J x
      = ∑ ν, (2 * c * (∑ μ, traceForm n (fieldStrengthUp A x μ ν)
          (covAdj A (fun y => a y ν) x μ)) + traceForm n (J x ν) (a x ν)) := by
  have h : contract (fieldStrength A x) (linearFieldStrength A a x)
      = 2 * ∑ ν, ∑ μ, traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y ν) x μ) := by
    have e : contract (fieldStrength A x) (linearFieldStrength A a x)
        = ∑ μ, ∑ ν, traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y ν) x μ)
          - ∑ μ, ∑ ν, traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y μ) x ν) := by
      simp only [contract, linearFieldStrength, fieldStrengthUp, map_smul, map_sub,
        LinearMap.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hswap : ∑ μ, ∑ ν, traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y μ) x ν)
        = -∑ μ, ∑ ν, traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y ν) x μ) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [fieldStrengthUp_antisymm, map_neg, LinearMap.neg_apply]
    rw [e, hswap, Finset.sum_comm (f := fun ν μ => traceForm n (fieldStrengthUp A x μ ν)
      (covAdj A (fun y => a y ν) x μ))]
    ring
  rw [linearVariation, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The product rule for the covariant derivative: `∂ ⟨X, Y⟩ = ⟨D X, Y⟩ + ⟨X, D Y⟩`. -/
theorem partialDeriv_traceForm_covAdj (A : Potential n) {X Y : FourVector → CMatrix n}
    {x : FourVector} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (μ : Fin 4) :
    partialDeriv μ (fun y => traceForm n (X y) (Y y)) x
      = traceForm n (covAdj A X x μ) (Y x) + traceForm n (X x) (covAdj A Y x μ) := by
  rw [partialDeriv_traceForm hX hY]
  simp only [covAdj, map_add, LinearMap.add_apply, traceForm_lie (X x)]
  ring

/-- The first variation after integration by parts:
`∫ ∑_ν Re tr ((J^ν - 2c D_μ F^μν) a_ν) d⁴x`. -/
theorem integral_linearVariation (hA : ContDiff ℝ 2 A) (hJ : Continuous J) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    ∫ x, linearVariation c A a J x
      = ∑ ν, ∫ x, traceForm n (J x ν - (2 * c) • covDiv A x ν) (a x ν) := by
  have hF : ∀ μ ν, ContDiff ℝ 1 fun x => fieldStrengthUp A x μ ν :=
    contDiff_fieldStrengthUp (m := 1) hA
  have haν : ∀ ν, ContDiff ℝ 1 fun x => a x ν := contDiff_component ha
  have hasν : ∀ ν, HasCompactSupport fun x => a x ν := fun ν =>
    has.comp_left (g := fun v : Fin 4 → CMatrix n => v ν) rfl
  -- the total derivative
  have hKd : ∀ μ ν, ContDiff ℝ 1 fun x => traceForm n (fieldStrengthUp A x μ ν) (a x ν) :=
    fun μ ν => contDiff_traceForm (hF μ ν) (haν ν)
  have hKs : ∀ μ ν, HasCompactSupport fun x => traceForm n (fieldStrengthUp A x μ ν) (a x ν) :=
    fun μ ν => HasCompactSupport.intro (hasν ν) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  have hdK : ∀ μ ν, Integrable
      (partialDeriv μ fun x => traceForm n (fieldStrengthUp A x μ ν) (a x ν)) := fun μ ν =>
    (continuous_partialDeriv (hKd μ ν)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hKs μ ν))
  have hRi : ∀ ν, Integrable fun x => traceForm n (J x ν - (2 * c) • covDiv A x ν) (a x ν) := by
    intro ν
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_traceForm (((continuous_apply ν).comp hJ).sub
        ((continuous_covDiv hA ν).const_smul (2 * c))) (haν ν).continuous)
      (HasCompactSupport.intro (hasν ν) fun x hx => ?_)
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
  have hpt : ∀ x, linearVariation c A a J x
      = ∑ ν, (traceForm n (J x ν - (2 * c) • covDiv A x ν) (a x ν)
        + 2 * c * ∑ μ,
          partialDeriv μ (fun y => traceForm n (fieldStrengthUp A y μ ν) (a y ν)) x) := by
    intro x
    rw [linearVariation_eq_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have h : ∀ μ, partialDeriv μ (fun y => traceForm n (fieldStrengthUp A y μ ν) (a y ν)) x
        = traceForm n (covAdj A (fun y => fieldStrengthUp A y μ ν) x μ) (a x ν)
          + traceForm n (fieldStrengthUp A x μ ν) (covAdj A (fun y => a y ν) x μ) := fun μ =>
      partialDeriv_traceForm_covAdj A ((hF μ ν).differentiable one_ne_zero x)
        ((haν ν).differentiable one_ne_zero x) μ
    have hD : traceForm n (covDiv A x ν) (a x ν)
        = ∑ μ, traceForm n (covAdj A (fun y => fieldStrengthUp A y μ ν) x μ) (a x ν) := by
      rw [covDiv, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_congr rfl fun μ _ => h μ, Finset.sum_add_distrib, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD]
    ring
  have hsum : ∀ ν, Integrable fun x => 2 * c * ∑ μ,
      partialDeriv μ (fun y => traceForm n (fieldStrengthUp A y μ ν) (a y ν)) x :=
    fun ν => (integrable_finsetSum _ fun μ _ => hdK μ ν).const_mul _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun ν _ => (hRi ν).fun_add (hsum ν)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [integral_add (hRi ν) (hsum ν), integral_const_mul,
    integral_finsetSum _ fun μ _ => hdK μ ν,
    Finset.sum_eq_zero fun μ _ => integral_partialDeriv_eq_zero (hKd μ ν) (hKs μ ν) μ,
    mul_zero, add_zero]

end PhysicsMath.GaugeTheory.YangMills
