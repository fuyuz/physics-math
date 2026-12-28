module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Invariants
public import PhysicsMath.GaugeTheory.YangMills.FieldStrength
public import PhysicsMath.GaugeTheory.YangMills.TraceForm

/-!
# The Yang–Mills Lagrangian density

`ℒ = (c/2) Re tr (F_μν F^μν) + Re tr (J^μ A_μ)`, with a constant `c` and an external current `J`.
Definitions and symmetries; nothing is assumed about nature here.

## Conventions
The trace form is negative definite on anti-Hermitian matrices. Hence with `c > 0` the free part is
`c (∑ |F_0i|² - ∑ |F_ij|²)`, where `|X|² = -Re tr (X X)`: electric minus magnetic energy, as in
Maxwell's theory (`fieldLagrangian_eq_electric_sub_magnetic`). The value `c = 1/2` gives Maxwell's
normalization for `u(1)` (`Maxwell.lean`); in general `c` is related to the coupling constant.

## Main definitions
- `contract F G`: `Re tr (F_μν G^μν)`
- `fieldLagrangian`, `lagrangianDensity`
- `lorentzTransform`: the potential seen by another inertial observer

## Main results
- `fieldLagrangian_eq_electric_sub_magnetic`: the sign
- `fieldLagrangian_gaugeTransform`: gauge invariance
- `fieldLagrangian_lorentzTransform`: Lorentz invariance

The source term `Re tr (J^μ A_μ)` is not gauge invariant: if `J` is transformed as `U J U⁻¹`, it
changes by `-Re tr (U J^μ U⁻¹ (∂_μ U) U⁻¹)`. The field equations are nevertheless gauge covariant
(`Conservation.lean`).

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.2
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.GaugeSymmetry (IsLorentz)
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {U : FourVector → G} {A : Potential n}
  {J : Current n} {𝔤 : GaugeAlgebra n}

/-- The contraction `Re tr (F_μν G^μν) = ∑ η^μμ η^νν Re tr (F_μν G_μν)` of two tensor fields at a
point. -/
noncomputable def contract (F H : Fin 4 → Fin 4 → CMatrix n) : ℝ :=
  ∑ μ, ∑ ν, metricSign μ * metricSign ν * traceForm n (F μ ν) (H μ ν)

/-- The free Lagrangian density `(c/2) Re tr (F_μν F^μν)`. -/
noncomputable def fieldLagrangian (c : ℝ) (A : Potential n) (x : FourVector) : ℝ :=
  c / 2 * contract (fieldStrength A x) (fieldStrength A x)

/-- The Lagrangian density `(c/2) Re tr (F_μν F^μν) + Re tr (J^μ A_μ)` of the gauge field coupled
to an external current. -/
noncomputable def lagrangianDensity (c : ℝ) (A : Potential n) (J : Current n) (x : FourVector) :
    ℝ :=
  fieldLagrangian c A x + ∑ μ, traceForm n (J x μ) (A x μ)

/-- `contract F F` with raised indices written out. -/
theorem fieldLagrangian_eq_sum (c : ℝ) (A : Potential n) (x : FourVector) :
    fieldLagrangian c A x
      = c / 2 * ∑ μ, ∑ ν, traceForm n (fieldStrength A x μ ν) (fieldStrengthUp A x μ ν) := by
  simp only [fieldLagrangian, contract, fieldStrengthUp, map_smul, smul_eq_mul]

/-- **The sign of the action**: the free density is `c` times the squared electric field strength
`∑_i |F_0i|²` minus the squared magnetic field strength `∑_{i<j} |F_ij|²`, with
`|X|² = -Re tr (X X) ≥ 0`. -/
theorem fieldLagrangian_eq_electric_sub_magnetic (c : ℝ) (A : Potential n) (x : FourVector) :
    fieldLagrangian c A x
      = c * ((∑ i : Fin 3, -traceForm n (fieldStrength A x 0 i.succ) (fieldStrength A x 0 i.succ))
        - (-traceForm n (fieldStrength A x 1 2) (fieldStrength A x 1 2)
          + -traceForm n (fieldStrength A x 1 3) (fieldStrength A x 1 3)
          + -traceForm n (fieldStrength A x 2 3) (fieldStrength A x 2 3))) := by
  have h : ∀ μ ν, traceForm n (fieldStrength A x ν μ) (fieldStrength A x ν μ)
      = traceForm n (fieldStrength A x μ ν) (fieldStrength A x μ ν) := fun μ ν => by
    rw [fieldStrength_antisymm A x ν μ, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have h1 : metricSign 0 = 1 := rfl
  have h2 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
    fin_cases i <;> rfl
  have e1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have e2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have e3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [fieldLagrangian, contract, Fin.sum_univ_succ (n := 3), h1, h2, fieldStrength_self,
    map_zero, mul_zero, h _ 0]
  simp only [Fin.sum_univ_three, fieldStrength_self, map_zero, mul_zero, e1, e2, e3,
    h (Fin.succ 0) (Fin.succ 1), h (Fin.succ 0) (Fin.succ 2), h (Fin.succ 1) (Fin.succ 2)]
  ring

/-- **Gauge invariance** of the free Lagrangian density. -/
theorem fieldLagrangian_gaugeTransform (c : ℝ) (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 1 A)
    (x : FourVector) : fieldLagrangian c (gaugeTransform U A) x = fieldLagrangian c A x := by
  simp only [fieldLagrangian, contract, fieldStrength_gaugeTransform hU hA,
    traceForm_conj (star_mul_mat U x)]

/-! ### Lorentz invariance -/

/-- The potential `A'_μ(x) = Λ^α_μ A_α(Λ x)` seen by another inertial observer. -/
noncomputable def lorentzTransform (Λ : Matrix (Fin 4) (Fin 4) ℝ) (A : Potential n) : Potential n :=
  fun x μ => ∑ α, Λ α μ • A (Λ *ᵥ x) α

/-- The chain rule `∂_μ (f(Λ x)) = Λ^α_μ (∂_α f)(Λ x)`. -/
theorem partialDeriv_comp_mulVec {f : FourVector → CMatrix n} (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    {x : FourVector} (hf : DifferentiableAt ℝ f (Λ *ᵥ x)) (μ : Fin 4) :
    partialDeriv μ (fun y => f (Λ *ᵥ y)) x = ∑ α, Λ α μ • partialDeriv α f (Λ *ᵥ x) := by
  set L : FourVector →L[ℝ] FourVector := (Matrix.mulVecLin Λ).toContinuousLinearMap with hL
  have h : HasFDerivAt (fun y => f (Λ *ᵥ y)) ((fderiv ℝ f (Λ *ᵥ x)).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  have hs : L (Pi.single μ 1) = ∑ α, Λ α μ • (Pi.single α 1 : FourVector) := by
    change Λ *ᵥ Pi.single μ 1 = _
    rw [mulVec_single_one]
    conv_lhs => rw [← Finset.univ_sum_single (Λ.col μ)]
    exact Finset.sum_congr rfl fun α _ => by
      rw [← Pi.single_smul, smul_eq_mul, mul_one, col_apply]
  refine (congrArg (fun T : FourVector →L[ℝ] CMatrix n => T (Pi.single μ 1)) h.fderiv).trans ?_
  rw [ContinuousLinearMap.comp_apply, hs, map_sum]
  simp only [map_smul]
  rfl

theorem contDiff_lorentzTransform {m : ℕ∞ω} (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ContDiff ℝ m A) : ContDiff ℝ m (lorentzTransform Λ A) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun α _ =>
    ((contDiff_component hA α).comp
      (Matrix.mulVecLin Λ).toContinuousLinearMap.contDiff).const_smul _

theorem lorentzTransform_takesValues (Λ : Matrix (Fin 4) (Fin 4) ℝ) (h : TakesValues 𝔤 A) :
    TakesValues 𝔤 (lorentzTransform Λ A) := fun _ _ =>
  sum_mem fun α _ => 𝔤.carrier.smul_mem _ (h _ α)

/-- The field strength transforms as a tensor: `F'_μν(x) = Λ^α_μ Λ^β_ν F_αβ(Λ x)`. -/
theorem fieldStrength_lorentzTransform (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hA : Differentiable ℝ A)
    (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (lorentzTransform Λ A) x μ ν
      = ∑ α, Λ α μ • ∑ β, Λ β ν • fieldStrength A (Λ *ᵥ x) α β := by
  have hA1 : ∀ α, DifferentiableAt ℝ (fun y => A y α) (Λ *ᵥ x) := fun α =>
    differentiable_component hA α _
  have hc : ∀ α, DifferentiableAt ℝ (fun y => A (Λ *ᵥ y) α) x := fun α =>
    (hA1 α).comp x (Matrix.mulVecLin Λ).toContinuousLinearMap.differentiableAt
  have h : ∀ κ ρ, partialDeriv κ (fun y => lorentzTransform Λ A y ρ) x
      = ∑ α, ∑ β, (Λ α κ * Λ β ρ) • partialDeriv α (fun y => A y β) (Λ *ᵥ x) := by
    intro κ ρ
    unfold lorentzTransform
    rw [partialDeriv_sum fun β _ => (hc β).fun_const_smul _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hs : partialDeriv κ (fun y => Λ β ρ • A (Λ *ᵥ y) β) x
        = Λ β ρ • partialDeriv κ (fun y => A (Λ *ᵥ y) β) x :=
      partialDeriv_linearMap (Λ β ρ • LinearMap.id) (hc β)
    rw [hs, partialDeriv_comp_mulVec Λ (hA1 β), Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [smul_smul, mul_comm]
  unfold fieldStrength
  rw [h, h, Finset.sum_comm (f := fun α β => (Λ α ν * Λ β μ) •
    partialDeriv α (fun y => A y β) (Λ *ᵥ x))]
  simp only [lorentzTransform, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_smul]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [mul_comm]
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [mul_comm]

/-- A Lorentz matrix preserves a contraction with the metric. -/
theorem sum_metric_bilin_lorentz {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (B : LinearMap.BilinForm ℝ (CMatrix n)) (X Y : Fin 4 → CMatrix n) :
    ∑ μ, metricSign μ * B (∑ α, Λ α μ • X α) (∑ β, Λ β μ • Y β)
      = ∑ α, metricSign α * B (X α) (Y α) := by
  have h : ∀ α β, ∑ μ, metricSign μ * (Λ α μ * Λ β μ) = if α = β then metricSign α else 0 := by
    intro α β
    have := congrFun (congrFun hΛ.mul_minkowskiMatrix_mul_transpose α) β
    rw [minkowskiMatrix, Matrix.mul_apply, diagonal_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  calc _ = ∑ α, ∑ β, (∑ μ, metricSign μ * (Λ α μ * Λ β μ)) * B (X α) (Y β) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => by ring
    _ = _ := by simp [h, ite_mul]

/-- **Lorentz invariance** of the free Lagrangian density: the density of the transformed potential
at `x` is that of the potential at `Λ x`. -/
theorem fieldLagrangian_lorentzTransform (c : ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : IsLorentz Λ)
    (hA : Differentiable ℝ A) (x : FourVector) :
    fieldLagrangian c (lorentzTransform Λ A) x = fieldLagrangian c A (Λ *ᵥ x) := by
  set F := fieldStrength A (Λ *ᵥ x) with hF
  unfold fieldLagrangian contract
  congr 1
  simp only [fieldStrength_lorentzTransform Λ hA, ← hF, mul_assoc, ← Finset.mul_sum]
  have h1 : ∀ μ, ∑ ν, metricSign ν * traceForm n (∑ α, Λ α μ • ∑ β, Λ β ν • F α β)
        (∑ α, Λ α μ • ∑ β, Λ β ν • F α β)
      = ∑ β, metricSign β * traceForm n (∑ α, Λ α μ • F α β) (∑ α, Λ α μ • F α β) := by
    intro μ
    have e : ∀ ν, ∑ α, Λ α μ • ∑ β, Λ β ν • F α β = ∑ β, Λ β ν • ∑ α, Λ α μ • F α β := fun ν => by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by rw [mul_comm]
    simp only [e]
    exact sum_metric_bilin_lorentz hΛ (traceForm n) _ _
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h2 := sum_metric_bilin_lorentz hΛ (traceForm n) (fun α => F α β) (fun α => F α β)
  have e : ∀ μ, metricSign μ * (metricSign β * traceForm n (∑ α, Λ α μ • F α β)
      (∑ α, Λ α μ • F α β)) = metricSign β * (metricSign μ * traceForm n (∑ α, Λ α μ • F α β)
      (∑ α, Λ α μ • F α β)) := fun μ => by ring
  simp only [e, ← Finset.mul_sum, h2]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

end PhysicsMath.GaugeTheory.YangMills
