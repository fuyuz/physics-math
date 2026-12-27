module

public import PhysicsMath.GaugeTheory.YangMills.StationaryAction

/-!
# Covariant conservation of the current, and gauge covariance of the equations

## Physical assumptions
The results about solutions assume the Yang–Mills equations, which are equivalent to stationary
action (`StationaryAction.lean`).

## Main results
- `sum_covAdj_covDiv`: the identity `D_ν D_μ F^μν = 0`
- `SolvesYangMills.current_covariantly_conserved`: `D_ν J^ν = 0`
- `SolvesYangMills.divergence_current`: `∂_ν J^ν = -[A_ν, J^ν]`
- `SolvesYangMills.gauge`: the equations are gauge covariant

## Why `J` is not conserved in the ordinary sense
The electromagnetic current satisfies `∂_μ J^μ = 0`, so the total charge is constant. Here only the
covariant divergence vanishes, and `∂_ν J^ν = -[A_ν, J^ν]` is in general not zero. The gauge field
itself carries the charge of the group and exchanges it with the matter that produces `J`. Writing
the equation as `∂_μ F^μν = J^ν / (2c) - [A_μ, F^μν]` shows that the right side, the current of
matter and gauge field together, has vanishing ordinary divergence; but its second term depends on
the choice of gauge, so it is not a gauge covariant charge density.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15.2
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {U : FourVector → G}
  {𝔤 : GaugeAlgebra n} {c : ℝ} {J : Current n} {A : Potential n}

theorem covAdj_sum (A : Potential n) {ι : Type*} (s : Finset ι) {X : ι → FourVector → CMatrix n}
    {x : FourVector} (hX : ∀ i ∈ s, DifferentiableAt ℝ (X i) x) (μ : Fin 4) :
    covAdj A (fun y => ∑ i ∈ s, X i y) x μ = ∑ i ∈ s, covAdj A (X i) x μ := by
  simp only [covAdj, partialDeriv_sum hX, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem covAdj_const_smul (A : Potential n) {X : FourVector → CMatrix n} {x : FourVector}
    (hX : DifferentiableAt ℝ X x) (r : ℝ) (μ : Fin 4) :
    covAdj A (fun y => r • X y) x μ = r • covAdj A X x μ := by
  have h : partialDeriv μ (fun y => r • X y) x = r • partialDeriv μ X x :=
    partialDeriv_linearMap (r • LinearMap.id) hX
  simp only [covAdj, h, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- **The identity** `D_ν D_μ F^μν = 0`, for every `C³` potential. -/
theorem sum_covAdj_covDiv (hA : ContDiff ℝ 3 A) (x : FourVector) :
    ∑ ν, covAdj A (fun y => covDiv A y ν) x ν = 0 := by
  have hF : ∀ μ ν, ContDiff ℝ 2 fun y => fieldStrengthUp A y μ ν :=
    contDiff_fieldStrengthUp (m := 2) hA
  have hA1 : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hd : ∀ μ ν α, DifferentiableAt ℝ
      (fun y => covAdj A (fun z => fieldStrengthUp A z μ ν) y α) x := by
    intro μ ν α
    have h1 : DifferentiableAt ℝ (partialDeriv α fun z => fieldStrengthUp A z μ ν) x :=
      (contDiff_partialDeriv (n := 1) (hF μ ν)).differentiable one_ne_zero x
    have h2 : DifferentiableAt ℝ (fun y => A y α) x := differentiable_component hA1 α x
    have h3 : DifferentiableAt ℝ (fun y => fieldStrengthUp A y μ ν) x :=
      (hF μ ν).differentiable two_ne_zero x
    simp only [covAdj, Ring.lie_def]
    exact h1.add ((h2.mul h3).sub (h3.mul h2))
  set S := ∑ ν, ∑ μ, covAdj A (fun y => covAdj A (fun z => fieldStrengthUp A z μ ν) y μ) x ν
    with hS
  have h1 : ∑ ν, covAdj A (fun y => covDiv A y ν) x ν = S :=
    Finset.sum_congr rfl fun ν _ => covAdj_sum A _ (fun μ _ => hd μ ν μ) ν
  -- swapping the labels and using the antisymmetry of `F` gives the reverse order
  have h2 : S = -∑ ν, ∑ μ,
      covAdj A (fun y => covAdj A (fun z => fieldStrengthUp A z μ ν) y ν) x μ := by
    rw [hS, Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    have e : (fun y => covAdj A (fun z => fieldStrengthUp A z ν μ) y ν)
        = fun y => (-1 : ℝ) • covAdj A (fun z => fieldStrengthUp A z μ ν) y ν := by
      funext y
      have e' : (fun z => fieldStrengthUp A z ν μ)
          = fun z => (-1 : ℝ) • fieldStrengthUp A z μ ν :=
        funext fun z => by rw [fieldStrengthUp_antisymm, neg_one_smul]
      rw [e', covAdj_const_smul A ((hF μ ν).differentiable two_ne_zero y)]
    rw [e, covAdj_const_smul A (hd μ ν ν), neg_one_smul]
  have h3 : S + S = 0 := by
    nth_rw 2 [h2]
    rw [← sub_eq_add_neg, hS, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [covAdj_comm hA1 (hF μ ν), fieldStrength_antisymm A x ν μ, fieldStrengthUp]
    simp only [Ring.lie_def, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg]
    abel
  have h4 : (2 : ℝ) • S = 0 := by rw [two_smul, h3]
  rw [h1]
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- **Covariant conservation of the current**: `D_ν J^ν = 0`. It is a consequence of the field
equations, so these have solutions only for covariantly conserved currents. -/
theorem SolvesYangMills.current_covariantly_conserved (h : SolvesYangMills 𝔤 c J A)
    (hA : ContDiff ℝ 3 A) (x : FourVector) :
    ∑ ν, covAdj A (fun y => J y ν) x ν = 0 := by
  have e : ∀ ν, (fun y => J y ν) = fun y => (2 * c) • covDiv A y ν := fun ν =>
    funext fun y => (h.equation y ν).symm
  have hd : ∀ ν, DifferentiableAt ℝ (fun y => covDiv A y ν) x := by
    intro ν
    refine DifferentiableAt.fun_sum fun μ _ => ?_
    have hF := contDiff_fieldStrengthUp (m := 2) hA μ ν
    have h1 : DifferentiableAt ℝ (partialDeriv μ fun z => fieldStrengthUp A z μ ν) x :=
      (contDiff_partialDeriv (n := 1) hF).differentiable one_ne_zero x
    have h2 : DifferentiableAt ℝ (fun y => A y μ) x :=
      differentiable_component (hA.differentiable (by norm_num)) μ x
    have h3 := hF.differentiable two_ne_zero x
    simp only [covAdj, Ring.lie_def]
    exact h1.add ((h2.mul h3).sub (h3.mul h2))
  simp only [e, covAdj_const_smul A (hd _), ← Finset.smul_sum, sum_covAdj_covDiv hA, smul_zero]

/-- The ordinary divergence of the current is `∂_ν J^ν = -[A_ν, J^ν]`. -/
theorem SolvesYangMills.divergence_current (h : SolvesYangMills 𝔤 c J A) (hA : ContDiff ℝ 3 A)
    (x : FourVector) :
    ∑ ν, partialDeriv ν (fun y => J y ν) x = -∑ ν, ⁅A x ν, J x ν⁆ := by
  have h0 := h.current_covariantly_conserved hA x
  simp only [covAdj, Finset.sum_add_distrib] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The covariant divergence of the field strength transforms homogeneously. -/
theorem covDiv_gaugeTransform (hU : ContDiff ℝ 2 (mat U)) (hA : ContDiff ℝ 2 A) (x : FourVector)
    (ν : Fin 4) :
    covDiv (gaugeTransform U A) x ν = mat U x * covDiv A x ν * star (mat U x) := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  simp only [covDiv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have e : (fun y => fieldStrengthUp (gaugeTransform U A) y μ ν)
      = adjointTransform U fun y => fieldStrengthUp A y μ ν :=
    funext fun y => fieldStrengthUp_gaugeTransform hU hA1 y μ ν
  rw [e]
  exact covAdj_gaugeTransform (hU.differentiable two_ne_zero x)
    ((contDiff_fieldStrengthUp (m := 1) hA μ ν).differentiable one_ne_zero x) A μ

/-- **Gauge covariance of the Yang–Mills equations**: if `A` solves them with current `J`, then the
transformed potential solves them with the current `U J U⁻¹`. -/
theorem SolvesYangMills.gauge (h : SolvesYangMills 𝔤 c J A) (hc : IsCompatible G 𝔤)
    (hU : ContDiff ℝ 3 (mat U)) :
    SolvesYangMills 𝔤 c (fun x ν => mat U x * J x ν * star (mat U x)) (gaugeTransform U A) := by
  have hU2 : ContDiff ℝ 2 (mat U) := hU.of_le (by norm_num)
  refine ⟨contDiff_gaugeTransform (m := 2) hU h.contDiff,
    gaugeTransform_takesValues hc (hU.differentiable (by norm_num)) h.takesValues,
    fun x ν => ?_⟩
  rw [covDiv_gaugeTransform hU2 h.contDiff, ← h.equation x ν, Matrix.mul_smul, Matrix.smul_mul]

/-- Stationary action is preserved by gauge transformations, with the current transformed. -/
theorem IsStationary.gauge (h : IsStationary 𝔤 c J A) (hc : IsCompatible G 𝔤)
    (hU : ContDiff ℝ 3 (mat U)) :
    IsStationary 𝔤 c (fun x ν => mat U x * J x ν * star (mat U x)) (gaugeTransform U A) :=
  (h.solvesYangMills.gauge hc hU).isStationary

end PhysicsMath.GaugeTheory.YangMills
