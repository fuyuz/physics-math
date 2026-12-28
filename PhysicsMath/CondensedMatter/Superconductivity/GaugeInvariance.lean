module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.CondensedMatter.Superconductivity.GinzburgLandau

/-!
# Gauge invariance of the Ginzburg–Landau theory

The free energy density, the supercurrent and the Ginzburg–Landau equations do not change under
`ψ ↦ exp(iqχ/ħ) ψ`, `A ↦ A + ∇χ`.

## Physical assumptions
- None for the invariance of the densities; stationarity (`Postulates.lean`) for stationary states.

## Main results
- `freeEnergyDensity_gauge`, `supercurrent_gauge`, `glOperator_gauge`
- `IsStationary.gauge`: the gauge transform of a stationary state is stationary

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space} {χ : Space → ℝ}

variable (M) in
/-- The phase factor `exp(iqχ/ħ)` of the gauge transformation with the function `χ`. -/
noncomputable def gaugeFactor (χ : Space → ℝ) (x : Space) : ℂ :=
  Complex.exp ((M.q * χ x / M.ħ : ℝ) * Complex.I)

variable (M) in
/-- The transformed order parameter `exp(iqχ/ħ) ψ`. -/
noncomputable def gaugeOrder (χ : Space → ℝ) (ψ : Space → ℂ) (x : Space) : ℂ :=
  gaugeFactor M χ x * ψ x

/-- The transformed vector potential `A + ∇χ`. -/
noncomputable def gaugePotential (χ : Space → ℝ) (A : Space → Space) (x : Space) : Space :=
  fun i => A x i + partialDeriv i χ x

theorem norm_gaugeFactor (x : Space) : ‖gaugeFactor M χ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem contDiff_gaugeFactor {n : ℕ∞ω} (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (gaugeFactor M χ) :=
  ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul hχ).div_const _)).mul
    contDiff_const).cexp

theorem partialDeriv_gaugeOrder {x : Space} (hχ : DifferentiableAt ℝ χ x)
    (hψ : DifferentiableAt ℝ ψ x) (i : Fin 3) :
    partialDeriv i (gaugeOrder M χ ψ) x = gaugeFactor M χ x
      * (partialDeriv i ψ x + Complex.I * (M.q * partialDeriv i χ x / M.ħ : ℝ) * ψ x) := by
  have h1 : HasFDerivAt (fun y => ((M.q * χ y / M.ħ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((M.q / M.ħ) • fderiv ℝ χ x)) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hχ.hasFDerivAt.const_mul (M.q / M.ħ))
    have he : (fun y => ((M.q * χ y / M.ħ : ℝ) : ℂ))
        = Complex.ofRealCLM ∘ fun y => M.q / M.ħ * χ y := by
      funext y
      rw [Function.comp_apply, Complex.ofRealCLM_apply, div_mul_eq_mul_div]
    rw [he]
    exact h
  have h := (h1.mul_const Complex.I).cexp.mul hψ.hasFDerivAt
  have hg : gaugeOrder M χ ψ
      = (fun y => Complex.exp (((M.q * χ y / M.ħ : ℝ) : ℂ) * Complex.I)) * ψ := by
    funext y
    rw [Pi.mul_apply, gaugeOrder, gaugeFactor]
  rw [partialDeriv, hg, h.fderiv]
  simp only [gaugeFactor, partialDeriv, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- The kinetic momentum transforms like the order parameter. -/
theorem kineticMomentum_gauge {x : Space} (hχ : DifferentiableAt ℝ χ x)
    (hψ : DifferentiableAt ℝ ψ x) (i : Fin 3) :
    kineticMomentum M (gaugePotential χ A) (gaugeOrder M χ ψ) i x
      = gaugeOrder M χ (kineticMomentum M A ψ i) x := by
  have hħ : (M.ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.ħ_pos.ne'
  rw [kineticMomentum, partialDeriv_gaugeOrder hχ hψ]
  simp only [gaugeOrder, kineticMomentum, gaugePotential]
  push_cast
  field_simp
  linear_combination
    (-(gaugeFactor M χ x * M.q * ψ x * ((partialDeriv i χ x : ℝ) : ℂ))) * Complex.I_sq

theorem curl_gaugePotential (hA : Differentiable ℝ A) (hχ : ContDiff ℝ 2 χ) (x : Space) :
    curl (gaugePotential χ A) x = curl A x := by
  have hg : Differentiable ℝ fun y i => partialDeriv i χ y :=
    differentiable_pi.2 fun i =>
      (contDiff_partialDeriv (n := 1) hχ).differentiable one_ne_zero
  have h : gaugePotential χ A = A + (1 : ℝ) • fun y i => partialDeriv i χ y := by
    funext y i
    rw [gaugePotential, one_smul, Pi.add_apply, Pi.add_apply]
  funext i
  rw [h, curl_add_const_mul hA hg, curl_gradient hχ, Pi.zero_apply, mul_zero, add_zero]

theorem conj_gaugeFactor_mul (x : Space) :
    conj (gaugeFactor M χ x) * gaugeFactor M χ x = 1 := by
  rw [mul_comm, Complex.mul_conj', norm_gaugeFactor, Complex.ofReal_one, one_pow]

/-- **Gauge invariance of the free energy density.** -/
theorem freeEnergyDensity_gauge (hψ : Differentiable ℝ ψ) (hA : Differentiable ℝ A)
    (hχ : ContDiff ℝ 2 χ) (x : Space) :
    freeEnergyDensity M (gaugeOrder M χ ψ) (gaugePotential χ A) x
      = freeEnergyDensity M ψ A x := by
  have hn : ∀ φ : Space → ℂ, ‖gaugeOrder M χ φ x‖ = ‖φ x‖ := fun φ => by
    rw [gaugeOrder, norm_mul, norm_gaugeFactor, one_mul]
  simp only [freeEnergyDensity, curl_gaugePotential hA hχ,
    kineticMomentum_gauge (hχ.differentiable two_ne_zero x) (hψ x), hn]

/-- The supercurrent is gauge invariant. -/
theorem supercurrent_gauge {x : Space} (hχ : DifferentiableAt ℝ χ x)
    (hψ : DifferentiableAt ℝ ψ x) :
    supercurrent M (gaugeOrder M χ ψ) (gaugePotential χ A) x = supercurrent M ψ A x := by
  funext i
  have h : conj (gaugeOrder M χ ψ x) * gaugeOrder M χ (kineticMomentum M A ψ i) x
      = conj (ψ x) * kineticMomentum M A ψ i x := by
    have h1 := conj_gaugeFactor_mul (M := M) (χ := χ) x
    simp only [gaugeOrder, map_mul]
    linear_combination (conj (ψ x) * kineticMomentum M A ψ i x) * h1
  simp only [supercurrent, kineticMomentum_gauge hχ hψ, h]

/-- The left side of the first Ginzburg–Landau equation transforms like the order parameter. -/
theorem glOperator_gauge (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A) (hχ : ContDiff ℝ 2 χ)
    (x : Space) :
    glOperator M (gaugeOrder M χ ψ) (gaugePotential χ A) x
      = gaugeOrder M χ (glOperator M ψ A) x := by
  have hχd : Differentiable ℝ χ := hχ.differentiable two_ne_zero
  have h1 : ∀ i, kineticMomentum M (gaugePotential χ A) (gaugeOrder M χ ψ) i
      = gaugeOrder M χ (kineticMomentum M A ψ i) := fun i =>
    funext fun y => kineticMomentum_gauge (hχd y) (hψ.differentiable two_ne_zero y) i
  have h2 : ∀ i, DifferentiableAt ℝ (kineticMomentum M A ψ i) x := fun i =>
    (contDiff_kineticMomentum (n := 1) hA (by norm_num [hψ]) i).differentiable one_ne_zero x
  have hn : ‖gaugeOrder M χ ψ x‖ = ‖ψ x‖ := by
    rw [gaugeOrder, norm_mul, norm_gaugeFactor, one_mul]
  simp only [glOperator, h1, kineticMomentum_gauge (hχd x) (h2 _), hn]
  simp only [gaugeOrder, ← Finset.mul_sum, glOperator]
  ring

/-- **The gauge transform of a stationary state is stationary.** The function `χ` has to be `C³`
so that the new potential is `C²`. -/
theorem IsStationary.gauge (h : IsStationary M ψ A) (hχ : ContDiff ℝ 3 χ) :
    IsStationary M (gaugeOrder M χ ψ) (gaugePotential χ A) := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hψ := h.contDiff_order
  have hA := h.contDiff_potential
  have hψ' : ContDiff ℝ 2 (gaugeOrder M χ ψ) := (contDiff_gaugeFactor hχ2).mul hψ
  have hA' : ContDiff ℝ 2 (gaugePotential χ A) := contDiff_pi.2 fun i =>
    (contDiff_pi.1 hA i).add (contDiff_partialDeriv (n := 2) (by norm_num [hχ]))
  refine (isStationary_iff hψ' hA').2 ⟨fun x => ?_, fun x => ?_⟩
  · rw [glOperator_gauge hψ (hA.of_le one_le_two) hχ2, gaugeOrder, h.glOperator_eq_zero,
      mul_zero]
  · have hc : curl (gaugePotential χ A) = curl A :=
      funext (curl_gaugePotential (hA.differentiable two_ne_zero) hχ2)
    rw [hc, h.curl_curl_eq, supercurrent_gauge (hχ2.differentiable two_ne_zero x)
      (hψ.differentiable two_ne_zero x)]

end PhysicsMath.CondensedMatter.Superconductivity
