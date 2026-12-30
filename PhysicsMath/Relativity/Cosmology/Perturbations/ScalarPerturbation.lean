module

public import PhysicsMath.Relativity.Cosmology.Inflation.ScalarField
public import PhysicsMath.Relativity.Cosmology.Perturbations.PerturbedMetric

/-!
# Perturbations of an expanding universe with a scalar field

The metric of `PerturbedMetric.lean` with a scalar field `φ₀(η) + ε δφ(η, z)` in a potential `V`,
with the stress-energy tensor `scalarStressEnergy` and `Λ = 0`. For `ε = 0` Einstein's equation
says `3ℋ² = κ (½ φ₀'² + a² V)` and `ℋ² - ℋ' = ½ κ φ₀'²`. To first order in `ε` it says

- `∂²(Φ - Ψ) = 0`
- `∂_z (Ψ̇ + ℋΦ) = ½ κ φ₀' ∂_z δφ`
- `∂²Ψ - 3ℋ (Ψ̇ + ℋΦ) = ½ κ (-φ₀'²Φ + φ₀' δφ̇ + a² V' δφ)`
- `Ψ̈ + ℋ (2Ψ̇ + Φ̇) + (2ℋ' + ℋ²) Φ + ½ ∂²(Φ - Ψ) = ½ κ (-φ₀'²Φ + φ₀' δφ̇ - a² V' δφ)`

The equations of a plane wave are in `ScalarWaves.lean`.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`.

## Inputs
The form of the metric (longitudinal gauge), the scalar field with its potential. The Einstein
tensor and the stress-energy tensor are exact for every `ε`; the equations for the perturbations
are the first order in `ε` of Einstein's equation, which is the approximation.

## Main definitions
- `IsScalarBackground`, `scalarResidual`, `ScalarFirstOrder`

## Main results
- `satisfiesEinsteinEquation_scalarBackground_iff`
- `hasDerivAt_scalarResidual`, `firstOrder_einsteinEquation_scalar_iff`

## Not covered
Other gauges and gauge transformations, vector perturbations, a cosmological constant, the field
equations where `φ₀' = 0`, several fields.

## References
- J. M. Bardeen, *Gauge-invariant cosmological perturbations*, Phys. Rev. D 22, 1882 (1980)
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The **background** of a homogeneous scalar field `φ₀` in conformal time: the two Friedmann
equations with `ℋ = a'/a`. -/
structure IsScalarBackground (a : ScaleFactor) (κ : ℝ) (V φ₀ : ℝ → ℝ) : Prop where
  /-- The field is smooth. -/
  smooth : ContDiffOn ℝ ∞ φ₀ a.times
  /-- The potential is differentiable at the values of the field. -/
  differentiable : ∀ η ∈ a.times, DifferentiableAt ℝ V (φ₀ η)
  /-- `3ℋ² = κ (½ φ₀'² + a² V)`. -/
  first : ∀ η ∈ a.times,
    3 * hubbleRate a η ^ 2 = κ * (deriv φ₀ η ^ 2 / 2 + a.toFun η ^ 2 * V (φ₀ η))
  /-- `ℋ² - ℋ' = ½ κ φ₀'²`. -/
  second : ∀ η ∈ a.times,
    hubbleRate a η ^ 2 - deriv (hubbleRate a) η = κ / 2 * deriv φ₀ η ^ 2

/-- The field `φ₀(η) + ε δφ(η, z)`. -/
def perturbedField (φ₀ : ℝ → ℝ) (δφ : ℝ → ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  φ₀ (y 0) + ε * δφ (y 0) (y 3)

variable {a : ScaleFactor} {Φ Ψ δφ : ℝ → ℝ → ℝ} {κ : ℝ} {V φ₀ : ℝ → ℝ} {y : Fin 4 → ℝ}
  {hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ)}
  {hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ)}
  {hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ)}

/-- **The residual of Einstein's equation** `G - κ T` for the metric with the potentials `εΦ`,
`εΨ` and the field `φ₀ + ε δφ`. -/
noncomputable def scalarResidual
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ))
    (κ : ℝ) (V φ₀ : ℝ → ℝ) (δφ : ℝ → ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (perturbedMetric hΦ hΨ ε).einstein y
    - κ • scalarStressEnergy (perturbedMetric hΦ hΨ ε) V (perturbedField φ₀ δφ ε) y

/-- The stress-energy tensor of the field, exactly, for every `ε`. -/
private theorem scalarStressEnergy_perturbed
    (hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ))
    (hφ : DifferentiableAt ℝ φ₀ (y 0)) (hy : y ∈ conformalDomain a) (ε : ℝ) :
    let P := deriv φ₀ (y 0) + ε * timeDeriv δφ (y 0) (y 3)
    let Q := ε * spaceDeriv δφ (y 0) (y 3)
    let A := a.toFun (y 0) ^ 2 * Real.exp (2 * (ε * Φ (y 0) (y 3)))
    let B := a.toFun (y 0) ^ 2 * Real.exp (-(2 * (ε * Ψ (y 0) (y 3))))
    let L := (P ^ 2 / A - Q ^ 2 / B) / 2 - V (φ₀ (y 0) + ε * δφ (y 0) (y 3))
    scalarStressEnergy (perturbedMetric hΦ hΨ ε) V (perturbedField φ₀ δφ ε) y
      = !![P ^ 2 - L * A, 0, 0, P * Q;
          0, L * B, 0, 0;
          0, 0, L * B, 0;
          P * Q, 0, 0, Q ^ 2 + L * B] := by
  intro P Q A B L
  have hg : (perturbedMetric hΦ hΨ ε).toFun y = Matrix.diagonal ![A, -B, -B, -B] := by
    rw [perturbedMetric_toFun hy]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hA : A ≠ 0 := mul_ne_zero (pow_ne_zero 2 (a.ne_zero hy)) (Real.exp_ne_zero _)
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero 2 (a.ne_zero hy)) (Real.exp_ne_zero _)
  have hinv : (perturbedMetric hΦ hΨ ε).inverse y
      = Matrix.diagonal ![A⁻¹, -B⁻¹, -B⁻¹, -B⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hA, hB]
  have hd : (fun c => partialDeriv c (perturbedField φ₀ δφ ε) y) = ![P, 0, 0, Q] := by
    obtain ⟨⟨d, t, z⟩, -, -⟩ := planeFunction_derivatives (z := y 3) hδφ hy
    have dφ : DifferentiableAt ℝ (fun q : ℝ × ℝ => φ₀ q.1) (y 0, y 3) :=
      hφ.comp (f := Prod.fst) (y 0, y 3) differentiableAt_fst
    funext c
    exact partialDeriv_planeFunction (f := fun s t => φ₀ s + ε * δφ s t)
      (dφ.add (d.const_mul ε)) (hφ.hasDerivAt.add (t.const_mul ε)) ((z.const_mul ε).const_add _) c
  have hL : scalarLagrangian (perturbedMetric hΦ hΨ ε) V (perturbedField φ₀ δφ ε) y = L := by
    rw [scalarLagrangian, hd, hinv]
    simp only [dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, perturbedField, L]
    ring
  rw [scalarStressEnergy, hL, hd, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Einstein's equation without the perturbation** is the pair of Friedmann equations. -/
theorem satisfiesEinsteinEquation_scalarBackground_iff
    (hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ))
    (hφ : ∀ η ∈ a.times, DifferentiableAt ℝ φ₀ η) :
    SatisfiesEinsteinEquation (perturbedMetric hΦ hΨ 0) 0 κ
        (scalarStressEnergy (perturbedMetric hΦ hΨ 0) V (perturbedField φ₀ δφ 0))
      ↔ ∀ η ∈ a.times,
        3 * hubbleRate a η ^ 2 = κ * (deriv φ₀ η ^ 2 / 2 + a.toFun η ^ 2 * V (φ₀ η)) ∧
        hubbleRate a η ^ 2 - deriv (hubbleRate a) η = κ / 2 * deriv φ₀ η ^ 2 := by
  have key : ∀ y ∈ conformalDomain a,
      (perturbedMetric hΦ hΨ 0).einstein y - (0 : ℝ) • (perturbedMetric hΦ hΨ 0).toFun y
          = κ • scalarStressEnergy (perturbedMetric hΦ hΨ 0) V (perturbedField φ₀ δφ 0) y
      ↔ 3 * hubbleRate a (y 0) ^ 2
          = κ * (deriv φ₀ (y 0) ^ 2 / 2 + a.toFun (y 0) ^ 2 * V (φ₀ (y 0))) ∧
        -(2 * deriv (hubbleRate a) (y 0) + hubbleRate a (y 0) ^ 2)
          = κ * (deriv φ₀ (y 0) ^ 2 / 2 - a.toFun (y 0) ^ 2 * V (φ₀ (y 0))) := by
    intro y hy
    have h0 : a.toFun (y 0) ≠ 0 := a.ne_zero hy
    have eT : scalarStressEnergy (perturbedMetric hΦ hΨ 0) V (perturbedField φ₀ δφ 0) y
        = Matrix.diagonal fun i => if i = 0
          then deriv φ₀ (y 0) ^ 2 / 2 + a.toFun (y 0) ^ 2 * V (φ₀ (y 0))
          else deriv φ₀ (y 0) ^ 2 / 2 - a.toFun (y 0) ^ 2 * V (φ₀ (y 0)) := by
      rw [scalarStressEnergy_perturbed hδφ (hφ _ hy) hy]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      ring
    rw [zero_smul, sub_zero, einstein_perturbedMetric_zero hy, eT, ← Matrix.diagonal_smul]
    constructor
    · intro h
      have h' := Matrix.diagonal_injective h
      exact ⟨by simpa using congrFun h' 0, by simpa using congrFun h' 3⟩
    · rintro ⟨h1, h2⟩
      congr 1
      funext i
      fin_cases i <;> simp [h1, h2]
  constructor
  · intro h η hη
    obtain ⟨h1, h2⟩ := (key ![η, 0, 0, 0] hη).1 (h _ hη)
    simp only [Matrix.cons_val_zero] at h1 h2
    exact ⟨h1, by linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2⟩
  · intro h y hy
    obtain ⟨h1, h2⟩ := h (y 0) hy
    exact (key y hy).2 ⟨h1, by linear_combination (2 : ℝ) * h2 - h1⟩

/-- The equations of the **perturbations to first order** at the point `(η, z)`. -/
structure ScalarFirstOrder (a : ScaleFactor) (κ : ℝ) (V φ₀ : ℝ → ℝ) (Φ Ψ δφ : ℝ → ℝ → ℝ)
    (η z : ℝ) : Prop where
  /-- `∂²Φ = ∂²Ψ`: there is no anisotropic stress. -/
  anisotropy : spaceDeriv (spaceDeriv Φ) η z = spaceDeriv (spaceDeriv Ψ) η z
  /-- The momentum equation, the component `03`. -/
  momentum : spaceDeriv (timeDeriv Ψ) η z + hubbleRate a η * spaceDeriv Φ η z
    = κ / 2 * deriv φ₀ η * spaceDeriv δφ η z
  /-- The energy equation, the component `00`. -/
  energy : spaceDeriv (spaceDeriv Ψ) η z
      - 3 * hubbleRate a η * (timeDeriv Ψ η z + hubbleRate a η * Φ η z)
    = κ / 2 * (-(deriv φ₀ η ^ 2 * Φ η z) + deriv φ₀ η * timeDeriv δφ η z
      + a.toFun η ^ 2 * deriv V (φ₀ η) * δφ η z)
  /-- The pressure equation, the spatial components. -/
  pressure : timeDeriv (timeDeriv Ψ) η z
      + hubbleRate a η * (2 * timeDeriv Ψ η z + timeDeriv Φ η z)
      + (2 * deriv (hubbleRate a) η + hubbleRate a η ^ 2) * Φ η z
      + (spaceDeriv (spaceDeriv Φ) η z - spaceDeriv (spaceDeriv Ψ) η z) / 2
    = κ / 2 * (-(deriv φ₀ η ^ 2 * Φ η z) + deriv φ₀ η * timeDeriv δφ η z
      - a.toFun η ^ 2 * deriv V (φ₀ η) * δφ η z)

/-- The derivative of the stress-energy tensor of the perturbed field. -/
private theorem hasDerivAt_scalarStressEnergy_perturbed
    (hb : IsScalarBackground a κ V φ₀)
    (hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ))
    (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    let f := deriv φ₀ (y 0)
    let V' := a.toFun (y 0) ^ 2 * deriv V (φ₀ (y 0)) * δφ (y 0) (y 3)
    let dρ := -(f ^ 2 * Φ (y 0) (y 3)) + f * timeDeriv δφ (y 0) (y 3) + V'
    let dp := -(f ^ 2 * Φ (y 0) (y 3)) + f * timeDeriv δφ (y 0) (y 3) - V'
    let ρ := f ^ 2 / 2 + a.toFun (y 0) ^ 2 * V (φ₀ (y 0))
    let p := f ^ 2 / 2 - a.toFun (y 0) ^ 2 * V (φ₀ (y 0))
    let t11 := dp - 2 * Ψ (y 0) (y 3) * p
    let t03 := f * spaceDeriv δφ (y 0) (y 3)
    HasDerivAt
      (fun ε => scalarStressEnergy (perturbedMetric hΦ hΨ ε) V (perturbedField φ₀ δφ ε) y b d)
      (!![dρ + 2 * Φ (y 0) (y 3) * ρ, 0, 0, t03;
          0, t11, 0, 0;
          0, 0, t11, 0;
          t03, 0, 0, t11] b d) 0 := by
  intro f V' dρ dp ρ p t11 t03
  have hy' : y 0 ∈ a.times := hy
  have hφ : DifferentiableAt ℝ φ₀ (y 0) :=
    ((hb.smooth.contDiffAt (a.isOpen_times.mem_nhds hy')).differentiableAt (by simp))
  set ft := timeDeriv δφ (y 0) (y 3)
  set fz := spaceDeriv δφ (y 0) (y 3)
  set P0 := Φ (y 0) (y 3)
  set S0 := Ψ (y 0) (y 3)
  set d0 := δφ (y 0) (y 3)
  set A := a.toFun (y 0)
  set W := V (φ₀ (y 0))
  set W' := deriv V (φ₀ (y 0))
  have hA : A ≠ 0 := a.ne_zero hy
  have hid := hasDerivAt_id (0 : ℝ)
  have hl : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using hid.mul_const c
  have dP : HasDerivAt (fun ε : ℝ => f + ε * ft) ft 0 := (hl ft).const_add f
  have dQ : HasDerivAt (fun ε : ℝ => ε * fz) fz 0 := hl fz
  have dV : HasDerivAt (fun ε : ℝ => V (φ₀ (y 0) + ε * d0)) (W' * d0) 0 := by
    have h : HasDerivAt V W' (φ₀ (y 0) + 0 * d0) := by
      rw [zero_mul, add_zero]
      exact (hb.differentiable _ hy').hasDerivAt
    exact h.comp (0 : ℝ) ((hl d0).const_add _)
  -- the entries of the stress-energy tensor in a form without quotients
  have eq_ : ∀ ε : ℝ, Real.exp (2 * (ε * (P0 + S0)))
      = Real.exp (2 * (ε * P0)) / Real.exp (-(2 * (ε * S0))) := fun ε => by
    rw [← Real.exp_sub]
    exact congrArg _ (by ring)
  have eq' : ∀ ε : ℝ, Real.exp (-(2 * (ε * (P0 + S0))))
      = Real.exp (-(2 * (ε * S0))) / Real.exp (2 * (ε * P0)) := fun ε => by
    rw [← Real.exp_sub]
    exact congrArg _ (by ring)
  set L0 := fun ε : ℝ => (f + ε * ft) ^ 2 / 2 + (ε * fz) ^ 2 * Real.exp (2 * (ε * (P0 + S0))) / 2
    + A ^ 2 * Real.exp (2 * (ε * P0)) * V (φ₀ (y 0) + ε * d0) with hL0
  set L1 := fun ε : ℝ => (f + ε * ft) ^ 2 * Real.exp (-(2 * (ε * (P0 + S0)))) / 2
    - (ε * fz) ^ 2 / 2 - A ^ 2 * Real.exp (-(2 * (ε * S0))) * V (φ₀ (y 0) + ε * d0) with hL1
  have eT : ∀ ε, scalarStressEnergy (perturbedMetric hΦ hΨ ε) V (perturbedField φ₀ δφ ε) y
      = !![L0 ε, 0, 0, (f + ε * ft) * (ε * fz);
          0, L1 ε, 0, 0;
          0, 0, L1 ε, 0;
          (f + ε * ft) * (ε * fz), 0, 0, (ε * fz) ^ 2 + L1 ε] := by
    intro ε
    rw [scalarStressEnergy_perturbed hδφ hφ hy]
    have h1 := Real.exp_ne_zero (2 * (ε * P0))
    have h2 := Real.exp_ne_zero (-(2 * (ε * S0)))
    have ha : a.toFun (y 0) ≠ 0 := a.ne_zero hy
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L0, L1, eq_, eq', A, P0, S0, ft, fz, d0, f] <;>
      field_simp
    ring
  have dL0 : HasDerivAt L0 (f * ft + 2 * P0 * A ^ 2 * W + A ^ 2 * W' * d0) 0 := by
    have dE : HasDerivAt (fun ε : ℝ => Real.exp (2 * (ε * (P0 + S0)))) (2 * (P0 + S0)) 0 := by
      simpa using ((hl (P0 + S0)).const_mul 2).exp
    have dF : HasDerivAt (fun ε : ℝ => Real.exp (2 * (ε * P0))) (2 * P0) 0 := by
      simpa using ((hl P0).const_mul 2).exp
    refine ((((dP.pow 2).div_const 2).add (((dQ.pow 2).mul dE).div_const 2)).add
      ((dF.const_mul (A ^ 2)).mul dV)).congr_deriv ?_
    simp [W]
    ring
  have dL1 : HasDerivAt L1
      (f * ft - (P0 + S0) * f ^ 2 + 2 * S0 * A ^ 2 * W - A ^ 2 * W' * d0) 0 := by
    have dE : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * (P0 + S0))))) (-(2 * (P0 + S0))) 0 := by
      simpa using (((hl (P0 + S0)).const_mul 2).fun_neg).exp
    have dF : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * S0)))) (-(2 * S0)) 0 := by
      simpa using (((hl S0).const_mul 2).fun_neg).exp
    refine (((((dP.pow 2).mul dE).div_const 2).sub ((dQ.pow 2).div_const 2)).sub
      ((dF.const_mul (A ^ 2)).mul dV)).congr_deriv ?_
    simp [W]
    ring
  have dPQ : HasDerivAt (fun ε : ℝ => (f + ε * ft) * (ε * fz)) (f * fz) 0 := by
    refine (dP.mul dQ).congr_deriv ?_
    simp
  have dQ2 : HasDerivAt (fun ε : ℝ => (ε * fz) ^ 2 + L1 ε)
      (f * ft - (P0 + S0) * f ^ 2 + 2 * S0 * A ^ 2 * W - A ^ 2 * W' * d0) 0 := by
    refine ((dQ.pow 2).add dL1).congr_deriv ?_
    simp
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have e00 : dρ + 2 * Φ (y 0) (y 3) * ρ = f * ft + 2 * P0 * A ^ 2 * W + A ^ 2 * W' * d0 := by
    simp only [dρ, ρ, V', P0, A, W, W', d0, ft]
    ring
  have e11 : t11 = f * ft - (P0 + S0) * f ^ 2 + 2 * S0 * A ^ 2 * W - A ^ 2 * W' * d0 := by
    simp only [t11, dp, p, V', P0, S0, A, W, W', d0, ft]
    ring
  rw [e00, e11]
  simp only [eT]
  fin_cases b <;> fin_cases d
  exacts [dL0, h0, h0, dPQ, h0, dL1, h0, h0, h0, h0, dL1, h0, dPQ, h0, h0, dQ2]

/-- **The first order of Einstein's equation** with a scalar field: the derivative of `G - κT` in
`ε`, all components. The entries are twice the differences of the two sides of the equations in
`ScalarFirstOrder` (the component `33` without the term `∂²(Φ - Ψ)`). -/
theorem hasDerivAt_scalarResidual (hb : IsScalarBackground a κ V φ₀)
    (hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ))
    (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    let H := hubbleRate a (y 0)
    let H' := deriv (hubbleRate a) (y 0)
    let f := deriv φ₀ (y 0)
    let V' := a.toFun (y 0) ^ 2 * deriv V (φ₀ (y 0)) * δφ (y 0) (y 3)
    let E00 := spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
      - 3 * H * (timeDeriv Ψ (y 0) (y 3) + H * Φ (y 0) (y 3))
      - κ / 2 * (-(f ^ 2 * Φ (y 0) (y 3)) + f * timeDeriv δφ (y 0) (y 3) + V')
    let E03 := spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3)
      - κ / 2 * f * spaceDeriv δφ (y 0) (y 3)
    let E33 := timeDeriv (timeDeriv Ψ) (y 0) (y 3)
      + H * (2 * timeDeriv Ψ (y 0) (y 3) + timeDeriv Φ (y 0) (y 3))
      + (2 * H' + H ^ 2) * Φ (y 0) (y 3)
      - κ / 2 * (-(f ^ 2 * Φ (y 0) (y 3)) + f * timeDeriv δφ (y 0) (y 3) - V')
    let E11 := E33
      + (spaceDeriv (spaceDeriv Φ) (y 0) (y 3) - spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)) / 2
    HasDerivAt (fun ε => scalarResidual hΦ hΨ κ V φ₀ δφ ε y b d)
      (!![2 * E00, 0, 0, 2 * E03;
          0, 2 * E11, 0, 0;
          0, 0, 2 * E11, 0;
          2 * E03, 0, 0, 2 * E33] b d) 0 := by
  intro H H' f V' E00 E03 E33 E11
  have h := hasDerivAt_einstein_sub_perturbed (hΦ := hΦ) (hΨ := hΨ) hy b d
    (κ := κ) (q := -(f * spaceDeriv δφ (y 0) (y 3)))
    (by simpa only [neg_neg] using
      hasDerivAt_scalarStressEnergy_perturbed (hΦ := hΦ) (hΨ := hΨ) hb hδφ hy b d)
    (hb.first (y 0) hy) (by rw [hb.second (y 0) hy]; ring)
  refine h.congr_deriv ?_
  have e : E03 = spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3)
      + κ / 2 * -(f * spaceDeriv δφ (y 0) (y 3)) := by
    simp only [E03]
    ring
  rw [e]

/-- **Einstein's equation to first order** holds at a point exactly if the four equations of
`ScalarFirstOrder` do. -/
theorem firstOrder_einsteinEquation_scalar_iff (hb : IsScalarBackground a κ V φ₀)
    (hδφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => δφ p.1 p.2) (a.times ×ˢ univ))
    (hy : y ∈ conformalDomain a) :
    (∀ b d, HasDerivAt (fun ε => scalarResidual hΦ hΨ κ V φ₀ δφ ε y b d) 0 0)
      ↔ ScalarFirstOrder a κ V φ₀ Φ Ψ δφ (y 0) (y 3) := by
  have key := hasDerivAt_scalarResidual (hΦ := hΦ) (hΨ := hΨ) hb hδφ hy
  constructor
  · intro h
    have e00 := (key 0 0).unique (h 0 0)
    have e03 := (key 0 3).unique (h 0 3)
    have e11 := (key 1 1).unique (h 1 1)
    have e33 := (key 3 3).unique (h 3 3)
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, Matrix.empty_val'] at e00 e03 e11 e33
    have ha : spaceDeriv (spaceDeriv Φ) (y 0) (y 3) = spaceDeriv (spaceDeriv Ψ) (y 0) (y 3) := by
      linear_combination e11 - e33
    exact ⟨ha, by linear_combination (1 / 2 : ℝ) * e03, by linear_combination (1 / 2 : ℝ) * e00,
      by linear_combination (1 / 2 : ℝ) * e33 + (1 / 2 : ℝ) * ha⟩
  · intro h b d
    refine (key b d).congr_deriv ?_
    have ha := h.anisotropy
    have h03 := h.momentum
    have h00 := h.energy
    have h33 := h.pressure
    fin_cases b <;> fin_cases d <;> simp
    · linear_combination h00
    · linear_combination h03
    · linear_combination h33
    · linear_combination h33
    · linear_combination h03
    · linear_combination h33 - (1 / 2 : ℝ) * ha

end PhysicsMath.Relativity.Cosmology
