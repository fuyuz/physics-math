module

public import PhysicsMath.Relativity.Cosmology.Friedmann
public import PhysicsMath.Relativity.Cosmology.Perturbations.PerturbedMetric

/-!
# Perturbations of an expanding universe with a perfect fluid

The metric of `PerturbedMetric.lean` with a perfect fluid of energy density `ρ(η) + ε δρ` and
pressure `p(η) + ε δp` that moves with the velocity `u = ((1 - εΦ)/a, 0, 0, ε v/a)`, normalized to
first order. For `ε = 0` Einstein's equation says `3ℋ² = κ a² ρ` and `ℋ² - ℋ' = ½ κ a² (ρ + p)`.
To first order in `ε` it says

- `∂²(Φ - Ψ) = 0`
- `∂_z (Ψ̇ + ℋΦ) = -½ κ a² (ρ + p) v`
- `∂²Ψ - 3ℋ (Ψ̇ + ℋΦ) = ½ κ a² δρ`
- `Ψ̈ + ℋ (2Ψ̇ + Φ̇) + (2ℋ' + ℋ²) Φ + ½ ∂²(Φ - Ψ) = ½ κ a² δp`

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`.

## Inputs
The form of the metric (longitudinal gauge), the matter as a perfect fluid, and the velocity along
`z`. The Einstein tensor and the stress-energy tensor are exact for every `ε`; the equations for
the perturbations are the first order in `ε`, which is the approximation. The velocity is
normalized only to that order.

## Main definitions
- `IsFluidBackground`, `fluidVelocity`, `fluidResidual`, `FluidFirstOrder`

## Main results
- `hasDerivAt_fluidVelocity_norm`
- `satisfiesEinsteinEquation_fluidBackground_iff`
- `IsFluidBackground.deriv_density`: `ρ' = -3ℋ (ρ + p)`
- `hasDerivAt_fluidResidual`, `firstOrder_einsteinEquation_fluid_iff`

## Not covered
Other gauges, vector perturbations, anisotropic stresses, several fluids with different
velocities.

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- J. M. Bardeen, *Gauge-invariant cosmological perturbations*, Phys. Rev. D 22, 1882 (1980)
- H. Kodama, M. Sasaki, *Cosmological Perturbation Theory*, Prog. Theor. Phys. Suppl. 78, 1 (1984)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The **background** of a perfect fluid in conformal time, with the square `c² = p'/ρ'` of the
speed of sound. -/
structure IsFluidBackground (a : ScaleFactor) (κ : ℝ) (ρ pr c2 : ℝ → ℝ) : Prop where
  /-- The energy density is differentiable. -/
  differentiable : ∀ η ∈ a.times, DifferentiableAt ℝ ρ η
  /-- `3ℋ² = κ a² ρ`. -/
  first : ∀ η ∈ a.times, 3 * hubbleRate a η ^ 2 = κ * (a.toFun η ^ 2 * ρ η)
  /-- `ℋ² - ℋ' = ½ κ a² (ρ + p)`. -/
  second : ∀ η ∈ a.times,
    hubbleRate a η ^ 2 - deriv (hubbleRate a) η = κ / 2 * (a.toFun η ^ 2 * (ρ η + pr η))
  /-- `p' = c² ρ'`. -/
  sound : ∀ η ∈ a.times, HasDerivAt pr (c2 η * deriv ρ η) η

variable {a : ScaleFactor} {Φ Ψ δρ δp v : ℝ → ℝ → ℝ} {κ η : ℝ} {ρ pr c2 : ℝ → ℝ}
  {y : Fin 4 → ℝ}
  {hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ)}
  {hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ)}

/-- **Conservation of energy** of the background, `ρ' = -3ℋ (ρ + p)`. -/
theorem IsFluidBackground.deriv_density (hb : IsFluidBackground a κ ρ pr c2) (hκ : κ ≠ 0)
    (hη : η ∈ a.times) : deriv ρ η = -(3 * hubbleRate a η * (ρ η + pr η)) := by
  have hH : HasDerivAt (hubbleRate a) (deriv (hubbleRate a) η) η :=
    (hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt
  have h1 := (hH.pow 2).const_mul 3
  have h2 := (((a.hasDerivAt hη).pow 2).mul (hb.differentiable η hη).hasDerivAt).const_mul κ
  have e : (fun s => 3 * hubbleRate a s ^ 2) =ᶠ[𝓝 η] fun s => κ * (a.toFun s ^ 2 * ρ s) :=
    Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) hb.first
  have h := h1.unique (h2.congr_of_eventuallyEq e)
  have ha : deriv a.toFun η = hubbleRate a η * a.toFun η :=
    (div_mul_cancel₀ _ (a.ne_zero hη)).symm
  simp only [Pi.pow_apply] at h
  rw [ha] at h
  push_cast at h
  refine mul_left_cancel₀ (mul_ne_zero hκ (pow_ne_zero 2 (a.ne_zero hη))) ?_
  linear_combination (-1 : ℝ) * h + (2 * hubbleRate a η) * hb.first η hη
    - (6 * hubbleRate a η) * hb.second η hη

/-- The velocity `u = ((1 - εΦ)/a, 0, 0, ε v/a)` of the fluid. -/
noncomputable def fluidVelocity (a : ScaleFactor) (Φ v : ℝ → ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![(1 - ε * Φ (y 0) (y 3)) / a.toFun (y 0), 0, 0, ε * v (y 0) (y 3) / a.toFun (y 0)]

/-- **The residual of Einstein's equation** `G - κ T` for the metric with the potentials `εΦ`,
`εΨ` and the perturbed fluid. -/
noncomputable def fluidResidual
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ))
    (κ : ℝ) (ρ pr : ℝ → ℝ) (δρ δp v : ℝ → ℝ → ℝ) (ε : ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (perturbedMetric hΦ hΨ ε).einstein y
    - κ • perfectFluid (perturbedMetric hΦ hΨ ε) (ρ (y 0) + ε * δρ (y 0) (y 3))
      (pr (y 0) + ε * δp (y 0) (y 3)) (fluidVelocity a Φ v ε y) y

/-- **The velocity is normalized to first order**: `g(u, u) = 1 + O(ε²)`. -/
theorem hasDerivAt_fluidVelocity_norm (hy : y ∈ conformalDomain a) :
    let N := fun ε => fluidVelocity a Φ v ε y
      ⬝ᵥ ((perturbedMetric hΦ hΨ ε).toFun y *ᵥ fluidVelocity a Φ v ε y)
    N 0 = 1 ∧ HasDerivAt N 0 0 := by
  intro N
  set P := Φ (y 0) (y 3)
  set S := Ψ (y 0) (y 3)
  set w := v (y 0) (y 3)
  have ha := a.ne_zero hy
  have e : N = fun ε => (1 - ε * P) ^ 2 * Real.exp (2 * (ε * P))
      - (ε * w) ^ 2 * Real.exp (-(2 * (ε * S))) := by
    funext ε
    simp only [N, perturbedMetric_toFun hy, dotProduct, Fin.sum_univ_four,
      Matrix.mulVec_diagonal, fluidVelocity, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte, P, S, w]
    field_simp
    ring
  have hl : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  refine ⟨by simp [e], ?_⟩
  rw [e]
  refine (((((hl P).const_sub 1).pow 2).mul ((hl P).const_mul 2).exp).sub
    (((hl w).pow 2).mul ((hl S).const_mul 2).neg.exp)).congr_deriv ?_
  simp

/-- The stress-energy tensor of the fluid, exactly, for every `ε`. -/
private theorem perfectFluid_perturbed (hy : y ∈ conformalDomain a) (ε e q : ℝ) :
    let A := a.toFun (y 0) ^ 2 * Real.exp (2 * (ε * Φ (y 0) (y 3)))
    let B := a.toFun (y 0) ^ 2 * Real.exp (-(2 * (ε * Ψ (y 0) (y 3))))
    let U := A * ((1 - ε * Φ (y 0) (y 3)) / a.toFun (y 0))
    let W := -(B * (ε * v (y 0) (y 3) / a.toFun (y 0)))
    perfectFluid (perturbedMetric hΦ hΨ ε) e q (fluidVelocity a Φ v ε y) y
      = !![(e + q) * U ^ 2 - q * A, 0, 0, (e + q) * U * W;
          0, q * B, 0, 0;
          0, 0, q * B, 0;
          (e + q) * U * W, 0, 0, (e + q) * W ^ 2 + q * B] := by
  intro A B U W
  have hg : (perturbedMetric hΦ hΨ ε).toFun y = Matrix.diagonal ![A, -B, -B, -B] := by
    rw [perturbedMetric_toFun hy]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hu : (perturbedMetric hΦ hΨ ε).toFun y *ᵥ fluidVelocity a Φ v ε y = ![U, 0, 0, W] := by
    rw [hg]
    funext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [fluidVelocity, U, W]
  rw [perfectFluid, hu, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, mul_assoc, mul_comm W U]

/-- **Einstein's equation without the perturbation** is the pair of Friedmann equations in
conformal time. -/
theorem satisfiesEinsteinEquation_fluidBackground_iff :
    SatisfiesEinsteinEquation (perturbedMetric hΦ hΨ 0) 0 κ
        (fun y => perfectFluid (perturbedMetric hΦ hΨ 0) (ρ (y 0)) (pr (y 0))
          (fluidVelocity a Φ v 0 y) y)
      ↔ ∀ η ∈ a.times,
        3 * hubbleRate a η ^ 2 = κ * (a.toFun η ^ 2 * ρ η) ∧
        hubbleRate a η ^ 2 - deriv (hubbleRate a) η
          = κ / 2 * (a.toFun η ^ 2 * (ρ η + pr η)) := by
  have key : ∀ y ∈ conformalDomain a,
      (perturbedMetric hΦ hΨ 0).einstein y - (0 : ℝ) • (perturbedMetric hΦ hΨ 0).toFun y
          = κ • perfectFluid (perturbedMetric hΦ hΨ 0) (ρ (y 0)) (pr (y 0))
            (fluidVelocity a Φ v 0 y) y
      ↔ 3 * hubbleRate a (y 0) ^ 2 = κ * (a.toFun (y 0) ^ 2 * ρ (y 0)) ∧
        -(2 * deriv (hubbleRate a) (y 0) + hubbleRate a (y 0) ^ 2)
          = κ * (a.toFun (y 0) ^ 2 * pr (y 0)) := by
    intro y hy
    have ha : a.toFun (y 0) ≠ 0 := a.ne_zero hy
    have eT : perfectFluid (perturbedMetric hΦ hΨ 0) (ρ (y 0)) (pr (y 0))
          (fluidVelocity a Φ v 0 y) y
        = Matrix.diagonal fun i => if i = 0 then a.toFun (y 0) ^ 2 * ρ (y 0)
          else a.toFun (y 0) ^ 2 * pr (y 0) := by
      rw [perfectFluid_perturbed hy]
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

/-- The equations of the **perturbations of a fluid to first order** at the point `(η, z)`. -/
structure FluidFirstOrder (a : ScaleFactor) (κ : ℝ) (ρ pr : ℝ → ℝ) (Φ Ψ δρ δp v : ℝ → ℝ → ℝ)
    (η z : ℝ) : Prop where
  /-- `∂²Φ = ∂²Ψ`: there is no anisotropic stress. -/
  anisotropy : spaceDeriv (spaceDeriv Φ) η z = spaceDeriv (spaceDeriv Ψ) η z
  /-- The momentum equation, the component `03`. -/
  momentum : spaceDeriv (timeDeriv Ψ) η z + hubbleRate a η * spaceDeriv Φ η z
    = -(κ / 2 * (a.toFun η ^ 2 * (ρ η + pr η)) * v η z)
  /-- The energy equation, the component `00`. -/
  energy : spaceDeriv (spaceDeriv Ψ) η z
      - 3 * hubbleRate a η * (timeDeriv Ψ η z + hubbleRate a η * Φ η z)
    = κ / 2 * (a.toFun η ^ 2 * δρ η z)
  /-- The pressure equation, the spatial components. -/
  pressure : timeDeriv (timeDeriv Ψ) η z
      + hubbleRate a η * (2 * timeDeriv Ψ η z + timeDeriv Φ η z)
      + (2 * deriv (hubbleRate a) η + hubbleRate a η ^ 2) * Φ η z
      + (spaceDeriv (spaceDeriv Φ) η z - spaceDeriv (spaceDeriv Ψ) η z) / 2
    = κ / 2 * (a.toFun η ^ 2 * δp η z)

/-- The derivative of the stress-energy tensor of the perturbed fluid. -/
private theorem hasDerivAt_perfectFluid_fluidVelocity (ρ pr : ℝ → ℝ) (δρ δp v : ℝ → ℝ → ℝ)
    (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    let A2 := a.toFun (y 0) ^ 2
    let t11 := A2 * δp (y 0) (y 3) - 2 * Ψ (y 0) (y 3) * (A2 * pr (y 0))
    let t03 := -(A2 * (ρ (y 0) + pr (y 0)) * v (y 0) (y 3))
    HasDerivAt (fun ε => perfectFluid (perturbedMetric hΦ hΨ ε) (ρ (y 0) + ε * δρ (y 0) (y 3))
        (pr (y 0) + ε * δp (y 0) (y 3)) (fluidVelocity a Φ v ε y) y b d)
      (!![A2 * δρ (y 0) (y 3) + 2 * Φ (y 0) (y 3) * (A2 * ρ (y 0)), 0, 0, t03;
          0, t11, 0, 0;
          0, 0, t11, 0;
          t03, 0, 0, t11] b d) 0 := by
  intro A2 t11 t03
  set P := Φ (y 0) (y 3) with hP
  set S := Ψ (y 0) (y 3) with hS
  set w := v (y 0) (y 3) with hw
  set r := ρ (y 0)
  set q := pr (y 0)
  set dr := δρ (y 0) (y 3)
  set dq := δp (y 0) (y 3)
  have ha : a.toFun (y 0) ≠ 0 := a.ne_zero hy
  have hl : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
  set A := fun ε : ℝ => a.toFun (y 0) ^ 2 * Real.exp (2 * (ε * P)) with hA
  set B := fun ε : ℝ => a.toFun (y 0) ^ 2 * Real.exp (-(2 * (ε * S))) with hB
  set U := fun ε : ℝ => A ε * ((1 - ε * P) / a.toFun (y 0)) with hU
  set W := fun ε : ℝ => -(B ε * (ε * w / a.toFun (y 0))) with hW
  set e := fun ε : ℝ => r + ε * dr with he
  set f := fun ε : ℝ => q + ε * dq with hf
  have eT : ∀ ε, perfectFluid (perturbedMetric hΦ hΨ ε) (r + ε * dr) (q + ε * dq)
      (fluidVelocity a Φ v ε y) y
      = !![(e ε + f ε) * U ε ^ 2 - f ε * A ε, 0, 0, (e ε + f ε) * U ε * W ε;
          0, f ε * B ε, 0, 0;
          0, 0, f ε * B ε, 0;
          (e ε + f ε) * U ε * W ε, 0, 0, (e ε + f ε) * W ε ^ 2 + f ε * B ε] := fun ε =>
    perfectFluid_perturbed hy ε _ _
  have de : HasDerivAt e dr 0 := (hl dr).const_add r
  have df : HasDerivAt f dq 0 := (hl dq).const_add q
  have dA : HasDerivAt A (a.toFun (y 0) ^ 2 * (2 * P)) 0 := by
    refine (((hl P).const_mul 2).exp.const_mul _).congr_deriv ?_
    simp
  have dB : HasDerivAt B (-(a.toFun (y 0) ^ 2 * (2 * S))) 0 := by
    refine (((hl S).const_mul 2).neg.exp.const_mul _).congr_deriv ?_
    simp
  have A0 : A 0 = a.toFun (y 0) ^ 2 := by simp [A]
  have B0 : B 0 = a.toFun (y 0) ^ 2 := by simp [B]
  have dU : HasDerivAt U (a.toFun (y 0) * P) 0 := by
    refine (dA.mul (((hl P).const_sub 1).div_const _)).congr_deriv ?_
    rw [A0]
    field_simp
    ring
  have U0 : U 0 = a.toFun (y 0) := by
    simp only [U, A0, zero_mul, sub_zero]
    field_simp
  have dW : HasDerivAt W (-(a.toFun (y 0) * w)) 0 := by
    refine (dB.mul ((hl w).div_const _)).neg.congr_deriv ?_
    rw [B0, zero_mul, zero_div, mul_zero, zero_add]
    field_simp
  have W0 : W 0 = 0 := by simp [W]
  have e0 : e 0 = r := by simp [e]
  have f0 : f 0 = q := by simp [f]
  have d00 : HasDerivAt (fun ε => (e ε + f ε) * U ε ^ 2 - f ε * A ε)
      (A2 * dr + 2 * P * (A2 * r)) 0 := by
    refine (((de.add df).mul (dU.pow 2)).sub (df.mul dA)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, U0, A0, e0, f0, A2]
    push_cast
    ring
  have d03 : HasDerivAt (fun ε => (e ε + f ε) * U ε * W ε) (-(A2 * (r + q) * w)) 0 := by
    refine (((de.add df).mul dU).mul dW).congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, U0, W0, e0, f0, A2]
    ring
  have d11 : HasDerivAt (fun ε => f ε * B ε) (A2 * dq - 2 * S * (A2 * q)) 0 := by
    refine (df.mul dB).congr_deriv ?_
    rw [B0, f0]
    ring
  have d33 : HasDerivAt (fun ε => (e ε + f ε) * W ε ^ 2 + f ε * B ε)
      (A2 * dq - 2 * S * (A2 * q)) 0 := by
    refine (((de.add df).mul (dW.pow 2)).add d11).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, W0]
    push_cast
    ring
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  simp only [eT]
  fin_cases b <;> fin_cases d
  exacts [d00, h0, h0, d03, h0, d11, h0, h0, h0, h0, d11, h0, d03, h0, h0, d33]

/-- **The first order of Einstein's equation** with a fluid: the derivative of `G - κT` in `ε`,
all components. The entries are twice the differences of the two sides of the equations in
`FluidFirstOrder` (the component `33` without the term `∂²(Φ - Ψ)`). -/
theorem hasDerivAt_fluidResidual (hb : IsFluidBackground a κ ρ pr c2)
    (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    let H := hubbleRate a (y 0)
    let H' := deriv (hubbleRate a) (y 0)
    let A2 := a.toFun (y 0) ^ 2
    let E00 := spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
      - 3 * H * (timeDeriv Ψ (y 0) (y 3) + H * Φ (y 0) (y 3))
      - κ / 2 * (A2 * δρ (y 0) (y 3))
    let E03 := spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3)
      + κ / 2 * (A2 * (ρ (y 0) + pr (y 0))) * v (y 0) (y 3)
    let E33 := timeDeriv (timeDeriv Ψ) (y 0) (y 3)
      + H * (2 * timeDeriv Ψ (y 0) (y 3) + timeDeriv Φ (y 0) (y 3))
      + (2 * H' + H ^ 2) * Φ (y 0) (y 3) - κ / 2 * (A2 * δp (y 0) (y 3))
    let E11 := E33
      + (spaceDeriv (spaceDeriv Φ) (y 0) (y 3) - spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)) / 2
    HasDerivAt (fun ε => fluidResidual hΦ hΨ κ ρ pr δρ δp v ε y b d)
      (!![2 * E00, 0, 0, 2 * E03;
          0, 2 * E11, 0, 0;
          0, 0, 2 * E11, 0;
          2 * E03, 0, 0, 2 * E33] b d) 0 := by
  intro H H' A2 E00 E03 E33 E11
  have h := hasDerivAt_einstein_sub_perturbed (hΦ := hΦ) (hΨ := hΨ) hy b d
    (hasDerivAt_perfectFluid_fluidVelocity (hΦ := hΦ) (hΨ := hΨ) ρ pr δρ δp v hy b d)
    (κ := κ) (hb.first (y 0) hy) (by rw [hb.second (y 0) hy, mul_add])
  refine h.congr_deriv ?_
  have e : E03 = spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3)
      + κ / 2 * (A2 * (ρ (y 0) + pr (y 0)) * v (y 0) (y 3)) := by
    simp only [E03]
    ring
  rw [e]

/-- **Einstein's equation to first order** holds at a point exactly if the four equations of
`FluidFirstOrder` do. -/
theorem firstOrder_einsteinEquation_fluid_iff (hb : IsFluidBackground a κ ρ pr c2)
    (hy : y ∈ conformalDomain a) :
    (∀ b d, HasDerivAt (fun ε => fluidResidual hΦ hΨ κ ρ pr δρ δp v ε y b d) 0 0)
      ↔ FluidFirstOrder a κ ρ pr Φ Ψ δρ δp v (y 0) (y 3) := by
  have key := hasDerivAt_fluidResidual (hΦ := hΦ) (hΨ := hΨ) (δρ := δρ) (δp := δp) (v := v) hb hy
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
