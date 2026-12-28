module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A charged particle in the plane in a uniform magnetic field

A particle of charge `q` and mass `m` moves in the plane, in a magnetic field `B` perpendicular to
it. With a vector potential `A` of the field, `∂_x A_y - ∂_y A_x = B`, the kinetic momentum is
`π = p - q A`, `p = -iħ ∇`, and the Hamiltonian is `π²/2m`. The two components of `π` do not
commute, `[π_x, π_y] = iħqB`; the consequences are in `Operators.lean`.

The product `qB` is taken to be positive. The other sign is obtained by the reflection
`y ↦ -y`, which reverses the field; it is not treated.

## Physical assumptions
The description of the system: the field is uniform and given, momentum is `-iħ∇`, the coupling to
the field is minimal (`p ↦ p - qA`), and the Hamiltonian is `π²/2m`. Spin is left out. These
are inputs that describe a particular system, not new postulates.

## Main definitions
- `ChargedParticle`, `cyclotronFreq`, `magneticLength`
- `VectorPotential`, `linearGauge`
- `kineticX`, `kineticY`, `hamiltonianAt`: the operators on functions of the plane

## Main results
- `kinetic_commutator`: `[π_x, π_y] = iħq (∂_x A_y - ∂_y A_x)`
- `kineticX_gauge`, `kineticY_gauge`, `linearGauge_eq_add_grad`: gauge covariance

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open Complex
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.QuantumHall

/-- A charged particle in a uniform magnetic field with `qB > 0`. -/
structure ChargedParticle where
  /-- The charge `q`. -/
  charge : ℝ
  /-- The mass `m`. -/
  mass : ℝ
  /-- The component `B` of the magnetic field perpendicular to the plane. -/
  field : ℝ
  /-- The reduced Planck constant. -/
  hbar : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < hbar
  /-- The orientation: `qB > 0`. -/
  charge_field_pos : 0 < charge * field

variable (p : ChargedParticle)

namespace ChargedParticle

/-- The **cyclotron frequency** `ω_c = qB/m`. -/
noncomputable def cyclotronFreq : ℝ := p.charge * p.field / p.mass

/-- The **magnetic length** `ℓ = √(ħ/qB)`. -/
noncomputable def magneticLength : ℝ := Real.sqrt (p.hbar / (p.charge * p.field))

theorem cyclotronFreq_pos : 0 < p.cyclotronFreq := div_pos p.charge_field_pos p.mass_pos

theorem magneticLength_pos : 0 < p.magneticLength :=
  Real.sqrt_pos.2 (div_pos p.hbar_pos p.charge_field_pos)

/-- `ℓ² = ħ/qB`. -/
theorem magneticLength_sq : p.magneticLength ^ 2 = p.hbar / (p.charge * p.field) :=
  Real.sq_sqrt (div_pos p.hbar_pos p.charge_field_pos).le

theorem charge_ne_zero : p.charge ≠ 0 := left_ne_zero_of_mul p.charge_field_pos.ne'

theorem field_ne_zero : p.field ≠ 0 := right_ne_zero_of_mul p.charge_field_pos.ne'

end ChargedParticle

/-! ### The operators on functions -/

/-- The partial derivative in `x`. -/
noncomputable def partialX (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ := fderiv ℝ ψ r (1, 0)

/-- The partial derivative in `y`. -/
noncomputable def partialY (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ := fderiv ℝ ψ r (0, 1)

/-- The **kinetic momentum** `π_x ψ = -iħ ∂_x ψ - q A_x ψ`. -/
noncomputable def kineticX (A : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  -(I * p.hbar) * partialX ψ r - (p.charge * (A r).1 : ℝ) * ψ r

/-- The **kinetic momentum** `π_y ψ = -iħ ∂_y ψ - q A_y ψ`. -/
noncomputable def kineticY (A : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  -(I * p.hbar) * partialY ψ r - (p.charge * (A r).2 : ℝ) * ψ r

/-- The **Hamiltonian** `π²/2m`. -/
noncomputable def hamiltonianAt (A : ℝ × ℝ → ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  (kineticX p A (kineticX p A ψ) r + kineticY p A (kineticY p A ψ) r) / (2 * p.mass)

/-- A smooth **vector potential** of the uniform field `B`. -/
structure VectorPotential where
  /-- The components `(A_x, A_y)`. -/
  toFun : ℝ × ℝ → ℝ × ℝ
  /-- The potential is smooth. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Its curl is the field: `∂_x A_y - ∂_y A_x = B`. -/
  curl_eq : ∀ r, (fderiv ℝ toFun r (1, 0)).2 - (fderiv ℝ toFun r (0, 1)).1 = p.field

/-- The **linear gauges** `A = (-(1-s) B y, s B x)`: `s = 1/2` is the symmetric gauge, `s = 0` and
`s = 1` are the two Landau gauges. -/
noncomputable def linearGauge (s : ℝ) : VectorPotential p where
  toFun r := (-(1 - s) * p.field * r.2, s * p.field * r.1)
  smooth := (contDiff_const.mul contDiff_snd).prodMk (contDiff_const.mul contDiff_fst)
  curl_eq r := by
    have h : HasFDerivAt (fun r : ℝ × ℝ => (-(1 - s) * p.field * r.2, s * p.field * r.1))
        (((-(1 - s) * p.field) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((s * p.field) • ContinuousLinearMap.fst ℝ ℝ ℝ)) r :=
      (hasFDerivAt_snd.const_mul _).prodMk (hasFDerivAt_fst.const_mul _)
    rw [h.fderiv]
    simp
    ring

theorem linearGauge_apply (s : ℝ) (r : ℝ × ℝ) :
    (linearGauge p s).toFun r = (-(1 - s) * p.field * r.2, s * p.field * r.1) := rfl

/-! ### The commutator and gauge covariance -/

private theorem hasFDerivAt_kinetic {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) {a : ℝ × ℝ → ℝ}
    {a' : ℝ × ℝ →L[ℝ] ℝ} {r : ℝ × ℝ} (ha : HasFDerivAt a a' r) (v : ℝ × ℝ) :
    HasFDerivAt (fun x => -(I * p.hbar) * fderiv ℝ ψ x v - (p.charge * a x : ℝ) * ψ x)
      (-(I * p.hbar) • (fderiv ℝ (fderiv ℝ ψ) r).flip v
        - (((p.charge * a r : ℝ) : ℂ) • fderiv ℝ ψ r
          + ψ r • ofRealCLM.comp (p.charge • a'))) r := by
  have h2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) r) r :=
    (((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) r).hasFDerivAt
  have h1 : HasFDerivAt (fun x => fderiv ℝ ψ x v) ((fderiv ℝ (fderiv ℝ ψ) r).flip v) r := by
    simpa using h2.clm_apply (hasFDerivAt_const v r)
  have h3 : HasFDerivAt (fun x => ((p.charge * a x : ℝ) : ℂ))
      (ofRealCLM.comp (p.charge • a')) r :=
    ofRealCLM.hasFDerivAt.comp r (ha.const_mul p.charge)
  exact (h1.const_mul _).sub (h3.mul ((hψ.differentiable two_ne_zero) r).hasFDerivAt)

/-- **The commutator of the kinetic momenta**: `[π_x, π_y] = iħq (∂_x A_y - ∂_y A_x)`. -/
theorem kinetic_commutator {A : ℝ × ℝ → ℝ × ℝ} {ψ : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A r) (hψ : ContDiff ℝ 2 ψ) :
    kineticX p A (kineticY p A ψ) r - kineticY p A (kineticX p A ψ) r
      = I * p.hbar * p.charge
        * ((fderiv ℝ A r (1, 0)).2 - (fderiv ℝ A r (0, 1)).1 : ℝ) * ψ r := by
  have hx : HasFDerivAt (fun x => (A x).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ A r))
      r := hA.hasFDerivAt.fst
  have hy : HasFDerivAt (fun x => (A x).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ A r))
      r := hA.hasFDerivAt.snd
  have hsymm : fderiv ℝ (fderiv ℝ ψ) r (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ ψ) r (0, 1) (1, 0) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have dY : kineticY p A ψ = fun x => -(I * p.hbar) * fderiv ℝ ψ x (0, 1)
      - (p.charge * (A x).2 : ℝ) * ψ x := rfl
  have dX : kineticX p A ψ = fun x => -(I * p.hbar) * fderiv ℝ ψ x (1, 0)
      - (p.charge * (A x).1 : ℝ) * ψ x := rfl
  have e1 : kineticX p A (kineticY p A ψ) r = -(I * p.hbar) * fderiv ℝ (kineticY p A ψ) r (1, 0)
      - (p.charge * (A r).1 : ℝ) * kineticY p A ψ r := rfl
  have e2 : kineticY p A (kineticX p A ψ) r = -(I * p.hbar) * fderiv ℝ (kineticX p A ψ) r (0, 1)
      - (p.charge * (A r).2 : ℝ) * kineticX p A ψ r := rfl
  rw [e1, e2, dY, dX, (hasFDerivAt_kinetic p hψ hy _).fderiv,
    (hasFDerivAt_kinetic p hψ hx _).fderiv]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    hsymm]
  push_cast
  ring

/-- The phase `e^{iqχ/ħ}` of the gauge transformation with the function `χ`. -/
noncomputable def gaugePhase (χ : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ℂ :=
  exp (I * (p.charge * χ r / p.hbar : ℝ))

/-- The norm of the phase is one: a gauge transformation does not change `|ψ|`. -/
theorem norm_gaugePhase (χ : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ‖gaugePhase p χ r‖ = 1 :=
  norm_exp_I_mul_ofReal _

private theorem fderiv_gaugePhase_mul {χ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hχ : DifferentiableAt ℝ χ r) (hψ : DifferentiableAt ℝ ψ r) (v : ℝ × ℝ) :
    -(I * p.hbar) * fderiv ℝ (fun x => gaugePhase p χ x * ψ x) r v
      = gaugePhase p χ r
        * (-(I * p.hbar) * fderiv ℝ ψ r v + (p.charge * fderiv ℝ χ r v : ℝ) * ψ r) := by
  have h : HasFDerivAt (fun x => ((p.charge * χ x / p.hbar : ℝ) : ℂ))
      (ofRealCLM.comp (p.hbar⁻¹ • p.charge • fderiv ℝ χ r)) r := by
    refine ofRealCLM.hasFDerivAt.comp r ?_
    refine ((hχ.hasFDerivAt.const_mul p.charge).const_mul p.hbar⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)
    exact div_eq_inv_mul _ _
  have he := (h.const_mul I).cexp.mul hψ.hasFDerivAt
  change -(I * p.hbar) * fderiv ℝ ((fun x => exp (I * ((p.charge * χ x / p.hbar : ℝ) : ℂ))) * ψ)
    r v = _
  rw [he.fderiv]
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    smul_eq_mul, gaugePhase]
  push_cast
  field_simp
  linear_combination (-(p.charge * fderiv ℝ χ r v * ψ r : ℂ)) * I_sq

/-- **Gauge covariance**: `π_x (A + ∇χ) (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} π_x(A) ψ`. -/
theorem kineticX_gauge {A A' : ℝ × ℝ → ℝ × ℝ} {χ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hχ : DifferentiableAt ℝ χ r) (hψ : DifferentiableAt ℝ ψ r)
    (hA : (A' r).1 = (A r).1 + fderiv ℝ χ r (1, 0)) :
    kineticX p A' (fun x => gaugePhase p χ x * ψ x) r = gaugePhase p χ r * kineticX p A ψ r := by
  rw [kineticX, kineticX, partialX, partialX, fderiv_gaugePhase_mul p hχ hψ, hA]
  push_cast
  ring

/-- **Gauge covariance** of `π_y`. -/
theorem kineticY_gauge {A A' : ℝ × ℝ → ℝ × ℝ} {χ : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hχ : DifferentiableAt ℝ χ r) (hψ : DifferentiableAt ℝ ψ r)
    (hA : (A' r).2 = (A r).2 + fderiv ℝ χ r (0, 1)) :
    kineticY p A' (fun x => gaugePhase p χ x * ψ x) r = gaugePhase p χ r * kineticY p A ψ r := by
  rw [kineticY, kineticY, partialY, partialY, fderiv_gaugePhase_mul p hχ hψ, hA]
  push_cast
  ring

/-- The linear gauges differ by gradients: `A_s = A_t + ∇((s - t) B x y)`. Together with
`kineticX_gauge` and `kineticY_gauge` this maps one gauge into the other. -/
theorem linearGauge_eq_add_grad (s t : ℝ) (r : ℝ × ℝ) :
    let χ : ℝ × ℝ → ℝ := fun r => (s - t) * p.field * (r.1 * r.2)
    (linearGauge p s).toFun r
      = (linearGauge p t).toFun r + (fderiv ℝ χ r (1, 0), fderiv ℝ χ r (0, 1)) := by
  intro χ
  have h : HasFDerivAt χ (((s - t) * p.field) • (r.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
      + r.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) r :=
    (hasFDerivAt_fst.mul hasFDerivAt_snd).const_mul _
  rw [h.fderiv]
  simp only [linearGauge_apply, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_add_mk]
  ext <;> dsimp only <;> ring

end PhysicsMath.CondensedMatter.QuantumHall
