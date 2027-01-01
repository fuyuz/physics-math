module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.CondensedMatter.QuantumHall.Operators
public import PhysicsMath.Mathematics.LadderSpectrum
public import PhysicsMath.Mathematics.QuasiPeriodicEntire

/-!
# Magnetic translations and the torus

The **magnetic translations** commute with the kinetic momenta, but not with each other:
`T_a T_b = e^{i (a × b)/ℓ²} T_b T_a`, where the phase is `q/ħ` times the flux through the
parallelogram. Quasi-periodic boundary conditions on a rectangle `L₁ × L₂` (a torus) therefore
have a nonzero solution only if the flux is a whole number `N` of flux quanta `h/q`,
`qB L₁ L₂ = N h`. That every Landau level then has dimension `N` is proved in `TorusLevels.lean`.

## Physical assumptions
Those of `Basic.lean`, with quasi-periodic boundary conditions: the torus is the description of the
system. The states are smooth; the gauge is `A = (-By, 0)`.

## Main definitions
- `magneticTranslation`, `torusStates`, `torusLower`, `torusRaise`, `torusHamiltonian`

## Main results
- `magneticTranslation_comm`, `kineticX_magneticTranslation`
- `exists_flux_eq`: **the flux is quantized**
- `mem_torusStates_of_commute`, `translation_ladder`: the ladder operators act on the torus

## References
- J. Zak, *Magnetic translation group*, Phys. Rev. **134**, A1602 (1964)
- F. D. M. Haldane, E. H. Rezayi, *Periodic Laughlin–Jastrow wave functions for the fractional
  quantized Hall effect*, Phys. Rev. B **31**, 2529 (1985)
-/

@[expose] public section

open Complex MeasureTheory Set intervalIntegral
open scoped ContDiff ComplexConjugate Real

namespace PhysicsMath.CondensedMatter.QuantumHall

open Mathematics

variable (p : ChargedParticle) (s : ℝ)

/-- The **magnetic translation** by `a` in the linear gauge `s`:
`(T_a ψ)(r) = e^{i((1-s) a_y x - s a_x y)/ℓ²} ψ(r + a)`. -/
noncomputable def magneticTranslation (a : ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  exp (I * (((1 - s) * a.2 * r.1 - s * a.1 * r.2) / p.magneticLength ^ 2 : ℝ)) * ψ (r + a)

/-- The translations commute up to a phase, `q/ħ` times the flux through the parallelogram. -/
theorem magneticTranslation_comm (a b : ℝ × ℝ) (ψ : ℝ × ℝ → ℂ) (r : ℝ × ℝ) :
    magneticTranslation p s a (magneticTranslation p s b ψ) r
      = exp (I * ((a.1 * b.2 - a.2 * b.1) / p.magneticLength ^ 2 : ℝ))
        * magneticTranslation p s b (magneticTranslation p s a ψ) r := by
  simp only [magneticTranslation, ← mul_assoc, ← Complex.exp_add]
  rw [add_right_comm r a b]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem hasFDerivAt_magneticTranslation (a : ℝ × ℝ) {ψ : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hψ : DifferentiableAt ℝ ψ (r + a)) (v : ℝ × ℝ) :
    fderiv ℝ (magneticTranslation p s a ψ) r v
      = exp (I * (((1 - s) * a.2 * r.1 - s * a.1 * r.2) / p.magneticLength ^ 2 : ℝ))
        * (fderiv ℝ ψ (r + a) v
          + I * (((1 - s) * a.2 * v.1 - s * a.1 * v.2) / p.magneticLength ^ 2 : ℝ)
            * ψ (r + a)) := by
  have h : HasFDerivAt (fun r : ℝ × ℝ =>
      ((((1 - s) * a.2 * r.1 - s * a.1 * r.2) / p.magneticLength ^ 2 : ℝ) : ℂ))
      (ofRealCLM.comp ((p.magneticLength ^ 2)⁻¹ • (((1 - s) * a.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
        - (s * a.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))) r := by
    refine ofRealCLM.hasFDerivAt.comp r ?_
    refine (((hasFDerivAt_fst.const_mul _).sub (hasFDerivAt_snd.const_mul _)).const_mul
      (p.magneticLength ^ 2)⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    exact div_eq_inv_mul _ _
  have h2 : HasFDerivAt (fun x => ψ (x + a)) (fderiv ℝ ψ (r + a)) r :=
    hψ.hasFDerivAt.comp r ((hasFDerivAt_id r).add_const a)
  have hm := (h.const_mul I).cexp.mul h2
  change fderiv ℝ ((fun r : ℝ × ℝ => exp (I * ((((1 - s) * a.2 * r.1 - s * a.1 * r.2)
    / p.magneticLength ^ 2 : ℝ) : ℂ))) * fun x => ψ (x + a)) r v = _
  rw [hm.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

private theorem charge_field_eq :
    (p.charge * p.field : ℂ) = p.hbar / (p.magneticLength : ℂ) ^ 2 := by
  have h : p.charge * p.field = p.hbar / p.magneticLength ^ 2 := by
    rw [p.magneticLength_sq, div_div_cancel₀ p.hbar_pos.ne']
  exact_mod_cast h

/-- The magnetic translations commute with `π_x`. -/
theorem kineticX_magneticTranslation (a : ℝ × ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) :
    kineticX p (linearGauge p s).toFun (magneticTranslation p s a ψ)
      = magneticTranslation p s a (kineticX p (linearGauge p s).toFun ψ) := by
  funext r
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  have hqB := charge_field_eq p
  rw [kineticX, partialX, hasFDerivAt_magneticTranslation p s a (hψ _)]
  simp only [magneticTranslation, kineticX, partialX, linearGauge_apply, Prod.fst_add,
    Prod.snd_add, mul_one, mul_zero, sub_zero]
  push_cast
  set E := exp (I * (((1 - s) * a.2 * r.1 - s * a.1 * r.2) / p.magneticLength ^ 2))
  linear_combination -(E * ψ (r + a) * ((1 - s) * a.2)) * hqB
    - (E * ψ (r + a) * ((1 - s) * a.2) * p.hbar / p.magneticLength ^ 2) * I_sq

/-- The magnetic translations commute with `π_y`. -/
theorem kineticY_magneticTranslation (a : ℝ × ℝ) {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) :
    kineticY p (linearGauge p s).toFun (magneticTranslation p s a ψ)
      = magneticTranslation p s a (kineticY p (linearGauge p s).toFun ψ) := by
  funext r
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  have hqB := charge_field_eq p
  rw [kineticY, partialY, hasFDerivAt_magneticTranslation p s a (hψ _)]
  simp only [magneticTranslation, kineticY, partialY, linearGauge_apply, Prod.fst_add,
    Prod.snd_add, mul_one, mul_zero, zero_sub]
  push_cast
  set E := exp (I * (((1 - s) * a.2 * r.1 - s * a.1 * r.2) / p.magneticLength ^ 2))
  linear_combination (E * ψ (r + a) * (s * a.1)) * hqB
    + (E * ψ (r + a) * (s * a.1) * p.hbar / p.magneticLength ^ 2) * I_sq

/-- **The flux is quantized**: if a nonzero function is quasi-periodic under the magnetic
translations by `(L₁, 0)` and `(0, L₂)`, then `L₁ L₂ / ℓ² = 2πN` with an integer `N`, that is,
`qB L₁ L₂ = N h`. -/
theorem exists_flux_eq {ψ : ℝ × ℝ → ℂ} {L₁ L₂ : ℝ} {c₁ c₂ : ℂ} (h0 : ψ ≠ 0)
    (h₁ : magneticTranslation p s (L₁, 0) ψ = c₁ • ψ)
    (h₂ : magneticTranslation p s (0, L₂) ψ = c₂ • ψ) :
    ∃ N : ℤ, L₁ * L₂ / p.magneticLength ^ 2 = 2 * π * N := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h0
  -- a translation is injective, so its eigenvalues do not vanish
  have hc : ∀ (a : ℝ × ℝ) (c : ℂ), magneticTranslation p s a ψ = c • ψ → c ≠ 0 := by
    rintro a c h rfl
    have := congrFun h (r - a)
    rw [zero_smul, Pi.zero_apply, magneticTranslation, sub_add_cancel] at this
    exact hr ((mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _))
  have hsmul : ∀ (a : ℝ × ℝ) (c : ℂ) (φ : ℝ × ℝ → ℂ),
      magneticTranslation p s a (c • φ) = c • magneticTranslation p s a φ := by
    intro a c φ
    funext x
    simp only [magneticTranslation, Pi.smul_apply, smul_eq_mul]
    ring
  have h := magneticTranslation_comm p s (L₁, 0) (0, L₂) ψ r
  rw [h₁, h₂, hsmul, hsmul, h₁, h₂] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero] at h
  have h1 : exp (I * (L₁ * L₂ / p.magneticLength ^ 2 : ℝ)) = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero (hc _ _ h₂) (mul_ne_zero (hc _ _ h₁) hr)) ?_
    rw [one_mul]
    linear_combination -h
  obtain ⟨N, hN⟩ := exp_eq_one_iff.1 h1
  refine ⟨N, ofReal_injective (mul_left_cancel₀ I_ne_zero ?_)⟩
  rw [hN]
  push_cast
  ring

/-! ### The states on the torus, in the gauge `A = (-By, 0)` -/

variable (L₁ L₂ θ₁ θ₂ : ℝ)

/-- The smooth states on the torus: `T_{(L₁,0)} ψ = e^{iθ₁} ψ` and `T_{(0,L₂)} ψ = e^{iθ₂} ψ`. -/
noncomputable def torusStates : Submodule ℂ smoothFns where
  carrier := {ψ | magneticTranslation p 0 (L₁, 0) ψ.1 = exp (I * θ₁) • ψ.1
    ∧ magneticTranslation p 0 (0, L₂) ψ.1 = exp (I * θ₂) • ψ.1}
  add_mem' := by
    have h : ∀ (a : ℝ × ℝ) (φ χ : ℝ × ℝ → ℂ), magneticTranslation p 0 a (φ + χ)
        = magneticTranslation p 0 a φ + magneticTranslation p 0 a χ := fun a φ χ =>
      funext fun x => mul_add _ _ _
    rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    refine ⟨?_, ?_⟩
    · rw [Submodule.coe_add, h, hf1, hg1, smul_add]
    · rw [Submodule.coe_add, h, hf2, hg2, smul_add]
  zero_mem' := by
    constructor <;> funext x <;> simp [magneticTranslation]
  smul_mem' := by
    have h : ∀ (a : ℝ × ℝ) (c : ℂ) (φ : ℝ × ℝ → ℂ), magneticTranslation p 0 a (c • φ)
        = c • magneticTranslation p 0 a φ := fun a c φ =>
      funext fun x => mul_left_comm _ _ _
    rintro c f ⟨hf1, hf2⟩
    exact ⟨by rw [SetLike.val_smul, h, hf1, smul_comm],
      by rw [SetLike.val_smul, h, hf2, smul_comm]⟩

/-- An operator that respects the eigenvalues of the translations preserves the states of the
torus. -/
theorem mem_torusStates_of_commute (T : Module.End ℂ smoothFns)
    (hT : ∀ (a : ℝ × ℝ) (c : ℂ) (ψ φ : smoothFns), magneticTranslation p 0 a ψ.1 = c • ψ.1 →
      φ = T ψ → magneticTranslation p 0 a φ.1 = c • φ.1)
    {ψ : smoothFns} (h : ψ ∈ torusStates p L₁ L₂ θ₁ θ₂) :
    T ψ ∈ torusStates p L₁ L₂ θ₁ θ₂ :=
  ⟨hT _ _ ψ _ h.1 rfl, hT _ _ ψ _ h.2 rfl⟩

/-- The ladder operators respect the boundary conditions. -/
theorem translation_ladder (κ : ℂ) (a : ℝ × ℝ) (c : ℂ) (ψ φ : smoothFns)
    (h : magneticTranslation p 0 a ψ.1 = c • ψ.1)
    (hφ : φ = ladderScale p • (πx p (linearGauge p 0) ψ + κ • πy p (linearGauge p 0) ψ)) :
    magneticTranslation p 0 a φ.1 = c • φ.1 := by
  have hx : magneticTranslation p 0 a (πx p (linearGauge p 0) ψ).1
      = c • (πx p (linearGauge p 0) ψ).1 := by
    rw [πx_apply, ← kineticX_magneticTranslation p 0 a (smoothFns.differentiable ψ), h,
      ← SetLike.val_smul, ← πx_apply, map_smul, SetLike.val_smul, πx_apply]
  have hy : magneticTranslation p 0 a (πy p (linearGauge p 0) ψ).1
      = c • (πy p (linearGauge p 0) ψ).1 := by
    rw [πy_apply, ← kineticY_magneticTranslation p 0 a (smoothFns.differentiable ψ), h,
      ← SetLike.val_smul, ← πy_apply, map_smul, SetLike.val_smul, πy_apply]
  have key : ∀ x, magneticTranslation p 0 a φ.1 x = ladderScale p
      * (magneticTranslation p 0 a (πx p (linearGauge p 0) ψ).1 x
        + κ * magneticTranslation p 0 a (πy p (linearGauge p 0) ψ).1 x) := by
    intro x
    have e : ∀ z, φ.1 z = ladderScale p * ((πx p (linearGauge p 0) ψ).1 z
        + κ * (πy p (linearGauge p 0) ψ).1 z) := fun z => by rw [hφ]; rfl
    simp only [magneticTranslation, e]
    ring
  funext x
  rw [key, hx, hy, hφ]
  change _ = c * (ladderScale p * ((πx p (linearGauge p 0) ψ).1 x
    + κ * (πy p (linearGauge p 0) ψ).1 x))
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The lowering operator on the states of the torus. -/
noncomputable def torusLower : Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂) :=
  (lower p (linearGauge p 0)).restrict fun _ h =>
    mem_torusStates_of_commute p L₁ L₂ θ₁ θ₂ _ (translation_ladder p I) h

/-- The raising operator on the states of the torus. -/
noncomputable def torusRaise : Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂) :=
  (raise p (linearGauge p 0)).restrict fun _ h =>
    mem_torusStates_of_commute p L₁ L₂ θ₁ θ₂ _ (fun a c ψ φ hψ hφ =>
      translation_ladder p (-I) a c ψ φ hψ
        (by
          rw [hφ]
          simp only [raise, LinearMap.smul_apply, LinearMap.sub_apply]
          module)) h

/-- The Hamiltonian on the states of the torus, `ħω_c (a†a + 1/2)`. -/
noncomputable def torusHamiltonian : Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂) :=
  ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
    • (torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂ + (1 / 2 : ℂ) • 1)

/-- `torusHamiltonian` is `π²/2m`. -/
theorem coe_torusHamiltonian (ψ : torusStates p L₁ L₂ θ₁ θ₂) :
    ((torusHamiltonian p L₁ L₂ θ₁ θ₂ ψ).1 : ℝ × ℝ → ℂ)
      = hamiltonianAt p (linearGauge p 0).toFun ψ.1.1 := by
  rw [← hamiltonian_apply, hamiltonian_eq]
  rfl

theorem torusLower_torusRaise (ψ : torusStates p L₁ L₂ θ₁ θ₂) :
    torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ ψ)
      - torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ ψ) = ψ :=
  Subtype.ext (lower_raise p (linearGauge p 0) ψ.1)

end PhysicsMath.CondensedMatter.QuantumHall
