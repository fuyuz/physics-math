module

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.CondensedMatter.QuantumHall.Operators
public import PhysicsMath.Mathematics.GaussianSchwartz
public import PhysicsMath.Mathematics.LadderSpectrum
public import PhysicsMath.Mathematics.SchwartzTensor

/-!
# Landau levels in the plane

On the Schwartz functions of the plane `a†` is the adjoint of `a`, so that the eigenvalues of
`a†a` are natural numbers: **the energies of a charged particle in a uniform magnetic field are
`ħω_c (n + 1/2)`**. This holds in every linear gauge. In the symmetric gauge each of these values
occurs, with infinitely many linearly independent states `(a†)ⁿ (b†)ᵐ φ₀`, where
`φ₀ = e^{-|r|²/4ℓ²}` and `b†` is the raising operator of the guiding centre. The states of the
lowest level are the functions `f(z) e^{-|z|²/4ℓ²}` with `z = x + iy` and `f` entire.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `πxS`, `πyS`, `hamiltonianS`, `lowerS`, `raiseS`: the operators on `𝓢(ℝ × ℝ, ℂ)`
- `groundGaussian`, `level`

## Main results
- `inner_lowerS`: `a†` is the adjoint of `a`
- `exists_energy_eq`: **every eigenvalue is `ħω_c (n + 1/2)`**
- `hamiltonianS_level`, `level_ne_zero`, `linearIndependent_level`: each value occurs, infinitely
  often
- `lower_eq_zero_iff_differentiable`: **the lowest level in the symmetric gauge**

## Not covered
The self-adjoint Hamiltonian on `L²(ℝ²)`: the energies are those of eigenfunctions in the Schwartz
space, and that the states `level` are complete is not proved.

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open Complex MeasureTheory SchwartzMap LineDeriv Polynomial
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff

namespace PhysicsMath.CondensedMatter.QuantumHall

open Mathematics

/-- The Lebesgue measure of the plane is a Haar measure, as a product of two. -/
instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

/-- A Schwartz function as an element of `L²(ℝ²)`. -/
noncomputable def toL2 : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem toL2_injective : Function.Injective toL2 :=
  injective_toLp (E := ℝ × ℝ) (F := ℂ) two_ne_zero volume

/-- The inner product of `L²(ℝ²)` on Schwartz functions is `∫ conj f · g`. -/
theorem inner_toL2 (f g : 𝓢(ℝ × ℝ, ℂ)) : ⟪toL2 f, toL2 g⟫_ℂ = ∫ r, conj (f r) * g r := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero volume, g.coeFn_toLp two_ne_zero volume] with r hf hg
  change ⟪(f.toLp 2) r, (g.toLp 2) r⟫_ℂ = _
  rw [hf, hg, RCLike.inner_apply, mul_comm]

/-- A Schwartz function as a smooth function. -/
noncomputable def toSmooth : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] smoothFns where
  toFun f := ⟨f, mem_smoothFns.2 (f.smooth ⊤)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toSmooth_injective : Function.Injective toSmooth := fun _ _ h =>
  DFunLike.coe_injective (congrArg Subtype.val h)

/-- Multiplication by `x`. -/
noncomputable def mulXS : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (smulLeftCLM ℂ fun r : ℝ × ℝ => (r.1 : ℂ)).toLinearMap

/-- Multiplication by `y`. -/
noncomputable def mulYS : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (smulLeftCLM ℂ fun r : ℝ × ℝ => (r.2 : ℂ)).toLinearMap

/-- The derivative in the direction `v`. -/
noncomputable def derivS (v : ℝ × ℝ) : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) v).toLinearMap

theorem mulXS_apply (f : 𝓢(ℝ × ℝ, ℂ)) (r : ℝ × ℝ) : mulXS f r = (r.1 : ℂ) * f r :=
  smulLeftCLM_apply_apply (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasTemperateGrowth f r

theorem mulYS_apply (f : 𝓢(ℝ × ℝ, ℂ)) (r : ℝ × ℝ) : mulYS f r = (r.2 : ℂ) * f r :=
  smulLeftCLM_apply_apply (ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasTemperateGrowth f r

theorem derivS_apply (v : ℝ × ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (r : ℝ × ℝ) :
    derivS v f r = fderiv ℝ f r v :=
  lineDerivOp_apply_eq_fderiv v f r

theorem inner_mulXS (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (mulXS f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (mulXS g)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [mulXS_apply, map_mul, conj_ofReal]
  ring

theorem inner_mulYS (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (mulYS f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (mulYS g)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only [mulYS_apply, map_mul, conj_ofReal]
  ring

/-- The derivative is antisymmetric: integration by parts. -/
theorem inner_derivS (v : ℝ × ℝ) (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (derivS v f), toL2 g⟫_ℂ = -⟪toL2 f, toL2 (derivS v g)⟫_ℂ := by
  rw [inner_toL2, inner_toL2]
  have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp (conjCLE : ℂ →L[ℝ] ℂ)) v
  change ∫ r, conj (f r) * derivS v g r = -∫ r, conj (derivS v f r) * g r at h
  rw [h, neg_neg]

variable (p : ChargedParticle) (s : ℝ)

/-- `π_x` in the linear gauge `s`. -/
noncomputable def πxS : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * p.hbar)) • derivS (1, 0) + (p.charge * p.field * (1 - s) : ℂ) • mulYS

/-- `π_y` in the linear gauge `s`. -/
noncomputable def πyS : 𝓢(ℝ × ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (-(I * p.hbar)) • derivS (0, 1) - (p.charge * p.field * s : ℂ) • mulXS

/-- `π_x` on Schwartz functions is `π_x`. -/
theorem toSmooth_πxS (f : 𝓢(ℝ × ℝ, ℂ)) :
    toSmooth (πxS p s f) = πx p (linearGauge p s) (toSmooth f) := by
  refine Subtype.ext (funext fun r => ?_)
  rw [πx_apply]
  change (πxS p s f) r = kineticX p _ f r
  simp only [πxS, LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply, derivS_apply,
    mulYS_apply, kineticX, partialX, linearGauge_apply, smul_eq_mul]
  push_cast
  ring

/-- `π_y` on Schwartz functions is `π_y`. -/
theorem toSmooth_πyS (f : 𝓢(ℝ × ℝ, ℂ)) :
    toSmooth (πyS p s f) = πy p (linearGauge p s) (toSmooth f) := by
  refine Subtype.ext (funext fun r => ?_)
  rw [πy_apply]
  change (πyS p s f) r = kineticY p _ f r
  simp only [πyS, LinearMap.sub_apply, LinearMap.smul_apply, sub_apply, smul_apply, derivS_apply,
    mulXS_apply, kineticY, partialY, linearGauge_apply, smul_eq_mul]
  push_cast
  ring

/-- The lowering operator on Schwartz functions. -/
noncomputable def lowerS : Module.End ℂ 𝓢(ℝ × ℝ, ℂ) := ladderScale p • (πxS p s + I • πyS p s)

/-- The raising operator on Schwartz functions. -/
noncomputable def raiseS : Module.End ℂ 𝓢(ℝ × ℝ, ℂ) := ladderScale p • (πxS p s - I • πyS p s)

/-- The Hamiltonian `π²/2m` on Schwartz functions. -/
noncomputable def hamiltonianS : Module.End ℂ 𝓢(ℝ × ℝ, ℂ) :=
  (2 * p.mass : ℂ)⁻¹ • (πxS p s ∘ₗ πxS p s + πyS p s ∘ₗ πyS p s)

theorem toSmooth_lowerS (f : 𝓢(ℝ × ℝ, ℂ)) :
    toSmooth (lowerS p s f) = lower p (linearGauge p s) (toSmooth f) := by
  simp only [lowerS, lower, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    toSmooth_πxS, toSmooth_πyS]

theorem toSmooth_raiseS (f : 𝓢(ℝ × ℝ, ℂ)) :
    toSmooth (raiseS p s f) = raise p (linearGauge p s) (toSmooth f) := by
  simp only [raiseS, raise, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    toSmooth_πxS, toSmooth_πyS]

theorem toSmooth_hamiltonianS (f : 𝓢(ℝ × ℝ, ℂ)) :
    toSmooth (hamiltonianS p s f) = hamiltonian p (linearGauge p s) (toSmooth f) := by
  simp only [hamiltonianS, hamiltonian, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.comp_apply, mul_apply_eq_comp, map_smul, map_add, toSmooth_πxS, toSmooth_πyS]

/-- `[a, a†] = 1`. -/
theorem lowerS_raiseS (f : 𝓢(ℝ × ℝ, ℂ)) :
    lowerS p s (raiseS p s f) - raiseS p s (lowerS p s f) = f := by
  refine toSmooth_injective ?_
  rw [map_sub, toSmooth_lowerS, toSmooth_raiseS, toSmooth_raiseS, toSmooth_lowerS, lower_raise]

/-- `H = ħω_c (a†a + 1/2)`. -/
theorem hamiltonianS_eq (f : 𝓢(ℝ × ℝ, ℂ)) :
    hamiltonianS p s f = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
      • (raiseS p s (lowerS p s f) + (1 / 2 : ℂ) • f) := by
  refine toSmooth_injective ?_
  rw [toSmooth_hamiltonianS, hamiltonian_eq, map_smul, map_add, map_smul, toSmooth_raiseS,
    toSmooth_lowerS]

theorem inner_πxS (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (πxS p s f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (πxS p s g)⟫_ℂ := by
  simp only [πxS, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, inner_derivS, inner_mulYS, map_neg,
    map_mul, map_sub, map_one, conj_I, conj_ofReal]
  ring

theorem inner_πyS (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (πyS p s f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (πyS p s g)⟫_ℂ := by
  simp only [πyS, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_derivS, inner_mulXS, map_neg,
    map_mul, conj_I, conj_ofReal]
  ring

theorem conj_ladderScale : conj (ladderScale p) = ladderScale p := by
  rw [ladderScale, map_inv₀, conj_ofReal]

/-- **`a†` is the adjoint of `a`.** -/
theorem inner_lowerS (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪toL2 (lowerS p s f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (raiseS p s g)⟫_ℂ := by
  simp only [lowerS, raiseS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map_smul, map_add, map_sub, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_right, inner_πxS, inner_πyS, conj_ladderScale, conj_I]
  ring

/-- **The energies of the Landau levels**: every eigenvalue of `π²/2m` on the Schwartz functions,
in any linear gauge, is `ħω_c (n + 1/2)` with `n : ℕ`. -/
theorem exists_energy_eq {f : 𝓢(ℝ × ℝ, ℂ)} {E : ℂ} (h0 : f ≠ 0) (h : hamiltonianS p s f = E • f) :
    ∃ n : ℕ, E = ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) := by
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  have hN : raiseS p s (lowerS p s f)
      = (E / ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) - 1 / 2) • f := by
    rw [sub_smul, eq_sub_iff_add_eq, div_eq_inv_mul E, mul_smul, ← h, hamiltonianS_eq,
      inv_smul_smul₀ hw]
  obtain ⟨n, hn⟩ := ladder_eigenvalue_eq_natCast (lowerS_raiseS p s)
    (ladder_nonneg_of_adjoint toL2 toL2_injective (inner_lowerS p s)) h0 hN
  refine ⟨n, ?_⟩
  rw [sub_eq_iff_eq_add, div_eq_iff hw] at hn
  rw [hn]
  push_cast
  ring

/-! ### The states in the symmetric gauge -/

/-- The exponent `1/4ℓ²` is positive. -/
theorem gaussianExponent_pos : 0 < 1 / (4 * p.magneticLength ^ 2) := by
  have := p.magneticLength_pos
  positivity

/-- The Gaussian `φ₀ = e^{-(x² + y²)/4ℓ²}`. -/
noncomputable def groundGaussian : 𝓢(ℝ × ℝ, ℂ) :=
  schwartzTensor (polyGaussian (gaussianExponent_pos p) 1)
    (polyGaussian (gaussianExponent_pos p) 1)

theorem groundGaussian_apply (r : ℝ × ℝ) :
    groundGaussian p r
      = exp (-((r.1 ^ 2 + r.2 ^ 2) / (4 * p.magneticLength ^ 2) : ℝ)) := by
  rw [groundGaussian, schwartzTensor_apply, polyGaussian_apply, polyGaussian_apply, eval_one,
    eval_one, one_mul, one_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem groundGaussian_ne_zero : groundGaussian p ≠ 0 := by
  intro h
  have := congrArg (fun f : 𝓢(ℝ × ℝ, ℂ) => f 0) h
  simp [groundGaussian_apply] at this

private theorem fderiv_groundGaussian (r v : ℝ × ℝ) :
    fderiv ℝ (groundGaussian p) r v
      = -((r.1 * v.1 + r.2 * v.2) / (2 * p.magneticLength ^ 2) : ℝ) * groundGaussian p r := by
  have h : HasFDerivAt (fun r : ℝ × ℝ =>
      (-((r.1 ^ 2 + r.2 ^ 2) / (4 * p.magneticLength ^ 2)) : ℝ))
      (-((4 * p.magneticLength ^ 2)⁻¹ • ((2 * r.1) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + (2 * r.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) r := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := r)).pow 2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := r)).pow 2
    refine (((h1.add h2).const_mul (4 * p.magneticLength ^ 2)⁻¹).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · change -_ = -_
      rw [div_eq_inv_mul]
      rfl
    · simp
  have he : (groundGaussian p : ℝ × ℝ → ℂ) = fun r =>
      exp ((-((r.1 ^ 2 + r.2 ^ 2) / (4 * p.magneticLength ^ 2)) : ℝ) : ℂ) := by
    funext x
    rw [groundGaussian_apply, ofReal_neg]
  have hd : HasFDerivAt (groundGaussian p : ℝ × ℝ → ℂ) _ r :=
    he ▸ (ofRealCLM.hasFDerivAt.comp r h).cexp
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  rw [hd.fderiv, congrFun he r]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    _root_.neg_apply, _root_.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  push_cast
  field_simp
  ring

private theorem πxS_groundGaussian (r : ℝ × ℝ) :
    πxS p (1 / 2) (groundGaussian p) r
      = (p.charge * p.field / 2 : ℂ) * (I * r.1 + r.2) * groundGaussian p r := by
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hl : (p.magneticLength : ℂ) ^ 2 = p.hbar / (p.charge * p.field) := by
    exact_mod_cast p.magneticLength_sq
  simp only [πxS, LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply, derivS_apply,
    mulYS_apply, fderiv_groundGaussian, smul_eq_mul]
  push_cast
  rw [hl]
  field_simp
  ring

private theorem πyS_groundGaussian (r : ℝ × ℝ) :
    πyS p (1 / 2) (groundGaussian p) r
      = (p.charge * p.field / 2 : ℂ) * (I * r.2 - r.1) * groundGaussian p r := by
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hl : (p.magneticLength : ℂ) ^ 2 = p.hbar / (p.charge * p.field) := by
    exact_mod_cast p.magneticLength_sq
  simp only [πyS, LinearMap.sub_apply, LinearMap.smul_apply, sub_apply, smul_apply, derivS_apply,
    mulXS_apply, fderiv_groundGaussian, smul_eq_mul]
  push_cast
  rw [hl]
  field_simp
  ring

/-- `a φ₀ = 0`. -/
theorem lower_groundGaussian :
    lower p (linearGauge p (1 / 2)) (toSmooth (groundGaussian p)) = 0 := by
  rw [← toSmooth_lowerS, show lowerS p (1 / 2) (groundGaussian p) = 0 from ?_, map_zero]
  ext r
  simp only [lowerS, LinearMap.smul_apply, LinearMap.add_apply, smul_apply, add_apply,
    πxS_groundGaussian, πyS_groundGaussian, smul_eq_mul, zero_apply]
  linear_combination (ladderScale p * (p.charge * p.field / 2) * r.2 * groundGaussian p r) * I_sq

/-- `b φ₀ = 0`: the guiding centre lowering operator annihilates `φ₀` as well. -/
theorem centreLower_groundGaussian :
    centreLower p (linearGauge p (1 / 2)) (toSmooth (groundGaussian p)) = 0 := by
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  refine Subtype.ext (funext fun r => ?_)
  simp only [centreLower, centreX, centreY, ← toSmooth_πxS, ← toSmooth_πyS, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply]
  change centreScale p * (((r.1 : ℂ) * groundGaussian p r
      + (p.charge * p.field : ℂ)⁻¹ * πyS p (1 / 2) (groundGaussian p) r)
    - I * ((r.2 : ℂ) * groundGaussian p r
      - (p.charge * p.field : ℂ)⁻¹ * πxS p (1 / 2) (groundGaussian p) r)) = 0
  rw [πxS_groundGaussian, πyS_groundGaussian]
  field_simp
  linear_combination (centreScale p * r.1 * groundGaussian p r) * I_sq

/-- The states `(a†)ⁿ (b†)ᵐ φ₀` of the symmetric gauge, as smooth functions. -/
noncomputable def levelSmooth (n m : ℕ) : smoothFns :=
  (raise p (linearGauge p (1 / 2)) ^ n)
    ((centreRaise p (linearGauge p (1 / 2)) ^ m) (toSmooth (groundGaussian p)))

/-- The states of the symmetric gauge are Schwartz functions. -/
theorem exists_level (n m : ℕ) :
    ∃ f : 𝓢(ℝ × ℝ, ℂ), toSmooth f = levelSmooth p n m := by
  set A := linearGauge p (1 / 2) with hA
  have hr : ∀ (k : ℕ) (g : 𝓢(ℝ × ℝ, ℂ)), ∃ f, toSmooth f = (raise p A ^ k) (toSmooth g) := by
    intro k g
    induction k with
    | zero => exact ⟨g, rfl⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨raiseS p (1 / 2) f, by rw [toSmooth_raiseS, hf, pow_succ', mul_apply_eq_comp]⟩
  have hc : ∀ (k : ℕ), ∃ f, toSmooth f = (centreRaise p A ^ k) (toSmooth (groundGaussian p)) := by
    intro k
    induction k with
    | zero => exact ⟨_, rfl⟩
    | succ k ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨centreScale p • ((mulXS f + (p.charge * p.field : ℂ)⁻¹ • πyS p (1 / 2) f)
        + I • (mulYS f - (p.charge * p.field : ℂ)⁻¹ • πxS p (1 / 2) f)), ?_⟩
      have hx : toSmooth (mulXS f) = mulEnd Prod.fst contDiff_fst (toSmooth f) :=
        Subtype.ext (funext fun r => mulXS_apply f r)
      have hy : toSmooth (mulYS f) = mulEnd Prod.snd contDiff_snd (toSmooth f) :=
        Subtype.ext (funext fun r => mulYS_apply f r)
      rw [pow_succ', mul_apply_eq_comp, ← hf]
      simp only [centreRaise, centreX, centreY, map_smul, map_add, map_sub, hx, hy, toSmooth_πxS,
        toSmooth_πyS, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, hA]
  obtain ⟨g, hg⟩ := hc m
  obtain ⟨f, hf⟩ := hr n g
  exact ⟨f, by rw [hf, hg, levelSmooth]⟩

/-- The states `(a†)ⁿ (b†)ᵐ φ₀` of the symmetric gauge: `n` is the Landau level and `m` counts the
states within the level. -/
noncomputable def level (n m : ℕ) : 𝓢(ℝ × ℝ, ℂ) := (exists_level p n m).choose

theorem toSmooth_level (n m : ℕ) : toSmooth (level p n m) = levelSmooth p n m :=
  (exists_level p n m).choose_spec

private theorem lower_centreRaise_pow (m : ℕ) :
    lower p (linearGauge p (1 / 2))
      ((centreRaise p (linearGauge p (1 / 2)) ^ m) (toSmooth (groundGaussian p))) = 0 := by
  have h := LinearMap.congr_fun
    ((commute_centreRaise_lower p (linearGauge p (1 / 2))).pow_left m).eq
    (toSmooth (groundGaussian p))
  rw [mul_apply_eq_comp, mul_apply_eq_comp, lower_groundGaussian, map_zero] at h
  exact h.symm

/-- **Each energy occurs**: `H (a†)ⁿ (b†)ᵐ φ₀ = ħω_c (n + 1/2) (a†)ⁿ (b†)ᵐ φ₀`. -/
theorem hamiltonianS_level (n m : ℕ) :
    hamiltonianS p (1 / 2) (level p n m)
      = ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) • level p n m := by
  refine toSmooth_injective ?_
  rw [toSmooth_hamiltonianS, map_smul, toSmooth_level, hamiltonian_eq, levelSmooth,
    ladder_number_pow (lower_raise p _) (lower_centreRaise_pow p m), ← add_smul, smul_smul]
  congr 1
  push_cast
  ring

theorem level_ne_zero (n m : ℕ) : level p n m ≠ 0 := by
  intro h
  have h' := toSmooth_level p n m
  rw [h, map_zero] at h'
  have hg : toSmooth (groundGaussian p) ≠ 0 := fun hc =>
    groundGaussian_ne_zero p (toSmooth_injective (hc.trans (map_zero _).symm))
  exact ladder_pow_ne_zero (lower_raise p _) (lower_centreRaise_pow p m)
    (ladder_pow_ne_zero (centreLower_centreRaise p _) (centreLower_groundGaussian p) hg m) n h'.symm

/-- **Every level is infinitely degenerate** in the plane. -/
theorem linearIndependent_level (n : ℕ) : LinearIndependent ℂ (level p n) := by
  set A := linearGauge p (1 / 2) with hA
  refine LinearIndependent.of_comp toSmooth ?_
  refine Module.End.eigenvectors_linearIndependent' (centreRaise p A * centreLower p A)
    (fun m : ℕ => (m : ℂ)) Nat.cast_injective _ fun m => ?_
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => level_ne_zero p n m (toSmooth_injective
    (h.trans (map_zero _).symm))⟩
  have hc : Commute (centreRaise p A * centreLower p A) (raise p A ^ n) :=
    ((commute_centreRaise_raise p A).mul_left (commute_centreLower_raise p A)).pow_right n
  have h : (centreRaise p A * centreLower p A)
      ((raise p A ^ n) ((centreRaise p A ^ m) (toSmooth (groundGaussian p))))
      = (raise p A ^ n) ((centreRaise p A * centreLower p A)
        ((centreRaise p A ^ m) (toSmooth (groundGaussian p)))) :=
    LinearMap.congr_fun hc.eq _
  rw [mul_apply_eq_comp (centreRaise p A) (centreLower p A) ((centreRaise p A ^ m) _),
    ladder_number_pow (centreLower_centreRaise p A) (centreLower_groundGaussian p), map_smul] at h
  rw [Function.comp_apply, toSmooth_level, levelSmooth]
  exact h

/-! ### The lowest level -/

/-- **The lowest Landau level**: in the symmetric gauge a differentiable `ψ` satisfies `a ψ = 0`
exactly if `ψ(x, y) = f(z) e^{-|z|²/4ℓ²}` with `z = x + iy` and `f` entire. -/
theorem lower_eq_zero_iff_differentiable {ψ : ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ) :
    (∀ r, kineticX p (linearGauge p (1 / 2)).toFun ψ r
        + I * kineticY p (linearGauge p (1 / 2)).toFun ψ r = 0)
      ↔ Differentiable ℂ fun z : ℂ =>
        ψ (z.re, z.im) * exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ)) := by
  set f : ℂ → ℂ := fun z =>
    ψ (z.re, z.im) * exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ)) with hf
  set L : ℂ →L[ℝ] ℝ × ℝ := reCLM.prod imCLM with hL
  have hd : ∀ z v : ℂ, DifferentiableAt ℝ f z ∧ fderiv ℝ f z v
      = exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ))
        * (fderiv ℝ ψ (z.re, z.im) (v.re, v.im)
          + ((z.re * v.re + z.im * v.im) / (2 * p.magneticLength ^ 2) : ℝ)
            * ψ (z.re, z.im)) := by
    intro z v
    have h1 : HasFDerivAt (fun z : ℂ => ψ (z.re, z.im)) ((fderiv ℝ ψ (z.re, z.im)).comp L) z := by
      have := (hψ (L z)).hasFDerivAt.comp z L.hasFDerivAt
      exact this
    have h2 : HasFDerivAt (fun z : ℂ => (z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2))
        ((4 * p.magneticLength ^ 2)⁻¹ • ((2 * z.re) • reCLM + (2 * z.im) • imCLM)) z := by
      refine (((reCLM.hasFDerivAt.pow 2).add (imCLM.hasFDerivAt.pow 2)).const_mul
        (4 * p.magneticLength ^ 2)⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_) |>.congr_fderiv (by simp)
      rw [div_eq_inv_mul]
      rfl
    have h := h1.mul (ofRealCLM.hasFDerivAt.comp z h2).cexp
    refine ⟨h.differentiableAt, ?_⟩
    have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
    change fderiv ℝ ((fun z : ℂ => ψ (z.re, z.im)) * fun x : ℂ => exp ((ofRealCLM ∘
      fun z : ℂ => (z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2)) x)) z v = _
    rw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, hL, ContinuousLinearMap.prod_apply, reCLM_apply, imCLM_apply,
      smul_eq_mul, Function.comp_apply]
    push_cast
    field_simp
    ring
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hl2 : (p.magneticLength : ℂ) ^ 2 = p.hbar / (p.charge * p.field) := by
    exact_mod_cast p.magneticLength_sq
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  have key : ∀ z : ℂ, DifferentiableAt ℂ f z ↔
      kineticX p (linearGauge p (1 / 2)).toFun ψ (z.re, z.im)
        + I * kineticY p (linearGauge p (1 / 2)).toFun ψ (z.re, z.im) = 0 := by
    intro z
    have e : kineticX p (linearGauge p (1 / 2)).toFun ψ (z.re, z.im)
          + I * kineticY p (linearGauge p (1 / 2)).toFun ψ (z.re, z.im)
        = p.hbar * (exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ)))⁻¹
          * (fderiv ℝ f z I - I * fderiv ℝ f z 1) := by
      rw [(hd z I).2, (hd z 1).2]
      simp only [kineticX, kineticY, partialX, partialY, linearGauge_apply, I_re, I_im, one_re,
        one_im, mul_zero, mul_one, zero_add, add_zero]
      have he := Complex.exp_ne_zero (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ))
      generalize exp (((z.re ^ 2 + z.im ^ 2) / (4 * p.magneticLength ^ 2) : ℝ)) = w at he ⊢
      push_cast
      rw [hl2]
      field_simp
      linear_combination (-2 * (p.hbar : ℂ) * fderiv ℝ ψ (z.re, z.im) (0, 1)) * I_sq
    rw [differentiableAt_complex_iff_differentiableAt_real, e, mul_eq_zero, sub_eq_zero,
      smul_eq_mul]
    constructor
    · exact fun h => Or.inr h.2
    · rintro (h | h)
      · exact absurd h (mul_ne_zero hh (inv_ne_zero (Complex.exp_ne_zero _)))
      · exact ⟨(hd z 1).1, h⟩
  constructor
  · exact fun h z => (key z).2 (h _)
  · intro h r
    simpa using (key ⟨r.1, r.2⟩).1 (h _)

end PhysicsMath.CondensedMatter.QuantumHall
