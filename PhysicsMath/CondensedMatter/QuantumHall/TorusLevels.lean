module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.CondensedMatter.QuantumHall.Torus

/-!
# The dimension of the Landau levels on the torus

The states of the lowest level on the torus are `f(x + iy) e^{-y²/2ℓ²}` with an entire
quasi-periodic function `f`, so there are exactly `N` of them, `N` the number of flux quanta. On the
torus `a†` is the adjoint of `a` for the integral over the rectangle, and the ladder operators give
the same dimension to every level. The density of states of a level is therefore
`N/(L₁L₂) = qB/h`.

## Physical assumptions
Those of `Torus.lean`, with `qB L₁ L₂ = N h`.

## Main results
- `cellIntegral_torusLower`: `a†` is the adjoint of `a`
- `finrank_lowestLevel`: **the lowest level has dimension `N`**
- `finrank_torusHamiltonian_eigenspace`: **every level has dimension `N`**
- `exists_torus_energy_eq`: there are no other energies

## Not covered
Completeness of the levels in `L²` of the torus.

## References
- F. D. M. Haldane, E. H. Rezayi, *Periodic Laughlin–Jastrow wave functions for the fractional
  quantized Hall effect*, Phys. Rev. B **31**, 2529 (1985)
-/

@[expose] public section

open Complex MeasureTheory Set intervalIntegral
open scoped ContDiff ComplexConjugate Real

namespace PhysicsMath.CondensedMatter.QuantumHall

open Mathematics

variable (p : ChargedParticle) (L₁ L₂ θ₁ θ₂ : ℝ)

/-! ### `a†` is the adjoint of `a` -/

/-- The integral `∫∫ conj φ χ` over the rectangle `L₁ × L₂`. -/
noncomputable def cellIntegral (φ χ : ℝ × ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, conj (φ (x, y)) * χ (x, y)

private theorem integral_cell_partialX {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (h : ∀ y, g (L₁, y) = g (0, y)) :
    ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, partialX g (x, y) = 0 := by
  have hc : Continuous (partialX g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [intervalIntegral_intervalIntegral_swap]
  · refine (integral_congr (g := fun _ => (0 : ℂ)) fun y _ => ?_).trans integral_zero
    have hd : ∀ x, HasDerivAt (fun x => g (x, y)) (partialX g (x, y)) x := fun x =>
      (hg.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    change (∫ x in (0 : ℝ)..L₁, partialX g (x, y)) = 0
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _), h, sub_self]
  · exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

private theorem integral_cell_partialY {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (h : ∀ x, g (x, L₂) = g (x, 0)) :
    ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, partialY g (x, y) = 0 := by
  have hc : Continuous (partialY g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine (integral_congr (g := fun _ => (0 : ℂ)) fun x _ => ?_).trans integral_zero
  have hd : ∀ y, HasDerivAt (fun y => g (x, y)) (partialY g (x, y)) y := fun y =>
    (hg.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  change (∫ y in (0 : ℝ)..L₂, partialY g (x, y)) = 0
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _), h, sub_self]

variable {p L₁ L₂ θ₁ θ₂}

/-- The density `conj φ χ` of two states of the torus is periodic. -/
theorem periodic_density (φ χ : torusStates p L₁ L₂ θ₁ θ₂) (x y : ℝ) :
    conj (φ.1.1 (x + L₁, y)) * χ.1.1 (x + L₁, y) = conj (φ.1.1 (x, y)) * χ.1.1 (x, y)
      ∧ conj (φ.1.1 (x, y + L₂)) * χ.1.1 (x, y + L₂)
        = conj (φ.1.1 (x, y)) * χ.1.1 (x, y) := by
  have hu : ∀ θ : ℝ, conj (exp (I * θ)) * exp (I * θ) = 1 := fun θ => by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I, conj_ofReal, neg_mul,
      neg_add_cancel, Complex.exp_zero]
  have h1 : ∀ ψ : torusStates p L₁ L₂ θ₁ θ₂,
      ψ.1.1 (x + L₁, y) = exp (I * θ₁) * ψ.1.1 (x, y) := by
    intro ψ
    have h := congrFun ψ.2.1 (x, y)
    simpa [magneticTranslation] using h
  have h2 : ∀ ψ : torusStates p L₁ L₂ θ₁ θ₂,
      exp (I * (L₂ * x / p.magneticLength ^ 2 : ℝ)) * ψ.1.1 (x, y + L₂)
        = exp (I * θ₂) * ψ.1.1 (x, y) := by
    intro ψ
    have h := congrFun ψ.2.2 (x, y)
    simpa [magneticTranslation] using h
  constructor
  · rw [h1, h1, map_mul, mul_mul_mul_comm, hu, one_mul]
  · have h := congrArg₂ (fun a b : ℂ => conj a * b) (h2 φ) (h2 χ)
    simpa only [map_mul, mul_mul_mul_comm, hu, one_mul] using h

private theorem contDiff_density (φ χ : smoothFns) :
    ContDiff ℝ ∞ fun r => conj (φ.1 r) * χ.1 r :=
  ((conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (smoothFns.contDiff φ)).mul (smoothFns.contDiff χ)

private theorem fderiv_density (φ χ : smoothFns) (r v : ℝ × ℝ) :
    fderiv ℝ (fun r => conj (φ.1 r) * χ.1 r) r v
      = conj (φ.1 r) * fderiv ℝ χ.1 r v + conj (fderiv ℝ φ.1 r v) * χ.1 r := by
  have h := (((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp r
    (smoothFns.differentiable φ r).hasFDerivAt).mul (smoothFns.differentiable χ r).hasFDerivAt)
  change fderiv ℝ (((conjCLE : ℂ →L[ℝ] ℂ) ∘ φ.1) * χ.1) r v = _
  rw [h.fderiv]
  simp [mul_comm]

private theorem continuous_cell {φ χ : ℝ × ℝ → ℂ} (hφ : Continuous φ) (hχ : Continuous χ) :
    (∀ x, IntervalIntegrable (fun y => conj (φ (x, y)) * χ (x, y)) volume 0 L₂)
      ∧ IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..L₂, conj (φ (x, y)) * χ (x, y))
        volume 0 L₁ := by
  have h : Continuous fun r => conj (φ r) * χ r := (continuous_conj.comp hφ).mul hχ
  refine ⟨fun x => (h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _, ?_⟩
  exact (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => conj (φ (x, y)) * χ (x, y)) h 0 L₂).intervalIntegrable _ _

private theorem cellIntegral_add_smul {φ χ ξ : ℝ × ℝ → ℂ} (hφ : Continuous φ) (hχ : Continuous χ)
    (hξ : Continuous ξ) (c : ℂ) :
    cellIntegral L₁ L₂ φ (χ + c • ξ)
        = cellIntegral L₁ L₂ φ χ + c * cellIntegral L₁ L₂ φ ξ
      ∧ cellIntegral L₁ L₂ (χ + c • ξ) φ
        = cellIntegral L₁ L₂ χ φ + conj c * cellIntegral L₁ L₂ ξ φ := by
  constructor
  · simp only [cellIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      mul_left_comm _ c]
    rw [← intervalIntegral.integral_const_mul c, ← integral_add (continuous_cell hφ hχ).2
      ((continuous_cell hφ hξ).2.const_mul c)]
    refine integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_const_mul c, ← integral_add ((continuous_cell
      (L₁ := L₁) hφ hχ).1 x) (((continuous_cell (L₁ := L₁) hφ hξ).1 x).const_mul c)]
  · simp only [cellIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
      add_mul, mul_assoc]
    rw [← intervalIntegral.integral_const_mul (conj c), ← integral_add (continuous_cell hχ hφ).2
      ((continuous_cell hξ hφ).2.const_mul (conj c))]
    refine integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_const_mul (conj c), ← integral_add ((continuous_cell
      (L₁ := L₁) hχ hφ).1 x) (((continuous_cell (L₁ := L₁) hξ hφ).1 x).const_mul (conj c))]

/-- The kinetic momenta are symmetric on the states of the torus. -/
theorem cellIntegral_kinetic (φ χ : torusStates p L₁ L₂ θ₁ θ₂) :
    cellIntegral L₁ L₂ (πx p (linearGauge p 0) φ.1).1 χ.1.1
        = cellIntegral L₁ L₂ φ.1.1 (πx p (linearGauge p 0) χ.1).1
      ∧ cellIntegral L₁ L₂ (πy p (linearGauge p 0) φ.1).1 χ.1.1
        = cellIntegral L₁ L₂ φ.1.1 (πy p (linearGauge p 0) χ.1).1 := by
  set g : ℝ × ℝ → ℂ := fun r => conj (φ.1.1 r) * χ.1.1 r with hg
  have hg1 : ContDiff ℝ 1 g := (contDiff_density φ.1 χ.1).of_le (WithTop.coe_le_coe.2 le_top)
  have hcont : ∀ ψ : smoothFns, Continuous ψ.1 := fun ψ => (smoothFns.contDiff ψ).continuous
  have key : ∀ (T : Module.End ℂ smoothFns) (v : ℝ × ℝ),
      (∀ r, conj ((T φ.1).1 r) * χ.1.1 r - conj (φ.1.1 r) * (T χ.1).1 r
        = I * p.hbar * fderiv ℝ g r v) →
      (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, fderiv ℝ g (x, y) v) = 0 →
      cellIntegral L₁ L₂ (T φ.1).1 χ.1.1 = cellIntegral L₁ L₂ φ.1.1 (T χ.1).1 := by
    intro T v hpt h0
    have h1 := continuous_cell (L₁ := L₁) (L₂ := L₂) (hcont (T φ.1)) (hcont χ.1)
    have h2 := continuous_cell (L₁ := L₁) (L₂ := L₂) (hcont φ.1) (hcont (T χ.1))
    rw [← sub_eq_zero, cellIntegral, cellIntegral, ← integral_sub h1.2 h2.2]
    have h : ∀ x, ((∫ y in (0 : ℝ)..L₂, conj ((T φ.1).1 (x, y)) * χ.1.1 (x, y))
        - ∫ y in (0 : ℝ)..L₂, conj (φ.1.1 (x, y)) * (T χ.1).1 (x, y))
        = I * p.hbar * ∫ y in (0 : ℝ)..L₂, fderiv ℝ g (x, y) v := by
      intro x
      rw [← integral_sub (h1.1 x) (h2.1 x), ← intervalIntegral.integral_const_mul]
      exact integral_congr fun y _ => hpt (x, y)
    simp only [h]
    rw [intervalIntegral.integral_const_mul, h0, mul_zero]
  constructor
  · refine key _ (1, 0) (fun r => ?_) (integral_cell_partialX L₁ L₂ hg1 fun y => ?_)
    · rw [πx_apply, πx_apply, kineticX, kineticX, partialX, partialX, hg, fderiv_density]
      simp only [map_sub, map_mul, map_neg, conj_I, conj_ofReal]
      ring
    · simpa [hg] using (periodic_density φ χ 0 y).1
  · refine key _ (0, 1) (fun r => ?_) (integral_cell_partialY L₁ L₂ hg1 fun x => ?_)
    · rw [πy_apply, πy_apply, kineticY, kineticY, partialY, partialY, hg, fderiv_density]
      simp only [map_sub, map_mul, map_neg, conj_I, conj_ofReal]
      ring
    · simpa [hg] using (periodic_density φ χ x 0).2

/-- **`a†` is the adjoint of `a`** on the torus. -/
theorem cellIntegral_torusLower (φ χ : torusStates p L₁ L₂ θ₁ θ₂) :
    cellIntegral L₁ L₂ (torusLower p L₁ L₂ θ₁ θ₂ φ).1.1 χ.1.1
      = cellIntegral L₁ L₂ φ.1.1 (torusRaise p L₁ L₂ θ₁ θ₂ χ).1.1 := by
  have hcont : ∀ ψ : smoothFns, Continuous ψ.1 := fun ψ => (smoothFns.contDiff ψ).continuous
  set A := linearGauge p 0 with hA
  have e1 : (torusLower p L₁ L₂ θ₁ θ₂ φ).1.1
      = ladderScale p • (πx p A φ.1).1 + (ladderScale p * I) • (πy p A φ.1).1 := by
    change (ladderScale p • (πx p A φ.1 + I • πy p A φ.1) : smoothFns).1 = _
    rw [Submodule.coe_smul, Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
  have e2 : (torusRaise p L₁ L₂ θ₁ θ₂ χ).1.1
      = ladderScale p • (πx p A χ.1).1 + (-(ladderScale p * I)) • (πy p A χ.1).1 := by
    change (ladderScale p • (πx p A χ.1 - I • πy p A χ.1) : smoothFns).1 = _
    rw [Submodule.coe_smul, AddSubgroupClass.coe_sub, Submodule.coe_smul, smul_sub, smul_smul,
      neg_smul, sub_eq_add_neg]
  have hs : conj (ladderScale p) = ladderScale p := by rw [ladderScale, map_inv₀, conj_ofReal]
  have h0 : ∀ ξ : ℝ × ℝ → ℂ, cellIntegral L₁ L₂ 0 ξ = 0
      ∧ cellIntegral L₁ L₂ ξ 0 = 0 := fun ξ => by simp [cellIntegral]
  have left : ∀ (c d : ℂ) (u v w : ℝ × ℝ → ℂ), Continuous u → Continuous v → Continuous w →
      cellIntegral L₁ L₂ (c • u + d • v) w
        = conj c * cellIntegral L₁ L₂ u w + conj d * cellIntegral L₁ L₂ v w := by
    intro c d u v w hu hv hw
    rw [(cellIntegral_add_smul hw (hu.const_smul c) hv d).2]
    have := (cellIntegral_add_smul (L₁ := L₁) (L₂ := L₂) hw continuous_zero hu c).2
    rw [zero_add, (h0 w).1, zero_add] at this
    rw [this]
  have right : ∀ (c d : ℂ) (u v w : ℝ × ℝ → ℂ), Continuous u → Continuous v → Continuous w →
      cellIntegral L₁ L₂ w (c • u + d • v)
        = c * cellIntegral L₁ L₂ w u + d * cellIntegral L₁ L₂ w v := by
    intro c d u v w hu hv hw
    rw [(cellIntegral_add_smul hw (hu.const_smul c) hv d).1]
    have := (cellIntegral_add_smul (L₁ := L₁) (L₂ := L₂) hw continuous_zero hu c).1
    rw [zero_add, (h0 w).2, zero_add] at this
    rw [this]
  rw [e1, e2, left _ _ _ _ _ (hcont _) (hcont _) (hcont _),
    right _ _ _ _ _ (hcont _) (hcont _) (hcont _), (cellIntegral_kinetic φ χ).1,
    (cellIntegral_kinetic φ χ).2, map_mul, hs, conj_I, mul_neg]

/-- The eigenvalues of `a†a` on the torus have nonnegative real parts. -/
theorem torus_number_nonneg (h₁ : 0 < L₁) (h₂ : 0 < L₂) (ν : ℂ)
    (ψ : torusStates p L₁ L₂ θ₁ θ₂) (h0 : ψ ≠ 0)
    (h : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ ψ) = ν • ψ) : 0 ≤ ν.re := by
  have hcell : ∀ χ : ℝ × ℝ → ℂ, cellIntegral L₁ L₂ χ χ
      = (∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ‖χ (x, y)‖ ^ 2 : ℝ) := by
    intro χ
    rw [cellIntegral, ← intervalIntegral.integral_ofReal]
    refine integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_ofReal]
    refine integral_congr fun y _ => ?_
    rw [ofReal_pow, conj_mul']
  have hnonneg : ∀ χ : ℝ × ℝ → ℂ,
      0 ≤ ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ‖χ (x, y)‖ ^ 2 := fun χ =>
    integral_nonneg h₁.le fun x _ => integral_nonneg h₂.le fun y _ => sq_nonneg _
  have hc : Continuous ψ.1.1 := (smoothFns.contDiff ψ.1).continuous
  have hn2 : Continuous fun r => ‖ψ.1.1 r‖ ^ 2 := hc.norm.pow 2
  have hpos : 0 < ∫ x in (0 : ℝ)..L₁, ∫ y in (0 : ℝ)..L₂, ‖ψ.1.1 (x, y)‖ ^ 2 := by
    obtain ⟨r, hr⟩ : ∃ r, ψ.1.1 r ≠ 0 := by
      by_contra hz
      push Not at hz
      exact h0 (Subtype.ext (Subtype.ext (funext hz)))
    have hper : ∀ x y, ‖ψ.1.1 (x + L₁, y)‖ ^ 2 = ‖ψ.1.1 (x, y)‖ ^ 2
        ∧ ‖ψ.1.1 (x, y + L₂)‖ ^ 2 = ‖ψ.1.1 (x, y)‖ ^ 2 := by
      intro x y
      have h := periodic_density ψ ψ x y
      simp only [conj_mul', ← ofReal_pow, ofReal_inj] at h
      exact h
    obtain ⟨x₀, hx₀, hx⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun x => ‖ψ.1.1 (x, r.2)‖ ^ 2)
      (fun x => (hper x r.2).1) h₁ r.1
    obtain ⟨y₀, hy₀, hy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun y => ‖ψ.1.1 (x₀, y)‖ ^ 2)
      (fun y => (hper x₀ y).2) h₂ r.2
    have hne : ‖ψ.1.1 (x₀, y₀)‖ ^ 2 ≠ 0 := by
      rw [← hy, ← hx]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hr)
    have hin : 0 < ∫ y in (0 : ℝ)..L₂, ‖ψ.1.1 (x₀, y)‖ ^ 2 :=
      integral_pos h₂ (hn2.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun _ _ => sq_nonneg _) ⟨y₀, Ico_subset_Icc_self hy₀,
          lt_of_le_of_ne (sq_nonneg _) hne.symm⟩
    refine integral_pos h₁ (continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => ‖ψ.1.1 (x, y)‖ ^ 2) hn2 0 L₂).continuousOn
      (fun x _ => integral_nonneg h₂.le fun y _ => sq_nonneg _)
      ⟨x₀, Ico_subset_Icc_self hx₀, hin⟩
  have key := cellIntegral_torusLower ψ (torusLower p L₁ L₂ θ₁ θ₂ ψ)
  rw [h] at key
  have hs : cellIntegral L₁ L₂ ψ.1.1 (ν • ψ).1.1 = ν * cellIntegral L₁ L₂ ψ.1.1 ψ.1.1 := by
    simp only [cellIntegral, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ ν,
      intervalIntegral.integral_const_mul]
  rw [hs, hcell, hcell] at key
  have hre := congrArg re key
  rw [ofReal_re, re_mul_ofReal] at hre
  exact nonneg_of_mul_nonneg_left (hre ▸ hnonneg _) hpos

/-! ### The lowest level -/

/-- The profile `e^{-y²/2ℓ²}`. -/
private noncomputable def weight (p : ChargedParticle) (y : ℝ) : ℂ :=
  exp (-(y ^ 2 / (2 * p.magneticLength ^ 2) : ℝ))

private theorem hasFDerivAt_lowest {f : ℂ → ℂ} {r : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (r.1 + r.2 * I)) (v : ℝ × ℝ) :
    fderiv ℝ (fun r : ℝ × ℝ => f (r.1 + r.2 * I) * weight p r.2) r v
      = weight p r.2 * (fderiv ℝ f (r.1 + r.2 * I) (v.1 + v.2 * I)
        - (r.2 * v.2 / p.magneticLength ^ 2 : ℝ) * f (r.1 + r.2 * I)) := by
  set L : ℝ × ℝ →L[ℝ] ℂ := equivRealProdCLM.symm.toContinuousLinearMap with hL
  have hLa : ∀ r : ℝ × ℝ, L r = r.1 + r.2 * I := fun r => equivRealProd_symm_apply r
  have h1 : HasFDerivAt (fun r : ℝ × ℝ => f (r.1 + r.2 * I))
      ((fderiv ℝ f (r.1 + r.2 * I)).comp L) r := by
    have h := (hf.hasFDerivAt (x := r.1 + r.2 * I))
    rw [← hLa] at h ⊢
    exact (h.comp r L.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [hLa])
  have h2 : HasFDerivAt (fun r : ℝ × ℝ => (-(r.2 ^ 2 / (2 * p.magneticLength ^ 2)) : ℝ))
      (-((2 * p.magneticLength ^ 2)⁻¹ • (2 * r.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) r := by
    refine ((((hasFDerivAt_snd (𝕜 := ℝ) (p := r)).pow 2).const_mul
      (2 * p.magneticLength ^ 2)⁻¹).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)).congr_fderiv (by simp)
    change -_ = -_
    rw [div_eq_inv_mul]
  have h := h1.mul (ofRealCLM.hasFDerivAt.comp r h2).cexp
  have e : (fun r : ℝ × ℝ => f (r.1 + r.2 * I) * weight p r.2)
      = (fun r : ℝ × ℝ => f (r.1 + r.2 * I)) * fun x => exp ((ofRealCLM ∘
        fun r : ℝ × ℝ => (-(r.2 ^ 2 / (2 * p.magneticLength ^ 2)) : ℝ)) x) := by
    funext x
    simp only [Pi.mul_apply, weight, Function.comp_apply, ofRealCLM_apply, ofReal_neg]
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  rw [e, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    _root_.neg_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply, weight,
    hLa]
  push_cast
  field_simp
  ring

/-- The equation `a ψ = 0` for `ψ = f(x + iy) e^{-y²/2ℓ²}` is the Cauchy–Riemann equation
of `f`. -/
private theorem kinetic_lowest {f : ℂ → ℂ} {r : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (r.1 + r.2 * I)) :
    let ψ := fun r : ℝ × ℝ => f (r.1 + r.2 * I) * weight p r.2
    kineticX p (linearGauge p 0).toFun ψ r + I * kineticY p (linearGauge p 0).toFun ψ r
      = p.hbar * weight p r.2 * (fderiv ℝ f (r.1 + r.2 * I) I
        - I * fderiv ℝ f (r.1 + r.2 * I) 1) := by
  intro ψ
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hl : (p.magneticLength : ℂ) ^ 2 = p.hbar / (p.charge * p.field) := by
    exact_mod_cast p.magneticLength_sq
  simp only [kineticX, kineticY, partialX, partialY, linearGauge_apply, ψ,
    hasFDerivAt_lowest (p := p) hf, ofReal_one, ofReal_zero, zero_mul, add_zero, zero_add, one_mul,
    mul_zero, zero_div, sub_zero]
  push_cast
  have e : (r.1 : ℂ) + I * r.2 = r.1 + r.2 * I := by rw [mul_comm I]
  rw [hl]
  field_simp
  simp only [e]
  linear_combination (weight p r.2 * (p.charge * p.field * r.2 * f (r.1 + r.2 * I)
    - p.hbar * fderiv ℝ f (r.1 + r.2 * I) I)) * I_sq

variable (p L₁ L₂ θ₁ θ₂) in
/-- The lowest level on the torus. -/
noncomputable abbrev lowestLevel : Submodule ℂ (torusStates p L₁ L₂ θ₁ θ₂) :=
  LinearMap.ker (torusLower p L₁ L₂ θ₁ θ₂)

private theorem mem_lowestLevel_iff (ψ : torusStates p L₁ L₂ θ₁ θ₂) :
    ψ ∈ lowestLevel p L₁ L₂ θ₁ θ₂ ↔ ∀ r, kineticX p (linearGauge p 0).toFun ψ.1.1 r
      + I * kineticY p (linearGauge p 0).toFun ψ.1.1 r = 0 := by
  have hs : ladderScale p ≠ 0 := fun h => by
    simpa [h] using ladderScale_sq p
  have e : ∀ r, (torusLower p L₁ L₂ θ₁ θ₂ ψ).1.1 r = ladderScale p
      * (kineticX p (linearGauge p 0).toFun ψ.1.1 r
        + I * kineticY p (linearGauge p 0).toFun ψ.1.1 r) := by
    intro r
    rw [← πx_apply, ← πy_apply]
    rfl
  rw [lowestLevel, LinearMap.mem_ker]
  constructor
  · intro h r
    have := e r
    rw [h] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hs
  · intro h
    refine Subtype.ext (Subtype.ext (funext fun r => ?_))
    rw [e, h, mul_zero]
    rfl

omit p in
private theorem cell_add_fst (L x y : ℝ) :
    ((x + L : ℝ) : ℂ) + y * I = (x + y * I) + L := by
  push_cast
  ring

omit p in
private theorem cell_add_snd (L x y : ℝ) :
    (x : ℂ) + ((y + L : ℝ) : ℂ) * I = (x + y * I) + L * I := by
  push_cast
  ring

/-- The phases of the two descriptions of the boundary condition in the second direction
agree. -/
private theorem phase_identity {N : ℕ} (h₁ : 0 < L₁)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (x y : ℝ) :
    exp (I * (L₂ * x / p.magneticLength ^ 2 : ℝ))
      * exp (I * θ₂ + L₂ ^ 2 / (2 * p.magneticLength ^ 2) - 2 * π * I * N * (x + y * I) / L₁)
      * weight p (y + L₂) = exp (I * θ₂) * weight p y := by
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  have hL : (L₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁.ne'
  have hfl : (L₁ : ℂ) * L₂ = 2 * π * N * p.magneticLength ^ 2 := by exact_mod_cast hflux
  have hmult : ∀ z : ℂ,
      I * θ₂ + L₂ ^ 2 / (2 * p.magneticLength ^ 2) - 2 * π * I * N * z / L₁
        = I * θ₂ + L₂ ^ 2 / (2 * p.magneticLength ^ 2) - I * L₂ * z / p.magneticLength ^ 2 := by
    intro z
    field_simp
    linear_combination (2 * I * z) * hfl
  rw [hmult, weight, weight, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  linear_combination (-(2 * (L₂ : ℂ) * y)) * I_sq

/-- Every state of the lowest level comes from a quasi-periodic entire function. -/
private theorem exists_quasiPeriodic_of_mem_lowestLevel {N : ℕ} (h₁ : 0 < L₁)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2)
    {ψ : torusStates p L₁ L₂ θ₁ θ₂} (hψ : ψ ∈ lowestLevel p L₁ L₂ θ₁ θ₂) :
    ∃ f ∈ quasiPeriodicEntire L₁ L₂ N θ₁ (I * θ₂ + L₂ ^ 2 / (2 * p.magneticLength ^ 2)),
      (fun r : ℝ × ℝ => f (r.1 + r.2 * I) * weight p r.2) = ψ.1.1 := by
  have hw : ∀ y : ℝ, weight p y ≠ 0 := fun y => Complex.exp_ne_zero _
  set f : ℂ → ℂ := fun z => ψ.1.1 (z.re, z.im) * (weight p z.im)⁻¹ with hf
  have hfd : Differentiable ℝ f := by
    have h1 : Differentiable ℝ fun z : ℂ => ψ.1.1 (z.re, z.im) :=
      (smoothFns.differentiable ψ.1).comp (reCLM.differentiable.prodMk imCLM.differentiable)
    have h2 : Differentiable ℝ fun z : ℂ => weight p z.im := by
      have h : Differentiable ℝ fun z : ℂ => z.im ^ 2 / (2 * p.magneticLength ^ 2) := by
        have him : Differentiable ℝ fun z : ℂ => z.im := imCLM.differentiable
        fun_prop
      exact (ofRealCLM.differentiable.comp h).neg.cexp
    exact h1.mul (h2.inv fun z => hw _)
  have hΨf : (fun r : ℝ × ℝ => f (r.1 + r.2 * I) * weight p r.2) = ψ.1.1 := by
    funext r
    have h1 : ((r.1 : ℂ) + r.2 * I).re = r.1 := by simp
    have h2 : ((r.1 : ℂ) + r.2 * I).im = r.2 := by simp
    simp only [hf, h1, h2, Prod.mk.eta, inv_mul_cancel_right₀ (hw _)]
  have hfc : Differentiable ℂ f := by
    intro z
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hfd z, ?_⟩
    have h := kinetic_lowest (p := p) (f := f) (r := (z.re, z.im)) (hfd _)
    dsimp only at h
    rw [hΨf, (mem_lowestLevel_iff ψ).1 hψ, re_add_im] at h
    have := (mul_eq_zero.1 h.symm).resolve_left
      (mul_ne_zero (ofReal_ne_zero.2 p.hbar_pos.ne') (hw _))
    rw [smul_eq_mul]
    exact sub_eq_zero.1 this
  refine ⟨f, ⟨hfc, fun z => ?_, fun z => ?_⟩, hΨf⟩
  · have h := congrFun ψ.2.1 (z.re, z.im)
    rw [← hΨf] at h
    simp only [magneticTranslation, Prod.fst_add, Prod.snd_add, add_zero, Pi.smul_apply,
      smul_eq_mul, cell_add_fst, re_add_im, ofReal_zero, mul_zero, zero_mul, sub_zero,
      zero_div, Complex.exp_zero, one_mul] at h
    exact mul_right_cancel₀ (hw z.im) (by rw [h]; ring)
  · have h := congrFun ψ.2.2 (z.re, z.im)
    rw [← hΨf] at h
    simp only [magneticTranslation, Prod.fst_add, Prod.snd_add, add_zero, Pi.smul_apply,
      smul_eq_mul, cell_add_snd, re_add_im, sub_zero, one_mul, zero_mul] at h
    have h' := phase_identity (p := p) (θ₂ := θ₂) h₁ hflux z.re z.im
    rw [re_add_im] at h'
    refine mul_left_cancel₀ (Complex.exp_ne_zero (I * (L₂ * z.re / p.magneticLength ^ 2 : ℝ)))
      (mul_right_cancel₀ (hw (z.im + L₂)) ?_)
    linear_combination h - f z * h'

/-- **The lowest level has one state per flux quantum**: if `qB L₁ L₂ = N h`, its dimension is
`N`. -/
theorem finrank_lowestLevel {N : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) :
    Module.finrank ℂ (lowestLevel p L₁ L₂ θ₁ θ₂) = N := by
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun h => (mul_pos h₁ h₂).ne' ?_
    rw [hflux, h, Nat.cast_zero, mul_zero, zero_mul]
  set b : ℂ := I * θ₂ + L₂ ^ 2 / (2 * p.magneticLength ^ 2) with hb
  set F := quasiPeriodicEntire L₁ L₂ N θ₁ b with hF
  have hl : (p.magneticLength : ℂ) ≠ 0 := ofReal_ne_zero.2 p.magneticLength_pos.ne'
  have hL : (L₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 h₁.ne'
  have hfl : (L₁ : ℂ) * L₂ = 2 * π * N * p.magneticLength ^ 2 := by exact_mod_cast hflux
  have hw : ∀ y : ℝ, weight p y ≠ 0 := fun y => Complex.exp_ne_zero _
  set Ψ : (ℂ → ℂ) → ℝ × ℝ → ℂ := fun f r => f (r.1 + r.2 * I) * weight p r.2 with hΨ
  have hsm : ∀ f : F, Ψ f.1 ∈ smoothFns := by
    intro f
    have hf : ContDiff ℝ ∞ f.1 :=
      (f.2.1.contDiff (n := ∞)).restrict_scalars ℝ
    have hz : ContDiff ℝ ∞ fun r : ℝ × ℝ => f.1 (r.1 + r.2 * I) := by
      have e : (fun r : ℝ × ℝ => f.1 (r.1 + r.2 * I))
          = f.1 ∘ fun r => equivRealProdCLM.symm r :=
        funext fun r => congrArg f.1 (equivRealProd_symm_apply r).symm
      rw [e]
      exact hf.comp equivRealProdCLM.symm.contDiff
    refine mem_smoothFns.2 (hz.mul ?_)
    exact (ofRealCLM.contDiff.comp ((contDiff_snd.pow 2).div_const _)).neg.cexp
  have hphase := phase_identity (p := p) (θ₂ := θ₂) h₁ hflux
  have htor : ∀ f : F, (⟨Ψ f.1, hsm f⟩ : smoothFns) ∈ torusStates p L₁ L₂ θ₁ θ₂ := by
    intro f
    constructor
    · funext r
      simp only [magneticTranslation, hΨ, Prod.fst_add, Prod.snd_add, add_zero, Pi.smul_apply,
        smul_eq_mul]
      rw [cell_add_fst, f.2.2.1]
      simp [mul_assoc]
    · funext r
      simp only [magneticTranslation, hΨ, Prod.fst_add, Prod.snd_add, add_zero, Pi.smul_apply,
        smul_eq_mul, sub_zero, one_mul, zero_mul]
      rw [cell_add_snd, f.2.2.2]
      linear_combination f.1 (r.1 + r.2 * I) * hphase r.1 r.2
  have hlow : ∀ f : F, (⟨⟨Ψ f.1, hsm f⟩, htor f⟩ : torusStates p L₁ L₂ θ₁ θ₂)
      ∈ lowestLevel p L₁ L₂ θ₁ θ₂ := by
    intro f
    refine (mem_lowestLevel_iff _).2 fun r => ?_
    have h := kinetic_lowest (p := p) (r := r) ((f.2.1 _).restrictScalars ℝ)
    rw [(differentiableAt_complex_iff_differentiableAt_real.1 (f.2.1 (r.1 + r.2 * I))).2,
      smul_eq_mul, sub_self, mul_zero] at h
    exact h
  let T : F →ₗ[ℂ] lowestLevel p L₁ L₂ θ₁ θ₂ :=
    { toFun := fun f => ⟨⟨⟨Ψ f.1, hsm f⟩, htor f⟩, hlow f⟩
      map_add' := fun f g => Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun r =>
        add_mul _ _ _
      map_smul' := fun c f => Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun r =>
        mul_assoc _ _ _ }
  have hinj : Function.Injective T := by
    intro f g h
    refine Subtype.ext (funext fun z => ?_)
    have := congrArg (fun ψ : lowestLevel p L₁ L₂ θ₁ θ₂ => ψ.1.1.1 (z.re, z.im)) h
    simp only [T, hΨ, LinearMap.coe_mk, AddHom.coe_mk, re_add_im] at this
    exact mul_right_cancel₀ (hw _) this
  have hsurj : Function.Surjective T := by
    rintro ⟨ψ, hψ⟩
    obtain ⟨f, hf, e⟩ := exists_quasiPeriodic_of_mem_lowestLevel h₁ hflux hψ
    exact ⟨⟨f, hf⟩, Subtype.ext (Subtype.ext (Subtype.ext e))⟩
  rw [← (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).finrank_eq]
  exact finrank_quasiPeriodicEntire h₁ h₂ hN _ _

/-- **Every level has one state per flux quantum**: the eigenspace of the energy
`ħω_c (n + 1/2)` has dimension `N`. -/
theorem finrank_torusHamiltonian_eigenspace {N : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (n : ℕ) :
    Module.finrank ℂ (Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
      (torusHamiltonian p L₁ L₂ θ₁ θ₂)
      ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)) = N := by
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  have he : Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
      (torusHamiltonian p L₁ L₂ θ₁ θ₂)
        ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)
      = Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
        (torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂) (n : ℂ) := by
    ext ψ
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, torusHamiltonian,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      show ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)
        = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) * ((n + 1 / 2 : ℝ) : ℂ) from ofReal_mul _ _,
      mul_smul, (smul_right_injective _ hw).eq_iff]
    have : ((n + 1 / 2 : ℝ) : ℂ) • ψ = (n : ℂ) • ψ + (1 / 2 : ℂ) • ψ := by
      rw [← add_smul]
      push_cast
      rfl
    rw [this, add_left_inj]
  rw [he, ← (ladderEquiv (torusLower_torusRaise p L₁ L₂ θ₁ θ₂)
    (torus_number_nonneg h₁ h₂) n).finrank_eq]
  exact finrank_lowestLevel h₁ h₂ hflux

/-- There are no energies on the torus besides `ħω_c (n + 1/2)`. -/
theorem exists_torus_energy_eq (h₁ : 0 < L₁) (h₂ : 0 < L₂) {ψ : torusStates p L₁ L₂ θ₁ θ₂}
    {E : ℂ} (h0 : ψ ≠ 0) (h : torusHamiltonian p L₁ L₂ θ₁ θ₂ ψ = E • ψ) :
    ∃ n : ℕ, E = ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) := by
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  have hH : torusHamiltonian p L₁ L₂ θ₁ θ₂ ψ = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
      • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ ψ) + (1 / 2 : ℂ) • ψ) := rfl
  have h' : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ ψ) + (1 / 2 : ℂ) • ψ
      = (E / ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)) • ψ := by
    rw [div_eq_inv_mul E, mul_smul, ← h, hH, inv_smul_smul₀ hw]
  have hN : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ ψ)
      = (E / ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) - 1 / 2) • ψ := by
    linear_combination (norm := module) h'
  obtain ⟨n, hn⟩ := ladder_eigenvalue_eq_natCast (V := torusStates p L₁ L₂ θ₁ θ₂)
    (a := torusLower p L₁ L₂ θ₁ θ₂) (b := torusRaise p L₁ L₂ θ₁ θ₂)
    (torusLower_torusRaise p L₁ L₂ θ₁ θ₂)
    (torus_number_nonneg h₁ h₂) h0 hN
  refine ⟨n, ?_⟩
  rw [sub_eq_iff_eq_add, div_eq_iff hw] at hn
  rw [hn]
  push_cast
  ring

end PhysicsMath.CondensedMatter.QuantumHall
