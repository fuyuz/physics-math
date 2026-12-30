module

public import PhysicsMath.QuantumMechanics.Semiclassics.WalledWell

/-!
# The rule of Bohr and Sommerfeld between two walls

A particle between impenetrable walls at `x = 0` and `x = L`, in a potential `V` with two
derivatives, at energies above the maximum of `V`. With the action

`S(E) = ∫₀^L √(2m(E - V)) dx`

every energy level `E ≥ E₁ > max V` with a wave function with `n` zeros in `(0, L]` obeys
`|S(E) - nπħ| ≤ C ħ²`, where the constant `C` depends on `E₁`, but not on `ħ`, `n` or the level.
There is exactly one level in `[E₁, E₂]` for every `n` with `S(E₁) ≤ nπħ - Cħ²` and
`nπħ + Cħ² ≤ S(E₂)`.

## Method
The angle `φ` of the pair `(ħ d(√p ψ)/dS, √p ψ)` obeys `φ' = p/ħ + ħ p^{-1/2}(p^{-1/2})'' sin² φ`
and gives the estimate. It counts the same zeros as Prüfer's angle of `WalledWell.lean`, which
gives existence and uniqueness.

## Physical assumptions
- The time-independent Schrödinger equation.
- The potential and the two walls, `ψ(0) = ψ(L) = 0`, are inputs that describe the system.

## Main definitions
- `WalledWell.momentum E`: the momentum profile, for `E > max V`
- `WalledWell.phase ħ P`: the angle `φ(L)`

## Main results
- `WalledWell.exists_control_le`: the constant `C`
- `WalledWell.abs_action_sub_le`: **the rule**, `|S(E) - nπħ| ≤ C ħ²`
- `WalledWell.existsUnique_hasLevel`: exactly one level for every such `n`
- `WalledWell.existsUnique_eigenvalue_near`: exactly one eigenvalue near `S(E) = nπħ`

Weyl's law and the correspondence principle are in `WeylLaw.lean`.

## Not covered
Energies at which the classical motion has turning points.

## References
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. **356**, 1 (1916)
- G. Wentzel, *Eine Verallgemeinerung der Quantenbedingungen für die Zwecke der Wellenmechanik*,
  Z. Phys. **38**, 518 (1926)
- J. B. Keller, *Corrected Bohr–Sommerfeld quantum conditions for nonseparable systems*, Ann.
  Phys. (N.Y.) **4**, 180 (1958)
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.QuantumMechanics.Semiclassics

open Mathematics OneDimension Complex

namespace WalledWell

variable (W : WalledWell)

/-- The momentum `√(2m(E - V))` at an energy above the potential. -/
noncomputable def momentum {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) :
    SmoothPositive 0 W.width :=
  momentumOf W.mass_pos W.V W.dV W.ddV W.continuous_V W.hasDerivAt_V W.hasDerivAt_dV
    W.continuousOn_ddV hE

theorem momentum_sq {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) :
    ∀ x ∈ Icc 0 W.width, (W.momentum hE).p x ^ 2 = 2 * W.mass * (E - W.V x) := fun x hx =>
  Real.sq_sqrt (mul_pos (mul_pos two_pos W.mass_pos) (sub_pos.2 (hE x hx))).le

/-- The correction `p^{-1/2} (p^{-1/2})'' = 5m²V'²/(4p⁵) + mV''/(2p³)`. -/
theorem momentum_amp_mul_ddamp {E : ℝ} (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) {x : ℝ}
    (hx : x ∈ Icc 0 W.width) :
    (W.momentum hE).amp x * (W.momentum hE).ddamp x
      = 5 * W.mass ^ 2 * W.dV x ^ 2 / (4 * (W.momentum hE).p x ^ 5)
        + W.mass * W.ddV x / (2 * (W.momentum hE).p x ^ 3) := by
  set P := W.momentum hE with hP
  have p0 : 0 < P.p x := P.pos x hx
  have d1 : P.dp x = -(W.mass * W.dV x) / P.p x := by
    have e : P.dp x = 2 * W.mass * -W.dV x / (2 * P.p x) := rfl
    rw [e]
    field_simp
  have d2 : P.ddp x = -(W.mass * W.ddV x) / P.p x
      - W.mass ^ 2 * W.dV x ^ 2 / P.p x ^ 3 := by
    have e : P.ddp x = 2 * W.mass * -W.ddV x / (2 * P.p x)
        - (2 * W.mass * -W.dV x) ^ 2 / (4 * (2 * W.mass * (E - W.V x)) * P.p x) := rfl
    rw [e, ← W.momentum_sq hE x hx, ← hP]
    field_simp
    ring
  have s : √(P.p x) ^ 2 = P.p x := Real.sq_sqrt p0.le
  have s0 : √(P.p x) ≠ 0 := (Real.sqrt_pos.2 p0).ne'
  rw [SmoothPositive.amp, SmoothPositive.ddamp, d1, d2]
  generalize √(P.p x) = r at s s0 ⊢
  rw [← s]
  field_simp
  ring

/-- **The constant of the estimates**: the error control is bounded uniformly for `E ≥ E₁`. -/
theorem exists_control_le {E₁ : ℝ} (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁) :
    ∃ C, 0 ≤ C ∧ ∀ (E : ℝ) (_ : E₁ ≤ E) (hE : ∀ x ∈ Icc 0 W.width, W.V x < E),
      (W.momentum hE).control W.width ≤ C := by
  have hL := W.width_pos.le
  have hm := W.mass_pos
  have cdV : ContinuousOn W.dV (Icc 0 W.width) := fun x hx =>
    (W.hasDerivAt_dV x hx).continuousAt.continuousWithinAt
  obtain ⟨M1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn cdV
  obtain ⟨M2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn W.continuousOn_ddV
  set P₁ := W.momentum h₁ with hP₁
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hL)
    (P₁.continuous_p.continuousOn (s := Icc 0 W.width))
  set p := P₁.p y
  have p0 : 0 < p := P₁.pos y hy
  set B := 5 * W.mass ^ 2 * M1 ^ 2 / (4 * p ^ 5) + W.mass * M2 / (2 * p ^ 3) with hB
  have h0 : (0 : ℝ) ∈ Icc 0 W.width := ⟨le_rfl, hL⟩
  have M10 : 0 ≤ M1 := (norm_nonneg _).trans (h1 0 h0)
  have M20 : 0 ≤ M2 := (norm_nonneg _).trans (h2 0 h0)
  have B0 : 0 ≤ B := by positivity
  refine ⟨B * W.width, mul_nonneg B0 hL, fun E h₁E hE => ?_⟩
  set P := W.momentum hE with hP
  have le : ∀ x ∈ Icc 0 W.width, |P.amp x * P.ddamp x| ≤ B := fun x hx => by
    have pp : p ≤ P.p x := (hmin hx).trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h₁E _) (mul_pos two_pos hm).le))
    have q0 : 0 < P.p x := p0.trans_le pp
    have a1 : |W.dV x| ≤ M1 := h1 x hx
    have a2 : |W.ddV x| ≤ M2 := h2 x hx
    rw [W.momentum_amp_mul_ddamp hE hx, ← hP, hB]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity), ← sq_abs (W.dV x)]
      gcongr
    · rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos (a := 2 * P.p x ^ 3) (by positivity)]
      gcongr
  have := intervalIntegral.integral_mono_on hL
    (P.continuousOn_amp_mul_ddamp.abs.intervalIntegrable_of_Icc (μ := volume) hL)
    (intervalIntegrable_const (c := B)) le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at this
  exact this

/-! ### The angle of the approximation -/

section Phase

variable {E : ℝ} (ħ : ℝ) (P : SmoothPositive 0 W.width)

/-- `u = √p ψ`. -/
noncomputable def phaseSin (E : ℝ) (x : ℝ) : ℝ := P.scaled (W.sol ħ E) x

/-- `ħ du/dS`. -/
noncomputable def phaseCos (E : ℝ) (x : ℝ) : ℝ :=
  ħ * P.scaledDeriv (W.sol ħ E) (W.solDeriv ħ E) x

/-- The angular velocity `p/ħ + ħ p^{-1/2}(p^{-1/2})'' sin² φ`. -/
noncomputable def phaseRate (E : ℝ) (x : ℝ) : ℝ :=
  P.p x / ħ + ħ * (P.amp x * P.ddamp x)
    * (W.phaseSin ħ P E x ^ 2 / (W.phaseSin ħ P E x ^ 2 + W.phaseCos ħ P E x ^ 2))

/-- The angle `φ(L)` of the pair `(ħ du/dS, u)`, `u = √p ψ`, at the second wall. -/
noncomputable def phase (E : ℝ) : ℝ := ∫ x in (0 : ℝ)..W.width, W.phaseRate ħ P E x

variable {W ħ P}
variable (hħ : 0 < ħ) (hE : ∀ x ∈ Icc 0 W.width, P.p x ^ 2 = 2 * W.mass * (E - W.V x))

include hħ hE

omit hħ in
private theorem dsol : ∀ x ∈ Icc 0 W.width,
    HasDerivAt (W.solDeriv ħ E) (-(P.p x / ħ) ^ 2 • W.sol ħ E x) x := fun x hx => by
  have e : waveCoefficient W.mass ħ W.V E x = -(P.p x / ħ) ^ 2 := by
    rw [waveCoefficient, div_pow, hE x hx]
    ring
  rw [← e]
  exact (W.isSecondOrderSolution_sol ħ E).hasDerivAt_deriv
    (continuous_waveCoefficient W.continuous_V _ _ _) x

omit hE in
private theorem du : ∀ x ∈ Icc 0 W.width,
    HasDerivAt (W.phaseSin ħ P E) (P.p x / ħ * W.phaseCos ħ P E x) x := fun x hx => by
  refine (P.hasDerivAt_scaled hx
    ((W.isSecondOrderSolution_sol ħ E).hasDerivAt x)).congr_deriv ?_
  rw [phaseCos, smul_eq_mul]
  field_simp

private theorem dy : ∀ x ∈ Icc 0 W.width, HasDerivAt (W.phaseCos ħ P E)
    (-(P.p x / ħ) * W.phaseSin ħ P E x - ħ * (P.amp x * P.ddamp x) * W.phaseSin ħ P E x) x :=
    fun x hx => by
  have h := P.hasDerivAt_scaledDeriv (σ := -1) hx
    ((W.isSecondOrderSolution_sol ħ E).hasDerivAt x)
    (by simpa only [neg_one_mul] using dsol hE x hx)
  refine (h.const_mul ħ).congr_deriv ?_
  rw [phaseSin, smul_eq_mul, smul_eq_mul]
  field_simp

omit hE in
private theorem ne_zero :
    ∀ x ∈ Icc 0 W.width, W.phaseSin ħ P E x ^ 2 + W.phaseCos ħ P E x ^ 2 ≠ 0 := by
  intro x hx h
  have h1 := sq_nonneg (W.phaseSin ħ P E x)
  have h2 := sq_nonneg (W.phaseCos ħ P E x)
  have u0 : W.phaseSin ħ P E x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have y0 : W.phaseCos ħ P E x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have s0 : W.sol ħ E x = 0 := by
    rw [phaseSin, SmoothPositive.scaled, smul_eq_mul] at u0
    exact (mul_eq_zero.1 u0).resolve_left (Real.sqrt_pos.2 (P.pos x hx)).ne'
  have d0 : W.solDeriv ħ E x = 0 := by
    rw [phaseCos, SmoothPositive.scaledDeriv, s0, smul_zero, sub_zero, smul_eq_mul] at y0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 y0).resolve_left hħ.ne')).resolve_left
      (P.amp_pos hx).ne'
  have z := (W.isSecondOrderSolution_sol ħ E).ext
    (isSecondOrderSolution_zero (waveCoefficient W.mass ħ W.V E))
    (isRegularCoefficient_of_continuous (continuous_waveCoefficient W.continuous_V _ _ _))
    (x₀ := x) s0 d0
  have := congrFun z.2 0
  rw [W.solDeriv_zero] at this
  exact one_ne_zero this

private theorem continuousOn_phaseRate : ContinuousOn (W.phaseRate ħ P E) (Icc 0 W.width) := by
  have cu : ContinuousOn (W.phaseSin ħ P E) (Icc 0 W.width) := fun x hx =>
    (du hħ x hx).continuousAt.continuousWithinAt
  have cy : ContinuousOn (W.phaseCos ħ P E) (Icc 0 W.width) := fun x hx =>
    (dy hħ hE x hx).continuousAt.continuousWithinAt
  exact (P.continuous_p.continuousOn.div_const ħ).add
    ((continuousOn_const.mul P.continuousOn_amp_mul_ddamp).mul
      ((cu.pow 2).div ((cu.pow 2).add (cy.pow 2)) (ne_zero hħ)))

/-- The polar form: `u = ρ sin φ`, `ħ du/dS = ρ cos φ` with `ρ > 0`. -/
private theorem polar : ∀ x ∈ Icc 0 W.width, ∃ ρ, 0 < ρ ∧
    W.phaseSin ħ P E x = ρ * Real.sin (∫ t in (0 : ℝ)..x, W.phaseRate ħ P E t) ∧
    W.phaseCos ħ P E x = ρ * Real.cos (∫ t in (0 : ℝ)..x, W.phaseRate ħ P E t) := by
  intro x hx
  set g : ℝ → ℂ := fun t => (W.phaseCos ħ P E t : ℂ) + (W.phaseSin ħ P E t : ℂ) * I with hg
  set g' : ℝ → ℂ := fun t => I * (P.p t / ħ : ℝ) * g t
    - (ħ * (P.amp t * P.ddamp t) * W.phaseSin ħ P E t : ℝ) with hg'
  have sub : Icc 0 x ⊆ Icc 0 W.width := Icc_subset_Icc_right hx.2
  have d : ∀ t ∈ Icc 0 x, HasDerivAt g (g' t) t := fun t ht => by
    refine ((dy hħ hE t (sub ht)).ofReal_comp.add
      ((du hħ t (sub ht)).ofReal_comp.mul_const I)).congr_deriv ?_
    simp only [hg', hg]
    push_cast
    linear_combination (-(P.p t : ℂ) / ħ * W.phaseSin ħ P E t) * I_sq
  have n : ∀ t, normSq (g t) = W.phaseSin ħ P E t ^ 2 + W.phaseCos ħ P E t ^ 2 := fun t => by
    rw [hg, normSq_add_mul_I, add_comm]
  have g0 : ∀ t ∈ Icc 0 x, g t ≠ 0 := fun t ht e =>
    ne_zero hħ t (sub ht) (by rw [← n, e, map_zero])
  have cg : ContinuousOn g (Icc 0 x) := fun t ht => (d t ht).continuousAt.continuousWithinAt
  have cg' : ContinuousOn g' (Icc 0 x) := by
    have cu : ContinuousOn (W.phaseSin ħ P E) (Icc 0 x) := fun t ht =>
      (du hħ t (sub ht)).continuousAt.continuousWithinAt
    refine ((continuousOn_const.mul (continuous_ofReal.comp_continuousOn
      (P.continuous_p.continuousOn.div_const ħ))).mul cg).sub
      (continuous_ofReal.comp_continuousOn ?_)
    exact (continuousOn_const.mul (P.continuousOn_amp_mul_ddamp.mono sub)).mul cu
  have key := eq_mul_exp_integral_logDeriv hx.1 d cg' g0
  have im : ∀ t ∈ Icc 0 x, (g' t / g t).im = W.phaseRate ħ P E t := fun t ht => by
    have e : g' t / g t = I * (P.p t / ħ : ℝ)
        - (ħ * (P.amp t * P.ddamp t) * W.phaseSin ħ P E t : ℝ) / g t := by
      simp only [hg']
      rw [sub_div, mul_div_cancel_right₀ _ (g0 t ht)]
    have gim : (g t).im = W.phaseSin ħ P E t := by simp [hg]
    rw [e, sub_im, div_im, ofReal_im, ofReal_re, gim, n, I_mul_im, ofReal_re, phaseRate]
    ring
  have int : IntervalIntegrable (fun t => g' t / g t) volume 0 x :=
    (cg'.div cg g0).intervalIntegrable_of_Icc hx.1
  have him : (∫ t in (0 : ℝ)..x, g' t / g t).im
      = ∫ t in (0 : ℝ)..x, W.phaseRate ħ P E t := by
    have h := imCLM.intervalIntegral_comp_comm int
    simp only [imCLM_apply] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => im t ?_
    rwa [uIcc_of_le hx.1] at ht
  have h0 : (0 : ℝ) ∈ Icc 0 W.width := ⟨le_rfl, W.width_pos.le⟩
  have u00 : W.phaseSin ħ P E 0 = 0 := by
    rw [phaseSin, SmoothPositive.scaled, W.sol_zero, smul_zero]
  have y00 : W.phaseCos ħ P E 0 = ħ * P.amp 0 := by
    rw [phaseCos, SmoothPositive.scaledDeriv, W.sol_zero, W.solDeriv_zero, smul_zero, sub_zero,
      smul_eq_mul, mul_one]
  have g00 : g 0 = (ħ * P.amp 0 : ℝ) := by
    simp only [hg, u00, y00, ofReal_zero, zero_mul, add_zero]
  set z := ∫ t in (0 : ℝ)..x, g' t / g t
  have e : g x = (ħ * P.amp 0 * Real.exp z.re : ℝ)
      * exp ((∫ t in (0 : ℝ)..x, W.phaseRate ħ P E t : ℝ) * I) := by
    rw [key, g00, ← him]
    conv_lhs => rw [← re_add_im z]
    rw [exp_add, ← ofReal_exp]
    push_cast
    ring
  refine ⟨ħ * P.amp 0 * Real.exp z.re,
    mul_pos (mul_pos hħ (P.amp_pos h0)) (Real.exp_pos _), ?_, ?_⟩
  · have h := congrArg Complex.im e
    rw [im_ofReal_mul, exp_ofReal_mul_I_im] at h
    simpa [hg] using h
  · have h := congrArg Complex.re e
    rw [re_ofReal_mul, exp_ofReal_mul_I_re] at h
    simpa [hg] using h

/-- **The angle is the action up to a small error**: `|φ(L) - S/ħ| ≤ ħ F`. -/
theorem abs_phase_sub_le : |W.phase ħ P E - P.action W.width / ħ| ≤ ħ * P.control W.width := by
  have hL := W.width_pos.le
  have i1 : IntervalIntegrable (W.phaseRate ħ P E) volume 0 W.width :=
    (continuousOn_phaseRate hħ hE).intervalIntegrable_of_Icc hL
  have i2 : IntervalIntegrable (fun x => P.p x / ħ) volume 0 W.width :=
    (P.continuous_p.div_const ħ).intervalIntegrable _ _
  have e : P.action W.width / ħ = ∫ x in (0 : ℝ)..W.width, P.p x / ħ := by
    rw [intervalIntegral.integral_div]
    rfl
  rw [phase, e, ← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs,
    SmoothPositive.control, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hL
    (Filter.Eventually.of_forall fun x hx => ?_)
    ((P.continuousOn_amp_mul_ddamp.abs.intervalIntegrable_of_Icc hL).const_mul ħ)
  rw [phaseRate, add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hħ]
  refine mul_le_of_le_one_right (mul_nonneg hħ.le (abs_nonneg _)) ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The angle `φ` counts the zeros of the wave function, as Prüfer's angle does. -/
theorem phase_counts :
    (W.sol ħ E W.width = 0 ↔ Real.sin (W.phase ħ P E) = 0) ∧ 0 < W.phase ħ P E ∧
      {x | x ∈ Ioc 0 W.width ∧ W.sol ħ E x = 0}.ncard = ⌊W.phase ħ P E / π⌋₊ := by
  have hL := W.width_pos.le
  -- extend the rate to the whole line
  set r : ℝ → ℝ := IccExtend hL ((Icc 0 W.width).domRestrict (W.phaseRate ħ P E)) with hr
  have rc : Continuous r := (continuousOn_phaseRate hħ hE).domRestrict.Icc_extend'
  have re : ∀ t ∈ Icc 0 W.width, r t = W.phaseRate ħ P E t := fun t ht => by
    rw [hr, IccExtend_of_mem hL _ ht, domRestrict_apply]
  set θ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, r t with hθ
  have θe : ∀ x ∈ Icc 0 W.width, θ x = ∫ t in (0 : ℝ)..x, W.phaseRate ħ P E t := fun x hx => by
    refine intervalIntegral.integral_congr fun t ht => re t ?_
    rw [uIcc_of_le hx.1] at ht
    exact Icc_subset_Icc_right hx.2 ht
  have zero : ∀ x ∈ Icc 0 W.width, (Real.sin (θ x) = 0 ↔ W.sol ħ E x = 0) := fun x hx => by
    obtain ⟨ρ, hρ, hu, -⟩ := polar hħ hE x hx
    rw [θe x hx]
    rw [phaseSin, SmoothPositive.scaled, smul_eq_mul] at hu
    have s0 := (Real.sqrt_pos.2 (P.pos x hx)).ne'
    constructor
    · intro h
      rw [h, mul_zero, mul_eq_zero] at hu
      exact hu.resolve_left s0
    · intro h
      rw [h, mul_zero] at hu
      exact (mul_eq_zero.1 hu.symm).resolve_left hρ.ne'
  have n := ncard_sin_eq_zero (f := θ) (f' := r) (a := W.width)
    (fun x => (rc.integral_hasStrictDerivAt 0 x).hasDerivAt)
    (fun x hx hs => by
      have u0 : W.phaseSin ħ P E x = 0 := by
        rw [phaseSin, SmoothPositive.scaled, (zero x hx).1 hs, smul_zero]
      rw [re x hx, phaseRate, u0, zero_pow two_ne_zero, zero_div, mul_zero, add_zero]
      exact div_pos (P.pos x hx) hħ)
    intervalIntegral.integral_same W.width_pos
  have end_mem : W.width ∈ Icc 0 W.width := ⟨hL, le_rfl⟩
  have eL : θ W.width = W.phase ħ P E := θe _ end_mem
  have set_eq : {x | x ∈ Ioc 0 W.width ∧ Real.sin (θ x) = 0}
      = {x | x ∈ Ioc 0 W.width ∧ W.sol ħ E x = 0} := by
    ext x
    exact and_congr_right fun hx => zero x (Ioc_subset_Icc_self hx)
  rw [set_eq, eL] at n
  exact ⟨eL ▸ (zero _ end_mem).symm, n.1, n.2.2⟩

/-- The angle `φ(L)` and Prüfer's angle have the same number of half turns, and one of them is a
multiple of `π` exactly if the other is the same multiple. -/
theorem floor_endAngle_and_phase_eq_iff :
    ⌊W.endAngle ħ E / π⌋₊ = ⌊W.phase ħ P E / π⌋₊ ∧
      ∀ n : ℕ, W.phase ħ P E = n * π ↔ W.endAngle ħ E = n * π := by
  obtain ⟨z, pos, count⟩ := phase_counts hħ hE
  obtain ⟨-, -, count'⟩ := W.pruefer_facts ħ E
  have fl : ⌊W.endAngle ħ E / π⌋₊ = ⌊W.phase ħ P E / π⌋₊ := count'.symm.trans count
  refine ⟨fl, fun n => ?_⟩
  have floor : ∀ θ : ℝ, θ = n * π → ⌊θ / π⌋₊ = n := fun θ h => by
    rw [h, mul_div_cancel_right₀ _ Real.pi_ne_zero, Nat.floor_natCast]
  constructor
  · intro h
    have s : W.sol ħ E W.width = 0 := z.2 (by rw [h, Real.sin_nat_mul_pi])
    rw [← W.hasLevel_iff_endAngle]
    have hL := (W.hasLevel_iff_endAngle ħ E ⌊W.endAngle ħ E / π⌋₊).2
    rw [fl, floor _ h] at hL
    apply hL
    obtain ⟨-, pos', -⟩ := W.pruefer_facts ħ E
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (((W.pruefer_facts ħ E).1 W.width).2 s)
    have k0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ pos') Real.pi_pos.le
    have : 0 ≤ k := by exact_mod_cast k0.le
    lift k to ℕ using this
    rw [Int.cast_natCast] at hk
    have kn : k = n := by
      have := fl
      rw [floor _ h] at this
      rw [← this]
      change k = ⌊W.endAngle ħ E / π⌋₊
      rw [endAngle, ← hk, mul_div_cancel_right₀ _ Real.pi_ne_zero, Nat.floor_natCast]
    rw [endAngle, ← hk, kn]
  · intro h
    have s : W.sol ħ E W.width = 0 := by
      refine ((W.pruefer_facts ħ E).1 W.width).1 ?_
      change Real.sin (W.endAngle ħ E) = 0
      rw [h, Real.sin_nat_mul_pi]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (z.1 s)
    have k0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ pos) Real.pi_pos.le
    have : 0 ≤ k := by exact_mod_cast k0.le
    lift k to ℕ using this
    rw [Int.cast_natCast] at hk
    have kn : k = n := by
      have := fl
      rw [floor _ h] at this
      rw [this, ← hk, mul_div_cancel_right₀ _ Real.pi_ne_zero, Nat.floor_natCast]
    rw [← hk, kn]

end Phase

variable {W}

/-- **The rule of Bohr and Sommerfeld**: a level with `n` zeros obeys `|S(E) - nπħ| ≤ C ħ²`,
where `C` bounds the error control. -/
theorem abs_action_sub_le {ħ E C : ℝ} {n : ℕ} (hħ : 0 < ħ)
    (hE : ∀ x ∈ Icc 0 W.width, W.V x < E) (hC : (W.momentum hE).control W.width ≤ C)
    (h : W.HasLevel ħ E n) : |W.action E - n * π * ħ| ≤ C * ħ ^ 2 := by
  have pe := ((floor_endAngle_and_phase_eq_iff hħ (W.momentum_sq hE)).2 n).2
    ((W.hasLevel_iff_endAngle ħ E n).1 h)
  have est := abs_phase_sub_le hħ (W.momentum_sq hE)
  have act : (W.momentum hE).action W.width = W.action E := rfl
  rw [pe, act] at est
  have e : W.action E - n * π * ħ = ħ * -(n * π - W.action E / ħ) := by
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos hħ, pow_two, ← mul_assoc C, mul_comm _ ħ]
  refine mul_le_mul_of_nonneg_left (est.trans ?_) hħ.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hC hħ.le

/-- Prüfer's angle at the second wall depends continuously on the energy. -/
theorem continuous_endAngle (W : WalledWell) (ħ : ℝ) : Continuous (W.endAngle ħ) := by
  have hm := W.mass_pos
  by_cases hħ : ħ = 0
  · -- for `ħ = 0` the coefficient does not depend on the energy
    have q : ∀ E, waveCoefficient W.mass ħ W.V E = fun _ => 0 := fun E => funext fun x => by
      rw [waveCoefficient, hħ, zero_pow two_ne_zero, div_zero, zero_mul]
    have s : ∀ E, W.sol ħ E = W.sol ħ 0 ∧ W.solDeriv ħ E = W.solDeriv ħ 0 := fun E => by
      have h := W.isSecondOrderSolution_sol ħ E
      have h' := W.isSecondOrderSolution_sol ħ 0
      rw [q] at h h'
      exact h.ext h' (isRegularCoefficient_of_continuous continuous_const) (x₀ := 0)
        (by rw [W.sol_zero, W.sol_zero]) (by rw [W.solDeriv_zero, W.solDeriv_zero])
    have c : W.endAngle ħ = fun _ => W.endAngle ħ 0 := funext fun E => by
      rw [endAngle, endAngle, (s E).1, (s E).2, q, q]
    rw [c]
    exact continuous_const
  set k := 2 * W.mass / ħ ^ 2 with hk
  have k0 : k ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hm.ne') (pow_ne_zero 2 hħ)
  set Wf : ℝ → ℝ := fun x => k * W.V x with hWf
  have Wc : Continuous Wf := continuous_const.mul W.continuous_V
  have q : ∀ E, waveCoefficient W.mass ħ W.V E = fun x => Wf x - k * E := fun E =>
    funext fun x => by
      rw [waveCoefficient, ← hk, mul_sub]
  have sol : ∀ e, IsSecondOrderSolution (fun x => Wf x - e) (W.sol ħ (e / k))
      (W.solDeriv ħ (e / k)) := fun e => by
    have h := W.isSecondOrderSolution_sol ħ (e / k)
    rwa [q, mul_div_cancel₀ _ k0] at h
  have joint := continuousOn_secondOrder_shift (U := fun e => W.sol ħ (e / k))
    (V := fun e => W.solDeriv ħ (e / k)) Wc sol (y := 0) (z := 1) (fun e => W.sol_zero _ _)
    (fun e => W.solDeriv_zero _ _) (R := W.width)
  have hL := W.width_pos.le
  have joint' : Continuous fun p : ℝ × ℝ => (W.sol ħ p.1 (projIcc 0 W.width hL p.2),
      W.solDeriv ħ p.1 (projIcc 0 W.width hL p.2)) := by
    have c : Continuous fun p : ℝ × ℝ => (k * p.1, (projIcc 0 W.width hL p.2 : ℝ)) :=
      (continuous_const.mul continuous_fst).prodMk
        (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd))
    have := joint.comp_continuous c fun p => ⟨mem_univ _, (projIcc 0 W.width hL p.2).2⟩
    refine this.congr fun p => ?_
    simp only [Function.comp_def, mul_div_cancel_left₀ _ k0]
  set G : ℝ → ℝ → ℝ := fun E x =>
    prueferRate (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E) (W.solDeriv ħ E)
      (projIcc 0 W.width hL x)
  have Gc : Continuous (Function.uncurry G) := by
    have cu := joint'.fst
    have cv := joint'.snd
    have cq : Continuous fun p : ℝ × ℝ =>
        waveCoefficient W.mass ħ W.V p.1 (projIcc 0 W.width hL p.2) :=
      continuous_const.mul ((W.continuous_V.comp
        (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd))).sub
        continuous_fst)
    refine (continuous_const.mul ((cv.pow 2).sub (cq.mul (cu.pow 2)))).div
      ((cu.pow 2).add (continuous_const.mul (cv.pow 2))) fun p => ?_
    exact (sq_add_sq_pos_of_secondOrder (W.isSecondOrderSolution_sol ħ p.1)
      (continuous_waveCoefficient W.continuous_V _ _ _) (W.solDeriv_zero _ _) one_pos _).ne'
  have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) Gc 0 W.width
  refine c.congr fun E => intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hL] at hx
  simp only [G, projIcc_of_mem hL hx]

/-- **For every `n` there is exactly one level**: if `[nπħ - Cħ², nπħ + Cħ²]` lies in
`[S(E₁), S(E₂)]`, there is exactly one energy in `[E₁, E₂]` with a wave function with `n`
zeros. -/
theorem existsUnique_hasLevel {ħ E₁ E₂ C : ℝ} {n : ℕ} (hħ : 0 < ħ) (h12 : E₁ ≤ E₂)
    (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁)
    (hC : ∀ (E : ℝ) (_ : E₁ ≤ E) (hE : ∀ x ∈ Icc 0 W.width, W.V x < E),
      (W.momentum hE).control W.width ≤ C)
    (low : W.action E₁ ≤ n * π * ħ - C * ħ ^ 2) (high : n * π * ħ + C * ħ ^ 2 ≤ W.action E₂) :
    ∃! E, E ∈ Icc E₁ E₂ ∧ W.HasLevel ħ E n := by
  have h₂ : ∀ x ∈ Icc 0 W.width, W.V x < E₂ := fun x hx => (h₁ x hx).trans_le h12
  have C₁ := hC E₁ le_rfl h₁
  have C₂ := hC E₂ h12 h₂
  have est : ∀ (E : ℝ) (hE : ∀ x ∈ Icc 0 W.width, W.V x < E),
      (W.momentum hE).control W.width ≤ C →
      |W.phase ħ (W.momentum hE) E - W.action E / ħ| ≤ C * ħ := fun E hE hC => by
    refine (abs_phase_sub_le hħ (W.momentum_sq hE)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hC hħ.le
  have l : W.phase ħ (W.momentum h₁) E₁ ≤ n * π := by
    have h := (abs_le.1 (est E₁ h₁ C₁)).2
    have d : W.action E₁ / ħ ≤ n * π - C * ħ := by
      rw [div_le_iff₀ hħ]
      exact low.trans_eq (by ring)
    linarith
  have r : n * π ≤ W.phase ħ (W.momentum h₂) E₂ := by
    have h := (abs_le.1 (est E₂ h₂ C₂)).1
    have d : n * π + C * ħ ≤ W.action E₂ / ħ := by
      rw [le_div_iff₀ hħ]
      exact le_trans (le_of_eq (by ring)) high
    linarith
  obtain ⟨f₁, i₁⟩ := floor_endAngle_and_phase_eq_iff hħ (W.momentum_sq h₁)
  obtain ⟨f₂, i₂⟩ := floor_endAngle_and_phase_eq_iff hħ (W.momentum_sq h₂)
  have pos : ∀ E, 0 < W.endAngle ħ E := fun E => (W.pruefer_facts ħ E).2.1
  have θ1 : W.endAngle ħ E₁ ≤ n * π := by
    rcases l.eq_or_lt with h | h
    · exact ((i₁ n).1 h).le
    have p0 := (phase_counts hħ (W.momentum_sq h₁)).2.1
    have k : ⌊W.phase ħ (W.momentum h₁) E₁ / π⌋₊ < n :=
      (Nat.floor_lt (div_nonneg p0.le Real.pi_pos.le)).2 ((div_lt_iff₀ Real.pi_pos).2 h)
    rw [← f₁, Nat.floor_lt (div_nonneg (pos _).le Real.pi_pos.le),
      div_lt_iff₀ Real.pi_pos] at k
    exact k.le
  have θ2 : n * π ≤ W.endAngle ħ E₂ := by
    have p0 := (phase_counts hħ (W.momentum_sq h₂)).2.1
    have k : n ≤ ⌊W.phase ħ (W.momentum h₂) E₂ / π⌋₊ :=
      Nat.le_floor ((le_div_iff₀ Real.pi_pos).2 r)
    rw [← f₂, Nat.le_floor_iff (div_nonneg (pos _).le Real.pi_pos.le),
      le_div_iff₀ Real.pi_pos] at k
    exact k
  obtain ⟨E, hE, h⟩ := intermediate_value_Icc h12 (W.continuous_endAngle ħ).continuousOn
    ⟨θ1, θ2⟩
  refine ⟨E, ⟨hE, (W.hasLevel_iff_endAngle ħ E n).2 h⟩, fun E' h' => ?_⟩
  exact (W.endAngle_strictMono hħ).injective
    (((W.hasLevel_iff_endAngle ħ E' n).1 h'.2).trans h.symm)

/-- **Exactly one eigenvalue near `S(E) = nπħ`**, for `ħ` small: there is exactly one eigenvalue
in `[E₁, E₂]` with `|S(E) - nπħ| ≤ Cħ²`. -/
theorem existsUnique_eigenvalue_near {ħ E₁ E₂ C : ℝ} {n : ℕ} (hħ : 0 < ħ)
    (small : 2 * C * ħ < π) (h12 : E₁ ≤ E₂)
    (h₁ : ∀ x ∈ Icc 0 W.width, W.V x < E₁)
    (hC : ∀ (E : ℝ) (_ : E₁ ≤ E) (hE : ∀ x ∈ Icc 0 W.width, W.V x < E),
      (W.momentum hE).control W.width ≤ C)
    (low : W.action E₁ ≤ n * π * ħ - C * ħ ^ 2) (high : n * π * ħ + C * ħ ^ 2 ≤ W.action E₂) :
    ∃! E, E ∈ Icc E₁ E₂ ∧ W.IsEigenvalue ħ E ∧ |W.action E - n * π * ħ| ≤ C * ħ ^ 2 := by
  have above : ∀ E, E₁ ≤ E → ∀ x ∈ Icc 0 W.width, W.V x < E := fun E h x hx =>
    (h₁ x hx).trans_le h
  obtain ⟨E, ⟨hE, hl⟩, uniq⟩ := existsUnique_hasLevel (C := C) hħ h12 h₁ hC low high
  refine ⟨E, ⟨hE, (W.isEigenvalue_iff_exists_hasLevel ħ E).2 ⟨n, hl⟩,
    abs_action_sub_le hħ (above E hE.1) (hC E hE.1 (above E hE.1)) hl⟩,
    fun E' ⟨hE', ev, near⟩ => ?_⟩
  obtain ⟨m, hm⟩ := (W.isEigenvalue_iff_exists_hasLevel ħ E').1 ev
  have b := abs_action_sub_le hħ (above E' hE'.1) (hC E' hE'.1 (above E' hE'.1)) hm
  have d : |(m : ℝ) - n| * (π * ħ) ≤ 2 * C * ħ * ħ := by
    have h := abs_sub_le (n * π * ħ) (W.action E') (m * π * ħ)
    have e : |(m : ℝ) - n| * (π * ħ) = |n * π * ħ - m * π * ħ| := by
      rw [abs_sub_comm ((n : ℝ) * π * ħ),
        show (m : ℝ) * π * ħ - n * π * ħ = (m - n) * (π * ħ) by ring, abs_mul,
        abs_of_pos (mul_pos Real.pi_pos hħ)]
    rw [e]
    exact (h.trans (add_le_add ((abs_sub_comm _ _).trans_le near) b)).trans_eq (by ring)
  have lt : |(m : ℝ) - n| < 1 := by
    refine lt_of_mul_lt_mul_right (a := π * ħ) ?_ (mul_pos Real.pi_pos hħ).le
    rw [one_mul]
    exact d.trans_lt (mul_lt_mul_of_pos_right small hħ)
  have mn : m = n := by
    have h1 : ((|(m : ℤ) - n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact lt
    have h2 := Int.abs_lt_one_iff.1 (Int.cast_lt.1 h1)
    exact Int.natCast_inj.1 (sub_eq_zero.1 h2)
  exact uniq E' ⟨hE', mn ▸ hm⟩

end WalledWell

end PhysicsMath.QuantumMechanics.Semiclassics
