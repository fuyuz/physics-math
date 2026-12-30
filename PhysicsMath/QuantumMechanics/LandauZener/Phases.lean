module

public import PhysicsMath.QuantumMechanics.LandauZener.Theorem

/-!
# The phases of the transition

Beyond the probabilities, the amplitudes themselves have limits once the adiabatic phases are
removed. For a coupling `g ≠ 0`, `δ = g²`, and the solution with
`c₁(t) e^(it²/4) |t|^(iδ) → 1` and `c₂ → 0` for `t → -∞`, one has for `t → +∞`
`c₁(t) e^(it²/4) |t|^(iδ) → e^(-πδ)`, real and positive, and
`c₂(t) e^(-it²/4) |t|^(-iδ) → -ω g √(2π) e^(-πδ/2) / Γ(1 + iδ)`, `ω = e^(iπ/4)`: the other
amplitude has the phase of `Γ(1 - iδ)`, up to the constant `-ω`.

## Physical assumptions
The Schrödinger equation with the Hamiltonian of `Equation.lean`.

## Main definitions
- `sweepDressing g t = e^(it²/4) |t|^(ig²)`

## Main results
- `tendsto_sweepFirst_mul_dressing`: the asymptotic amplitude of the exact solution
- `exists_sweep_normalized`: the solution with the given phase at `-∞` exists
- `tendsto_dressed_of_normalized`: **the two amplitudes after the transition**

## References
- C. Zener, *Non-adiabatic crossing of energy levels*, Proc. R. Soc. Lond. A 137, 696 (1932)
- E. Majorana, *Atomi orientati in campo magnetico variabile*, Nuovo Cimento 9, 43 (1932)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics
open scoped ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.LandauZener

/-- The factor `e^(it²/4) |t|^(ig²)` that removes the adiabatic phase of the first amplitude. -/
noncomputable def sweepDressing (g t : ℝ) : ℂ :=
  cexp (I * t ^ 2 / 4) * ((|t| : ℝ) : ℂ) ^ ((g ^ 2 : ℝ) * I)

/-- The limit of `φ₁(t)` without its phase, `Γ(1 + ig²) e^(πg²/4) / (ω g)`. -/
noncomputable def sweepLimit (g : ℝ) : ℂ :=
  Gamma ((g ^ 2 : ℝ) * I + 1) * Real.exp (Real.pi * g ^ 2 / 4) / (sweepPhase * g)

theorem sweepDressing_neg (g t : ℝ) : sweepDressing g (-t) = sweepDressing g t := by
  rw [sweepDressing, sweepDressing, abs_neg, ofReal_neg, neg_sq]

theorem norm_sweepDressing {g t : ℝ} (ht : t ≠ 0) : ‖sweepDressing g t‖ = 1 := by
  have h : I * (t : ℂ) ^ 2 / 4 = (t ^ 2 / 4 : ℝ) * I := by
    push_cast
    ring
  rw [sweepDressing, norm_mul, h, norm_exp_ofReal_mul_I, one_mul,
    norm_cpow_eq_rpow_re_of_pos (abs_pos.2 ht), re_ofReal_mul, I_re, mul_zero, Real.rpow_zero]

theorem sweepDressing_mul_conj {g t : ℝ} (ht : t ≠ 0) :
    sweepDressing g t * conj (sweepDressing g t) = 1 := by
  rw [mul_conj', norm_sweepDressing ht, ofReal_one, one_pow]

private theorem sweepPhase_cpow (g : ℝ) :
    sweepPhase ^ (-((g ^ 2 : ℝ) * I)) = Real.exp (Real.pi * g ^ 2 / 4) := by
  have h : log sweepPhase = (Real.pi / 4 : ℝ) * I := by
    have hπ := Real.pi_pos
    refine log_exp ?_ ?_ <;> rw [im_ofReal_mul, I_im, mul_one] <;> linarith
  rw [cpow_def_of_ne_zero sweepPhase_ne_zero, h, ofReal_exp]
  congr 1
  have e : (Real.pi / 4 : ℝ) * I * -((g ^ 2 : ℝ) * I)
      = -(((Real.pi / 4 : ℝ) : ℂ) * (g ^ 2 : ℝ)) * (I * I) := by ring
  rw [e, I_mul_I]
  push_cast
  ring

private theorem sweepLimit_ne_zero {g : ℝ} (hg : g ≠ 0) : sweepLimit g ≠ 0 := by
  have hΓ : Gamma ((g ^ 2 : ℝ) * I + 1) ≠ 0 := by
    refine Gamma_ne_zero_of_re_pos ?_
    rw [add_re, re_ofReal_mul, I_re, mul_zero, zero_add, one_re]
    exact one_pos
  exact div_ne_zero (mul_ne_zero hΓ (ofReal_ne_zero.2 (Real.exp_ne_zero _)))
    (mul_ne_zero sweepPhase_ne_zero (ofReal_ne_zero.2 hg))

/-- **The asymptotic amplitude** of the exact solution:
`φ₁(t) e^(it²/4) t^(ig²) → Γ(1 + ig²) e^(πg²/4) / (ω g)`. -/
theorem tendsto_sweepFirst_mul_dressing (g : ℝ) :
    Tendsto (fun t => sweepFirst g t * sweepDressing g t) atTop (𝓝 (sweepLimit g)) := by
  set s : ℂ := (g ^ 2 : ℝ) * I with hs
  have hre : s.re = 0 := by rw [hs, re_ofReal_mul, I_re, mul_zero]
  have h1 : 0 < (s + 1).re := by rw [add_re, hre, one_re, zero_add]; exact one_pos
  have h2 : 0 < (s + 2).re := by rw [add_re, hre, re_ofNat, zero_add]; exact two_pos
  have hω := sweepPhase_ne_zero
  have L1 := tendsto_cpow_mul_gaussianMellin h1 sweepPhase_re_pos
  have L2 := tendsto_cpow_mul_gaussianMellin h2 sweepPhase_re_pos
  have h0 : Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) ^ 2) atTop (𝓝 0) := by
    have h := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [ofReal_zero] at h
    simpa only [Function.comp_def, ofReal_inv, zero_pow two_ne_zero] using h.pow 2
  have h := ((h0.mul L2).add (L1.const_mul sweepPhase)).const_mul (sweepPhase * g)⁻¹
  have hv : (sweepPhase * g)⁻¹ * (0 * (Gamma (s + 2) * sweepPhase ^ (-(s + 2)))
      + sweepPhase * (Gamma (s + 1) * sweepPhase ^ (-(s + 1)))) = sweepLimit g := by
    have e : sweepPhase * sweepPhase ^ (-(s + 1)) = Real.exp (Real.pi * g ^ 2 / 4) := by
      rw [neg_add, cpow_add _ _ hω, cpow_neg_one, mul_left_comm, mul_inv_cancel₀ hω, mul_one, hs,
        sweepPhase_cpow]
    rw [sweepLimit, ← hs, zero_mul, zero_add, mul_left_comm sweepPhase, e, inv_mul_eq_div]
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ s * t := by rw [cpow_add _ _ ht0, cpow_one]
  have e2 : (t : ℂ) ^ (s + 2) = (t : ℂ) ^ s * t ^ 2 := by rw [cpow_add _ _ ht0, cpow_ofNat]
  have hg' : cexp (-((sweepPhase * t) ^ 2 / 4)) * cexp (I * t ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, mul_pow, pow_two sweepPhase, sweepPhase_mul_self, neg_add_cancel,
      Complex.exp_zero]
  have o1 : ((g ^ 2 : ℝ) * I + 1 + 1 : ℂ) = s + 2 := by rw [← hs]; ring
  rw [sweepFirst, sweepDressing, abs_of_pos ht, o1, ← hs, weberFunction, weberFunction, e1, e2]
  have hinv : ((t : ℂ)⁻¹) ^ 2 * (t : ℂ) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ ht0, one_pow]
  linear_combination ((sweepPhase * g)⁻¹ * (t : ℂ) ^ s * gaussianMellin (s + 2) (sweepPhase * t))
      * hinv
    - ((sweepPhase * g)⁻¹ * (t : ℂ) ^ s * (gaussianMellin (s + 2) (sweepPhase * t)
      + sweepPhase * t * gaussianMellin (s + 1) (sweepPhase * t))) * hg'

variable {g : ℝ}

/-- The values of the exact solution that are needed: `|A|² = ‖φ‖²`, `⟨φ,ψ⟩ / |A|²` and the
product `φ₁(0) φ₂(0)`. -/
private theorem limit_values (hg : g ≠ 0) :
    ‖sweepLimit g‖ ^ 2 = ‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2 ∧
      ‖sweepFirst g 0‖ ^ 2 - ‖sweepSecond g 0‖ ^ 2
        = Real.exp (-(Real.pi * g ^ 2)) * ‖sweepLimit g‖ ^ 2 := by
  have hφ := isSweepSolution_sweep hg
  have hA : ‖sweepLimit g‖ ^ 2 = ‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2 := by
    have h1 : Tendsto (fun t => ‖sweepFirst g t‖ ^ 2) atTop (𝓝 (‖sweepLimit g‖ ^ 2)) := by
      refine ((tendsto_sweepFirst_mul_dressing g).norm.pow 2).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [norm_mul, norm_sweepDressing ht.ne', mul_one]
    have h2 : Tendsto (fun t => ‖sweepFirst g t‖ ^ 2) atTop
        (𝓝 (‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2)) := by
      have h := ((tendsto_sweepSecond g).norm.pow 2).const_sub
        (‖sweepFirst g 0‖ ^ 2 + ‖sweepSecond g 0‖ ^ 2)
      rw [norm_zero, zero_pow two_ne_zero, sub_zero] at h
      exact h.congr fun t => by rw [← hφ.norm_eq t 0, add_sub_cancel_right]
    exact tendsto_nhds_unique h1 h2
  refine ⟨hA, ?_⟩
  have hx : 0 < Real.pi * g ^ 2 / 2 :=
    div_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hg)) two_pos
  rw [hA, norm_sweepFirst_zero_sq hg, norm_sweepSecond_zero_sq]
  set x := Real.pi * g ^ 2 / 2 with hx'
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have he : Real.exp (-(Real.pi * g ^ 2)) = Real.exp (-x) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hx']
    push_cast
    ring
  have h1 : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have h2 : Real.exp (-x) * (Real.cosh x + Real.sinh x) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : Real.cosh x - Real.sinh x = Real.exp (-x) ^ 2 * (Real.sinh x + Real.cosh x) := by
    linear_combination h1 - Real.exp (-x) * h2
  rw [he]
  field_simp
  linear_combination h3

/-- `2 φ₁(0) φ₂(0) / A = √(2π) e^(-πg²/4)`, by the duplication formula. -/
private theorem two_mul_values (g : ℝ) :
    2 * sweepFirst g 0 * sweepSecond g 0
      = √(2 * Real.pi) * Real.exp (-(Real.pi * g ^ 2 / 4)) * sweepLimit g := by
  set s : ℂ := (g ^ 2 : ℝ) * I with hs
  have hre : s.re = 0 := by rw [hs, re_ofReal_mul, I_re, mul_zero]
  have h1 : 0 < (s + 1).re := by rw [add_re, hre, one_re, zero_add]; exact one_pos
  have h2 : 0 < (s + 1 + 1).re := by
    rw [add_re, add_re, hre, one_re, zero_add]
    norm_num
  have h0 : ∀ s, weberFunction s 0 = gaussianMellin s 0 := fun s => by
    rw [weberFunction, zero_pow two_ne_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
  have hd := Gamma_mul_Gamma_add_half ((s + 1) / 2)
  have e1 : (s + 1) / 2 + 1 / 2 = (s + 1 + 1) / 2 := by ring
  have e2 : 2 * ((s + 1) / 2) = s + 1 := by ring
  have e3 : 1 - (s + 1) = -s := by ring
  rw [e1, e2, e3] at hd
  have hp : (2 : ℂ) ^ ((s + 1 + 1) / 2 - 1) * 2 ^ ((s + 1) / 2 - 1) * 2 ^ (-s)
      = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    have e : (s + 1 + 1) / 2 - 1 + ((s + 1) / 2 - 1) + -s = -(1 / 2 : ℂ) := by ring
    have e' : (((1 / 2 : ℝ)) : ℂ) = 1 / 2 := by push_cast; ring
    rw [e, cpow_neg, Real.sqrt_eq_rpow, ofReal_cpow zero_le_two, ofReal_ofNat, e']
  have h2π : (√(2 * Real.pi) : ℂ) = 2 * ((√2 : ℝ) : ℂ)⁻¹ * (√Real.pi : ℝ) := by
    have h : (√2 : ℂ) * (√2 : ℝ) = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
    have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 two_pos)
    have e : (2 : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ = (√2 : ℝ) := by
      rw [mul_inv_eq_iff_eq_mul₀ h0, h]
    rw [e, ← ofReal_mul, Real.sqrt_mul zero_le_two]
  have hE : (Real.exp (-(Real.pi * g ^ 2 / 4)) : ℂ) * Real.exp (Real.pi * g ^ 2 / 4) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  have hA : (√(2 * Real.pi) : ℂ) * Real.exp (-(Real.pi * g ^ 2 / 4)) * sweepLimit g
      = √(2 * Real.pi) * Gamma (s + 1) / (sweepPhase * g) := by
    rw [sweepLimit, ← hs]
    linear_combination ((√(2 * Real.pi) : ℂ) * Gamma (s + 1) / (sweepPhase * g)) * hE
  rw [hA, sweepFirst, sweepSecond, ← hs, ofReal_zero, mul_zero, zero_mul, add_zero, h0, h0,
    gaussianMellin_zero h2, gaussianMellin_zero h1, h2π]
  linear_combination (2 * (sweepPhase * g)⁻¹ * (2 : ℂ) ^ ((s + 1 + 1) / 2 - 1)
      * 2 ^ ((s + 1) / 2 - 1)) * hd
    + (2 * (sweepPhase * g)⁻¹ * Gamma (s + 1) * (√Real.pi : ℝ)) * hp

/-- **The solution with a given phase at `-∞` exists**: `c₁(t) e^(it²/4) |t|^(ig²) → 1` and
`c₂ → 0`. -/
theorem exists_sweep_normalized (hg : g ≠ 0) :
    ∃ c₁ c₂ : ℝ → ℂ, IsSweepSolution g c₁ c₂ ∧
      Tendsto (fun t => c₁ t * sweepDressing g t) atBot (𝓝 1) ∧ Tendsto c₂ atBot (𝓝 0) := by
  have hA := sweepLimit_ne_zero hg
  refine ⟨_, _, (isSweepSolution_reversed hg).const_mul (-(sweepLimit g)⁻¹), ?_, ?_⟩
  · have h := ((tendsto_sweepFirst_mul_dressing g).comp tendsto_neg_atBot_atTop).const_mul
      (sweepLimit g)⁻¹
    rw [inv_mul_cancel₀ hA] at h
    refine h.congr fun t => ?_
    rw [Function.comp_apply, sweepDressing_neg]
    ring
  · have h := ((tendsto_sweepSecond g).comp tendsto_neg_atBot_atTop).const_mul (-(sweepLimit g)⁻¹)
    rwa [mul_zero] at h

/-- **The two amplitudes after the transition**, for every solution with
`c₁(t) e^(it²/4) |t|^(ig²) → 1` and `c₂ → 0` for `t → -∞`: the first one has the limit
`e^(-πg²)`, real and positive, and the second one the phase of `Γ(1 - ig²)` up to `-ω`. -/
theorem tendsto_dressed_of_normalized (hg : g ≠ 0) {c₁ c₂ : ℝ → ℂ}
    (hc : IsSweepSolution g c₁ c₂)
    (h1 : Tendsto (fun t => c₁ t * sweepDressing g t) atBot (𝓝 1))
    (h2 : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun t => c₁ t * sweepDressing g t) atTop
        (𝓝 (Real.exp (-(Real.pi * g ^ 2)) : ℂ)) ∧
      Tendsto (fun t => c₂ t * conj (sweepDressing g t)) atTop
        (𝓝 (-(sweepPhase * g * √(2 * Real.pi) * Real.exp (-(Real.pi * g ^ 2 / 2))
          / Gamma ((g ^ 2 : ℝ) * I + 1)))) := by
  set A := sweepLimit g with hAdef
  have hA : A ≠ 0 := sweepLimit_ne_zero hg
  set φ₁ := sweepFirst g with hφ₁
  set φ₂ := sweepSecond g with hφ₂
  set ψ₁ : ℝ → ℂ := fun t => -φ₁ (-t) with hψ₁
  set ψ₂ : ℝ → ℂ := fun t => φ₂ (-t) with hψ₂
  have hφ : IsSweepSolution g φ₁ φ₂ := isSweepSolution_sweep hg
  have hψ : IsSweepSolution g ψ₁ ψ₂ := isSweepSolution_reversed hg
  have hlimA : Tendsto (fun t => φ₁ t * sweepDressing g t) atTop (𝓝 A) :=
    tendsto_sweepFirst_mul_dressing g
  have hφ2 : Tendsto φ₂ atTop (𝓝 0) := tendsto_sweepSecond g
  -- the solution is the multiple `-ψ / A`
  have huniq : ∀ t, c₁ t = -A⁻¹ * ψ₁ t ∧ c₂ t = -A⁻¹ * ψ₂ t := by
    have hd := hc.sub (hψ.const_mul (-A⁻¹))
    have hd1 : Tendsto (fun t => c₁ t - -A⁻¹ * ψ₁ t) atBot (𝓝 0) := by
      have h3 : Tendsto (fun t => -A⁻¹ * ψ₁ t * sweepDressing g t) atBot (𝓝 1) := by
        have h := (hlimA.comp tendsto_neg_atBot_atTop).const_mul A⁻¹
        rw [inv_mul_cancel₀ hA] at h
        refine h.congr fun t => ?_
        rw [Function.comp_apply, sweepDressing_neg, hψ₁]
        ring
      have h4 := (h1.sub h3).norm
      rw [sub_self, norm_zero] at h4
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h4.congr' ?_
      filter_upwards [eventually_lt_atBot 0] with t ht
      rw [← sub_mul, norm_mul, norm_sweepDressing ht.ne, mul_one]
    have hd2 : Tendsto (fun t => c₂ t - -A⁻¹ * ψ₂ t) atBot (𝓝 0) := by
      have h := h2.sub ((hφ2.comp tendsto_neg_atBot_atTop).const_mul (-A⁻¹))
      rwa [mul_zero, sub_zero] at h
    intro t
    have h0 : Tendsto (fun t => ‖c₁ t - -A⁻¹ * ψ₁ t‖ ^ 2 + ‖c₂ t - -A⁻¹ * ψ₂ t‖ ^ 2) atBot
        (𝓝 0) := by
      simpa using (hd1.norm.pow 2).add (hd2.norm.pow 2)
    have h3 := tendsto_nhds_unique (tendsto_const_nhds.congr fun u => hd.norm_eq t u) h0
    have p1 := sq_nonneg ‖c₁ t - -A⁻¹ * ψ₁ t‖
    have p2 := sq_nonneg ‖c₂ t - -A⁻¹ * ψ₂ t‖
    exact ⟨sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) p1))),
      sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) p2)))⟩
  obtain ⟨hn, hdiff⟩ := limit_values hg
  rw [← hAdef, ← hφ₁, ← hφ₂] at hn hdiff
  have hbound : ∀ t, ‖ψ₁ t‖ ^ 2 + ‖ψ₂ t‖ ^ 2 = ‖A‖ ^ 2 := fun t => by
    rw [hψ.norm_eq t 0, hn, hψ₁, hψ₂]
    simp only [neg_zero, norm_neg]
  have hle : ∀ t, ‖ψ₁ t‖ ≤ ‖A‖ := fun t =>
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by linarith [hbound t, sq_nonneg ‖ψ₂ t‖])
  have hsmall : ∀ f : ℝ → ℂ, (∀ t, ‖f t‖ ≤ ‖A‖) →
      Tendsto (fun t => f t * φ₂ t) atTop (𝓝 0) := fun f hf => by
    refine squeeze_zero_norm (a := fun t => ‖A‖ * ‖φ₂ t‖) (fun t => ?_)
      (by simpa using hφ2.norm.const_mul ‖A‖)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf t) (norm_nonneg _)
  -- `⟨φ, ψ⟩` is constant
  have hP : Tendsto (fun t => conj (φ₁ t) * ψ₁ t) atTop
      (𝓝 ((‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ) : ℂ)) := by
    have h3 : Tendsto (fun t => conj (φ₂ t) * ψ₂ t) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => ‖A‖ * ‖φ₂ t‖) (fun t => ?_)
        (by simpa using hφ2.norm.const_mul ‖A‖)
      rw [norm_mul, norm_conj, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by linarith [hbound t, sq_nonneg ‖ψ₁ t‖])
    have h4 := (tendsto_const_nhds (x := ((‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ) : ℂ))).sub h3
    rw [sub_zero] at h4
    refine h4.congr fun t => ?_
    have e : conj (φ₁ 0) * ψ₁ 0 + conj (φ₂ 0) * ψ₂ 0
        = ((‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hψ₁, hψ₂, neg_zero]
      push_cast
      rw [← conj_mul', ← conj_mul']
      ring
    rw [← e, ← hφ.inner_eq hψ t 0, add_sub_cancel_right]
  -- `⟨(-φ̄₂, φ̄₁), ψ⟩` is constant
  have hQ : Tendsto (fun t => φ₁ t * ψ₂ t) atTop (𝓝 (2 * φ₁ 0 * φ₂ 0)) := by
    have h4 := (tendsto_const_nhds (x := 2 * φ₁ 0 * φ₂ 0)).add (hsmall ψ₁ hle)
    rw [add_zero] at h4
    refine h4.congr fun t => ?_
    have e := hφ.conjSwap.inner_eq hψ t 0
    simp only [map_neg, conj_conj] at e
    have e0 : -φ₂ 0 * ψ₁ 0 + φ₁ 0 * ψ₂ 0 = 2 * φ₁ 0 * φ₂ 0 := by
      simp only [hψ₁, hψ₂, neg_zero]
      ring
    rw [e0] at e
    linear_combination -e
  constructor
  · have hc' := (continuous_conj.tendsto _).comp hlimA
    have h := (hP.const_mul (-A⁻¹)).div hc' ((map_ne_zero _).2 hA)
    have hv : -A⁻¹ * ((‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ) : ℂ) / conj A
        = (Real.exp (-(Real.pi * g ^ 2)) : ℂ) := by
      have e : (‖φ₂ 0‖ ^ 2 - ‖φ₁ 0‖ ^ 2 : ℝ)
          = -(Real.exp (-(Real.pi * g ^ 2)) * ‖A‖ ^ 2) := by linarith
      rw [e, div_eq_iff ((map_ne_zero _).2 hA)]
      push_cast
      rw [← mul_conj']
      linear_combination ((Complex.exp (-(Real.pi * g ^ 2)) : ℂ) * conj A)
        * inv_mul_cancel₀ hA
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hlimA.eventually_ne hA] with t ht hne
    have hE := sweepDressing_mul_conj (g := g) ht.ne'
    have hcne : conj (φ₁ t * sweepDressing g t) ≠ 0 := (map_ne_zero _).2 hne
    rw [Pi.div_apply, Function.comp_apply, (huniq t).1, div_eq_iff hcne, map_mul]
    linear_combination (A⁻¹ * ψ₁ t * conj (φ₁ t)) * hE
  · have h := (hQ.const_mul (-A⁻¹)).div hlimA hA
    have hv : -A⁻¹ * (2 * φ₁ 0 * φ₂ 0) / A
        = -(sweepPhase * g * √(2 * Real.pi) * Real.exp (-(Real.pi * g ^ 2 / 2))
          / Gamma ((g ^ 2 : ℝ) * I + 1)) := by
      have hΓ : Gamma ((g ^ 2 : ℝ) * I + 1) ≠ 0 := by
        refine Gamma_ne_zero_of_re_pos ?_
        rw [add_re, re_ofReal_mul, I_re, mul_zero, zero_add, one_re]
        exact one_pos
      have hw : sweepPhase * g ≠ 0 :=
        mul_ne_zero sweepPhase_ne_zero (ofReal_ne_zero.2 hg)
      have e2 : (Real.exp (-(Real.pi * g ^ 2 / 2)) : ℂ) * Real.exp (Real.pi * g ^ 2 / 4)
          = Real.exp (-(Real.pi * g ^ 2 / 4)) := by
        rw [← ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      have e3 : sweepPhase * g * √(2 * Real.pi) * Real.exp (-(Real.pi * g ^ 2 / 2))
            / Gamma ((g ^ 2 : ℝ) * I + 1)
          = √(2 * Real.pi) * Real.exp (-(Real.pi * g ^ 2 / 4)) / A := by
        rw [div_eq_div_iff hΓ hA, hAdef, sweepLimit, ← e2]
        have hω := sweepPhase_ne_zero
        have hg' : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 hg
        field_simp
      rw [two_mul_values g, ← hAdef, e3]
      field_simp
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hlimA.eventually_ne hA] with t ht hne
    have hE := sweepDressing_mul_conj (g := g) ht.ne'
    rw [Pi.div_apply, (huniq t).2, div_eq_iff hne]
    linear_combination (A⁻¹ * ψ₂ t * φ₁ t) * hE

end PhysicsMath.QuantumMechanics.LandauZener
