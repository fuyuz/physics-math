module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhysicsMath.Mathematics.LinearODEUnique

/-!
# The high gain of a free electron laser (Bonifacio, Pellegrini and Narducci)

Along the undulator the amplitude `A` of the wave, the bunching `b` and the momentum modulation
`p` of a cold beam at resonance obey, to first order, `b' = -ip`, `p' = -A`, `A' = b`. Hence
`A''' = iA`. Of the three modes `e^{λz}`, `λ³ = i`, exactly one grows, with the rate `√3/2`. A wave
`A₀` sent into an unbunched beam splits evenly into the three, so that
`|A(z)|² e^{-√3 z} → |A₀|²/9`.

## Physical assumptions
- Input that describes the system: the linearized equations of a cold beam at resonance in the
  scaled variables (one dimensional model, no space charge). Their derivation from the motion
  and from Maxwell's equations is not done here.

## Main definitions
- `IsHighGainSolution A b p`, `highGainAmplitude A₀`

## Main results
- `IsHighGainSolution.hasDerivAt_third`: `A''' = iA`
- `cube_eq_I_re_pos_iff`: exactly one growing mode
- `isHighGainSolution_input`, `IsHighGainSolution.eq_input`
- `tendsto_intensity`: **one ninth of the input grows exponentially**

## References
- R. Bonifacio, C. Pellegrini, L. M. Narducci, *Collective instabilities and high-gain regime in
  a free electron laser*, Opt. Commun. **50**, 373 (1984), doi 10.1016/0030-4018(84)90105-6
-/

@[expose] public section

open Complex Filter
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- A solution of the linear equations of the amplitude `A`, the bunching `b` and the momentum
modulation `p`. -/
structure IsHighGainSolution (A b p : ℝ → ℂ) : Prop where
  /-- The bunching grows by the momentum modulation. -/
  hasDerivAt_bunching : ∀ z, HasDerivAt b (-I * p z) z
  /-- The wave modulates the momenta. -/
  hasDerivAt_momentum : ∀ z, HasDerivAt p (-A z) z
  /-- The bunched beam radiates. -/
  hasDerivAt_amplitude : ∀ z, HasDerivAt A (b z) z

/-- The growing mode. -/
noncomputable def growingRoot : ℂ := ⟨√3 / 2, 1 / 2⟩

/-- The damped mode. -/
noncomputable def dampedRoot : ℂ := ⟨-(√3 / 2), 1 / 2⟩

private theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]

theorem growingRoot_eq : growingRoot = (√3 + I) / 2 := by
  apply Complex.ext <;> simp [growingRoot]

theorem dampedRoot_eq : dampedRoot = (-√3 + I) / 2 := by
  apply Complex.ext <;> simp [dampedRoot, neg_div]

private theorem sum_roots : growingRoot + dampedRoot + -I = 0 := by
  rw [growingRoot_eq, dampedRoot_eq]
  ring

private theorem sum_sq_roots : growingRoot ^ 2 + dampedRoot ^ 2 + (-I) ^ 2 = 0 := by
  rw [growingRoot_eq, dampedRoot_eq]
  linear_combination sqrt_three_sq / 2 + (3 / 2 : ℂ) * I_sq

theorem cube_sub_I_eq (l : ℂ) : l ^ 3 - I = (l - growingRoot) * (l - dampedRoot) * (l + I) := by
  have h : (l - growingRoot) * (l - dampedRoot) = l ^ 2 - I * l - 1 := by
    rw [growingRoot_eq, dampedRoot_eq]
    linear_combination (-1 / 4 : ℂ) * sqrt_three_sq + (1 / 4 : ℂ) * I_sq
  rw [h]
  linear_combination l * I_sq

/-- **Exactly one growing mode**: of the roots of `λ³ = i` only `(√3 + i)/2` has a positive real
part, `√3/2`. -/
theorem cube_eq_I_re_pos_iff {l : ℂ} (h : l ^ 3 = I) : 0 < l.re ↔ l = growingRoot := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro hl
    have h0 := cube_sub_I_eq l
    rw [h, sub_self, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
    rcases h0 with (h1 | h1) | h1
    · exact h1
    · rw [h1] at hl
      simp only [dampedRoot] at hl
      linarith
    · rw [eq_neg_of_add_eq_zero_left h1] at hl
      simp at hl
  · rintro rfl
    exact div_pos h3 two_pos

private theorem root_cube {l : ℂ} (h : l = growingRoot ∨ l = dampedRoot ∨ l = -I) :
    l ^ 3 = I := by
  have h0 := cube_sub_I_eq l
  have : (l - growingRoot) * (l - dampedRoot) * (l + I) = 0 := by
    rcases h with rfl | rfl | rfl <;> simp
  exact sub_eq_zero.1 (h0.trans this)

/-- The derivatives of the amplitude. -/
theorem IsHighGainSolution.hasDerivAt_third {A b p : ℝ → ℂ} (h : IsHighGainSolution A b p)
    (z : ℝ) : deriv A = b ∧ deriv (deriv A) = (fun z => -I * p z) ∧
      deriv (deriv (deriv A)) z = I * A z := by
  have h1 : deriv A = b := funext fun z => (h.hasDerivAt_amplitude z).deriv
  have h2 : deriv b = fun z => -I * p z := funext fun z => (h.hasDerivAt_bunching z).deriv
  refine ⟨h1, h1 ▸ h2, ?_⟩
  rw [h1, h2, ((h.hasDerivAt_momentum z).const_mul (-I)).deriv]
  ring

/-- The sum `(A₀/3) ∑ λ^k e^{λz}` over the three modes. -/
noncomputable def modeSum (A₀ : ℂ) (k : ℕ) (z : ℝ) : ℂ :=
  A₀ / 3 * (growingRoot ^ k * exp (growingRoot * z) + dampedRoot ^ k * exp (dampedRoot * z)
    + (-I) ^ k * exp (-I * z))

/-- The amplitude of a wave `A₀` sent into an unbunched beam. -/
noncomputable def highGainAmplitude (A₀ : ℂ) : ℝ → ℂ := modeSum A₀ 0

private theorem hasDerivAt_modeSum (A₀ : ℂ) (k : ℕ) (z : ℝ) :
    HasDerivAt (modeSum A₀ k) (modeSum A₀ (k + 1) z) z := by
  have h : ∀ l : ℂ, HasDerivAt (fun z : ℝ => l ^ k * exp (l * z)) (l ^ (k + 1) * exp (l * z)) z :=
    fun l => by
      have h1 : HasDerivAt (fun z : ℝ => l * z) l z := by
        simpa using (hasDerivAt_id z).ofReal_comp.const_mul l
      exact (h1.cexp.const_mul (l ^ k)).congr_deriv (by ring)
  exact (((h growingRoot).add (h dampedRoot)).add (h (-I))).const_mul (A₀ / 3)

private theorem modeSum_add_three (A₀ : ℂ) (k : ℕ) (z : ℝ) :
    modeSum A₀ (k + 3) z = I * modeSum A₀ k z := by
  simp only [modeSum, pow_add, root_cube (Or.inl rfl), root_cube (Or.inr (Or.inl rfl)),
    root_cube (Or.inr (Or.inr rfl))]
  ring

/-- The solution with `A(0) = A₀` and no bunching and no modulation at the entrance. -/
theorem isHighGainSolution_input (A₀ : ℂ) :
    IsHighGainSolution (highGainAmplitude A₀) (modeSum A₀ 1) (fun z => I * modeSum A₀ 2 z) ∧
      highGainAmplitude A₀ 0 = A₀ ∧ modeSum A₀ 1 0 = 0 ∧ I * modeSum A₀ 2 0 = 0 := by
  refine ⟨⟨fun z => ?_, fun z => ?_, fun z => hasDerivAt_modeSum A₀ 0 z⟩, ?_, ?_, ?_⟩
  · refine (hasDerivAt_modeSum A₀ 1 z).congr_deriv ?_
    linear_combination (modeSum A₀ 2 z) * I_sq
  · refine ((hasDerivAt_modeSum A₀ 2 z).const_mul I).congr_deriv ?_
    rw [modeSum_add_three A₀ 0, highGainAmplitude]
    linear_combination (modeSum A₀ 0 z) * I_sq
  · simp only [highGainAmplitude, modeSum, pow_zero, ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · simp only [modeSum, pow_one, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sum_roots,
      mul_zero]
  · simp only [modeSum, ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sum_sq_roots, mul_zero]

/-- **Uniqueness**: every solution with these data at the entrance is this one. -/
theorem IsHighGainSolution.eq_input {A b p : ℝ → ℂ} (h : IsHighGainSolution A b p) {A₀ : ℂ}
    (hA : A 0 = A₀) (hb : b 0 = 0) (hp : p 0 = 0) : A = highGainAmplitude A₀ := by
  set M : (ℂ × ℂ × ℂ) →L[ℝ] (ℂ × ℂ × ℂ) :=
    (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ) |> fun a =>
      let b' := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
      let p' := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
      b'.prod (((-I) • p').prod (-a))) with hM
  have key : ∀ {A b p : ℝ → ℂ}, IsHighGainSolution A b p → ∀ z,
      HasDerivAt (fun z => (A z, b z, p z)) (M (A z, b z, p z)) z := fun h z => by
    refine ((h.hasDerivAt_amplitude z).prodMk
      ((h.hasDerivAt_bunching z).prodMk (h.hasDerivAt_momentum z))).congr_deriv ?_
    simp [hM]
  obtain ⟨h', h0, h1, h2⟩ := isHighGainSolution_input A₀
  have e := eq_of_hasDerivAt_linear (A := fun _ => M) continuous_const (key h) (key h')
    (by simp only [hA, hb, hp, h0, h1, h2])
  exact funext fun z => congrArg Prod.fst (congrFun e z)

/-- **The high gain**: the intensity grows like `e^{√3 z}`, and one ninth of the input is in the
growing mode. -/
theorem tendsto_intensity (A₀ : ℂ) :
    Tendsto (fun z => ‖highGainAmplitude A₀ z‖ ^ 2 * Real.exp (-(√3 * z))) atTop
      (𝓝 (‖A₀‖ ^ 2 / 9)) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hdec : ∀ l : ℂ, l.re < growingRoot.re →
      Tendsto (fun z : ℝ => exp ((l - growingRoot) * z)) atTop (𝓝 0) := fun l hl => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp, mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hl))
  have h1 := hdec dampedRoot (by simp only [dampedRoot, growingRoot]; linarith)
  have h2 := hdec (-I) (by simp [growingRoot, h3])
  have key := ((((h1.const_add 1).add h2).const_mul (A₀ / 3)).norm).pow 2
  have e : ‖A₀ / 3 * (1 + 0 + 0)‖ ^ 2 = ‖A₀‖ ^ 2 / 9 := by
    rw [add_zero, add_zero, mul_one, norm_div, div_pow, RCLike.norm_ofNat]
    norm_num
  rw [e] at key
  refine key.congr fun z => ?_
  have hs : highGainAmplitude A₀ z = A₀ / 3 * (1 + exp ((dampedRoot - growingRoot) * z)
      + exp ((-I - growingRoot) * z)) * exp (growingRoot * z) := by
    have hm : ∀ l : ℂ, exp ((l - growingRoot) * z) * exp (growingRoot * z) = exp (l * z) :=
      fun l => by
        rw [← Complex.exp_add]
        ring_nf
    simp only [highGainAmplitude, modeSum, pow_zero, one_mul, ← hm dampedRoot, ← hm (-I)]
    ring
  have hn : ‖exp (growingRoot * z)‖ ^ 2 = Real.exp (√3 * z) := by
    rw [norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp only [growingRoot, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    push_cast
    ring
  rw [hs, norm_mul (A₀ / 3 * _), mul_pow, hn, mul_assoc, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, mul_one]

end PhysicsMath.Electromagnetism.ParticleBeams
