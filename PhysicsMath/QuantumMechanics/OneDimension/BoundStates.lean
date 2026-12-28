module

public import PhysicsMath.Mathematics.ConstantCoefficient
public import PhysicsMath.QuantumMechanics.OneDimension.Scattering

/-!
# Bound states in a potential that vanishes outside an interval

A stationary state of energy `E = -ħ²κ²/2m`, `κ > 0`, that tends to zero on the right of the
potential is proportional to `e^{-κx}` there, so that `ψ'(b) = -κ ψ(b)`; similarly on the left.
For `E ≥ 0` there is no state that tends to zero except `ψ = 0`.

## Physical assumptions
Those of `Scattering.lean`.

## Main definitions
- `Scatterer.IsBoundEnergy ħ E`: there is a nonzero state that tends to zero on both sides
- `Scatterer.decayConstant ħ E`: `κ = √(-2mE)/ħ`

## Main results
- `Scatterer.tendsto_atTop_iff`, `Scatterer.tendsto_atBot_iff`: the conditions at the ends
- `Scatterer.energy_neg_of_tendsto`: bound states have negative energy

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §22
-/

@[expose] public section

open Set Filter Topology

namespace PhysicsMath.QuantumMechanics.OneDimension.Scatterer

open Mathematics Complex

variable (S : Scatterer) (ħ E : ℝ)

/-- **A bound state**: `E` is the energy of a nonzero stationary state that tends to zero on both
sides. -/
def IsBoundEnergy : Prop :=
  ∃ ψ φ, S.IsState ħ E ψ φ ∧ ψ ≠ 0 ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)

/-- The decay constant `κ = √(-2mE)/ħ` outside the potential. -/
noncomputable def decayConstant : ℝ := √(2 * S.mass * -E) / ħ

variable {S ħ E} {ψ φ : ℝ → ℂ}

theorem decayConstant_pos (hħ : 0 < ħ) (hE : E < 0) : 0 < S.decayConstant ħ E := by
  have := S.mass_pos
  exact div_pos (Real.sqrt_pos.2 (by nlinarith)) hħ

theorem coefficient_outside_neg (hE : E ≤ 0) {x : ℝ} (hx : x ∉ Icc S.left S.right) :
    waveCoefficient S.mass ħ S.potential E x = S.decayConstant ħ E ^ 2 := by
  have := S.mass_pos
  rw [waveCoefficient, potential, indicator_of_notMem hx, decayConstant, div_pow,
    Real.sq_sqrt (by nlinarith)]
  ring

/-- A state that vanishes with its derivative at one point is zero. -/
theorem IsState.eq_zero (h : S.IsState ħ E ψ φ) {x₀ : ℝ} (h0 : ψ x₀ = 0) (h1 : φ x₀ = 0) :
    ψ = 0 := by
  have z : S.IsState ħ E 0 0 := by
    refine ⟨fun x => hasDerivAt_const x 0, continuous_const, ∅, countable_empty, fun x _ => ?_⟩
    rw [Pi.zero_apply, smul_zero]
    exact hasDerivAt_const x (0 : ℂ)
  exact (IsStationaryState.ext h z S.isRegularCoefficient_potential (x₀ := x₀) h0 h1).1

/-- Right of the potential, a state of negative energy is a combination of `e^{±κx}`. -/
private theorem right_form (h : S.IsState ħ E ψ φ) (hħ : 0 < ħ) (hE : E < 0) :
    ∀ x, S.right ≤ x → ψ x
      = ψ S.right * (Real.cosh (S.decayConstant ħ E * (x - S.right)) : ℂ)
        + φ S.right * ((Real.sinh (S.decayConstant ħ E * (x - S.right))
          / S.decayConstant ħ E : ℝ) : ℂ) := by
  intro x hx
  exact (IsSecondOrderSolution.eqOn_Ici h
    (isSecondOrderSolution_cosh S.right (ψ S.right) (φ S.right)
      (decayConstant_pos hħ hE).ne') (S.isRegularCoefficient_coefficient ħ E)
    (fun y hy => coefficient_outside_neg hE.le fun m => not_le.2 hy m.2) (by simp) (by simp)).1 hx

/-- **The condition at the right end**: a state of negative energy tends to zero for `x → ∞`
exactly if `ψ'(b) = -κ ψ(b)`. -/
theorem tendsto_atTop_iff (h : S.IsState ħ E ψ φ) (hħ : 0 < ħ) (hE : E < 0) :
    Tendsto ψ atTop (𝓝 0) ↔ φ S.right = -(S.decayConstant ħ E : ℂ) * ψ S.right := by
  set κ := S.decayConstant ħ E with hκd
  have hκ : 0 < κ := decayConstant_pos hħ hE
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  set A := (ψ S.right + φ S.right / κ) / 2 with hA
  set B := (ψ S.right - φ S.right / κ) / 2 with hB
  have form : ∀ x, S.right ≤ x → ψ x = A * (Real.exp (κ * (x - S.right)) : ℂ)
      + B * (Real.exp (-(κ * (x - S.right))) : ℂ) := by
    intro x hx
    rw [right_form h hħ hE x hx, ← hκd, Real.cosh_eq, Real.sinh_eq, hA, hB]
    push_cast
    field_simp
    ring
  have grow : Tendsto (fun x => κ * (x - S.right)) atTop atTop :=
    Tendsto.const_mul_atTop hκ (tendsto_atTop_add_const_right _ (-S.right) tendsto_id)
  have up : Tendsto (fun x => Real.exp (κ * (x - S.right))) atTop atTop :=
    Real.tendsto_exp_atTop.comp grow
  have down : Tendsto (fun x => (Real.exp (-(κ * (x - S.right))) : ℂ)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp grow).ofReal
    rwa [ofReal_zero] at this
  have zero : φ S.right = -(κ : ℂ) * ψ S.right ↔ A = 0 := by
    rw [hA, div_eq_zero_iff, or_iff_left two_ne_zero]
    constructor
    · intro e
      rw [e]
      field_simp
      ring
    · intro e
      field_simp at e
      linear_combination e
  rw [zero]
  constructor
  · intro t
    by_contra hA0
    have h1 : Tendsto (fun x => A * (Real.exp (κ * (x - S.right)) : ℂ)) atTop (𝓝 0) := by
      have := t.sub (down.const_mul B)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop S.right] with x hx
      rw [form x hx, add_sub_cancel_right]
    have h2 := h1.norm
    simp only [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, norm_zero] at h2
    exact not_tendsto_atTop_of_tendsto_nhds h2 (up.const_mul_atTop (norm_pos_iff.2 hA0))
  · intro hA0
    have := down.const_mul B
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop S.right] with x hx
    rw [form x hx, hA0, zero_mul, zero_add]

/-- The mirror image of a state. -/
theorem IsState.mirror (h : S.IsState ħ E ψ φ) :
    S.mirror.IsState ħ E (fun x => ψ (-x)) fun x => -φ (-x) := by
  have e : (fun x => waveCoefficient S.mass ħ S.potential E (-x))
      = waveCoefficient S.mirror.mass ħ S.mirror.potential E := by
    funext x
    rw [waveCoefficient, waveCoefficient, S.mirror_potential]
    simp only [Scatterer.mirror]
  have := IsSecondOrderSolution.comp_neg h
  rw [e] at this
  exact this

/-- **The condition at the left end**: `ψ` tends to zero for `x → -∞` exactly if
`ψ'(a) = κ ψ(a)`. -/
theorem tendsto_atBot_iff (h : S.IsState ħ E ψ φ) (hħ : 0 < ħ) (hE : E < 0) :
    Tendsto ψ atBot (𝓝 0) ↔ φ S.left = (S.decayConstant ħ E : ℂ) * ψ S.left := by
  have m := tendsto_atTop_iff h.mirror hħ hE
  have r : S.mirror.right = -S.left := by simp only [Scatterer.mirror]
  have κ : S.mirror.decayConstant ħ E = S.decayConstant ħ E := by
    simp only [decayConstant, Scatterer.mirror]
  rw [r, κ, neg_neg, neg_mul, neg_inj] at m
  rw [← m]
  constructor
  · exact fun t => t.comp tendsto_neg_atTop_atBot
  · intro t
    have := t.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this

/-- **A state that tends to zero on the right has negative energy**, unless it vanishes. -/
theorem energy_neg_of_tendsto (h : S.IsState ħ E ψ φ) (hħ : 0 < ħ) (hne : ψ ≠ 0)
    (t : Tendsto ψ atTop (𝓝 0)) : E < 0 := by
  have := S.mass_pos
  by_contra hE
  rw [not_lt] at hE
  have tS : Tendsto (fun x => ψ (S.right + x)) atTop (𝓝 0) :=
    t.comp (tendsto_atTop_add_const_left _ S.right tendsto_id)
  rcases hE.lt_or_eq with hE | rfl
  · -- oscillating waves do not tend to zero
    set k := S.wavenumber ħ E with hk
    have hk0 : 0 < k := S.wavenumber_pos hħ hE
    have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
    have form : ∀ x, S.right ≤ x → ψ x = ψ S.right * (Real.cos (k * (x - S.right)) : ℂ)
        + φ S.right * ((Real.sin (k * (x - S.right)) / k : ℝ) : ℂ) := fun x hx =>
      (IsSecondOrderSolution.eqOn_Ici h
        (isSecondOrderSolution_cos S.right (ψ S.right) (φ S.right) hk0.ne')
        (S.isRegularCoefficient_coefficient ħ E)
        (fun y hy => S.coefficient_outside hE.le fun m => not_le.2 hy m.2) (by simp) (by simp)).1
        hx
    have lim : ∀ c : ℝ, 0 ≤ c → Tendsto (fun n : ℕ => ψ (S.right + (c + n * (2 * Real.pi)) / k))
        atTop (𝓝 0) := by
      intro c _
      refine tS.comp (Tendsto.atTop_div_const hk0 (tendsto_atTop_add_const_left _ c ?_))
      exact tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
    have val : ∀ c : ℝ, 0 ≤ c → ψ S.right * (Real.cos c : ℂ)
        + φ S.right * ((Real.sin c / k : ℝ) : ℂ) = 0 := by
      intro c hc
      refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) (lim c hc)
      have hx : S.right ≤ S.right + (c + n * (2 * Real.pi)) / k := by
        have := Real.pi_pos
        exact le_add_of_nonneg_right (by positivity)
      have arg : k * (S.right + (c + n * (2 * Real.pi)) / k - S.right)
          = c + n * (2 * Real.pi) := by
        field_simp
        ring
      rw [form _ hx, arg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have v0 := val 0 le_rfl
    have v1 := val (Real.pi / 2) (by positivity)
    simp only [Real.cos_zero, Real.sin_zero, zero_div, ofReal_one, ofReal_zero, mul_one,
      mul_zero, add_zero] at v0
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, ofReal_zero, mul_zero, zero_add,
      mul_eq_zero, ofReal_eq_zero, one_div, inv_eq_zero, hk0.ne', or_false] at v1
    exact hne (h.eq_zero v0 v1)
  · -- linear functions do not tend to zero
    have form : ∀ x, S.right ≤ x → ψ x = ψ S.right + φ S.right * ((x - S.right : ℝ) : ℂ) :=
      fun x hx => (IsSecondOrderSolution.eqOn_Ici h
        (isSecondOrderSolution_affine S.right (ψ S.right) (φ S.right))
        (S.isRegularCoefficient_coefficient ħ 0)
        (fun y hy => by
          rw [coefficient_outside_neg le_rfl fun m => not_le.2 hy m.2, decayConstant, neg_zero,
            mul_zero, Real.sqrt_zero, zero_div, zero_pow two_ne_zero]) (by simp) rfl).1 hx
    have lim : ∀ c : ℝ, Tendsto (fun x => ψ (S.right + (x + c))) atTop (𝓝 0) := fun c =>
      tS.comp (tendsto_atTop_add_const_right _ c tendsto_id)
    have slope : φ S.right = 0 := by
      have d := (lim 1).sub (lim 0)
      rw [sub_zero] at d
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) d
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [form (S.right + (x + 1)) (by linarith), form (S.right + (x + 0)) (by linarith)]
      push_cast
      ring
    have value : ψ S.right = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (lim 0)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [form (S.right + (x + 0)) (by linarith), slope, zero_mul, add_zero]
    exact hne (h.eq_zero value slope)

end PhysicsMath.QuantumMechanics.OneDimension.Scatterer
