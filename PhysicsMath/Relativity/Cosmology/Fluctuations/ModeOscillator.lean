module

public import PhysicsMath.Mathematics.VariableFrequency
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions

/-!
# A mode as a quantum oscillator whose frequency depends on time

A mode `u'' + q(η) u = 0` of a field in an expanding universe (`ModeEquation.lean`), with a real
`q = ω²` of either sign, quantized: with the ladder operators `a`, `a†` of an oscillator with unit
mass and frequency,

`X(η) = u(η) a + ū(η) a†`,   `Π(η) = u'(η) a + ū'(η) a†`

act on Schwartz functions (the Heisenberg picture). The canonical commutation relation `[X, Π] = i`
holds exactly if `u ū' - ū u' = i`, and the equation keeps it. The state is the ground state `|0⟩`
of `a`. Units `ħ = 1`.

## Inputs
The quantization of one mode as an oscillator with `[X, Π] = i`. The equation of the mode is the
input of `ModeEquation.lean`. Everything below is exact.

## Main definitions
- `modeOperator c = c a + c̄ a†`
- `vacuumExpectation`
- `bogoliubovLowering α β`, `bogoliubovRaising α β`

## Main results
- `commutator_modeOperator_eq_I_iff`: `[X, Π] = i ↔ u ū' - ū u' = i`
- `hasDerivAt_modeOperator`: `X' = Π` and `Π' = -q X`
- `vacuumExpectation_square`, `vacuumExpectation_symmetrized`, `uncertainty_of_normalized`:
  `⟨X²⟩ = |u|²`, `⟨Π²⟩ = |u'|²`, `⟨X²⟩⟨Π²⟩ - (Re u ū')² = ¼`
- `half_frequency_le_energy`: `½ (|u'|² + ω² |u|²) ≥ ω/2`, with equality exactly for `u' = -iωu`
  (the vacuum for `ω > 0`)
- `eq_plane_wave_of_constant_frequency`
- `exists_bogoliubov`: **particle production**: `v = α u + β ū`, `|α|² - |β|² = 1`, and the vacuum
  of `a` contains `|β|²` particles of the kind `b = ᾱ a - β̄ a†`

## Not covered
The unitary operator between the two Fock spaces, infinitely many modes and the renormalization of
sums over them, interactions.

## References
- L. Parker, *Particle Creation in Expanding Universes*, Phys. Rev. Lett. 21, 562 (1968)
- L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, Phys. Rev. 183,
  1057 (1969)
-/

@[expose] public section

open SchwartzMap Set PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.HarmonicOscillator
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.Relativity.Cosmology

/-- The oscillator with unit mass, frequency and `ħ`, whose ladder operators are used for every
mode. -/
def unitOscillator : Oscillator := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

local notation "low" => loweringOp unitOscillator
local notation "high" => raisingOp unitOscillator
local notation "Ω" => groundState unitOscillator

/-- The operator `c a + c̄ a†`. With `c = u(η)` it is the field `X(η)` of the mode, with
`c = u'(η)` its momentum `Π(η)`. -/
noncomputable def modeOperator (c : ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) := c • low + conj c • high

/-- The expectation value `⟨0| T |0⟩` in the ground state of `a`. -/
noncomputable def vacuumExpectation (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) : ℂ := ⟪toL2 Ω, toL2 (T Ω)⟫_ℂ

/-- The annihilation operator `b = ᾱ a - β̄ a†` of Bogoliubov's transformation. -/
noncomputable def bogoliubovLowering (α β : ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  conj α • low - conj β • high

/-- The creation operator `b† = α a† - β a`. -/
noncomputable def bogoliubovRaising (α β : ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) := α • high - β • low

private theorem high_low (f : 𝓢(ℝ, ℂ)) : high (low f) = low (high f) - f := by
  have h := lowering_raising unitOscillator f
  rw [sub_eq_iff_eq_add] at h
  rw [h, add_sub_cancel_left]

/-- `[c a + c̄ a†, d a + d̄ a†] = c d̄ - c̄ d`. -/
theorem commutator_modeOperator (c d : ℂ) (f : 𝓢(ℝ, ℂ)) :
    modeOperator c (modeOperator d f) - modeOperator d (modeOperator c f)
      = (c * conj d - conj c * d) • f := by
  have h := high_low f
  simp only [modeOperator, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h]
  module

private theorem groundState_ne_zero : Ω ≠ 0 := fun h => by
  have := norm_toL2_groundState unitOscillator
  rw [h, map_zero, norm_zero] at this
  exact zero_ne_one this

/-- **The canonical commutation relation** `[X, Π] = i` holds exactly if `u ū' - ū u' = i`. -/
theorem commutator_modeOperator_eq_I_iff (u v : ℝ → ℂ) (η : ℝ) :
    (∀ f, modeOperator (u η) (modeOperator (v η) f) - modeOperator (v η) (modeOperator (u η) f)
      = Complex.I • f) ↔ modeWronskian u v η = Complex.I := by
  simp only [commutator_modeOperator, modeWronskian]
  exact ⟨fun h => smul_left_injective ℂ groundState_ne_zero (h Ω), fun h f => by rw [h]⟩

private theorem modeOperator_apply (c : ℂ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modeOperator c f x = c * low f x + conj c * high f x := rfl

/-- **Heisenberg's equations** `X' = Π` and `Π' = -q X` of a mode `u'' + q u = 0`, for the values
of `X(η) f` and `Π(η) f`. -/
theorem hasDerivAt_modeOperator {q : ℝ → ℝ} {I : Set ℝ} {u v : ℝ → ℂ}
    (h : IsOscillatorSolutionOn q I u v) {η : ℝ} (hη : η ∈ I) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun η => modeOperator (u η) f x) (modeOperator (v η) f x) η ∧
      HasDerivAt (fun η => modeOperator (v η) f x) (-(q η) * modeOperator (u η) f x) η := by
  have key : ∀ {w z : ℝ → ℂ}, (∀ s ∈ I, IsOscillatorSolutionOn q I w z → True) →
      ∀ {z' : ℂ}, HasDerivAt w z' η →
      HasDerivAt (fun η => modeOperator (w η) f x) (modeOperator z' f x) η := by
    intro w z _ z' hw
    simp only [modeOperator_apply]
    exact (hw.mul_const _).add
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt η hw).mul_const _)
  refine ⟨key (z := v) (fun _ _ _ => trivial) (h.hasDerivAt η hη),
    (key (z := v) (fun _ _ _ => trivial) (h.hasDerivAt_deriv η hη)).congr_deriv ?_⟩
  simp only [modeOperator_apply, Complex.real_smul, map_mul, map_neg, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

private theorem inner_modeOperator (c : ℂ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (modeOperator c f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (modeOperator c g)⟫_ℂ := by
  simp only [modeOperator, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_loweringOp,
    inner_raisingOp, Complex.conj_conj]
  ring

private theorem raising_groundState : high Ω = eigenfunction unitOscillator 1 := by
  have := raisingOp_eigenfunction unitOscillator 0
  simp [eigenfunction] at this ⊢

private theorem inner_eigenfunction_one :
    ⟪toL2 (eigenfunction unitOscillator 1), toL2 (eigenfunction unitOscillator 1)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_toL2_eigenfunction]
  simp

private theorem modeOperator_groundState (c : ℂ) :
    modeOperator c Ω = conj c • eigenfunction unitOscillator 1 := by
  rw [modeOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    loweringOp_groundState, raising_groundState, smul_zero, zero_add]

/-- `⟨0| (c a + c̄ a†) (d a + d̄ a†) |0⟩ = c d̄`. -/
theorem vacuumExpectation_modeOperator_mul (c d : ℂ) :
    vacuumExpectation (modeOperator c ∘ₗ modeOperator d) = c * conj d := by
  rw [vacuumExpectation, LinearMap.comp_apply, ← inner_modeOperator, modeOperator_groundState,
    modeOperator_groundState, map_smul, map_smul, inner_smul_left, inner_smul_right,
    inner_eigenfunction_one, Complex.conj_conj, mul_one]

/-- `⟨X²⟩ = |u|²`, and with `c = u'`, `⟨Π²⟩ = |u'|²`. -/
theorem vacuumExpectation_square (c : ℂ) :
    vacuumExpectation (modeOperator c ∘ₗ modeOperator c) = Complex.normSq c := by
  rw [vacuumExpectation_modeOperator_mul, Complex.mul_conj]

/-- `½ ⟨X Π + Π X⟩ = Re (u ū')`. -/
theorem vacuumExpectation_symmetrized (c d : ℂ) :
    (vacuumExpectation (modeOperator c ∘ₗ modeOperator d)
      + vacuumExpectation (modeOperator d ∘ₗ modeOperator c)) / 2 = ((c * conj d).re : ℂ) := by
  rw [vacuumExpectation_modeOperator_mul, vacuumExpectation_modeOperator_mul,
    Complex.re_eq_add_conj, map_mul, Complex.conj_conj, mul_comm d]

/-- **The state stays pure and as sharp as Heisenberg's relation allows**: for a normalized `u`,
`⟨X²⟩ ⟨Π²⟩ - (½⟨XΠ + ΠX⟩)² = ¼` at all times. -/
theorem uncertainty_of_normalized {u v : ℝ → ℂ} {η : ℝ} (h : modeWronskian u v η = Complex.I) :
    Complex.normSq (u η) * Complex.normSq (v η) - (u η * conj (v η)).re ^ 2 = 1 / 4 := by
  have him : (u η * conj (v η)).im = 1 / 2 := by
    have := congrArg Complex.im h
    simp [modeWronskian, Complex.mul_im] at this ⊢
    linarith
  have := Complex.normSq_apply (u η * conj (v η))
  rw [map_mul, Complex.normSq_conj, him] at this
  rw [this]
  ring

/-- **The vacuum of a frequency `ω`** (of interest for `ω > 0`): a normalized `u` has the energy
`½ (|u'|² + ω² |u|²) ≥ ω/2`, with equality exactly for `u' = -i ω u`. The left-hand side is
`⟨½ (Π² + ω² X²)⟩` (`vacuumExpectation_square`). -/
theorem half_frequency_le_energy {u v : ℝ → ℂ} {η : ℝ} (ω : ℝ)
    (h : modeWronskian u v η = Complex.I) :
    ω / 2 ≤ (Complex.normSq (v η) + ω ^ 2 * Complex.normSq (u η)) / 2 ∧
      ((Complex.normSq (v η) + ω ^ 2 * Complex.normSq (u η)) / 2 = ω / 2 ↔
        v η = -(Complex.I * ω) * u η) := by
  have key : Complex.normSq (v η + Complex.I * ω * u η)
      = Complex.normSq (v η) + ω ^ 2 * Complex.normSq (u η) - ω := by
    have him := congrArg Complex.im h
    simp [modeWronskian, Complex.mul_im] at him
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination (-ω) * him
  have h0 := Complex.normSq_nonneg (v η + Complex.I * ω * u η)
  refine ⟨by linarith, ?_⟩
  rw [neg_mul, ← add_eq_zero_iff_eq_neg, ← Complex.normSq_eq_zero, key]
  constructor <;> intro <;> linarith

/-- **For a constant frequency `ω > 0` the vacuum is the plane wave**: a normalized solution with
`u' = -i ω u` at one time is `e^(-iωη)/√(2ω)` up to a constant phase. -/
theorem eq_plane_wave_of_constant_frequency {I : Set ℝ} {u v : ℝ → ℂ} {ω η₀ : ℝ} (hω : 0 < ω)
    (h : IsOscillatorSolutionOn (fun _ => ω ^ 2) I u v) (hI : IsOpen I) (hI' : IsPreconnected I)
    (hη₀ : η₀ ∈ I) (hW : modeWronskian u v η₀ = Complex.I)
    (h0 : v η₀ = -(Complex.I * ω) * u η₀) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ η ∈ I,
      u η = c * (Complex.exp (-(Complex.I * ω * η)) / √(2 * ω)) := by
  have hexp : ∀ (z : ℂ) (s : ℝ), HasDerivAt (fun s : ℝ => Complex.exp (z * s))
      (z * Complex.exp (z * s)) s := fun z s => by
    simpa [mul_comm] using ((hasDerivAt_id (s : ℂ)).const_mul z).cexp.comp_ofReal
  have const : ∀ f : ℝ → ℂ, (∀ s ∈ I, HasDerivAt f 0 s) → ∀ s ∈ I, f s = f η₀ := by
    intro f hf s hs
    exact hI.is_const_of_deriv_eq_zero hI'
      (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hf t ht).deriv) hs hη₀
  -- `w = u' + i ω u` satisfies `w' = i ω w`, hence vanishes
  have hw : ∀ s ∈ I, v s = -(Complex.I * ω) * u s := by
    intro s hs
    have hc := const (fun s => (v s + Complex.I * ω * u s)
      * Complex.exp (-(Complex.I * ω) * s)) (fun t ht => by
        refine (((h.hasDerivAt_deriv t ht).add ((h.hasDerivAt t ht).const_mul _)).mul
          (hexp (-(Complex.I * ω)) t)).congr_deriv ?_
        simp only [Pi.add_apply, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]
        linear_combination (-(ω : ℂ) ^ 2 * u t * Complex.exp (-(Complex.I * ω) * t))
          * Complex.I_mul_I) s hs
    have h1 : v η₀ + Complex.I * ω * u η₀ = 0 := by rw [h0]; ring
    rw [h1, zero_mul, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)] at hc
    linear_combination hc
  set C : ℂ := u η₀ * Complex.exp (Complex.I * ω * η₀) with hC
  have hu : ∀ s ∈ I, u s = C * Complex.exp (-(Complex.I * ω * s)) := by
    intro s hs
    have hc := const (fun s => u s * Complex.exp (Complex.I * ω * s)) (fun t ht => by
      refine ((h.hasDerivAt t ht).mul (hexp (Complex.I * ω) t)).congr_deriv ?_
      rw [hw t ht]
      ring) s hs
    rw [hC, ← hc, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hnorm : Complex.normSq (u η₀) * (2 * ω) = 1 := by
    rw [modeWronskian, h0] at hW
    have : (Complex.normSq (u η₀) : ℂ) * (2 * ω) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal] at hW
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hW
    exact_mod_cast this
  have hs : (√(2 * ω) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  refine ⟨C * √(2 * ω), ?_, fun η hη => ?_⟩
  · have hCn : ‖C‖ = ‖u η₀‖ := by
      rw [hC, norm_mul, mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, hCn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_def, ← Real.sqrt_mul (Complex.normSq_nonneg _), hnorm, Real.sqrt_one]
  · rw [hu η hη]
    field_simp

/-- The commutation relation `[b, b†] = 1`. -/
theorem commutator_bogoliubov {α β : ℂ} (h : Complex.normSq α - Complex.normSq β = 1)
    (f : 𝓢(ℝ, ℂ)) :
    bogoliubovLowering α β (bogoliubovRaising α β f)
      - bogoliubovRaising α β (bogoliubovLowering α β f) = f := by
  have hc := high_low f
  have h' : conj α * α - conj β * β = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  simp only [bogoliubovLowering, bogoliubovRaising, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul, hc]
  match_scalars <;> first | linear_combination h' | linear_combination -h' | ring

/-- **The number of particles** `⟨0| b† b |0⟩ = |β|²`. -/
theorem vacuumExpectation_number (α β : ℂ) :
    vacuumExpectation (bogoliubovRaising α β ∘ₗ bogoliubovLowering α β) = Complex.normSq β := by
  have hadj : ∀ f g, ⟪toL2 (bogoliubovLowering α β f), toL2 g⟫_ℂ
      = ⟪toL2 f, toL2 (bogoliubovRaising α β g)⟫_ℂ := by
    intro f g
    simp only [bogoliubovLowering, bogoliubovRaising, LinearMap.sub_apply, LinearMap.smul_apply,
      map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_loweringOp, inner_raisingOp, Complex.conj_conj]
  have h : bogoliubovLowering α β Ω = (-conj β) • eigenfunction unitOscillator 1 := by
    rw [bogoliubovLowering, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      loweringOp_groundState, raising_groundState, smul_zero, zero_sub, neg_smul]
  rw [vacuumExpectation, LinearMap.comp_apply, ← hadj, h, map_smul, inner_smul_left,
    inner_smul_right, inner_eigenfunction_one, map_neg, Complex.conj_conj, mul_one, neg_mul_neg,
    Complex.mul_conj]

/-- `u a + ū a† = w b + w̄ b†` for `w = α u + β ū`: the same field in terms of the new
operators. -/
private theorem modeOperator_eq_bogoliubov {α β c : ℂ}
    (h : Complex.normSq α - Complex.normSq β = 1) (f : 𝓢(ℝ, ℂ)) :
    modeOperator c f = (α * c + β * conj c) • bogoliubovLowering α β f
      + conj (α * c + β * conj c) • bogoliubovRaising α β f := by
  have h' : conj α * α - conj β * β = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h
  simp only [modeOperator, bogoliubovLowering, bogoliubovRaising, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_mul, Complex.conj_conj]
  match_scalars
  · linear_combination (-c) * h'
  · linear_combination (-conj c) * h'

/-- **Production of particles** (Parker). Let `u` and `w` be two solutions of the same mode
equation that are normalized at one time, for example the vacua of an early and of a late time.
Then `w = α u + β ū` with `|α|² - |β|² = 1`; the field `u a + ū a†` is `w b + w̄ b†` with
`b = ᾱ a - β̄ a†`, `[b, b†] = 1`, and the vacuum of `a` contains `⟨b† b⟩ = |β|²` particles of the
kind `b`. -/
theorem exists_bogoliubov {q : ℝ → ℝ} {I : Set ℝ} {u v w z : ℝ → ℂ}
    (h : IsOscillatorSolutionOn q I u v) (h' : IsOscillatorSolutionOn q I w z) (hI : IsOpen I)
    (hI' : IsPreconnected I) {η₀ : ℝ} (hη₀ : η₀ ∈ I) (hu : modeWronskian u v η₀ = Complex.I)
    (hw : modeWronskian w z η₀ = Complex.I) :
    ∃ α β : ℂ, Complex.normSq α - Complex.normSq β = 1 ∧
      (∀ η ∈ I, w η = α * u η + β * conj (u η) ∧ z η = α * v η + β * conj (v η)) ∧
      (∀ η ∈ I, ∀ f,
        modeOperator (u η) f = w η • bogoliubovLowering α β f
            + conj (w η) • bogoliubovRaising α β f ∧
          modeOperator (v η) f = z η • bogoliubovLowering α β f
            + conj (z η) • bogoliubovRaising α β f) ∧
      (∀ f, bogoliubovLowering α β (bogoliubovRaising α β f)
        - bogoliubovRaising α β (bogoliubovLowering α β f) = f) ∧
      vacuumExpectation (bogoliubovRaising α β ∘ₗ bogoliubovLowering α β) = Complex.normSq β := by
  set α := -Complex.I * (w η₀ * conj (v η₀) - z η₀ * conj (u η₀)) with hα
  set β := -Complex.I * (u η₀ * z η₀ - v η₀ * w η₀) with hβ
  have hcomb : ∀ η ∈ I, w η = α * u η + β * conj (u η) ∧ z η = α * v η + β * conj (v η) :=
    h.exists_eq_combination h' hI hI'
      (fun x hx => (h.modeWronskian_eq hI hI' hx hη₀).trans hu) hη₀
  have hab : Complex.normSq α - Complex.normSq β = 1 := by
    have h1 := modeWronskian_combination (u := u) (v := v) (c := α) (d := β) η₀
    have h2 : modeWronskian (fun x => α * u x + β * conj (u x))
        (fun x => α * v x + β * conj (v x)) η₀ = modeWronskian w z η₀ := by
      simp only [modeWronskian, ← (hcomb η₀ hη₀).1, ← (hcomb η₀ hη₀).2]
    rw [h2, hw, hu] at h1
    have h3 : ((Complex.normSq α - Complex.normSq β : ℝ) : ℂ) = 1 := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [one_mul, ← h1]
    exact_mod_cast h3
  refine ⟨α, β, hab, hcomb, fun η hη f => ?_, commutator_bogoliubov hab,
    vacuumExpectation_number α β⟩
  rw [(hcomb η hη).1, (hcomb η hη).2]
  exact ⟨modeOperator_eq_bogoliubov hab f, modeOperator_eq_bogoliubov hab f⟩

end PhysicsMath.Relativity.Cosmology
