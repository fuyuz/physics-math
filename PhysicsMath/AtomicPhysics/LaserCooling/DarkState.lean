module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# States that do not couple to the light: cooling below the photon recoil

An atom with two ground states `g₋`, `g₊` and an excited state `e` in two opposite beams of light:
one leads from `|g₋, p - ħk⟩` to `|e, p⟩`, the other from `|g₊, p + ħk⟩` to `|e, p⟩`, with the same
strength. The momentum `p` labels a family of three states that the light does not leave, and on it
the Hamiltonian, in the frame rotating with the light, is the matrix

`((p - ħk)²/2m, 0, ħΩ/2; 0, (p + ħk)²/2m, ħΩ/2; ħΩ/2, ħΩ/2, p²/2m - ħΔ)`.

The combination `(|g₋⟩ - |g₊⟩)/√2` is not coupled to `e`. The kinetic energy couples it to the
orthogonal combination with the strength `-ħkp/m`. So for `p = 0`, and only then, it is a
stationary state: an atom in it scatters no light, although the light is on. Atoms with `p ≠ 0`
scatter photons until one of them brings them into this state, which therefore collects atoms with
a momentum spread below `ħk` (Aspect et al.).

## Physical assumptions
- The three-level system with the rotating wave approximation, and the sign of the two couplings
  (input; it depends on the Clebsch–Gordan coefficients of the atom and only changes which
  combination is dark).
- Spontaneous emission, which changes the family `p`, is not part of the Hamiltonian.

## Not covered
The accumulation in the dark state as a process in time (Lévy flights), the momentum spread as a
function of the interaction time.

## Main definitions
- `lambdaHamiltonian`, `darkState`, `brightState`, `IsLambdaMotion`

## Main results
- `lambdaHamiltonian_mulVec_darkState`: **the coupling of the dark state is `-ħkp/m`**
- `isEigenvector_darkState_iff`: stationary exactly for `p = 0`
- `IsLambdaMotion.momentum_eq_zero`: a motion that never excites the atom has `p = 0`

## References
- A. Aspect, E. Arimondo, R. Kaiser, N. Vansteenkiste, C. Cohen-Tannoudji, *Laser Cooling below
  the One-Photon Recoil Energy by Velocity-Selective Coherent Population Trapping*, Phys. Rev.
  Lett. **61**, 826 (1988)
-/

@[expose] public section

open Matrix Complex

namespace PhysicsMath.AtomicPhysics.LaserCooling

variable (ħ m k Ω Δ p : ℝ)

/-- The Hamiltonian on the family `|g₋, p - ħk⟩`, `|g₊, p + ħk⟩`, `|e, p⟩`. -/
noncomputable def lambdaHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(((p - ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ), 0, ((ħ * Ω / 2 : ℝ) : ℂ);
    0, (((p + ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ), ((ħ * Ω / 2 : ℝ) : ℂ);
    ((ħ * Ω / 2 : ℝ) : ℂ), ((ħ * Ω / 2 : ℝ) : ℂ), ((p ^ 2 / (2 * m) - ħ * Δ : ℝ) : ℂ)]

/-- The combination `g₋ - g₊` (not normalized), which the light does not couple to `e`. -/
def darkState : Fin 3 → ℂ :=
  ![1, -1, 0]

/-- The combination `g₋ + g₊` (not normalized), which the light couples to `e`. -/
def brightState : Fin 3 → ℂ :=
  ![1, 1, 0]

theorem lambdaHamiltonian_isHermitian : (lambdaHamiltonian ħ m k Ω Δ p).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lambdaHamiltonian, conjTranspose_apply]

/-- **The dark state is not coupled to the excited state**; the kinetic energy couples it to the
bright state with the strength `-ħkp/m`. -/
theorem lambdaHamiltonian_mulVec_darkState :
    lambdaHamiltonian ħ m k Ω Δ p *ᵥ darkState
      = (((p ^ 2 + (ħ * k) ^ 2) / (2 * m) : ℝ) : ℂ) • darkState
        - ((ħ * k * p / m : ℝ) : ℂ) • brightState := by
  funext i
  fin_cases i <;>
    simp [lambdaHamiltonian, darkState, brightState, mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

variable {ħ m k Ω Δ p}

/-- The dark state is an eigenstate exactly for `p = 0`. -/
theorem isEigenvector_darkState_iff (hħ : ħ ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) :
    (∃ E : ℂ, lambdaHamiltonian ħ m k Ω Δ p *ᵥ darkState = E • darkState) ↔ p = 0 := by
  rw [lambdaHamiltonian_mulVec_darkState]
  constructor
  · rintro ⟨E, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [darkState, brightState, Pi.sub_apply, Pi.smul_apply, cons_val_zero, cons_val_one,
      smul_eq_mul, mul_one, mul_neg] at h0 h1
    have h2 : ((ħ * k * p / m : ℝ) : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h0
      + (-1 / 2 : ℂ) * h1
    rw [ofReal_eq_zero, div_eq_zero_iff] at h2
    exact (mul_eq_zero.1 (h2.resolve_right hm)).resolve_left (mul_ne_zero hħ hk)
  · rintro rfl
    refine ⟨(((0 ^ 2 + (ħ * k) ^ 2) / (2 * m) : ℝ) : ℂ), ?_⟩
    simp

/-- A solution of Schrödinger's equation `iħψ' = Hψ` on the family of three states. -/
def IsLambdaMotion (ħ m k Ω Δ p : ℝ) (ψ : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ t i, HasDerivAt (fun t => ψ t i)
    (-(I / ħ) * (lambdaHamiltonian ħ m k Ω Δ p *ᵥ ψ t) i) t

/-- For `p = 0` the dark state, with its phase, solves Schrödinger's equation. -/
theorem isLambdaMotion_darkState :
    IsLambdaMotion ħ m k Ω Δ 0 fun t =>
      exp (-(I / ħ) * (((ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) * t) • darkState := by
  intro t i
  set E : ℂ := (((ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) with hE
  have h : HasDerivAt (fun t : ℝ => exp (-(I / ħ) * E * t))
      (exp (-(I / ħ) * E * t) * (-(I / ħ) * E)) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp.const_mul (-(I / ħ) * E)).cexp
    simpa using h1
  have e : lambdaHamiltonian ħ m k Ω Δ 0 *ᵥ darkState = E • darkState := by
    rw [lambdaHamiltonian_mulVec_darkState]
    have h0 : (0 ^ 2 + (ħ * k) ^ 2) / (2 * m) = (ħ * k) ^ 2 / (2 * m) := by ring
    rw [h0, mul_zero, zero_div, ofReal_zero, zero_smul, sub_zero]
  have h2 := h.mul_const (darkState i)
  refine h2.congr_deriv ?_
  rw [mulVec_smul, e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Only atoms at rest can stay dark**: a motion that never excites the atom, and is not zero,
has `p = 0`. -/
theorem IsLambdaMotion.momentum_eq_zero {ψ : ℝ → Fin 3 → ℂ} (h : IsLambdaMotion ħ m k Ω Δ p ψ)
    (hħ : ħ ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hΩ : Ω ≠ 0) (he : ∀ t, ψ t 2 = 0)
    (h0 : ψ 0 ≠ 0) : p = 0 := by
  have hc : -(I / ħ) ≠ 0 := neg_ne_zero.2 (div_ne_zero I_ne_zero (ofReal_ne_zero.2 hħ))
  have hV : ((ħ * Ω / 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero hħ hΩ) two_ne_zero)
  have h01 : ∀ t, ψ t 1 = -ψ t 0 := by
    intro t
    have h2 := h t 2
    have e : (fun t => ψ t 2) = fun _ => 0 := funext he
    rw [e] at h2
    have h3 := h2.unique (hasDerivAt_const t (0 : ℂ))
    have h4 := (mul_eq_zero.1 h3).resolve_left hc
    have h5 : ((ħ * Ω / 2 : ℝ) : ℂ) * (ψ t 0 + ψ t 1) = 0 := by
      rw [← h4]
      simp [lambdaHamiltonian, mulVec, dotProduct, Fin.sum_univ_three, he t]
      ring
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h5).resolve_left hV)
  have hd : ((((p - ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) - (((p + ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ))
      * ψ 0 0 = 0 := by
    have h1 := h 0 1
    have e : (fun t => ψ t 1) = fun t => -ψ t 0 := funext h01
    rw [e] at h1
    have h2 := h1.unique (h 0 0).neg
    have r0 : (lambdaHamiltonian ħ m k Ω Δ p *ᵥ ψ 0) 0
        = (((p - ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) * ψ 0 0 := by
      simp [lambdaHamiltonian, mulVec, dotProduct, Fin.sum_univ_three, he 0]
    have r1 : (lambdaHamiltonian ħ m k Ω Δ p *ᵥ ψ 0) 1
        = -((((p + ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) * ψ 0 0) := by
      simp [lambdaHamiltonian, mulVec, dotProduct, Fin.sum_univ_three, he 0, h01 0]
    rw [r0, r1] at h2
    have h3 := mul_left_cancel₀ hc (a := -(I / ħ))
      (b := -((((p + ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) * ψ 0 0))
      (c := -((((p - ħ * k) ^ 2 / (2 * m) : ℝ) : ℂ) * ψ 0 0)) (by rw [h2]; ring)
    linear_combination h3
  have h00 : ψ 0 0 ≠ 0 := by
    intro h00
    apply h0
    funext i
    fin_cases i
    · exact h00
    · simp [h01 0, h00]
    · exact he 0
  have h3 := (mul_eq_zero.1 hd).resolve_right h00
  rw [sub_eq_zero, ofReal_inj, div_left_inj₀ (mul_ne_zero two_ne_zero hm)] at h3
  have h4 : ħ * k * p = 0 := by linear_combination (-1 / 4 : ℝ) * h3
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hħ hk)

end PhysicsMath.AtomicPhysics.LaserCooling
