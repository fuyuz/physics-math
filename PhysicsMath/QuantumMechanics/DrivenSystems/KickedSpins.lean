module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Kicked Ising spins: a response with twice the period of the drive

Spins `σ ∈ {↑, ↓}^Λ` are driven by the **Floquet operator** `U_F = e^{-iE(σ)/ħ} X`: in every
period first all spins are flipped, `X`, and then they evolve with an Ising Hamiltonian that is
diagonal in the configurations, with the energy `E` (times the duration of this half of the
period). `E` is any function with `E (-σ) = E σ`.

A configuration returns only after two periods, so the magnetization is `(-1)ⁿ m σ`: the response
has twice the period of the drive. The eigenvalues of `U_F` come in pairs `±e^{-iE/ħ}` with the
eigenvectors `|σ⟩ ± |-σ⟩`, superpositions of two macroscopically different states.

Without interaction this is not rigid. Independent spins that are turned by the angle `π (1 - δ)`
in every period have the magnetization `cos (nπ (1 - δ)) = (-1)ⁿ cos (nπδ)`, which beats with a
period that depends on `δ`.

## Physical assumptions
The Floquet operator is the model: a flip of all spins followed by the free evolution of an Ising
Hamiltonian. The Hamiltonian that switches between these two steps is not continuous in time, so it
is not derived here from the von Neumann equation; the same holds for the rotation of the
independent spins.

## Main definitions
- `kickedIsing ħ E`: `U_F`
- `magnetization σ`, `magnetizationOp`
- `tiltedRotation θ`: the turn of one spin about the `x` axis

## Main results
- `kickedIsing_mulVec_ket`, `kickedIsing_sq_mulVec_ket`, `kickedIsing_mulVec_ket_dotProduct`
- `magnetization_kickedIsing`: `⟨M⟩ = (-1)ⁿ m σ`
- `kickedIsing_mulVec_cat`: the eigenvectors `|σ⟩ ± |-σ⟩`
- `magnetization_independent_spins`: the beating without interaction

## Not covered
That interactions with disorder make the response with twice the period stable against
imperfections of the flip (many-body localization), or prethermally stable, is **not** covered.
Without such a statement the Ising example is a fine-tuned one and no proof of a time crystal
phase.

## References
- D. V. Else, B. Bauer, C. Nayak, *Floquet Time Crystals*, Phys. Rev. Lett. **117**, 090402
  (2016)
- V. Khemani, A. Lazarides, R. Moessner, S. L. Sondhi, *Phase Structure of Driven Quantum
  Systems*, Phys. Rev. Lett. **116**, 250401 (2016)
-/

@[expose] public section

open Matrix Finset Complex
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The configuration with all spins flipped, `-σ`. -/
def spinFlip (σ : Λ → Fin 2) : Λ → Fin 2 := fun x => (σ x).rev

omit [Fintype Λ] [DecidableEq Λ] in
theorem spinFlip_involutive : Function.Involutive (spinFlip (Λ := Λ)) :=
  fun σ => funext fun x => Fin.rev_rev (σ x)

/-- The flip `X` of all spins. -/
def flipAll (Λ : Type*) [Fintype Λ] [DecidableEq Λ] : Op (fun _ : Λ => Fin 2) :=
  Matrix.of fun σ τ => if σ = spinFlip τ then 1 else 0

/-- **The kicked Ising model**: `U_F = e^{-iE(σ)/ħ} X`. -/
noncomputable def kickedIsing (ħ : ℝ) (E : (Λ → Fin 2) → ℝ) : Op (fun _ : Λ => Fin 2) :=
  diagonal (fun σ => cexp (-(I * E σ / ħ))) * flipAll Λ

/-- The magnetization `m σ = ∑ₓ ±1` of a configuration. -/
def magnetization (σ : Λ → Fin 2) : ℝ := ∑ x, if σ x = 0 then 1 else -1

/-- The magnetization as an observable. -/
noncomputable def magnetizationOp (Λ : Type*) [Fintype Λ] [DecidableEq Λ] :
    Op (fun _ : Λ => Fin 2) :=
  diagonal fun σ => (magnetization σ : ℂ)

omit [DecidableEq Λ] in
/-- The flipped configuration has the opposite magnetization. -/
theorem magnetization_spinFlip (σ : Λ → Fin 2) :
    magnetization (spinFlip σ) = -magnetization σ := by
  rw [magnetization, magnetization, ← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ a : Fin 2, (if a.rev = 0 then (1 : ℝ) else -1) = -if a = 0 then 1 else -1 :=
    fun a => by fin_cases a <;> simp
  exact h (σ x)

variable {ħ : ℝ} {E : (Λ → Fin 2) → ℝ}

private theorem flipAll_mulVec_ket (σ : Λ → Fin 2) : flipAll Λ *ᵥ ket σ = ket (spinFlip σ) := by
  funext τ
  rw [ket, mulVec_single_one]
  simp [flipAll, ket, Pi.single_apply, col_apply]

private theorem diagonal_mulVec_ket (d : (Λ → Fin 2) → ℂ) (σ : Λ → Fin 2) :
    diagonal d *ᵥ ket σ = d σ • ket σ := by
  funext τ
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- **One period** takes `|σ⟩` to `e^{-iE(σ)/ħ} |-σ⟩`. -/
theorem kickedIsing_mulVec_ket (hE : ∀ σ, E (spinFlip σ) = E σ) (σ : Λ → Fin 2) :
    kickedIsing ħ E *ᵥ ket σ = cexp (-(I * E σ / ħ)) • ket (spinFlip σ) := by
  rw [kickedIsing, ← mulVec_mulVec, flipAll_mulVec_ket, diagonal_mulVec_ket, hE]

/-- **Two periods** bring every configuration back. -/
theorem kickedIsing_sq_mulVec_ket (hE : ∀ σ, E (spinFlip σ) = E σ) (σ : Λ → Fin 2) :
    kickedIsing ħ E ^ 2 *ᵥ ket σ = cexp (-(I * E σ / ħ)) ^ 2 • ket σ := by
  rw [sq, ← mulVec_mulVec, kickedIsing_mulVec_ket hE, mulVec_smul, kickedIsing_mulVec_ket hE,
    spinFlip_involutive, hE, smul_smul, sq]

/-- After one period the state is orthogonal to the initial one: no configuration has the period of
the drive. -/
theorem kickedIsing_mulVec_ket_dotProduct [Nonempty Λ] (hE : ∀ σ, E (spinFlip σ) = E σ)
    (σ : Λ → Fin 2) : ket σ ⬝ᵥ (kickedIsing ħ E *ᵥ ket σ) = 0 := by
  have h : σ ≠ spinFlip σ := fun h => by
    obtain ⟨x⟩ := ‹Nonempty Λ›
    have h1 : ∀ a : Fin 2, a ≠ a.rev := by decide
    exact h1 (σ x) (congrFun h x)
  rw [kickedIsing_mulVec_ket hE, dotProduct_smul, ket, ket, single_one_dotProduct,
    Pi.single_eq_of_ne h, smul_zero]

/-- After `n` periods the state is `|σ⟩` or `|-σ⟩`, up to a phase. -/
theorem kickedIsing_pow_mulVec_ket (hE : ∀ σ, E (spinFlip σ) = E σ) (σ : Λ → Fin 2) (n : ℕ) :
    kickedIsing ħ E ^ n *ᵥ ket σ = cexp (-(I * E σ / ħ)) ^ n • ket (spinFlip^[n] σ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : E (spinFlip^[n] σ) = E σ := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hE, ih]
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, kickedIsing_mulVec_ket hE, h, smul_smul,
      ← pow_succ, Function.iterate_succ_apply']

/-- **The magnetization has twice the period of the drive**: `⟨M⟩ = (-1)ⁿ m σ` after `n`
periods. -/
theorem magnetization_kickedIsing (hE : ∀ σ, E (spinFlip σ) = E σ) (σ : Λ → Fin 2) (n : ℕ) :
    star (kickedIsing ħ E ^ n *ᵥ ket σ) ⬝ᵥ
        (magnetizationOp Λ *ᵥ (kickedIsing ħ E ^ n *ᵥ ket σ))
      = (((-1) ^ n * magnetization σ : ℝ) : ℂ) := by
  have hm : magnetization (spinFlip^[n] σ) = (-1) ^ n * magnetization σ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', magnetization_spinFlip, ih, pow_succ]
      ring
  have hc : conj (cexp (-(I * E σ / ħ))) * cexp (-(I * E σ / ħ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_neg, map_div₀, map_mul, conj_I,
      conj_ofReal, conj_ofReal, neg_mul, neg_div, neg_neg, add_neg_cancel, Complex.exp_zero]
  have hstar : ∀ τ : Λ → Fin 2, star (ket τ) = (ket τ : (Λ → Fin 2) → ℂ) := fun τ => by
    rw [ket, ← Pi.single_star, star_one]
  rw [kickedIsing_pow_mulVec_ket hE, mulVec_smul, magnetizationOp, diagonal_mulVec_ket, star_smul,
    hstar, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ket, single_one_dotProduct, Pi.single_eq_same, mul_one, hm, ← mul_assoc,
    star_pow, ← mul_pow, Complex.star_def, hc, one_pow, one_mul]

/-- **The eigenstates are superpositions of macroscopically different states**:
`U_F (|σ⟩ ± |-σ⟩) = ±e^{-iE(σ)/ħ} (|σ⟩ ± |-σ⟩)`. The two parts have the magnetizations `m σ` and
`-m σ`. -/
theorem kickedIsing_mulVec_cat (hE : ∀ σ, E (spinFlip σ) = E σ) (σ : Λ → Fin 2) {s : ℂ}
    (hs : s ^ 2 = 1) :
    kickedIsing ħ E *ᵥ (ket σ + s • ket (spinFlip σ))
      = (s * cexp (-(I * E σ / ħ))) • (ket σ + s • ket (spinFlip σ)) := by
  rw [mulVec_add, mulVec_smul, kickedIsing_mulVec_ket hE, kickedIsing_mulVec_ket hE,
    spinFlip_involutive, hE, smul_add, smul_smul, smul_smul,
    show s * cexp (-(I * E σ / ħ)) * s = cexp (-(I * E σ / ħ)) by
      rw [mul_right_comm, ← sq, hs, one_mul], add_comm]

/-! ### Independent spins with an imperfect flip -/

/-- The turn `e^{-iθσ_x/2} = cos (θ/2) - i sin (θ/2) σ_x` of one spin by the angle `θ` about the
`x` axis. -/
noncomputable def tiltedRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos (θ / 2) : ℂ) • 1 - (I * Real.sin (θ / 2)) • pauliSigma 0

private theorem tiltedRotation_eq (θ : ℝ) :
    tiltedRotation θ = !![(Real.cos (θ / 2) : ℂ), -(I * Real.sin (θ / 2));
      -(I * Real.sin (θ / 2)), (Real.cos (θ / 2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltedRotation, pauliSigma]

/-- `n` turns by `θ` are one turn by `nθ`. -/
theorem tiltedRotation_pow (θ : ℝ) (n : ℕ) : tiltedRotation θ ^ n = tiltedRotation (n * θ) := by
  induction n with
  | zero =>
    rw [pow_zero, tiltedRotation_eq, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero,
      Real.sin_zero, one_fin_two]
    simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * θ / 2 = n * θ / 2 + θ / 2 := by
      push_cast
      ring
    rw [pow_succ, ih, tiltedRotation_eq, tiltedRotation_eq, tiltedRotation_eq, mul_fin_two, h,
      Real.cos_add, Real.sin_add]
    push_cast
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first
        | ring1
        | linear_combination (sin (n * θ / 2) * sin (θ / 2)) * I_sq

/-- The magnetization of a spin that starts up and has been turned `n` times by `θ` is
`cos (nθ)`. -/
theorem magnetization_tiltedRotation (θ : ℝ) (n : ℕ) :
    ((tiltedRotation θ ^ n)ᴴ * pauliSigma 2 * tiltedRotation θ ^ n) 0 0
      = (Real.cos (n * θ) : ℂ) := by
  have h := Real.cos_two_mul' (n * θ / 2)
  rw [show 2 * (n * θ / 2) = n * θ by ring] at h
  rw [tiltedRotation_pow, tiltedRotation_eq, h]
  simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    ← Complex.cos_conj, ← Complex.sin_conj, map_ofNat]
  linear_combination Complex.sin ((n : ℂ) * θ / 2) ^ 2 * I_sq

/-- **Without interaction the response is not rigid**: independent spins turned by `π (1 - δ)` in
every period have the magnetization `(-1)ⁿ cos (nπδ)` per spin. The factor `cos (nπδ)` beats with
the period `2/δ`; after `n = 1/δ` periods the response has the opposite sign of that of a perfect
flip. -/
theorem magnetization_independent_spins (δ : ℝ) (n : ℕ) :
    ((tiltedRotation (Real.pi * (1 - δ)) ^ n)ᴴ * pauliSigma 2
        * tiltedRotation (Real.pi * (1 - δ)) ^ n) 0 0
      = (((-1) ^ n * Real.cos (n * Real.pi * δ) : ℝ) : ℂ) := by
  rw [magnetization_tiltedRotation,
    show (n : ℝ) * (Real.pi * (1 - δ)) = n * Real.pi - n * Real.pi * δ by ring,
    Real.cos_nat_mul_pi_sub]

end PhysicsMath.QuantumMechanics.DrivenSystems
