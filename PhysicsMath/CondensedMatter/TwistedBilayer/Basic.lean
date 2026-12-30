module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The ingredients of the model of Bistritzer and MacDonald

Two layers of graphene turned by a small angle `θ`. Near one valley the electrons of each layer
obey `ħv σ·p`, and tunnelling between the layers joins a momentum of one layer to the momenta of
the other that differ by one of three vectors `k_θ q_j`, `k_θ = 2 |K| sin (θ/2)`:
`q₁ = (0, -1)`, `q₂ = (√3/2, 1/2)`, `q₃ = (-√3/2, 1/2)`, with the matrices
`T_j = r + cos (2π(j-1)/3) σ_x + sin (2π(j-1)/3) σ_y`. Energies are measured in `ħ v k_θ`,
momenta (as complex numbers `k_x + i k_y`) in `k_θ`, and the strength of the tunnelling is
`α = w / (ħ v k_θ)`. The ratio `r ∈ [0, 1]` of the two tunnelling amplitudes is `1` in the
original model and `0` in the chiral model.

## Physical assumptions
Non-interacting electrons in one valley; the given tunnelling Hamiltonian with its three momentum
transfers; the small rotation of the Pauli matrices of the two layers by `±θ/2` is neglected. The
Hamiltonian is an input.

## Main definitions
- `diracMatrix p`: `σ·p`
- `shellMomentum j` (`q_j`), `tunnelMatrix r j` (`T_j`)

## References
- R. Bistritzer, A. H. MacDonald, *Moiré bands in twisted double-layer graphene*, Proc. Natl.
  Acad. Sci. USA **108**, 12233 (2011)
- G. Tarnopolsky, A. J. Kruchkov, A. Vishwanath, *Origin of Magic Angles in Twisted Bilayer
  Graphene*, Phys. Rev. Lett. **122**, 106405 (2019)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TwistedBilayer

open Matrix Complex
open scoped Real ComplexConjugate

/-- The matrix `σ·p = p_x σ_x + p_y σ_y` of the momentum `p = p_x + i p_y`. -/
noncomputable def diracMatrix (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, conj p; p, 0]

theorem isHermitian_diracMatrix (p : ℂ) : (diracMatrix p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [diracMatrix]

theorem diracMatrix_sub (p q : ℂ) : diracMatrix (p - q) = diracMatrix p - diracMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracMatrix]

/-- `(σ·p)² = |p|²`. -/
theorem diracMatrix_mul_self (p : ℂ) : diracMatrix p * diracMatrix p = ((‖p‖ : ℂ) ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_conj', conj_mul']

/-- The phases `1, ω, ω²`, `ω = e^{2πi/3}`. -/
noncomputable def tunnelPhase : Fin 3 → ℂ :=
  ![1, -(1 / 2) + (√3 / 2 : ℝ) * I, -(1 / 2) - (√3 / 2 : ℝ) * I]

private theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem tunnelPhase_mul_conj (j : Fin 3) : tunnelPhase j * conj (tunnelPhase j) = 1 := by
  have h := sqrt_three_sq
  fin_cases j <;> simp [tunnelPhase, map_add, map_sub, map_mul, map_div₀, map_ofNat,
    conj_ofReal, conj_I]
  all_goals
    ring_nf
    rw [h, I_sq]
    ring

theorem sum_tunnelPhase : ∑ j, tunnelPhase j = 0 := by
  simp [tunnelPhase, Fin.sum_univ_three]
  ring

theorem sum_tunnelPhase_sq : ∑ j, tunnelPhase j ^ 2 = 0 := by
  have h := sqrt_three_sq
  simp [tunnelPhase, Fin.sum_univ_three]
  ring_nf
  rw [h, I_sq]
  ring

theorem tunnelPhase_pow_three (j : Fin 3) : tunnelPhase j ^ 3 = 1 := by
  have h := sqrt_three_sq
  fin_cases j <;> simp [tunnelPhase]
  all_goals
    ring_nf
    rw [show ((√3 : ℝ) : ℂ) ^ 3 = 3 * (√3 : ℝ) by rw [pow_succ, h], I_pow_three, h, I_sq]
    ring

/-- The momentum transfers `q_j = -i ω^{j-1}`, in units of `k_θ`. -/
noncomputable def shellMomentum (j : Fin 3) : ℂ := -I * tunnelPhase j

theorem shellMomentum_zero : shellMomentum 0 = -I := by simp [shellMomentum, tunnelPhase]

theorem shellMomentum_one : shellMomentum 1 = (√3 / 2 : ℝ) + (1 / 2) * I := by
  simp only [shellMomentum, tunnelPhase, cons_val_one, cons_val_zero]
  linear_combination (-(√3 / 2 : ℝ) : ℂ) * I_sq

theorem shellMomentum_two : shellMomentum 2 = -(√3 / 2 : ℝ) + (1 / 2) * I := by
  simp only [shellMomentum, tunnelPhase, cons_val]
  linear_combination ((√3 / 2 : ℝ) : ℂ) * I_sq

theorem norm_shellMomentum (j : Fin 3) : ‖shellMomentum j‖ = 1 := by
  have h : ‖tunnelPhase j‖ ^ 2 = 1 := by
    have := tunnelPhase_mul_conj j
    rw [mul_conj'] at this
    exact_mod_cast this
  rw [shellMomentum, norm_mul, norm_neg, norm_I, one_mul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem sum_shellMomentum : ∑ j, shellMomentum j = 0 := by
  simp only [shellMomentum, ← Finset.mul_sum, sum_tunnelPhase, mul_zero]

/-- The **tunnelling matrix** `T_j`. -/
noncomputable def tunnelMatrix (r : ℝ) (j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r : ℂ), conj (tunnelPhase j); tunnelPhase j, r]

theorem isHermitian_tunnelMatrix (r : ℝ) (j : Fin 3) : (tunnelMatrix r j).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [tunnelMatrix]

theorem tunnelPhase_zero : tunnelPhase 0 = 1 := rfl

theorem tunnelPhase_two : tunnelPhase 2 = tunnelPhase 1 ^ 2 := by
  have h := sqrt_three_sq
  simp only [tunnelPhase, cons_val, cons_val_one, cons_val_zero]
  push_cast
  ring_nf
  rw [h, I_sq]
  ring

theorem tunnelPhase_one_relation : tunnelPhase 1 ^ 2 + tunnelPhase 1 + 1 = 0 := by
  have h := sum_tunnelPhase
  rw [Fin.sum_univ_three, tunnelPhase_zero, tunnelPhase_two] at h
  linear_combination h

theorem conj_tunnelPhase_one : conj (tunnelPhase 1) = tunnelPhase 1 ^ 2 := by
  have a := tunnelPhase_mul_conj 1
  have b := tunnelPhase_pow_three 1
  linear_combination (tunnelPhase 1 ^ 2) * a - conj (tunnelPhase 1) * b

/-! ### The three identities behind the effective velocity -/

/-- `∑_j T_j σ(q_j) T_j = 0`. -/
theorem sum_tunnel_dirac_tunnel (r : ℝ) :
    ∑ j, tunnelMatrix r j * diracMatrix (shellMomentum j) * tunnelMatrix r j = 0 := by
  have h := tunnelPhase_one_relation
  have c := conj_tunnelPhase_one
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tunnelMatrix, diracMatrix, shellMomentum, Fin.sum_univ_three,
      tunnelPhase_zero, tunnelPhase_two, c] <;>
    grobner

/-- `∑_j T_j² = 3 (1 + r²)`. -/
theorem sum_tunnel_sq (r : ℝ) :
    ∑ j, tunnelMatrix r j * tunnelMatrix r j = ((3 * (1 + r ^ 2) : ℝ) : ℂ) • 1 := by
  have h := tunnelPhase_one_relation
  have c := conj_tunnelPhase_one
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tunnelMatrix, Fin.sum_univ_three,
      tunnelPhase_zero, tunnelPhase_two, c] <;>
    grobner

/-- `∑_j T_j σ(q_j) σ(p) σ(q_j) T_j = -3 σ(p)`. -/
theorem sum_tunnel_reflect (r : ℝ) (p : ℂ) :
    ∑ j, tunnelMatrix r j * diracMatrix (shellMomentum j) * diracMatrix p
        * diracMatrix (shellMomentum j) * tunnelMatrix r j = (-3 : ℂ) • diracMatrix p := by
  have h := tunnelPhase_one_relation
  have c := conj_tunnelPhase_one
  have i := I_sq
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tunnelMatrix, diracMatrix, shellMomentum, Fin.sum_univ_three,
      tunnelPhase_zero, tunnelPhase_two, c] <;>
    grobner

end PhysicsMath.CondensedMatter.TwistedBilayer
