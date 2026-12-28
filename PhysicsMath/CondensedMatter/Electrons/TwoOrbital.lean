module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import PhysicsMath.CondensedMatter.Electrons.Bloch

/-!
# Two sublattices with hopping between them

A tight-binding model with two orbitals `A` and `B` per cell: an electron hops with the amplitude
`t_b` from `A` in the cell `x` to `B` in the cell `x + v_b`, and back, for a finite family of bonds
`b`; the orbitals have the energies `M` and `-M`. The Bloch matrix is
`[[M, z], [z̄, -M]]` with `z = ∑_b t_b e^{ik·v_b}`, and the energies are `±√(M² + |z|²)`.
The alternating chain (`AlternatingChain.lean`) and the honeycomb lattice (`Graphene.lean`) are
of this form.

## Physical assumptions
None beyond the description of the system: non-interacting electrons in the given hopping
Hamiltonian, with real hopping amplitudes.

## Main results
- `charpoly_massiveChiral`: the energies of `[[M, z], [z̄, -M]]`
- `blochMatrix_bipartite`: the Bloch matrix of the model
- `charpoly_bipartite`: the spectrum of the finite crystal

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 10
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex Polynomial
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open scoped ComplexConjugate

/-- The matrix `[[M, z], [z̄, -M]]`. -/
noncomputable def massiveChiral (M : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(M : ℂ), z; conj z, -(M : ℂ)]

/-- The upper energy `√(M² + |z|²)` of `[[M, z], [z̄, -M]]`. -/
noncomputable def chiralEnergy (M : ℝ) (z : ℂ) : ℝ :=
  √(M ^ 2 + ‖z‖ ^ 2)

theorem chiralEnergy_zero_mass (z : ℂ) : chiralEnergy 0 z = ‖z‖ := by
  rw [chiralEnergy, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg z)]

theorem abs_le_chiralEnergy (M : ℝ) (z : ℂ) : |M| ≤ chiralEnergy M z := by
  rw [chiralEnergy, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem chiralEnergy_eq_abs_iff (M : ℝ) (z : ℂ) : chiralEnergy M z = |M| ↔ z = 0 := by
  rw [chiralEnergy, ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (by positivity) (sq_nonneg M),
    add_eq_left, sq_eq_zero_iff, norm_eq_zero]

/-- **The two energies** of `[[M, z], [z̄, -M]]` are `±√(M² + |z|²)`. -/
theorem charpoly_massiveChiral (M : ℝ) (z : ℂ) :
    (massiveChiral M z).charpoly
      = (X - C (chiralEnergy M z : ℂ)) * (X + C (chiralEnergy M z : ℂ)) := by
  have trace : (massiveChiral M z).trace = 0 := by
    simp [massiveChiral, trace_fin_two]
  have det : (massiveChiral M z).det = -((chiralEnergy M z : ℂ) ^ 2) := by
    have h : chiralEnergy M z ^ 2 = M ^ 2 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [← ofReal_pow, h, massiveChiral, det_fin_two_of, mul_conj, normSq_eq_norm_sq]
    push_cast
    ring
  rw [charpoly_fin_two, trace, det, map_zero, map_neg, map_pow]
  ring

variable {d N : ℕ} {β : Type*} [Fintype β]

/-- The amplitude `∑_b t_b [r = v_b]` to hop by the vector `r`. -/
noncomputable def bondAmplitude (t : β → ℝ) (v : β → Site d N) (r : Site d N) : ℝ :=
  ∑ b, if r = v b then t b else 0

/-- The hopping Hamiltonian of two sublattices: `A` at `x` is joined to `B` at `x + v_b` with the
amplitude `t_b`, and the energies of the two orbitals are `M` and `-M`. -/
noncomputable def bipartiteHamiltonian (M : ℝ) (t : β → ℝ) (v : β → Site d N) :
    Matrix (Site d N × Fin 2) (Site d N × Fin 2) ℂ :=
  Matrix.of fun p q =>
    !![if p.1 = q.1 then (M : ℂ) else 0, (bondAmplitude t v (q.1 - p.1) : ℂ);
      (bondAmplitude t v (p.1 - q.1) : ℂ), if p.1 = q.1 then -(M : ℂ) else 0] p.2 q.2

theorem isTranslationInvariant_bipartite (M : ℝ) (t : β → ℝ) (v : β → Site d N) :
    IsTranslationInvariant (bipartiteHamiltonian M t v) := by
  intro a x y i j
  simp only [bipartiteHamiltonian, of_apply, add_left_inj, add_sub_add_right_eq_sub]

theorem isHermitian_bipartite (M : ℝ) (t : β → ℝ) (v : β → Site d N) :
    (bipartiteHamiltonian M t v).IsHermitian := by
  refine Matrix.IsHermitian.ext fun ⟨x, i⟩ ⟨y, j⟩ => ?_
  fin_cases i <;> fin_cases j <;> simp [bipartiteHamiltonian, apply_ite (star : ℂ → ℂ), eq_comm]

variable [NeZero N]

private theorem sum_bondAmplitude_mul (t : β → ℝ) (v : β → Site d N) (f : Site d N → ℂ) :
    ∑ r, (bondAmplitude t v r : ℂ) * f r = ∑ b, (t b : ℂ) * f (v b) := by
  simp only [bondAmplitude, ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [apply_ite ((↑) : ℝ → ℂ), ite_mul]

/-- **The Bloch matrix** of the model is `[[M, z], [z̄, -M]]` with `z = ∑_b t_b e^{ik·v_b}`. -/
theorem blochMatrix_bipartite (M : ℝ) (t : β → ℝ) (v : β → Site d N) (κ : Site d N) :
    blochMatrix (bipartiteHamiltonian M t v) κ
      = massiveChiral M (∑ b, (t b : ℂ) * planeWave κ (v b)) := by
  have off : ∑ R, (bondAmplitude t v (0 - R) : ℂ) * planeWave κ (-R)
      = ∑ b, (t b : ℂ) * planeWave κ (v b) := by
    rw [← sum_bondAmplitude_mul t v (planeWave κ), ← Equiv.sum_comp (Equiv.neg (Site d N))]
    simp only [Equiv.neg_apply, zero_sub, neg_neg]
  have back : ∑ R, (bondAmplitude t v (R - 0) : ℂ) * planeWave κ (-R)
      = conj (∑ b, (t b : ℂ) * planeWave κ (v b)) := by
    have h := sum_bondAmplitude_mul t v fun r => planeWave κ (-r)
    simp only [sub_zero]
    rw [h]
    simp only [map_sum, map_mul, conj_ofReal, planeWave_neg]
  have zero : planeWave κ 0 = 1 := by simp [planeWave]
  have diag : ∀ c : ℂ, ∑ R : Site d N, (if R = 0 then c else 0) * planeWave κ (-R) = c := by
    intro c
    simp [ite_mul, zero]
  ext i j
  simp only [blochMatrix, of_apply, bipartiteHamiltonian, massiveChiral]
  fin_cases i <;> fin_cases j
  · exact diag M
  · exact off
  · exact back
  · exact diag (-(M : ℂ))

/-- **The spectrum of the finite crystal**: two bands `±√(M² + |∑_b t_b e^{ik·v_b}|²)`. -/
theorem charpoly_bipartite (M : ℝ) (t : β → ℝ) (v : β → Site d N) :
    (bipartiteHamiltonian M t v).charpoly
      = ∏ κ, (X - C (chiralEnergy M (∑ b, (t b : ℂ) * planeWave κ (v b)) : ℂ))
        * (X + C (chiralEnergy M (∑ b, (t b : ℂ) * planeWave κ (v b)) : ℂ)) := by
  rw [charpoly_eq_prod_blochMatrix (isTranslationInvariant_bipartite M t v)]
  simp only [blochMatrix_bipartite, charpoly_massiveChiral]

end PhysicsMath.CondensedMatter.Electrons
