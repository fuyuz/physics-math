module

public import Mathlib.Algebra.Polynomial.Sequence
public import PhysicsMath.Mathematics.GaussianMomentsComplete
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions
public import PhysicsMath.QuantumMechanics.Unbounded.DiagonalEvolution
public import PhysicsMath.QuantumMechanics.Unbounded.DiagonalMeasurement

/-!
# The spectrum of the harmonic oscillator

The Hermite functions are complete, so they form a Hilbert basis of `L²(ℝ)`, and the Hamiltonian is
the diagonal operator with the energies `ħω (n + 1/2)` in this basis. It is self-adjoint and agrees
with `-(ħ²/2m) d²/dx² + mω²x²/2` on Schwartz functions.

## Physical input
The oscillator of `HarmonicOscillator/Basic.lean`.

## Main definitions
- `eigenbasis o`: the Hermite functions as a Hilbert basis of `L²(ℝ)`
- `hamiltonian o`: the self-adjoint Hamiltonian

## Main results
- `eq_zero_of_inner_eigenfunction_eq_zero`: completeness
- `hamiltonian_toL2`: it acts on Schwartz functions as the differential operator
- `isEigenvalue_hamiltonian_iff`: the eigenvalues are exactly `ħω (n + 1/2)`
- `le_expectation_hamiltonian`: the energy of every state is at least `ħω/2`
- `isUnboundedSchrodingerEvolution_hamiltonian`: the solutions of the Schrödinger equation

## Not covered
That the differential operator on Schwartz functions has no other self-adjoint extension (essential
self-adjointness). The free particle and other systems with a continuous spectrum.

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.6
-/

@[expose] public section

open MeasureTheory SchwartzMap Polynomial
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.HarmonicOscillator

open Mathematics Unbounded

variable (o : Oscillator)

/-- Every polynomial times the ground state Gaussian is a finite combination of the stationary
states. -/
theorem polyGaussian_mem_span (P : ℂ[X]) :
    polyGaussian (gaussianExponent_pos o) P ∈ Submodule.span ℂ (Set.range (eigenfunction o)) := by
  set S := (Submodule.span ℂ (Set.range (eigenfunction o))).comap
    (polyGaussian (gaussianExponent_pos o)) with hS
  have hk : ((Real.sqrt 2 : ℂ) / o.length) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr zero_lt_two))
      (Complex.ofReal_ne_zero.mpr o.length_pos.ne')
  have hdeg : ∀ n, (hermitePoly o n).degree = n := by
    intro n
    have hmon : ((hermite n).map (Int.castRingHom ℂ)).Monic := (hermite_monic n).map _
    have hne : hermitePoly o n ≠ 0 := by
      intro h
      rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
      · exact hmon.ne_zero h
      · have := congrArg natDegree h
        rw [natDegree_C_mul_X _ hk, natDegree_C] at this
        exact one_ne_zero this
    rw [degree_eq_natDegree hne, hermitePoly, natDegree_comp, natDegree_C_mul_X _ hk, mul_one,
      (hermite_monic n).natDegree_map, natDegree_hermite]
  let q : Polynomial.Sequence ℂ := ⟨hermitePoly o, hdeg⟩
  have hspan : Submodule.span ℂ (Set.range q) = ⊤ :=
    q.span fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (q.ne_zero i))
  have hle : Submodule.span ℂ (Set.range q) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    have hmem : eigenfunction o n ∈ Submodule.span ℂ (Set.range (eigenfunction o)) :=
      Submodule.subset_span ⟨n, rfl⟩
    rw [eigenfunction_eq_hermite] at hmem
    change polyGaussian (gaussianExponent_pos o) (hermitePoly o n)
      ∈ Submodule.span ℂ (Set.range (eigenfunction o))
    refine (Submodule.smul_mem_iff _ (mul_ne_zero (inv_ne_zero ?_) (inv_ne_zero ?_))).mp hmem
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
        (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) o.length_pos))
  rw [hspan] at hle
  exact hle (Submodule.mem_top (x := P))

/-- **Completeness of the Hermite functions**: an element of `L²(ℝ)` orthogonal to all stationary
states is zero. -/
theorem eq_zero_of_inner_eigenfunction_eq_zero (g : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ n, ⟪toL2 (eigenfunction o n), g⟫_ℂ = 0) : g = 0 := by
  refine eq_zero_of_inner_polyGaussian_eq_zero (gaussianExponent_pos o) g fun m => ?_
  change ⟪toL2 (polyGaussian (gaussianExponent_pos o) (X ^ m)), g⟫_ℂ = 0
  refine Submodule.span_induction
    (p := fun f _ => ⟪toL2 f, g⟫_ℂ = 0) ?_ ?_ ?_ ?_ (polyGaussian_mem_span o (X ^ m))
  · rintro _ ⟨n, rfl⟩
    exact h n
  · rw [map_zero, inner_zero_left]
  · intro x y _ _ hx hy
    rw [map_add, inner_add_left, hx, hy, add_zero]
  · intro a x _ hx
    rw [map_smul, inner_smul_left, hx, mul_zero]

private theorem orthogonal_span_eigenfunction :
    (Submodule.span ℂ (Set.range fun n => toL2 (eigenfunction o n)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  refine eq_zero_of_inner_eigenfunction_eq_zero o g fun n => ?_
  have hmem : toL2 (eigenfunction o n)
      ∈ Submodule.span ℂ (Set.range fun n => toL2 (eigenfunction o n)) :=
    Submodule.subset_span (Set.mem_range_self (f := fun n => toL2 (eigenfunction o n)) n)
  exact Submodule.inner_right_of_mem_orthogonal hmem hg

/-- **The Hermite functions are a Hilbert basis** of `L²(ℝ)`. -/
noncomputable def eigenbasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_eigenfunction o)
    (by exact orthogonal_span_eigenfunction o)

/-- The `n`-th vector of the basis is the `n`-th Hermite function. -/
theorem eigenbasis_apply (n : ℕ) : eigenbasis o n = toL2 (eigenfunction o n) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

/-- **The Hamiltonian** of the harmonic oscillator, a self-adjoint operator. -/
noncomputable def hamiltonian : UnboundedObservable (Lp ℂ 2 (volume : Measure ℝ)) :=
  diagonal (eigenbasis o) (energy o)

private theorem hamiltonian_toL2_aux (f : 𝓢(ℝ, ℂ)) :
    ∃ hf : toL2 f ∈ (hamiltonian o).1.domain,
      (hamiltonian o).1 ⟨toL2 f, hf⟩ = toL2 (hamiltonianOp o f) := by
  refine mem_domain_diagonal_of_inner (eigenbasis o) (energy o) fun n => ?_
  rw [eigenbasis_apply, ← inner_hamiltonianOp, hamiltonianOp_eigenfunction, map_smul,
    inner_smul_left, Complex.conj_ofReal]

/-- Schwartz functions are in the domain of the Hamiltonian. -/
theorem toL2_mem_domain (f : 𝓢(ℝ, ℂ)) : toL2 f ∈ (hamiltonian o).1.domain :=
  (hamiltonian_toL2_aux o f).1

/-- On Schwartz functions the Hamiltonian is `-(ħ²/2m) d²/dx² + mω²x²/2`. -/
theorem hamiltonian_toL2 (f : 𝓢(ℝ, ℂ)) :
    (hamiltonian o).1 ⟨toL2 f, toL2_mem_domain o f⟩ = toL2 (hamiltonianOp o f) :=
  (hamiltonian_toL2_aux o f).2

/-- **The spectrum of eigenvalues** of the harmonic oscillator is `ħω (n + 1/2)`, `n : ℕ`. -/
theorem isEigenvalue_hamiltonian_iff (μ : ℂ) :
    IsEigenvalue (hamiltonian o).1 μ ↔ ∃ n : ℕ, μ = (o.hbar * o.freq * (n + 1 / 2) : ℝ) :=
  isEigenvalue_diagonal_iff (eigenbasis o) (energy o) μ

/-- **Zero-point energy**: the energy of every state is at least `ħω/2`. -/
theorem le_expectation_hamiltonian (ψ : (hamiltonian o).1.domain) :
    o.hbar * o.freq / 2 * ‖(ψ : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2
      ≤ expectation (hamiltonian o).1 ψ := by
  refine le_expectation_diagonal (eigenbasis o) (energy o) (fun n => ?_) ψ
  have h := mul_pos o.hbar_pos o.freq_pos
  have := mul_nonneg h.le (Nat.cast_nonneg (α := ℝ) n)
  rw [energy]
  linarith

/-- The ground state attains the bound `ħω/2`. -/
theorem expectation_hamiltonian_groundState :
    expectation (hamiltonian o).1 ⟨toL2 (groundState o), toL2_mem_domain o _⟩
      = o.hbar * o.freq / 2 := by
  rw [expectation, hamiltonian_toL2,
    show hamiltonianOp o (groundState o) = (energy o 0 : ℂ) • groundState o from
      hamiltonianOp_eigenfunction o 0, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_toL2_groundState]
  rw [energy]
  norm_num
  ring

/-- **Time evolution**: for `ψ₀` in the domain, the propagator of the Hermite basis solves the
Schrödinger equation of the oscillator. -/
theorem isUnboundedSchrodingerEvolution_hamiltonian {ψ₀ : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ψ₀ ∈ (hamiltonian o).1.domain) :
    IsUnboundedSchrodingerEvolution o.hbar (hamiltonian o)
      (fun t => propagator (eigenbasis o) (energy o) o.hbar t ψ₀) :=
  isUnboundedSchrodingerEvolution_propagator (eigenbasis o) (energy o) o.hbar o.hbar_pos h

end PhysicsMath.QuantumMechanics.HarmonicOscillator
