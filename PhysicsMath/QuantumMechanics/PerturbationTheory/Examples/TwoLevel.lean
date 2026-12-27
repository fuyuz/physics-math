module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Degenerate
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Expansion

/-!
# A two-level system

`H(λ) = (Δ/2) σ_z + λ σ_x`. The exact energies are `±√((Δ/2)² + λ²)`: the two levels repel each
other. For `Δ > 0` the ground state energy is compared with the perturbation expansion,
`E(λ) = -Δ/2 - λ²/Δ + O(λ³)`. For `Δ = 0` the level is degenerate, and the formulas for a simple
level fail.

## Main results
- `energies`: `±r` are the eigenvalues, with `r = √((Δ/2)² + λ²)`
- `isSimpleLevel_down`, `expansion`: the ground state for `Δ > 0` and its expansion
- `level_repulsion`: the gap `2r` is larger than `Δ`
- `not_differentiableAt_ordered`: for `Δ = 0` the energies ordered by size, `∓|λ|`, are not
  differentiable
- `no_branch_through_up`: for `Δ = 0` no eigenvector branch starts at spin up, although the
  formula `E' = ⟨ψ₀, V ψ₀⟩` can be written down for it

## Not covered
Time-dependent perturbations.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.1, §5.2
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter Asymptotics

namespace PhysicsMath.QuantumMechanics.PerturbationTheory.TwoLevel

open Foundations Foundations.SpinHalf

/-- The unperturbed Hamiltonian `(Δ/2) σ_z`. -/
noncomputable def unperturbed (Δ : ℝ) : Observable Spinor := (Δ / 2) • pauliZ

/-- The distance `√((Δ/2)² + λ²)` of the two exact energies from zero. -/
noncomputable def radius (Δ l : ℝ) : ℝ := √((Δ / 2) ^ 2 + l ^ 2)

/-- Spin down. -/
noncomputable def spinDown : State Spinor :=
  ⟨!₂[0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- The square of the radius. -/
theorem radius_sq (Δ l : ℝ) : radius Δ l ^ 2 = (Δ / 2) ^ 2 + l ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The action of `H(λ)`. -/
theorem perturbed_apply (Δ l : ℝ) (a b : ℂ) :
    perturbed (unperturbed Δ) pauliX l !₂[a, b]
      = !₂[(Δ / 2 : ℝ) * a + l * b, l * a - (Δ / 2 : ℝ) * b] := by
  have h : (unperturbed Δ : Spinor →L[ℂ] Spinor)
      = ((Δ / 2 : ℝ) : ℂ) • (pauliZ : Spinor →L[ℂ] Spinor) := by
    rw [Complex.coe_smul]
    rfl
  rw [perturbed, h, add_apply, smul_apply, smul_apply, pauliZ_apply, pauliX_apply]
  ext i
  fin_cases i <;> simp; ring

/-- `H(λ)² = r²`. -/
theorem perturbed_perturbed (Δ l : ℝ) (v : Spinor) :
    perturbed (unperturbed Δ) pauliX l (perturbed (unperturbed Δ) pauliX l v)
      = ((radius Δ l ^ 2 : ℝ) : ℂ) • v := by
  have hv : v = !₂[v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv, perturbed_apply, perturbed_apply, radius_sq]
  ext i
  fin_cases i <;> simp <;> ring

/-- Both `r` and `-r` are eigenvalues: there is a nonzero eigenvector for each sign. -/
theorem exists_eigenvector (Δ l : ℝ) {s : ℝ} (hs : s ^ 2 = radius Δ l ^ 2) :
    ∃ v : Spinor, v ≠ 0 ∧ perturbed (unperturbed Δ) pauliX l v = (s : ℂ) • v := by
  have key : ∀ u : Spinor, perturbed (unperturbed Δ) pauliX l u + (s : ℂ) • u ≠ 0 →
      ∃ v : Spinor, v ≠ 0 ∧ perturbed (unperturbed Δ) pauliX l v = (s : ℂ) • v := by
    refine fun u hu => ⟨_, hu, ?_⟩
    rw [map_add, map_smul, perturbed_perturbed, ← hs, smul_add, smul_smul, ← Complex.ofReal_mul,
      ← sq, add_comm]
  by_cases h1 : perturbed (unperturbed Δ) pauliX l !₂[1, 0] + (s : ℂ) • !₂[1, 0] ≠ 0
  · exact key _ h1
  by_cases h2 : perturbed (unperturbed Δ) pauliX l !₂[0, 1] + (s : ℂ) • !₂[0, 1] ≠ 0
  · exact key _ h2
  -- both columns of `H + s` vanish: then `H(λ) = 0` and `s = 0`
  push Not at h1 h2
  rw [perturbed_apply] at h1 h2
  have h3 := congrArg (fun v : Spinor => v 0) h1
  have h4 := congrArg (fun v : Spinor => v 1) h1
  have h5 := congrArg (fun v : Spinor => v 1) h2
  simp at h3 h4 h5
  have hl : l = 0 := by exact_mod_cast h4
  have h6 : Δ / 2 + s = 0 := by
    apply Complex.ofReal_injective
    push_cast
    exact h3
  have h7 : -(Δ / 2) + s = 0 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination h5
  have hs0 : s = 0 := by linarith
  have hΔ : Δ = 0 := by linarith
  refine ⟨spinUp.vec, fun h => ?_, ?_⟩
  · have := spinUp.norm_vec
    rw [h, norm_zero] at this
    exact zero_ne_one this
  · change perturbed (unperturbed Δ) pauliX l !₂[1, 0] = (s : ℂ) • !₂[1, 0]
    rw [perturbed_apply, hs0, hl, hΔ]
    ext i
    fin_cases i <;> simp

/-- **The exact spectrum**: the eigenvalues of `H(λ)` are `±√((Δ/2)² + λ²)`. -/
theorem energies (Δ l s : ℝ) :
    (∃ v : Spinor, v ≠ 0 ∧ perturbed (unperturbed Δ) pauliX l v = (s : ℂ) • v)
      ↔ s = radius Δ l ∨ s = -radius Δ l := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  refine ⟨fun ⟨v, hv, h⟩ => ?_, fun h => exists_eigenvector Δ l h⟩
  have h1 := perturbed_perturbed Δ l v
  rw [h, map_smul, h, smul_smul, ← Complex.ofReal_mul, ← sq] at h1
  exact Complex.ofReal_injective (smul_left_injective ℂ hv h1)

/-- **Level repulsion**: the perturbation pushes the two levels apart. -/
theorem level_repulsion {Δ l : ℝ} (hΔ : 0 ≤ Δ) (hl : l ≠ 0) : Δ < 2 * radius Δ l := by
  have h : Δ / 2 < radius Δ l := by
    refine (Real.lt_sqrt (by linarith)).mpr ?_
    have : 0 < l ^ 2 := by positivity
    linarith
  linarith

/-- For `Δ > 0` the ground level `-Δ/2` of `(Δ/2) σ_z` is simple, with the eigenvector spin
down. -/
theorem isSimpleLevel_down {Δ : ℝ} (hΔ : 0 < Δ) :
    IsSimpleLevel (unperturbed Δ) (-(Δ / 2)) spinDown := by
  have h : ∀ a b : ℂ, (unperturbed Δ : Spinor →L[ℂ] Spinor) !₂[a, b]
      = !₂[(Δ / 2 : ℝ) * a, -((Δ / 2 : ℝ) * b)] := fun a b => by
    have := perturbed_apply Δ 0 a b
    simpa [perturbed] using this
  refine ⟨?_, fun φ hφ => ⟨φ 1, ?_⟩⟩
  · change (unperturbed Δ : Spinor →L[ℂ] Spinor) !₂[0, 1] = _ • !₂[0, 1]
    rw [h]
    ext i
    fin_cases i <;> simp
  · have hv : φ = !₂[φ 0, φ 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, h] at hφ
    have h0 := congrArg (fun v : Spinor => v 0) hφ
    simp at h0
    have h1 : φ 0 = 0 := by
      have h2 : (Δ : ℂ) * φ 0 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hΔ.ne')
    change φ = φ 1 • !₂[0, 1]
    ext i
    fin_cases i <;> simp [h1]

/-- **The expansion of the ground state energy**, from the general theory:
`E'(0) = 0` and `E''(0)/2 = -1/Δ`, so `-√((Δ/2)² + λ²) = -Δ/2 - λ²/Δ + O(λ³)`. -/
theorem expansion {Δ : ℝ} (hΔ : 0 < Δ) :
    deriv (fun l => -radius Δ l) 0 = 0 ∧ deriv (deriv fun l => -radius Δ l) 0 = -2 / Δ ∧
      (fun l => -radius Δ l - (-(Δ / 2) - l ^ 2 / Δ)) =O[𝓝 0] fun l => l ^ 3 := by
  have h := isSimpleLevel_down hΔ
  obtain ⟨E, φ, hb⟩ := exists_isPerturbationBranch (V := pauliX) h
  have hr0 : radius Δ 0 = Δ / 2 := by
    rw [radius, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have heq : (fun l => -radius Δ l) =ᶠ[𝓝 0] E := by
    refine hb.eventuallyEq_energy h ?_ (by rw [hr0]) (Eventually.of_forall fun l => ?_)
    · unfold radius
      fun_prop
    · exact exists_eigenvector Δ l (by ring)
  -- the data of the general formula: spin up and spin down
  set b : OrthonormalBasis (Fin 2) ℂ Spinor := EuclideanSpace.basisFun (Fin 2) ℂ with hbdef
  have hb0 : b 0 = !₂[1, 0] := by
    ext i
    fin_cases i <;> simp [hbdef]
  have hb1 : b 1 = !₂[0, 1] := by
    ext i
    fin_cases i <;> simp [hbdef]
  have hbasis : ∀ i, (unperturbed Δ : Spinor →L[ℂ] Spinor) (b i)
      = ((![Δ / 2, -(Δ / 2)] i : ℝ) : ℂ) • b i := fun i => by
    have h' : ∀ a c : ℂ, (unperturbed Δ : Spinor →L[ℂ] Spinor) !₂[a, c]
        = !₂[(Δ / 2 : ℝ) * a, -((Δ / 2 : ℝ) * c)] := fun a c => by
      simpa [perturbed] using perturbed_apply Δ 0 a c
    fin_cases i
    · simp only [Fin.zero_eta, hb0, h', Matrix.cons_val_zero]
      ext j
      fin_cases j <;> simp
    · simp only [Fin.mk_one, hb1, h', Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ext j
      fin_cases j <;> simp
  have h1 : deriv E 0 = 0 := by
    rw [(hb.hasDerivAt_energy h).deriv]
    change (⟪spinDown.vec, (pauliX : Spinor →L[ℂ] Spinor) !₂[0, 1]⟫_ℂ).re = 0
    rw [pauliX_apply]
    simp [spinDown, inner_spinor]
  have h2 : deriv (deriv E) 0 = -2 / Δ := by
    rw [hb.deriv_deriv_energy h (n₀ := 1) hbasis rfl,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton, hb0]
    have : ⟪(!₂[1, 0] : Spinor), (pauliX : Spinor →L[ℂ] Spinor) spinDown.vec⟫_ℂ = 1 := by
      change ⟪(!₂[1, 0] : Spinor), (pauliX : Spinor →L[ℂ] Spinor) !₂[0, 1]⟫_ℂ = 1
      rw [pauliX_apply, inner_spinor]
      simp
    rw [this, norm_one]
    simp only [Matrix.cons_val_zero]
    ring
  refine ⟨by rw [heq.deriv_eq, h1], by rw [heq.deriv.deriv_eq, h2], ?_⟩
  have h3 := hb.isBigO_energy h
  have h4 : expectation (pauliX : Spinor →L[ℂ] Spinor) spinDown.vec = 0 :=
    (hb.hasDerivAt_energy h).deriv.symm.trans h1
  refine h3.congr' ?_ EventuallyEq.rfl
  filter_upwards [heq] with l hl
  rw [h2, h4, show -radius Δ l = E l from hl]
  ring

/-- **A degenerate level** (`Δ = 0`): the energies are `±λ`, so ordered by size they are `∓|λ|`,
and these are not differentiable at `λ = 0`. -/
theorem not_differentiableAt_ordered :
    (∀ l, radius 0 l = |l|) ∧ ¬DifferentiableAt ℝ (fun l => radius 0 l) 0
      ∧ ¬DifferentiableAt ℝ (fun l => -radius 0 l) 0 := by
  have h : ∀ l, radius 0 l = |l| := fun l => by
    rw [radius, zero_div, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  refine ⟨h, ?_, ?_⟩
  · simp only [h]
    exact not_differentiableAt_abs_zero
  · simp only [h]
    intro hd
    exact not_differentiableAt_abs_zero (by simpa using hd.neg)

/-- For `Δ = 0` **no eigenvalue branch has an eigenvector that starts at spin up**: the eigenvalue
`⟨↑, σ_x ↑⟩ = 0` that the formula for a simple level would give does not belong to any branch.
The correct starting vectors are the eigenvectors `(↑ ± ↓)/√2` of `σ_x`. -/
theorem no_branch_through_up :
    ¬∃ (E : ℝ → ℝ) (ψ : ℝ → Spinor) (E₁ : ℝ), ContinuousAt ψ 0 ∧ HasDerivAt E E₁ 0 ∧ E 0 = 0 ∧
      ψ 0 = spinUp.vec ∧
      ∀ᶠ l in 𝓝 0, perturbed (unperturbed 0) pauliX l (ψ l) = (E l : ℂ) • ψ l := by
  rintro ⟨E, ψ, E₁, hψ, hE, h0, hup, heig⟩
  have hχ : (unperturbed 0 : Spinor →L[ℂ] Spinor) spinDown.vec
      = ((0 : ℝ) : ℂ) • spinDown.vec := by
    have h' := perturbed_apply 0 0 0 1
    simp only [perturbed, Complex.ofReal_zero, zero_smul, add_zero] at h'
    change (unperturbed 0 : Spinor →L[ℂ] Spinor) !₂[0, 1] = _
    rw [h', Complex.ofReal_zero, zero_smul]
    ext i
    fin_cases i <;> simp
  have h := inner_perturbation_eq_of_branch hψ hE h0 heig hχ
  rw [hup] at h
  change ⟪(!₂[0, 1] : Spinor), (pauliX : Spinor →L[ℂ] Spinor) !₂[1, 0]⟫_ℂ
    = (E₁ : ℂ) * ⟪(!₂[0, 1] : Spinor), !₂[1, 0]⟫_ℂ at h
  rw [pauliX_apply, inner_spinor, inner_spinor] at h
  simp at h

/-- The good starting vectors for `Δ = 0`: `(1, ±1)` are eigenvectors of `H(λ) = λ σ_x` for all
`λ` with the energies `±λ`, which are differentiable. -/
theorem branch_of_degenerate_level (l s : ℝ) (hs : s ^ 2 = 1) :
    perturbed (unperturbed 0) pauliX l !₂[1, (s : ℂ)] = ((s * l : ℝ) : ℂ) • !₂[1, (s : ℂ)] := by
  have h : (s : ℂ) * s = 1 := by
    rw [← sq]
    exact_mod_cast hs
  rw [perturbed_apply]
  ext i
  fin_cases i <;> simp
  · ring
  · linear_combination (-(l : ℂ)) * h

end PhysicsMath.QuantumMechanics.PerturbationTheory.TwoLevel
