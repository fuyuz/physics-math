module

public import PhysicsMath.QuantumMechanics.AngularMomentum.Rotations
public import PhysicsMath.QuantumMechanics.Foundations.Ehrenfest

/-!
# Rotational symmetry and precession

A system is rotationally symmetric if its Hamiltonian commutes with all three components of the
angular momentum. Then the angular momentum is conserved and the energy levels are degenerate. A
magnetic field breaks the symmetry: with `H = -γ B·J` the angular momentum precesses about `B`.
Each Hamiltonian here describes a particular system; the only law used is the Schrödinger equation.

## Main results
- `Triple.expectation_J_eq_of_symmetric`: conservation of angular momentum
- `Triple.le_finrank_eigenspace`: an energy level that contains a state of angular momentum `j` is
  at least `(2j+1)`-fold degenerate
- `Triple.hasDerivAt_expectation_larmor`: Larmor precession `d⟨J⟩/dt = γ ⟨J⟩ × B`
- `Triple.isSchrodingerEvolution_rotation`: the solution of the Schrödinger equation in a constant
  field is a rotation about the field

## Not covered
Infinite-dimensional systems, orbital angular momentum, continuous spectrum, fields that depend
on time, and the statement that rotations of space act on the system as these unitaries.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1, §4.1
-/

@[expose] public section

open scoped InnerProductSpace
open Matrix NormedSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum.Triple

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} (A : Triple ħ H) {Ham : Observable H}

omit [FiniteDimensional ℂ H] in
/-- **Conservation of angular momentum** for a rotationally symmetric Hamiltonian. -/
theorem expectation_J_eq_of_symmetric {ψ : ℝ → H} (h : IsSchrodingerEvolution ħ Ham ψ)
    (hsym : ∀ k, Commute (Ham : H →L[ℂ] H) (A.J k)) (k : Fin 3) (t₁ t₂ : ℝ) :
    expectation (A.J k) (ψ t₁) = expectation (A.J k) (ψ t₂) :=
  h.expectation_eq_of_commute (hsym k) t₁ t₂

/-- **Degeneracy from rotational symmetry**: if an eigenvector of `H` with energy `E` has the total
angular momentum `j = n/2`, the energy level `E` is at least `(2j+1)`-fold degenerate. -/
theorem le_finrank_eigenspace (hsym : ∀ k, Commute (Ham : H →L[ℂ] H) (A.J k)) {E : ℂ} {n : ℕ}
    {v : H} (hv : v ≠ 0) (hE : (Ham : H →L[ℂ] H) v = E • v) (hj : A.sq v = casimir ħ n • v) :
    n + 1 ≤ Module.finrank ℂ (Module.End.eigenspace ((Ham : H →L[ℂ] H) : H →ₗ[ℂ] H) E) := by
  set W := Module.End.eigenspace ((Ham : H →L[ℂ] H) : H →ₗ[ℂ] H) E with hW
  set V := W ⊓ Module.End.eigenspace (A.sq : H →ₗ[ℂ] H) (casimir ħ n) with hVdef
  have hS := A.isMultipletSpace_eigenspace (casimir ħ n)
  have hV : A.IsMultipletSpace (casimir ħ n) V := by
    refine ⟨fun k u hu => ⟨?_, hS.mem k u hu.2⟩, fun u hu => hS.sq_apply u hu.2⟩
    have h1 : (Ham : H →L[ℂ] H) u = E • u := Module.End.mem_eigenspace_iff.mp hu.1
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change (Ham : H →L[ℂ] H) (A.J k u) = E • A.J k u
    have h2 := DFunLike.congr_fun (hsym k).eq u
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h2
    rw [h2, h1, map_smul]
  have hne : V ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨v, ⟨Module.End.mem_eigenspace_iff.mpr hE, Module.End.mem_eigenspace_iff.mpr hj⟩, hv⟩
  obtain ⟨w, -, hw⟩ := hV.exists_multiplet hne
  have hk : ∀ k : Fin (n + 1), (k : ℕ) ≤ n := fun k => Nat.le_of_lt_succ k.2
  have hinj : Function.Injective fun k : Fin (n + 1) => ((ħ * (n / 2 - (k : ℕ)) : ℝ) : ℂ) := by
    intro k l h
    have h' := mul_left_cancel₀ A.hbar_pos.ne' (Complex.ofReal_injective h)
    exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℝ) = (l : ℕ)))
  have hli : LinearIndependent ℂ fun k : Fin (n + 1) => (A.lower ^ (k : ℕ)) w :=
    Module.End.eigenvectors_linearIndependent' (A.J 2 : H →ₗ[ℂ] H) _ hinj _ fun k =>
      ⟨Module.End.mem_eigenspace_iff.mpr (hw k (hk k)).2.2, (hw k (hk k)).2.1⟩
  have hliV : LinearIndependent ℂ fun k : Fin (n + 1) =>
      (⟨(A.lower ^ (k : ℕ)) w, (hw k (hk k)).1⟩ : V) :=
    LinearIndependent.of_comp V.subtype hli
  have h := hliV.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h.trans (Submodule.finrank_mono inf_le_left)

/-- The Hamiltonian `-γ B·J` of a magnetic moment `γJ` in a constant magnetic field `B`. -/
noncomputable def larmorHamiltonian (γ : ℝ) (B : Fin 3 → ℝ) : Observable H :=
  (-γ) • ⟨A.dot B, A.isSelfAdjoint_dot B⟩

omit [FiniteDimensional ℂ H] in
/-- The action of the Hamiltonian `-γ B·J`. -/
theorem coe_larmorHamiltonian (γ : ℝ) (B : Fin 3 → ℝ) :
    (A.larmorHamiltonian γ B : H →L[ℂ] H) = ((-γ : ℝ) : ℂ) • A.dot B := by
  rw [Complex.coe_smul]
  rfl

omit [FiniteDimensional ℂ H] in
/-- **Larmor precession**: in the field `B` the expectation values of the angular momentum obey
`d⟨J⟩/dt = γ ⟨J⟩ × B`. -/
theorem hasDerivAt_expectation_larmor {γ : ℝ} {B : Fin 3 → ℝ} {ψ : ℝ → H}
    (h : IsSchrodingerEvolution ħ (A.larmorHamiltonian γ B) ψ) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => expectation (A.J k) (ψ s))
      (γ * ((fun i => expectation (A.J i) (ψ t)) ⨯₃ B) k) t := by
  have hk : A.J k = A.dot (Pi.single k 1) := by
    rw [dot, Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hdot : ∀ c : Fin 3 → ℝ, ⟪ψ t, A.dot c (ψ t)⟫_ℂ
      = ((c ⬝ᵥ fun i => expectation (A.J i) (ψ t) : ℝ) : ℂ) := fun c => by
    have : ∀ i, ⟪ψ t, A.J i (ψ t)⟫_ℂ = (expectation (A.J i) (ψ t) : ℂ) :=
      fun i => inner_apply_eq_expectation (A.obs i) (ψ t)
    rw [dot, sum_apply, inner_sum, dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, inner_smul_right, this i, Complex.ofReal_mul]
  have htriple : (B ⨯₃ Pi.single k 1) ⬝ᵥ (fun i => expectation (A.J i) (ψ t))
      = ((fun i => expectation (A.J i) (ψ t)) ⨯₃ B) k := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      single_dotProduct, one_mul]
  refine (h.hasDerivAt_expectation (A.J k) t).congr_deriv ?_
  have hlie : ⁅(A.larmorHamiltonian γ B : H →L[ℂ] H), A.J k⁆
      = (((-γ : ℝ) : ℂ) * (Complex.I * ħ)) • A.dot (B ⨯₃ Pi.single k 1) := by
    rw [coe_larmorHamiltonian, hk, mul_smul, ← A.lie_dot]
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hc : Complex.I / ħ * (((-γ : ℝ) : ℂ) * (Complex.I * ħ)) = (γ : ℂ) := by
    have hħ := A.hbar_ne_zero
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [hlie, smul_apply, inner_smul_right, ← mul_assoc, hc, hdot, htriple, ← Complex.ofReal_mul,
    Complex.ofReal_re]

omit [FiniteDimensional ℂ H] in
/-- **The motion in a constant field is a rotation**: `ψ(t) = U(B, -γt) ψ₀` solves the Schrödinger
equation with the Hamiltonian `-γ B·J`. With `expectation_rotation_third` this is the explicit
precession about a field along the third axis, with the angular frequency `γ|B|`. -/
theorem isSchrodingerEvolution_rotation (γ : ℝ) (B : Fin 3 → ℝ) (v : H) :
    IsSchrodingerEvolution ħ (A.larmorHamiltonian γ B) (fun t => A.rotation B (-(γ * t)) v) := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  set X := (Complex.I * γ / ħ) • A.dot B with hX
  have hrot : ∀ t : ℝ, A.rotation B (-(γ * t)) = exp (t • X) := fun t => by
    rw [rotation, hX, ← Complex.coe_smul t, smul_smul]
    congr 2
    push_cast
    ring
  have hd : ∀ t : ℝ, HasDerivAt (fun s => A.rotation B (-(γ * s)) v)
      (X (A.rotation B (-(γ * t)) v)) t := fun t => by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
    have h2 := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t h1
    simp only [hrot]
    exact h2
  refine ⟨A.hbar_pos, fun t => (hd t).differentiableAt, fun t => ?_⟩
  have hc : Complex.I * ħ * (Complex.I * γ / ħ) = ((-γ : ℝ) : ℂ) := by
    have hħ := A.hbar_ne_zero
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [(hd t).deriv, coe_larmorHamiltonian, hX, smul_apply, smul_apply, smul_smul, hc]

end PhysicsMath.QuantumMechanics.AngularMomentum.Triple
