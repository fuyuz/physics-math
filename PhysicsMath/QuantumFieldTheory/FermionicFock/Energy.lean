module

public import PhysicsMath.Mathematics.FrequencyAlgebra
public import PhysicsMath.QuantumFieldTheory.FermionicFock.SecondQuantization

/-!
# The energy of fermions

Let the single-particle states evolve by a unitary group `V_t = e^{itA}` with the energy `A`. The
many-particle states then evolve by `Γ(V_t)`. If the energy of one particle is nonnegative, so is
the total energy. If there are infinitely many single-particle states of negative energy, the
total energy is not bounded below: by Pauli's principle each such state can be filled only once,
but all of them can be filled. This is why the field `a(f)` alone cannot describe the solutions of
a relativistic wave equation; see `ParticleAntiparticle.lean`.

"The energies of the vector `ψ` are nonnegative" is expressed as in the rest of the library:
`t ↦ ⟪ψ, U(t) ψ⟫` is the Fourier transform of a finite measure on `[0, ∞)`. Accordingly, the
energies of `ψ` are at most `E` if this holds for `t ↦ e^{itE} ⟪ψ, U(-t) ψ⟫`.

## Physical assumptions
- None.

## Main definitions
- `secondQuantGroup V`: the unitary group `t ↦ Γ(V_t)`

## Main results
- `isNonnegativeFrequency_secondQuant`: **positive energy**
- `exists_energy_le_secondQuant`: the energy is not bounded below, given infinitely many
  single-particle states with energy at most `-ε < 0`

## References
- P. A. M. Dirac, *A theory of electrons and protons*, Proc. R. Soc. Lond. A **126**, 360 (1930)
-/

@[expose] public section

open MeasureTheory Set Submodule PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The unitary group `t ↦ Γ(V_t)` of fermionic Fock space. -/
noncomputable def secondQuantGroup (V : UnitaryGroup L) : UnitaryGroup (FermionFock L) where
  U t := secondQuant (V.U t)
  add_apply s t ψ := by
    have h : V.U (s + t) = V.U s * V.U t :=
      LinearIsometryEquiv.ext fun f => V.add_apply s t f
    rw [h, map_mul]
    rfl
  continuous_apply ψ := continuous_secondQuant V.continuous_apply ψ

/-- The matrix element of `Γ(V)` between states of lists of equal length. -/
theorem inner_kerState_secondQuant (V : L ≃ₗᵢ[ℂ] L) (n : ℕ) (F G : Fin n → L) :
    ⟪kerState ⟨n, F⟩, secondQuant V (kerState ⟨n, G⟩)⟫_ℂ
      = (Matrix.of fun i j => ⟪F i, V (G j)⟫_ℂ).det := by
  rw [secondQuant_kerState, inner_kerState, Config.map, slater_mk]
  rfl

/-- **Positive energy**: if every single-particle state has nonnegative energies, then so has
every state of the Fock space. -/
theorem isNonnegativeFrequency_secondQuant (V : UnitaryGroup L)
    (h : ∀ f, IsNonnegativeFrequency fun t => ⟪f, V.U t f⟫_ℂ) (ψ : FermionFock L) :
    IsNonnegativeFrequency fun t => ⟪ψ, secondQuant (V.U t) ψ⟫_ℂ := by
  refine isNonnegativeFrequency_inner_of_dense_span (secondQuantGroup V)
    (dense_span_kerState L) ?_ ψ
  rintro _ ⟨⟨n, F⟩, rfl⟩
  obtain ⟨μ, _, hμ⟩ := (secondQuantGroup V).exists_charFun_eq_inner (kerState ⟨n, F⟩)
  have hmem : charFun μ ∈ frequencyAlgebra := by
    have e : charFun μ = fun t => (Matrix.of fun i j => ⟪F i, V.U t (F j)⟫_ℂ).det :=
      funext fun t => (hμ t).trans (inner_kerState_secondQuant (V.U t) n F F)
    rw [e]
    refine det_mem_subalgebra _ (fun i j t => ⟪F i, V.U t (F j)⟫_ℂ) fun i j => ?_
    exact inner_mem_frequencyAlgebra
      (fun t => (V.U t).toLinearEquiv.toLinearMap) (s := ⊤)
      (fun v _ => (h v).mem_frequencyAlgebra) mem_top mem_top
  have := isNonnegativeFrequency_of_mem_frequencyAlgebra hmem
  rwa [show charFun μ = _ from funext hμ] at this

/-- **The energy is not bounded below**: let `N` be a space of single-particle states with
energies at most `-ε < 0` that contains arbitrarily many orthonormal states. Then for every `E`
there is a state of the Fock space whose energies are all at most `E`. -/
theorem exists_energy_le_secondQuant (V : UnitaryGroup L) {N : Submodule ℂ L} {ε : ℝ}
    (hε : 0 < ε)
    (hN : ∀ f ∈ N, IsNonnegativeFrequency fun t =>
      Complex.exp (((-(ε * t) : ℝ) : ℂ) * Complex.I) * ⟪f, V.U (-t) f⟫_ℂ)
    (hinf : ∀ n : ℕ, ∃ F : Fin n → L, Orthonormal ℂ F ∧ ∀ i, F i ∈ N) (E : ℝ) :
    ∃ ψ : FermionFock L, ‖ψ‖ = 1 ∧ IsNonnegativeFrequency fun t =>
      Complex.exp (((E * t : ℝ) : ℂ) * Complex.I) * ⟪ψ, secondQuant (V.U (-t)) ψ⟫_ℂ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-E / ε)
  have hnE : 0 ≤ E + n * ε := by
    have := (div_le_iff₀ hε).1 hn
    linarith
  obtain ⟨F, hF, hFN⟩ := hinf n
  refine ⟨kerState ⟨n, F⟩, ?_, ?_⟩
  · have h1 : (Matrix.of fun i j => ⟪F i, F j⟫_ℂ) = 1 := by
      ext i j
      rw [Matrix.of_apply, orthonormal_iff_ite.1 hF, Matrix.one_apply]
    rw [@norm_eq_sqrt_re_inner ℂ, inner_kerState, slater_mk, h1, Matrix.det_one]
    simp
  obtain ⟨μ, _, hμ⟩ := (secondQuantGroup V).exists_charFun_eq_inner (kerState ⟨n, F⟩)
  have hchar : charFun (μ.map fun x => E - x) = fun t =>
      Complex.exp (((E * t : ℝ) : ℂ) * Complex.I)
        * ⟪kerState ⟨n, F⟩, secondQuant (V.U (-t)) (kerState ⟨n, F⟩)⟫_ℂ := by
    funext t
    change _ = _ * ⟪kerState ⟨n, F⟩, (secondQuantGroup V).U (-t) (kerState ⟨n, F⟩)⟫_ℂ
    rw [← hμ, charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hchar]
  refine isNonnegativeFrequency_of_mem_frequencyAlgebra ?_
  set A : ℝ → L →ₗ[ℂ] L := fun t => Complex.exp (((-(ε * t) : ℝ) : ℂ) * Complex.I)
    • (V.U (-t)).toLinearEquiv.toLinearMap with hA
  have hentry : ∀ i j, (fun t => ⟪F i, A t (F j)⟫_ℂ) ∈ frequencyAlgebra := fun i j =>
    inner_mem_frequencyAlgebra A (s := N)
      (fun v hv => by
        have e : (fun t => ⟪v, A t v⟫_ℂ) = fun t =>
            Complex.exp (((-(ε * t) : ℝ) : ℂ) * Complex.I) * ⟪v, V.U (-t) v⟫_ℂ :=
          funext fun t => inner_smul_right _ _ _
        rw [e]
        exact (hN v hv).mem_frequencyAlgebra) (hFN i) (hFN j)
  have e : charFun (μ.map fun x => E - x)
      = (fun t => Complex.exp ((((E + n * ε) * t : ℝ) : ℂ) * Complex.I))
        * fun t => (Matrix.of fun i j => ⟪F i, A t (F j)⟫_ℂ).det := by
    rw [hchar]
    funext t
    have h1 : (Matrix.of fun i j => ⟪F i, A t (F j)⟫_ℂ)
        = Complex.exp (((-(ε * t) : ℝ) : ℂ) * Complex.I)
          • Matrix.of fun i j => ⟪F i, V.U (-t) (F j)⟫_ℂ := by
      ext i j
      exact inner_smul_right _ _ _
    rw [Pi.mul_apply, h1, Matrix.det_smul, Fintype.card_fin, inner_kerState_secondQuant,
      ← mul_assoc, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e]
  exact mul_mem (isNonnegativeFrequency_exp hnE).mem_frequencyAlgebra
    (det_mem_subalgebra _ (fun i j t => ⟪F i, A t (F j)⟫_ℂ) hentry)

end PhysicsMath.QuantumFieldTheory.FermionicFock
