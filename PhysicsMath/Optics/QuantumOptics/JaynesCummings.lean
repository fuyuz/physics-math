module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.QuantumMechanics.Unbounded.DiagonalEvolution

/-!
# A two-level atom and one mode: the model of Jaynes and Cummings

`H = ħω a†a + (ħω₀/2) σ_z + ħg (a σ₊ + a† σ₋)`. The interaction only exchanges an excitation
between the atom and the field, so `H` splits into the state `|g, 0⟩` and the two-dimensional
blocks spanned by `|e, n⟩` and `|g, n+1⟩`. The eigenvectors of the blocks, the dressed states, are
a Hilbert basis, so `H` is a diagonal operator and self-adjoint.

## Physical input
The description of the system: a Hilbert space with a Hilbert basis `b` of the bare states
`|g, n⟩` and `|e, n⟩` (atom in the ground or excited state, `n` photons), the frequencies `ω` of
the mode and `ω₀` of the atom, the coupling `g` and `ħ > 0`. The interaction is already in the
rotating wave approximation, which is not derived here. No new postulate.

## Main definitions
- `JaynesCummings`: the parameters
- `detuning` `Δ = ω₀ - ω`, `rabiFrequency` `Ωₙ = √(Δ² + 4g²(n+1))`, `mixingAngle`
- `dressedBasis J b`, `dressedEnergy J`, `jcHamiltonian J b`

## Main results
- `jcHamiltonian_excited`, `jcHamiltonian_ground_succ`, `jcHamiltonian_ground_zero`: the
  operator on the bare states is the Hamiltonian above
- `isEigenvalue_jcHamiltonian_iff`: the energies are `ħω(n + 1/2) ± ħΩₙ/2` and `-ħω₀/2`

## References
- E. T. Jaynes, F. W. Cummings, *Comparison of quantum and semiclassical radiation theories with
  application to the beam maser*, Proc. IEEE 51, 89 (1963)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Optics.QuantumOptics

open QuantumMechanics.Unbounded

/-- The two levels of the atom. -/
inductive AtomLevel
  /-- The ground state. -/
  | ground
  /-- The excited state. -/
  | excited
  deriving DecidableEq

/-- The parameters of the model of Jaynes and Cummings. -/
structure JaynesCummings where
  /-- The reduced Planck constant. -/
  hbar : ℝ
  /-- The frequency of the mode. -/
  freq : ℝ
  /-- The frequency of the atomic transition. -/
  atomFreq : ℝ
  /-- The coupling of atom and mode (a frequency). -/
  coupling : ℝ
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < hbar

variable (J : JaynesCummings)

/-- The detuning `Δ = ω₀ - ω`. -/
def detuning : ℝ := J.atomFreq - J.freq

/-- The Rabi frequency `Ωₙ = √(Δ² + 4g²(n+1))` of the block with `n + 1` excitations. -/
noncomputable def rabiFrequency (n : ℕ) : ℝ :=
  Real.sqrt (detuning J ^ 2 + 4 * J.coupling ^ 2 * (n + 1))

/-- The mixing angle `θₙ`, with `cos 2θₙ = Δ/Ωₙ` and `sin 2θₙ = 2g√(n+1)/Ωₙ`. -/
noncomputable def mixingAngle (n : ℕ) : ℝ :=
  Complex.arg (⟨detuning J / 2, J.coupling * Real.sqrt (n + 1)⟩ : ℂ) / 2

private theorem norm_block (n : ℕ) :
    ‖(⟨detuning J / 2, J.coupling * Real.sqrt (n + 1)⟩ : ℂ)‖ = rabiFrequency J n / 2 := by
  have h : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have h4 : detuning J ^ 2 + 4 * J.coupling ^ 2 * (n + 1)
      = 2 ^ 2 * ((detuning J / 2) ^ 2 + (J.coupling * Real.sqrt (n + 1)) ^ 2) := by
    linear_combination (-4 * J.coupling ^ 2) * h
  rw [Complex.norm_eq_sqrt_sq_add_sq, rabiFrequency, h4, Real.sqrt_mul (sq_nonneg 2),
    Real.sqrt_sq zero_le_two, mul_div_cancel_left₀ _ two_ne_zero]

/-- `(Ωₙ/2) cos 2θₙ = Δ/2`. -/
theorem rabiFrequency_mul_cos (n : ℕ) :
    rabiFrequency J n / 2 * Real.cos (2 * mixingAngle J n) = detuning J / 2 := by
  rw [← norm_block, mixingAngle, mul_div_cancel₀ _ two_ne_zero]
  exact Complex.norm_mul_cos_arg _

/-- `(Ωₙ/2) sin 2θₙ = g √(n+1)`. -/
theorem rabiFrequency_mul_sin (n : ℕ) :
    rabiFrequency J n / 2 * Real.sin (2 * mixingAngle J n)
      = J.coupling * Real.sqrt (n + 1) := by
  rw [← norm_block, mixingAngle, mul_div_cancel₀ _ two_ne_zero]
  exact Complex.norm_mul_sin_arg _

/-- The labels of the dressed states: `none` for `|g, 0⟩`, and `some (n, ±)` for the two states of
the block of `|e, n⟩` and `|g, n+1⟩`. -/
abbrev DressedLabel := Option (ℕ × Bool)

/-- The energies `-ħω₀/2` and `ħω(n + 1/2) ± ħΩₙ/2`. -/
noncomputable def dressedEnergy : DressedLabel → ℝ
  | none => -(J.hbar * J.atomFreq / 2)
  | some (n, true) => J.hbar * J.freq * (n + 1 / 2) + J.hbar * rabiFrequency J n / 2
  | some (n, false) => J.hbar * J.freq * (n + 1 / 2) - J.hbar * rabiFrequency J n / 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (b : HilbertBasis (AtomLevel × ℕ) ℂ H)

/-- The dressed states. -/
noncomputable def dressedState : DressedLabel → H
  | none => b (.ground, 0)
  | some (n, true) => (Real.cos (mixingAngle J n) : ℂ) • b (.excited, n)
      + (Real.sin (mixingAngle J n) : ℂ) • b (.ground, n + 1)
  | some (n, false) => -(Real.sin (mixingAngle J n) : ℂ) • b (.excited, n)
      + (Real.cos (mixingAngle J n) : ℂ) • b (.ground, n + 1)

private theorem cos_sq_add_sin_sq (θ : ℝ) :
    (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  rw [sq, sq] at h
  exact_mod_cast h

/-- The dressed states are orthonormal. -/
theorem orthonormal_dressedState : Orthonormal ℂ (dressedState J b) := by
  rw [orthonormal_iff_ite]
  have hb : ∀ p q, ⟪b p, b q⟫_ℂ = if p = q then 1 else 0 :=
    fun p q => orthonormal_iff_ite.mp b.orthonormal p q
  intro i j
  rcases i with _ | ⟨n, s⟩ <;> rcases j with _ | ⟨m, r⟩
  · simp only [dressedState, hb, ↓reduceIte]
  · cases r <;>
      simp [dressedState, hb, inner_add_right, inner_smul_right, inner_neg_right]
  · cases s <;>
      simp [dressedState, hb, inner_add_left, inner_smul_left, inner_neg_left]
  · rcases eq_or_ne n m with rfl | h
    · have h1 := cos_sq_add_sin_sq (mixingAngle J n)
      cases s <;> cases r <;>
        simp only [dressedState, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, hb, map_neg, Complex.conj_ofReal, Prod.mk.injEq, reduceCtorEq,
          false_and, true_and, Option.some.injEq, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, mul_zero, mul_one, add_zero, zero_add]
      · linear_combination h1
      · ring
      · ring
      · linear_combination h1
    · cases s <;> cases r <;>
        simp [dressedState, hb, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, inner_neg_left, inner_neg_right, h]

/-- The bare state `|e, n⟩` as a combination of dressed states. -/
theorem basis_excited_eq (n : ℕ) :
    b (.excited, n) = (Real.cos (mixingAngle J n) : ℂ) • dressedState J b (some (n, true))
      - (Real.sin (mixingAngle J n) : ℂ) • dressedState J b (some (n, false)) := by
  have h := cos_sq_add_sin_sq (mixingAngle J n)
  simp only [dressedState]
  generalize (Real.cos (mixingAngle J n) : ℂ) = c at h ⊢
  generalize (Real.sin (mixingAngle J n) : ℂ) = s at h ⊢
  match_scalars
  · linear_combination -h
  · ring

/-- The bare state `|g, n+1⟩` as a combination of dressed states. -/
theorem basis_ground_succ_eq (n : ℕ) :
    b (.ground, n + 1) = (Real.sin (mixingAngle J n) : ℂ) • dressedState J b (some (n, true))
      + (Real.cos (mixingAngle J n) : ℂ) • dressedState J b (some (n, false)) := by
  have h := cos_sq_add_sin_sq (mixingAngle J n)
  simp only [dressedState]
  generalize (Real.cos (mixingAngle J n) : ℂ) = c at h ⊢
  generalize (Real.sin (mixingAngle J n) : ℂ) = s at h ⊢
  match_scalars
  · linear_combination -h
  · ring

private theorem span_dressedState :
    ⊤ ≤ (Submodule.span ℂ (Set.range (dressedState J b))).topologicalClosure := by
  rw [← b.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  have hmem : ∀ i, dressedState J b i ∈ Submodule.span ℂ (Set.range (dressedState J b)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  rintro _ ⟨⟨level, n⟩, rfl⟩
  cases level with
  | ground =>
    cases n with
    | zero => exact hmem none
    | succ n =>
      rw [SetLike.mem_coe, basis_ground_succ_eq J b]
      exact add_mem (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
  | excited =>
    rw [SetLike.mem_coe, basis_excited_eq J b]
    exact sub_mem (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))

variable [CompleteSpace H]

/-- **The dressed states are a Hilbert basis.** -/
noncomputable def dressedBasis : HilbertBasis DressedLabel ℂ H :=
  HilbertBasis.mk (orthonormal_dressedState J b) (by exact span_dressedState J b)

/-- The vectors of `dressedBasis` are the dressed states. -/
theorem dressedBasis_apply (i : DressedLabel) : dressedBasis J b i = dressedState J b i :=
  congrFun (HilbertBasis.coe_mk (orthonormal_dressedState J b) _) i

/-- **The Hamiltonian** of Jaynes and Cummings, a self-adjoint operator. -/
noncomputable def jcHamiltonian : UnboundedObservable H :=
  diagonal (dressedBasis J b) (dressedEnergy J)

/-- A dressed state is in the domain, and `H` multiplies it by its energy. -/
theorem jcHamiltonian_dressedState (i : DressedLabel) :
    ∃ h : dressedState J b i ∈ (jcHamiltonian J b).1.domain,
      (jcHamiltonian J b).1 ⟨dressedState J b i, h⟩
        = (dressedEnergy J i : ℂ) • dressedState J b i := by
  rw [← dressedBasis_apply J b]
  exact ⟨basis_mem_domain _ _ i, diagonal_apply_basis _ _ i⟩

private theorem apply_combination (n : ℕ) (x y : ℂ) {f : H}
    (hf : f = x • dressedState J b (some (n, true)) + y • dressedState J b (some (n, false))) :
    ∃ h : f ∈ (jcHamiltonian J b).1.domain, (jcHamiltonian J b).1 ⟨f, h⟩
      = x • (dressedEnergy J (some (n, true)) : ℂ) • dressedState J b (some (n, true))
        + y • (dressedEnergy J (some (n, false)) : ℂ) • dressedState J b (some (n, false)) := by
  obtain ⟨h1, e1⟩ := jcHamiltonian_dressedState J b (some (n, true))
  obtain ⟨h2, e2⟩ := jcHamiltonian_dressedState J b (some (n, false))
  subst hf
  refine ⟨add_mem (Submodule.smul_mem _ x h1) (Submodule.smul_mem _ y h2), ?_⟩
  have h := (jcHamiltonian J b).1.map_add (x • ⟨_, h1⟩) (y • ⟨_, h2⟩)
  rw [LinearPMap.map_smul, LinearPMap.map_smul, e1, e2] at h
  exact h

private theorem block_identities (n : ℕ) :
    (rabiFrequency J n : ℂ) * ((Real.cos (mixingAngle J n) : ℂ) * Real.cos (mixingAngle J n)
        - (Real.sin (mixingAngle J n) : ℂ) * Real.sin (mixingAngle J n)) = detuning J
      ∧ (rabiFrequency J n : ℂ) * ((Real.cos (mixingAngle J n) : ℂ)
          * Real.sin (mixingAngle J n)) = J.coupling * Real.sqrt (n + 1) := by
  have h1 := rabiFrequency_mul_cos J n
  have h2 := rabiFrequency_mul_sin J n
  rw [Real.cos_two_mul'] at h1
  rw [Real.sin_two_mul] at h2
  have h1' : rabiFrequency J n * (Real.cos (mixingAngle J n) * Real.cos (mixingAngle J n)
      - Real.sin (mixingAngle J n) * Real.sin (mixingAngle J n)) = detuning J := by
    linear_combination 2 * h1
  have h2' : rabiFrequency J n * (Real.cos (mixingAngle J n) * Real.sin (mixingAngle J n))
      = J.coupling * Real.sqrt (n + 1) := by
    linear_combination h2
  exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

/-- **On `|e, n⟩`**: `H |e,n⟩ = (ħωn + ħω₀/2) |e,n⟩ + ħg√(n+1) |g,n+1⟩`. -/
theorem jcHamiltonian_excited (n : ℕ) :
    ∃ h : b (.excited, n) ∈ (jcHamiltonian J b).1.domain,
      (jcHamiltonian J b).1 ⟨b (.excited, n), h⟩
        = ((J.hbar * J.freq * n + J.hbar * J.atomFreq / 2 : ℝ) : ℂ) • b (.excited, n)
          + ((J.hbar * J.coupling * Real.sqrt (n + 1) : ℝ) : ℂ) • b (.ground, n + 1) := by
  have hb : b (.excited, n)
      = (Real.cos (mixingAngle J n) : ℂ) • dressedState J b (some (n, true))
        + (-(Real.sin (mixingAngle J n) : ℂ)) • dressedState J b (some (n, false)) := by
    rw [neg_smul, ← sub_eq_add_neg]
    exact basis_excited_eq J b n
  obtain ⟨h, e⟩ := apply_combination J b n _ _ hb
  refine ⟨h, e.trans ?_⟩
  obtain ⟨k1, k2⟩ := block_identities J n
  have h1 := cos_sq_add_sin_sq (mixingAngle J n)
  have hd : (detuning J : ℂ) = J.atomFreq - J.freq := by
    rw [detuning, Complex.ofReal_sub]
  simp only [dressedState, dressedEnergy]
  push_cast only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  generalize (Real.cos (mixingAngle J n) : ℂ) = c at h1 k1 k2 ⊢
  generalize (Real.sin (mixingAngle J n) : ℂ) = s at h1 k1 k2 ⊢
  match_scalars
  · linear_combination (J.hbar * J.freq * (n + 1 / 2) : ℂ) * h1 + (J.hbar / 2 : ℂ) * k1
      + (J.hbar / 2 : ℂ) * hd
  · linear_combination (J.hbar : ℂ) * k2

/-- **On `|g, n+1⟩`**: `H |g,n+1⟩ = (ħω(n+1) - ħω₀/2) |g,n+1⟩ + ħg√(n+1) |e,n⟩`. -/
theorem jcHamiltonian_ground_succ (n : ℕ) :
    ∃ h : b (.ground, n + 1) ∈ (jcHamiltonian J b).1.domain,
      (jcHamiltonian J b).1 ⟨b (.ground, n + 1), h⟩
        = ((J.hbar * J.freq * (n + 1) - J.hbar * J.atomFreq / 2 : ℝ) : ℂ) • b (.ground, n + 1)
          + ((J.hbar * J.coupling * Real.sqrt (n + 1) : ℝ) : ℂ) • b (.excited, n) := by
  obtain ⟨h, e⟩ := apply_combination J b n _ _ (basis_ground_succ_eq J b n)
  refine ⟨h, e.trans ?_⟩
  obtain ⟨k1, k2⟩ := block_identities J n
  have h1 := cos_sq_add_sin_sq (mixingAngle J n)
  have hd : (detuning J : ℂ) = J.atomFreq - J.freq := by
    rw [detuning, Complex.ofReal_sub]
  simp only [dressedState, dressedEnergy]
  push_cast only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one]
  generalize (Real.cos (mixingAngle J n) : ℂ) = c at h1 k1 k2 ⊢
  generalize (Real.sin (mixingAngle J n) : ℂ) = s at h1 k1 k2 ⊢
  match_scalars
  · linear_combination (J.hbar : ℂ) * k2
  · linear_combination (J.hbar * J.freq * (n + 1 / 2) : ℂ) * h1 - (J.hbar / 2 : ℂ) * k1
      - (J.hbar / 2 : ℂ) * hd

/-- **On `|g, 0⟩`**: no photon and the atom in the ground state, `H = -ħω₀/2`. -/
theorem jcHamiltonian_ground_zero :
    ∃ h : b (.ground, 0) ∈ (jcHamiltonian J b).1.domain,
      (jcHamiltonian J b).1 ⟨b (.ground, 0), h⟩
        = ((-(J.hbar * J.atomFreq / 2) : ℝ) : ℂ) • b (.ground, 0) :=
  jcHamiltonian_dressedState J b none

/-- **The spectrum of eigenvalues**: `-ħω₀/2` and `ħω(n + 1/2) ± ħΩₙ/2`. -/
theorem isEigenvalue_jcHamiltonian_iff (μ : ℂ) :
    IsEigenvalue (jcHamiltonian J b).1 μ
      ↔ μ = ((-(J.hbar * J.atomFreq / 2) : ℝ) : ℂ)
        ∨ ∃ n : ℕ,
          μ = ((J.hbar * J.freq * (n + 1 / 2) + J.hbar * rabiFrequency J n / 2 : ℝ) : ℂ)
          ∨ μ = ((J.hbar * J.freq * (n + 1 / 2) - J.hbar * rabiFrequency J n / 2 : ℝ) : ℂ) := by
  refine (isEigenvalue_diagonal_iff _ _ μ).trans ⟨?_, ?_⟩
  · rintro ⟨_ | ⟨n, _ | _⟩, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, Or.inr h⟩
    · exact Or.inr ⟨n, Or.inl h⟩
  · rintro (h | ⟨n, h | h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some (n, true), h⟩
    · exact ⟨some (n, false), h⟩

end PhysicsMath.Optics.QuantumOptics
