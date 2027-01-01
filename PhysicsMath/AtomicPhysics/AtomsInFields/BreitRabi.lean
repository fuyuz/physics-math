module

public import PhysicsMath.AtomicPhysics.Transitions.Multiplets
public import PhysicsMath.QuantumMechanics.AngularMomentum.Addition

/-!
# The formula of Breit and Rabi

An electron spin `S = 1/2` and a nuclear spin `I = n/2 ≥ 1/2` with the hyperfine coupling in a
magnetic field along `z`:

`H = A I·S/ħ² + b S₃/ħ`.

All its eigenvalues are found exactly: `AI/2 ± b/2` for the two states with `m = ±(I + 1/2)`, and
for each `m = -(I - 1/2), …, I - 1/2` the two levels

`-A/4 ± (A(I + 1/2)/2) √(1 + 4mx/(2I+1) + x²)`,   `x = b / (A(I + 1/2))`.

## Physical assumptions
`H` is the description of the system, an input: the coupling constants `A` (hyperfine) and `b` (the
magnetic moment of the electron times the field) are given. The magnetic moment of the nucleus is
neglected.

## Main definitions
- `breitRabiHamiltonian S I A b`
- `breitRabiLevel A b n m s`: the level `-A/4 + s (A(I+1/2)/2) √(…)`, `s = ±1`

## Main results
- `hasEigenvalue_breitRabi_iff`: **the formula of Breit and Rabi**: these are the eigenvalues, and
  there are no others
- `hasEigenvalue_breitRabi_zero_field_iff`: without field there are two levels, `AI/2` and
  `-A(I+1)/2`, at the distance `A(I + 1/2)` (for hydrogen triplet and singlet, at the distance `A`)
- `tendsto_breitRabiLevel_add`, `tendsto_breitRabiLevel_sub`: in a strong field the levels are
  `± b/2 ± Am/2 - A/4`, those of the electron spin
- `hasEigenvalue_breitRabi_spinRep_iff`: the same for the representations `spinRep`, so that the
  assumptions can be met

## Not covered
The multiplicities of the levels, the magnetic moment of the nucleus and electron spins other than
`1/2`.

## References
- G. Breit, I. I. Rabi, *Measurement of Nuclear Spin*, Phys. Rev. **38**, 2082 (1931)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct Topology
open Filter

namespace PhysicsMath.AtomicPhysics.AtomsInFields

open QuantumMechanics.AngularMomentum QuantumMechanics.Composite Transitions

/-- The level `-A/4 + s (A(I + 1/2)/2) √(1 + 4mx/(2I+1) + x²)` with `x = b/(A(I+1/2))`, `I = n/2`;
`s = 1` or `s = -1`. -/
noncomputable def breitRabiLevel (A b : ℝ) (n : ℕ) (m s : ℝ) : ℝ :=
  -A / 4 + s * (A * ((n : ℝ) / 2 + 1 / 2) / 2)
    * √(1 + 4 * m * (b / (A * ((n : ℝ) / 2 + 1 / 2))) / (2 * ((n : ℝ) / 2) + 1)
      + (b / (A * ((n : ℝ) / 2 + 1 / 2))) ^ 2)

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable {ħ : ℝ} (S : Triple ħ H₁) (I : Triple ħ H₂)

/-- **The Hamiltonian** `H = A I·S/ħ² + b S₃/ħ` of an electron spin `S` and a nuclear spin `I` with
hyperfine coupling in a magnetic field. -/
noncomputable def breitRabiHamiltonian (A b : ℝ) : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ :=
  ((A / ħ ^ 2 : ℝ) : ℂ) • S.coupling I + ((b / ħ : ℝ) : ℂ) • (S.J 2).rTensor H₂

variable {S I}

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- `I·S = I₃S₃ + (S₊I₋ + S₋I₊)/2` on a product vector. -/
private theorem coupling_tmul (x : H₁) (y : H₂) :
    S.coupling I (x ⊗ₜ[ℂ] y) = S.J 2 x ⊗ₜ[ℂ] I.J 2 y
      + (2⁻¹ : ℂ) • (S.raise x ⊗ₜ[ℂ] I.lower y + S.lower x ⊗ₜ[ℂ] I.raise y) := by
  have h : S.coupling I (x ⊗ₜ[ℂ] y) = ∑ k, S.J k x ⊗ₜ[ℂ] I.J k y := by
    rw [Triple.coupling, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.rTensor_tmul]
  rw [h, Fin.sum_univ_three, Triple.raise, Triple.lower, Triple.raise, Triple.lower, add_comm]
  congr 1
  simp only [add_apply, sub_apply, smul_apply, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  match_scalars <;> ring

variable {n : ℕ} (M : Multiplet S 1) (N : Multiplet I n) (A b : ℝ)

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- The action of `H` on `|↑⟩ ⊗ |I, I - k⟩`. -/
private theorem hamiltonian_up {k : ℕ} (hk : k ≤ n) :
    breitRabiHamiltonian S I A b (M.vec 0 ⊗ₜ[ℂ] N.vec k)
      = ((A / 2 * (n / 2 - k) + b / 2 : ℝ) : ℂ) • (M.vec 0 ⊗ₜ[ℂ] N.vec k)
        + ((A / 2 * ladderCoeff (n / 2) (n / 2 - k) : ℝ) : ℂ)
          • (M.vec 1 ⊗ₜ[ℂ] N.vec (k - 1)) := by
  have hħ := S.hbar_ne_zero
  have h3 : S.J 2 (M.vec 0) = ((ħ / 2 : ℝ) : ℂ) • M.vec 0 := by
    rw [M.third 0 zero_le_one]
    congr 2
    push_cast; ring
  have hr : S.raise (M.vec 0) = 0 := by
    rw [M.raise 0 zero_le_one, Nat.cast_zero, sub_zero, ladderCoeff_self, mul_zero,
      Complex.ofReal_zero, zero_smul]
  have hl : S.lower (M.vec 0) = (ħ : ℂ) • M.vec 1 := by
    have e : ladderCoeff (((1 : ℕ) : ℝ) / 2) (((1 : ℕ) : ℝ) / 2 - (0 : ℕ) - 1) = 1 := by
      rw [ladderCoeff, ← Real.sqrt_one]
      congr 1
      norm_num
    rw [M.lower 0 zero_le_one, e, mul_one]
  rw [breitRabiHamiltonian, add_apply, smul_apply, smul_apply, coupling_tmul,
    ContinuousLinearMap.rTensor_tmul, h3, hr, hl, N.third k hk, N.raise k hk]
  simp only [TensorProduct.zero_tmul, zero_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, smul_add]
  match_scalars
  · field_simp
  · field_simp

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- The action of `H` on `|↓⟩ ⊗ |I, I - k⟩`. -/
private theorem hamiltonian_down {k : ℕ} (hk : k ≤ n) :
    breitRabiHamiltonian S I A b (M.vec 1 ⊗ₜ[ℂ] N.vec k)
      = ((-(A / 2) * (n / 2 - k) - b / 2 : ℝ) : ℂ) • (M.vec 1 ⊗ₜ[ℂ] N.vec k)
        + ((A / 2 * ladderCoeff (n / 2) (n / 2 - k - 1) : ℝ) : ℂ)
          • (M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1)) := by
  have hħ := S.hbar_ne_zero
  have h3 : S.J 2 (M.vec 1) = ((-(ħ / 2) : ℝ) : ℂ) • M.vec 1 := by
    rw [M.third 1 le_rfl]
    congr 2
    push_cast; ring
  have hr : S.raise (M.vec 1) = (ħ : ℂ) • M.vec 0 := by
    have e : ladderCoeff (((1 : ℕ) : ℝ) / 2) (((1 : ℕ) : ℝ) / 2 - (1 : ℕ)) = 1 := by
      rw [ladderCoeff, ← Real.sqrt_one]
      congr 1
      norm_num
    rw [M.raise 1 le_rfl, e, mul_one]
  have hl : S.lower (M.vec 1) = 0 := by
    have e : (((1 : ℕ) : ℝ) / 2 - (1 : ℕ) - 1) = -(((1 : ℕ) : ℝ) / 2) - 1 := by norm_num
    rw [M.lower 1 le_rfl, e, ladderCoeff_neg_sub_one, mul_zero, Complex.ofReal_zero, zero_smul]
  rw [breitRabiHamiltonian, add_apply, smul_apply, smul_apply, coupling_tmul,
    ContinuousLinearMap.rTensor_tmul, h3, hr, hl, N.third k hk, N.lower k hk]
  simp only [TensorProduct.zero_tmul, add_zero, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, smul_add]
  match_scalars
  · field_simp
    ring
  · field_simp

/-- The square of `level + A/4` is `(Am + b)²/4 + (A²/4) ((I + 1/2)² - m²)`. -/
private theorem breitRabiLevel_sq {m s : ℝ} (hA : A ≠ 0) (hs : s ^ 2 = 1)
    (hm : m ^ 2 ≤ ((n : ℝ) / 2 + 1 / 2) ^ 2) :
    (breitRabiLevel A b n m s + A / 4) ^ 2
      = (A * m + b) ^ 2 / 4 + A ^ 2 / 4 * (((n : ℝ) / 2 + 1 / 2) ^ 2 - m ^ 2) := by
  set J := (n : ℝ) / 2 + 1 / 2 with hJ
  have hJ0 : 0 < J := by positivity
  set x := b / (A * J) with hx
  have h2 : 2 * ((n : ℝ) / 2) + 1 = 2 * J := by rw [hJ]; ring
  have hb : b = x * (A * J) := by rw [hx, div_mul_cancel₀ _ (mul_ne_zero hA hJ0.ne')]
  have hr : 1 + 4 * m * x / (2 * J) + x ^ 2 = (m / J + x) ^ 2 + (J ^ 2 - m ^ 2) / J ^ 2 := by
    field_simp
    ring
  have h : 0 ≤ 1 + 4 * m * x / (2 * J) + x ^ 2 := by
    rw [hr]
    exact add_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hm) (sq_nonneg _))
  rw [breitRabiLevel, ← hJ, ← hx, h2]
  have e : (-A / 4 + s * (A * J / 2) * √(1 + 4 * m * x / (2 * J) + x ^ 2) + A / 4) ^ 2
      = s ^ 2 * (A * J / 2) ^ 2 * √(1 + 4 * m * x / (2 * J) + x ^ 2) ^ 2 := by ring
  rw [e, hs, one_mul, Real.sq_sqrt h, hb]
  field_simp
  ring

/-- The values of `m` of the two-dimensional blocks. -/
private theorem blockM_sq_le {k : ℕ} (hk : k < n) :
    (((n : ℝ) - 1) / 2 - k) ^ 2 ≤ ((n : ℝ) / 2 + 1 / 2) ^ 2 := by
  have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

/-- `(I + 1/2)² - m² = c²` for the coefficient `c` of the block. -/
private theorem ladderCoeff_block_sq {k : ℕ} (hk : k < n) :
    ladderCoeff (n / 2) (n / 2 - k - 1) ^ 2
      = ((n : ℝ) / 2 + 1 / 2) ^ 2 - (((n : ℝ) - 1) / 2 - k) ^ 2 := by
  have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e : (n : ℝ) / 2 * (n / 2 + 1) - (n / 2 - k - 1) * (n / 2 - k - 1 + 1)
      = ((n : ℝ) / 2 + 1 / 2) ^ 2 - (((n : ℝ) - 1) / 2 - k) ^ 2 := by ring
  rw [ladderCoeff, Real.sq_sqrt, e]
  rw [e]
  exact sub_nonneg.mpr (blockM_sq_le hk)

/-- The eigenvalues of the formula of Breit and Rabi. -/
private def IsBreitRabiValue (A b : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  E = A * (n / 2) / 2 + b / 2 ∨ E = A * (n / 2) / 2 - b / 2 ∨
    ∃ k < n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ E = breitRabiLevel A b n (((n : ℝ) - 1) / 2 - k) s

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
private theorem tmul_ne_zero {a k : ℕ} (ha : a ≤ 1) (hk : k ≤ n) :
    M.vec a ⊗ₜ[ℂ] N.vec k ≠ 0 := by
  rw [← norm_ne_zero_iff, TensorProduct.norm_tmul, M.norm_vec a ha, N.norm_vec k hk, mul_one]
  exact one_ne_zero

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- The two states of a block are orthogonal unit vectors. -/
private theorem inner_block {k : ℕ} (hk : k < n) :
    ⟪M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1), M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1)⟫_ℂ = 1 ∧
      ⟪M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1), M.vec 1 ⊗ₜ[ℂ] N.vec k⟫_ℂ = 0 := by
  have h01 : ⟪M.vec 0, M.vec 1⟫_ℂ = 0 :=
    M.orthonormal.2 (i := 0) (j := 1) (by decide)
  rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, h01, zero_mul,
    inner_self_eq_one_of_norm_eq_one (M.norm_vec 0 zero_le_one),
    inner_self_eq_one_of_norm_eq_one (N.norm_vec (k + 1) hk), mul_one]
  exact ⟨rfl, rfl⟩

section block

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : V →ₗ[ℂ] V} {u d : V} {a b c E E' : ℂ}

/-- An eigenvector in a two-dimensional block: `c u + (E - a) d`, for a root `E` of the
characteristic polynomial `(E - a)(E - b) = c²`. -/
private theorem apply_block_eigenvector (hu : T u = a • u + c • d) (hd : T d = b • d + c • u)
    (hE : (E - a) * (E - b) = c ^ 2) :
    T (c • u + (E - a) • d) = E • (c • u + (E - a) • d) := by
  simp only [map_add, map_smul, hu, hd]
  match_scalars
  · ring
  · linear_combination -hE

/-- Two such eigenvectors with different eigenvalues span the block. -/
private theorem block_le_of_mem {W : Submodule ℂ V} (hc : c ≠ 0) (hE : E - E' ≠ 0)
    (h : c • u + (E - a) • d ∈ W) (h' : c • u + (E' - a) • d ∈ W) : u ∈ W ∧ d ∈ W := by
  have hdW : d ∈ W := by
    have h1 : (c • u + (E - a) • d) - (c • u + (E' - a) • d) = (E - E') • d := by module
    have h2 := W.sub_mem h h'
    rw [h1] at h2
    exact (W.smul_mem_iff hE).mp h2
  refine ⟨?_, hdW⟩
  have h1 : c • u = (c • u + (E - a) • d) - (E - a) • d := by module
  have h2 := W.sub_mem h (W.smul_mem (E - a) hdW)
  rw [← h1] at h2
  exact (W.smul_mem_iff hc).mp h2

end block

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
/-- Every value of the formula has an eigenvector, and these eigenvectors span the space. -/
private theorem exists_eigenvectors (hA : A ≠ 0) (hM : M.space = ⊤) (hN : N.space = ⊤) :
    (∀ E, IsBreitRabiValue A b n E →
        ∃ v ≠ 0, breitRabiHamiltonian S I A b v = (E : ℂ) • v) ∧
      Submodule.span ℂ {v | ∃ E, IsBreitRabiValue A b n E ∧
        breitRabiHamiltonian S I A b v = (E : ℂ) • v} = ⊤ := by
  set Ham := breitRabiHamiltonian S I A b with hHam
  set W := Submodule.span ℂ {v | ∃ E, IsBreitRabiValue A b n E ∧ Ham v = (E : ℂ) • v} with hW
  have mem : ∀ v E, IsBreitRabiValue A b n E → Ham v = (E : ℂ) • v → v ∈ W := fun v E h1 h2 =>
    Submodule.subset_span ⟨E, h1, h2⟩
  have htop : Ham (M.vec 0 ⊗ₜ[ℂ] N.vec 0)
      = ((A * (n / 2) / 2 + b / 2 : ℝ) : ℂ) • (M.vec 0 ⊗ₜ[ℂ] N.vec 0) := by
    rw [hHam, hamiltonian_up M N A b (Nat.zero_le n), Nat.cast_zero, sub_zero, ladderCoeff_self,
      mul_zero, Complex.ofReal_zero, zero_smul, add_zero]
    congr 2
    ring
  have hbot : Ham (M.vec 1 ⊗ₜ[ℂ] N.vec n)
      = ((A * (n / 2) / 2 - b / 2 : ℝ) : ℂ) • (M.vec 1 ⊗ₜ[ℂ] N.vec n) := by
    have e : (n : ℝ) / 2 - n - 1 = -((n : ℝ) / 2) - 1 := by ring
    rw [hHam, hamiltonian_down M N A b le_rfl, e, ladderCoeff_neg_sub_one, mul_zero,
      Complex.ofReal_zero, zero_smul, add_zero]
    congr 2
    ring
  -- the two-dimensional blocks
  have block : ∀ k < n,
      (∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ v ≠ 0, Ham v
        = (breitRabiLevel A b n (((n : ℝ) - 1) / 2 - k) s : ℂ) • v) ∧
      M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1) ∈ W ∧ M.vec 1 ⊗ₜ[ℂ] N.vec k ∈ W := by
    intro k hk
    set m := ((n : ℝ) - 1) / 2 - k with hm
    set c := ladderCoeff (n / 2) (n / 2 - k - 1) with hc
    set u := M.vec 0 ⊗ₜ[ℂ] N.vec (k + 1) with hu
    set d := M.vec 1 ⊗ₜ[ℂ] N.vec k with hd
    set Huu : ℝ := A / 2 * (m - 1 / 2) + b / 2 with hHuu
    set Hdd : ℝ := -(A / 2) * (m + 1 / 2) - b / 2 with hHdd
    have hJm := blockM_sq_le (n := n) hk
    have hcsq := ladderCoeff_block_sq (n := n) hk
    rw [← hm] at hJm
    rw [← hm, ← hc] at hcsq
    have hc0 : c ≠ 0 := by
      have h1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      exact ladderCoeff_ne_zero (by linarith) (by linarith)
    have hHu : Ham u = (Huu : ℂ) • u + ((A / 2 * c : ℝ) : ℂ) • d := by
      have e : (n : ℝ) / 2 - (k + 1 : ℕ) = n / 2 - k - 1 := by push_cast; ring
      rw [hHam, hu, hamiltonian_up M N A b (k := k + 1) hk, Nat.add_sub_cancel, e, ← hc,
        ← hu, ← hd]
      congr 3
      rw [hHuu, hm]; ring
    have hHd : Ham d = (Hdd : ℂ) • d + ((A / 2 * c : ℝ) : ℂ) • u := by
      rw [hHam, hd, hamiltonian_down M N A b hk.le, ← hc, ← hu, ← hd]
      congr 3
      rw [hHdd, hm]; ring
    set v : ℝ → H₁ ⊗[ℂ] H₂ := fun E =>
      ((A / 2 * c : ℝ) : ℂ) • u + ((E : ℂ) - Huu) • d with hv
    have hAc : ((A / 2 * c : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero hA two_ne_zero) hc0)
    have hv0 : ∀ E, v E ≠ 0 := by
      intro E h0
      have h1 := congrArg (fun w => ⟪u, w⟫_ℂ) h0
      have h2 := inner_block M N hk
      rw [← hu, ← hd] at h2
      simp only [hv, inner_add_right, inner_zero_right] at h1
      have e1 := inner_smul_right (𝕜 := ℂ) u u ((A / 2 * c : ℝ) : ℂ)
      have e2 := inner_smul_right (𝕜 := ℂ) u d ((E : ℂ) - Huu)
      rw [h2.1, mul_one] at e1
      rw [h2.2, mul_zero] at e2
      have h3 := (congrArg₂ (· + ·) e1 e2).symm.trans h1
      rw [add_zero] at h3
      exact hAc h3
    set Ep := breitRabiLevel A b n m 1 with hEp
    set Em := breitRabiLevel A b n m (-1) with hEm
    have hlev : ∀ s : ℝ, (s = 1 ∨ s = -1) → Ham (v (breitRabiLevel A b n m s))
        = (breitRabiLevel A b n m s : ℂ) • v (breitRabiLevel A b n m s) := by
      intro s hs
      have h1 := breitRabiLevel_sq (n := n) A b (s := s) hA
        (by rcases hs with rfl | rfl <;> norm_num) hJm
      have h2 : (breitRabiLevel A b n m s - Huu) * (breitRabiLevel A b n m s - Hdd)
          = (A / 2 * c) ^ 2 := by
        rw [mul_pow, hcsq, hHuu, hHdd]
        linear_combination h1
      exact apply_block_eigenvector (T := Ham.toLinearMap) hHu hHd (by exact_mod_cast h2)
    refine ⟨fun s hs => ⟨_, hv0 _, hlev s hs⟩, ?_⟩
    have hpm : Ep - Em ≠ 0 := by
      intro h0
      have h1 : Ep + A / 4 = 0 := by
        have h2 : Ep + A / 4 = -(Em + A / 4) := by
          rw [hEp, hEm, breitRabiLevel, breitRabiLevel]; ring
        linarith
      have h3 := breitRabiLevel_sq (n := n) A b (s := 1) hA (one_pow 2) hJm
      rw [← hEp, h1, zero_pow two_ne_zero, ← hcsq] at h3
      have h4 : 0 < A ^ 2 / 4 * c ^ 2 := by positivity
      linarith [sq_nonneg (A * m + b)]
    have hvW : ∀ s : ℝ, (s = 1 ∨ s = -1) → v (breitRabiLevel A b n m s) ∈ W := fun s hs =>
      mem _ _ (Or.inr (Or.inr ⟨k, hk, s, hs, rfl⟩)) (hlev s hs)
    have hpm' : (Ep : ℂ) - Em ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr hpm
    exact block_le_of_mem hAc hpm' (hvW 1 (Or.inl rfl)) (hvW (-1) (Or.inr rfl))
  refine ⟨fun E h => ?_, ?_⟩
  · rcases h with rfl | rfl | ⟨k, hk, s, hs, rfl⟩
    · exact ⟨_, tmul_ne_zero M N zero_le_one (Nat.zero_le _), htop⟩
    · exact ⟨_, tmul_ne_zero M N le_rfl le_rfl, hbot⟩
    · exact (block k hk).1 s hs
  have hbasis : ∀ a ≤ 1, ∀ k ≤ n, M.vec a ⊗ₜ[ℂ] N.vec k ∈ W := by
    intro a ha k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · cases k with
      | zero => exact mem _ _ (Or.inl rfl) htop
      | succ k => exact (block k hk).2.1
    · rcases hk.lt_or_eq with h | h
      · exact (block k h).2.2
      · rw [h]
        exact mem _ _ (Or.inr (Or.inl rfl)) hbot
  refine Submodule.eq_top_iff'.mpr fun z => ?_
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => exact W.add_mem hz hw
  | tmul x y =>
    have hx : x ∈ M.space := hM ▸ Submodule.mem_top
    have hy : y ∈ N.space := hN ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hbasis a (Nat.le_of_lt_succ a.2) k (Nat.le_of_lt_succ k.2)
      | zero => rw [TensorProduct.tmul_zero]; exact W.zero_mem
      | add y y' _ _ h h' => rw [TensorProduct.tmul_add]; exact W.add_mem h h'
      | smul c y _ h => rw [TensorProduct.tmul_smul]; exact W.smul_mem _ h
    | zero => rw [TensorProduct.zero_tmul]; exact W.zero_mem
    | add x x' _ _ h h' => rw [TensorProduct.add_tmul]; exact W.add_mem h h'
    | smul c x _ h => rw [← TensorProduct.smul_tmul']; exact W.smul_mem _ h

variable (S I)

/-- The Hamiltonian is self-adjoint. -/
theorem isSelfAdjoint_breitRabiHamiltonian : IsSelfAdjoint (breitRabiHamiltonian S I A b) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint ((r : ℂ)) := fun r => Complex.conj_ofReal r
  refine ((hr _).smul ?_).add ((hr _).smul (onFst (H₂ := H₂) (S.obs 2)).2)
  refine isSelfAdjoint_sum _ fun k _ => ?_
  exact (IsSelfAdjoint.commute_iff (onFst (H₂ := H₂) (S.obs k)).2
    (onSnd (H₁ := H₁) (I.obs k)).2).mp (commute_onFst_onSnd _ _)

variable {S I}

/-- **The formula of Breit and Rabi**: for `A ≠ 0` the eigenvalues of
`A I·S/ħ² + b S₃/ħ` with `S = 1/2` and `I = n/2` are `AI/2 ± b/2` and, for
`m = (n-1)/2 - k`, `k = 0, …, n-1`, the two numbers `breitRabiLevel A b n m (±1)`. There are no
others. -/
theorem hasEigenvalue_breitRabi_iff (hA : A ≠ 0) (hM : M.space = ⊤) (hN : N.space = ⊤) (E : ℂ) :
    Module.End.HasEigenvalue (breitRabiHamiltonian S I A b).toLinearMap E ↔
      E = ((A * (n / 2) / 2 + b / 2 : ℝ) : ℂ) ∨ E = ((A * (n / 2) / 2 - b / 2 : ℝ) : ℂ) ∨
        ∃ k < n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          E = (breitRabiLevel A b n (((n : ℝ) - 1) / 2 - k) s : ℂ) := by
  obtain ⟨hex, hspan⟩ := exists_eigenvectors M N A b hA hM hN
  set Ham := breitRabiHamiltonian S I A b with hHam
  have hval : (∃ r : ℝ, IsBreitRabiValue A b n r ∧ E = (r : ℂ)) ↔
      E = ((A * (n / 2) / 2 + b / 2 : ℝ) : ℂ) ∨ E = ((A * (n / 2) / 2 - b / 2 : ℝ) : ℂ) ∨
        ∃ k < n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          E = (breitRabiLevel A b n (((n : ℝ) - 1) / 2 - k) s : ℂ) := by
    constructor
    · rintro ⟨r, (rfl | rfl | ⟨k, hk, s, hs, rfl⟩), rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨k, hk, s, hs, rfl⟩)]
    · rintro (rfl | rfl | ⟨k, hk, s, hs, rfl⟩)
      exacts [⟨_, Or.inl rfl, rfl⟩, ⟨_, Or.inr (Or.inl rfl), rfl⟩,
        ⟨_, Or.inr (Or.inr ⟨k, hk, s, hs, rfl⟩), rfl⟩]
  rw [← hval]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hHv : Ham v = E • v := Module.End.mem_eigenspace_iff.mp hv.1
    by_contra! hc
    refine hv.2 (inner_self_eq_zero.mp (?_ : ⟪v, v⟫_ℂ = 0))
    have hsym : (Ham : H₁ ⊗[ℂ] H₂ →ₗ[ℂ] H₁ ⊗[ℂ] H₂).IsSymmetric :=
      (isSelfAdjoint_breitRabiHamiltonian S I A b).isSymmetric
    have horth : ∀ w ∈ Submodule.span ℂ {w | ∃ r, IsBreitRabiValue A b n r ∧
        Ham w = (r : ℂ) • w}, ⟪w, v⟫_ℂ = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, hr, hHw⟩ := hw
        have h1 := hsym w v
        simp only [ContinuousLinearMap.coe_coe] at h1
        rw [hHw, hHv] at h1
        have e1 := inner_smul_left (𝕜 := ℂ) w v (r : ℂ)
        have e2 := inner_smul_right (𝕜 := ℂ) w v E
        rw [Complex.conj_ofReal] at e1
        have h3 := e1.symm.trans (h1.trans e2)
        have h2 : ((r : ℂ) - E) * ⟪w, v⟫_ℂ = 0 := by linear_combination h3
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr fun h3 => hc r hr h3.symm)
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact horth v (hspan ▸ Submodule.mem_top)
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨v, hv0, hv⟩ := hex r hr
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩

/-- **Without field there are two levels**: `AI/2` (total spin `I + 1/2`) and `-A(I+1)/2` (total
spin `I - 1/2`), at the distance `A(I + 1/2)`. For hydrogen, `n = 1`, these are the triplet `A/4`
and the singlet `-3A/4`, at the distance `A`. -/
theorem hasEigenvalue_breitRabi_zero_field_iff (hA : A ≠ 0) (hn : 0 < n) (hM : M.space = ⊤)
    (hN : N.space = ⊤) (E : ℂ) :
    Module.End.HasEigenvalue (breitRabiHamiltonian S I A 0).toLinearMap E ↔
      E = ((A * (n / 2) / 2 : ℝ) : ℂ) ∨ E = ((-(A * (n / 2 + 1)) / 2 : ℝ) : ℂ) := by
  rw [hasEigenvalue_breitRabi_iff M N A 0 hA hM hN, zero_div, add_zero, sub_zero]
  have h1 : ∀ m : ℝ, breitRabiLevel A 0 n m 1 = A * (n / 2) / 2 := fun m => by
    rw [breitRabiLevel]; simp; ring
  have h2 : ∀ m : ℝ, breitRabiLevel A 0 n m (-1) = -(A * (n / 2 + 1)) / 2 := fun m => by
    rw [breitRabiLevel]; simp; ring
  constructor
  · rintro (h | h | ⟨k, -, s, (rfl | rfl), h⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inl (by rw [h, h1])
    · exact Or.inr (by rw [h, h2])
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨0, hn, -1, Or.inr rfl, by rw [h, h2]⟩)

/-- `√(y² + K) - y → 0` for `y → ∞`. -/
private theorem tendsto_sqrt_sq_add_sub {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun y : ℝ => √(y ^ 2 + K) - y) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => K / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hK))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [sub_le_iff_le_add, Real.sqrt_le_left (add_nonneg (div_nonneg hK hy.le) hy.le)]
    have e : (K / y + y) ^ 2 = y ^ 2 + (2 * K + (K / y) ^ 2) := by
      field_simp
      ring
    rw [e]
    have := sq_nonneg (K / y)
    linarith

/-- In a strong field the level is `-A/4` plus or minus `(b + Am)/2`, up to a term that tends to
`0`. -/
private theorem tendsto_breitRabiLevel {A : ℝ} (hA : 0 < A) {n : ℕ} {m s : ℝ}
    (hm : m ^ 2 ≤ ((n : ℝ) / 2 + 1 / 2) ^ 2) :
    Tendsto (fun b => breitRabiLevel A b n m s - s * (b / 2)) atTop
      (𝓝 (-A / 4 + s * (A * m / 2))) := by
  set K := A ^ 2 / 4 * (((n : ℝ) / 2 + 1 / 2) ^ 2 - m ^ 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (sub_nonneg.mpr hm)
  have hy : Tendsto (fun b : ℝ => (A * m + b) / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos (tendsto_atTop_add_const_left _ _ tendsto_id)
  have h := (((tendsto_sqrt_sq_add_sub hK0).comp hy).const_mul s).const_add
    (-A / 4 + s * (A * m / 2))
  rw [mul_zero, add_zero] at h
  refine h.congr fun b => ?_
  have hR : breitRabiLevel A b n m 1 + A / 4 = √(((A * m + b) / 2) ^ 2 + K) := by
    have h0 : 0 ≤ breitRabiLevel A b n m 1 + A / 4 := by
      rw [breitRabiLevel, one_mul, neg_div, neg_add_eq_sub, sub_add_cancel]
      exact mul_nonneg (div_nonneg (mul_nonneg hA.le (by positivity)) zero_le_two)
        (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq h0, breitRabiLevel_sq A b hA.ne' (one_pow 2) hm, hK, div_pow]
    congr 2
    ring
  have hL : breitRabiLevel A b n m s = -A / 4 + s * (breitRabiLevel A b n m 1 + A / 4) := by
    rw [breitRabiLevel, breitRabiLevel]; ring
  simp only [Function.comp_apply]
  rw [hL, hR]
  ring

/-- **Strong field, spin up**: `level - b/2 → Am/2 - A/4 = A(m - 1/2)/2`, the energy `b/2 + A m_S
m_I` of an electron with spin up and a nucleus with `m_I = m - 1/2`. -/
theorem tendsto_breitRabiLevel_add {A : ℝ} (hA : 0 < A) {n : ℕ} {m : ℝ}
    (hm : m ^ 2 ≤ ((n : ℝ) / 2 + 1 / 2) ^ 2) :
    Tendsto (fun b => breitRabiLevel A b n m 1 - b / 2) atTop (𝓝 (A * (m - 1 / 2) / 2)) := by
  have h := tendsto_breitRabiLevel (s := 1) hA hm
  simp only [one_mul] at h
  convert h using 2
  ring

/-- **Strong field, spin down**: `level + b/2 → -Am/2 - A/4`, the energy `-b/2 + A m_S m_I` of an
electron with spin down and a nucleus with `m_I = m + 1/2`. -/
theorem tendsto_breitRabiLevel_sub {A : ℝ} (hA : 0 < A) {n : ℕ} {m : ℝ}
    (hm : m ^ 2 ≤ ((n : ℝ) / 2 + 1 / 2) ^ 2) :
    Tendsto (fun b => breitRabiLevel A b n m (-1) + b / 2) atTop
      (𝓝 (-(A * (m + 1 / 2)) / 2)) := by
  have h := tendsto_breitRabiLevel (s := -1) hA hm
  simp only [neg_one_mul, sub_neg_eq_add] at h
  convert h using 2
  ring

/-- **The formula of Breit and Rabi for explicit matrices**: the spin `1/2` and the spin `n/2` of
`spinRep`. -/
theorem hasEigenvalue_breitRabi_spinRep_iff (ħ : ℝ) (hħ : 0 < ħ) (n : ℕ) (A b : ℝ) (hA : A ≠ 0)
    (E : ℂ) :
    Module.End.HasEigenvalue
        (breitRabiHamiltonian (spinRep ħ 1 hħ) (spinRep ħ n hħ) A b).toLinearMap E ↔
      E = ((A * (n / 2) / 2 + b / 2 : ℝ) : ℂ) ∨ E = ((A * (n / 2) / 2 - b / 2 : ℝ) : ℂ) ∨
        ∃ k < n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          E = (breitRabiLevel A b n (((n : ℝ) - 1) / 2 - k) s : ℂ) := by
  obtain ⟨M, hM⟩ := exists_multiplet_spanning_spinRep ħ 1 hħ
  obtain ⟨N, hN⟩ := exists_multiplet_spanning_spinRep ħ n hħ
  exact hasEigenvalue_breitRabi_iff M N A b hA hM hN E

end PhysicsMath.AtomicPhysics.AtomsInFields
