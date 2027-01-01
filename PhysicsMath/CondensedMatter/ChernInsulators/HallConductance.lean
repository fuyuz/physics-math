module

public import PhysicsMath.CondensedMatter.ChernInsulators.TwoBand
public import PhysicsMath.Mathematics.SpectralProjection

/-!
# The quantization of the Hall conductance

Non-interacting electrons in a two-dimensional crystal with the Bloch Hamiltonian `H(k)`, at zero
temperature, with the Fermi energy `μ` in an energy gap. The Hall conductance is given by the Kubo
formula

`σ = (e²/ħ) ∫∫ d²k/(2π)² i ∑_{a filled} ∑_{b empty}`
`  (⟨a|∂₁H|b⟩⟨b|∂₂H|a⟩ - ⟨a|∂₂H|b⟩⟨b|∂₁H|a⟩) / (E_b - E_a)²`.

The integrand is `i` times the Berry curvature of the filled bands, so that
`σ = -(e²/h) C`, where `C` is their Chern number. Hence `σ` is an integer multiple of `e²/h`
(Thouless, Kohmoto, Nightingale, den Nijs).

The sign conventions: `C = (1 / 2πi) ∫∫ tr (P [∂₁P, ∂₂P])`, see `Basic.lean`; many authors use the
real curvature `i F`, whose Chern number is `-C`. If the conductivity is defined by
`j_c = σ_cb E_b`, with the current in the direction `c` and the electric field in the direction `b`,
then `σ` is `σ_yx`, and `σ_xy = -σ = (e²/h) C`. This is a theorem of
`StatisticalMechanics/LinearResponse/HallResponse.lean`; some authors call `σ` itself `σ_xy`. The
sign depends on the orientation of the sample, but not on the sign of the charge, which enters as
its square.

## Physical assumptions
Non-interacting electrons, translation invariance, zero temperature, a gap at the Fermi energy.
The Kubo formula is taken as the definition `hallConductivity` of the Hall conductance. It is
derived from the response of the filled states to an electric field in
`StatisticalMechanics/LinearResponse/HallResponse.lean`. The Hamiltonian `H(k)` is an input.

## Main definitions
- `kuboSum H U E S k`: the sum over filled and empty states in the Kubo formula
- `hallConductivity e ħ H U E S`: the Kubo formula
- `IsEigenbasis H P U E S`: the columns of `U` are an orthonormal eigenbasis of `H` with energies
  `E`, of which those in `S` are filled and span the range of `P`
- `IsGappedHamiltonian H μ`: smooth periodic Hermitian `H(k)` with no eigenvalue `μ`
- `IsGappedHamiltonian.filledBand`: the projection on the states below `μ`

## Main results
- `kuboSum_eq_berryCurvature`: the integrand of the Kubo formula is the Berry curvature
- `hallConductivity_eq`: `σ = -(e²/h) C`
- `IsGappedHamiltonian.isBand`: the filled states of a gapped Hamiltonian form a band
- `IsGappedHamiltonian.exists_hallConductivity_eq`: **the Hall conductance is quantized**
- `IsGappedTwoBand.filledBand_eq_lowerBand`: for `d(k) · σ` the filled band is `(1 - n·σ) / 2`

## Not covered
Interactions, disorder, edge states and the bulk-edge correspondence (for one model see
`CondensedMatter/QuantumSpinHall/EdgeStates.lean`), finite temperature.

## References
- D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, *Quantized Hall conductance in a
  two-dimensional periodic potential*, Phys. Rev. Lett. **49**, 405 (1982)
- D. Xiao, M.-C. Chang, Q. Niu, *Berry phase effects on electronic properties*, Rev. Mod. Phys.
  **82**, 1959 (2010), section III
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators

open Matrix Complex
open PhysicsMath.Mathematics
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The columns of `U` are an orthonormal basis of eigenvectors of `H` with the energies `E`. The
states in `S` are filled, they span the range of `P`, and their energies differ from the energies
of the empty states. -/
structure IsEigenbasis (H P U : Matrix n n ℂ) (E : n → ℝ) (S : Finset n) : Prop where
  /-- The eigenvectors are orthonormal. -/
  unitary : Uᴴ * U = 1
  /-- `H|a⟩ = E_a|a⟩`. -/
  eigen : H * U = U * diagonal fun a => (E a : ℂ)
  /-- `P = ∑_{a ∈ S} |a⟩⟨a|`. -/
  proj : P = U * diagonal (fun a => if a ∈ S then 1 else 0) * Uᴴ
  /-- Filled and empty states have different energies. -/
  gap : ∀ a ∈ S, ∀ b ∉ S, E a ≠ E b

/-- The sum in the **Kubo formula** at the momentum `k`:
`∑_{a ∈ S} ∑_{b ∉ S} (⟨a|∂₁H|b⟩⟨b|∂₂H|a⟩ - ⟨a|∂₂H|b⟩⟨b|∂₁H|a⟩) / (E_b - E_a)²`. -/
noncomputable def kuboSum (H : ℝ × ℝ → Matrix n n ℂ) (U : Matrix n n ℂ) (E : n → ℝ)
    (S : Finset n) (k : ℝ × ℝ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ Sᶜ,
    ((Uᴴ * matrixDeriv (1, 0) H k * U) a b * (Uᴴ * matrixDeriv (0, 1) H k * U) b a
      - (Uᴴ * matrixDeriv (0, 1) H k * U) a b * (Uᴴ * matrixDeriv (1, 0) H k * U) b a)
        / ((E b - E a : ℝ) : ℂ) ^ 2

/-- The Hall conductivity `σ = σ_yx = -σ_xy` of the filled states, **defined by the Kubo formula**
`(e²/ħ) ∫∫ d²k/(2π)² i · kuboSum` over the Brillouin torus. -/
noncomputable def hallConductivity (e ħ : ℝ) (H : ℝ × ℝ → Matrix n n ℂ)
    (U : ℝ × ℝ → Matrix n n ℂ) (E : ℝ × ℝ → n → ℝ) (S : ℝ × ℝ → Finset n) : ℂ :=
  (e ^ 2 / ħ : ℝ) * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
    I * kuboSum H (U (x, y)) (E (x, y)) (S (x, y)) (x, y) / (2 * π) ^ 2

/-- **The integrand of the Kubo formula is the Berry curvature** of the filled states. -/
theorem kuboSum_eq_berryCurvature {H P : ℝ × ℝ → Matrix n n ℂ} {U : Matrix n n ℂ} {E : n → ℝ}
    {S : Finset n} {k : ℝ × ℝ} (hH : SmoothMatrixAt 1 H k) (hP : SmoothMatrixAt 1 P k)
    (hidem : ∀ q, P q * P q = P q) (hcomm : ∀ q, H q * P q = P q * H q)
    (h : IsEigenbasis (H k) (P k) U E S) : kuboSum H U E S k = berryCurvature P k := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  have dH := hH.differentiableAt one_ne_zero
  have dP := hP.differentiableAt one_ne_zero
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  set D : Matrix n n ℂ := diagonal fun a => (E a : ℂ) with hD
  have hQ : Uᴴ * P k * U = diagonal χ := by
    rw [h.proj, ← hχ]
    simp only [Matrix.mul_assoc, h.unitary, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have hDH : Uᴴ * H k * U = D := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  -- the derivative of `H P = P H`
  have hcom : ∀ e, matrixDeriv e H k * P k + H k * matrixDeriv e P k
      = matrixDeriv e P k * H k + P k * matrixDeriv e H k := by
    intro e
    rw [← matrixDeriv_mul dH dP, ← matrixDeriv_mul dP dH]
    exact congrArg (fun M => matrixDeriv e M k) (funext hcomm)
  have hrel : ∀ e a b, (Uᴴ * matrixDeriv e H k * U) a b * χ b
        + (E a : ℂ) * (Uᴴ * matrixDeriv e P k * U) a b
      = (Uᴴ * matrixDeriv e P k * U) a b * (E b : ℂ)
        + χ a * (Uᴴ * matrixDeriv e H k * U) a b := by
    intro e a b
    have := congrArg (fun M => (Uᴴ * M * U) a b) (hcom e)
    simp only [Matrix.mul_add, Matrix.add_mul, hmul, hQ, hDH, Matrix.add_apply, hD,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    exact this
  have hentry : ∀ a ∈ S, ∀ b ∉ S,
      ((Uᴴ * matrixDeriv (1, 0) H k * U) a b * (Uᴴ * matrixDeriv (0, 1) H k * U) b a
        - (Uᴴ * matrixDeriv (0, 1) H k * U) a b * (Uᴴ * matrixDeriv (1, 0) H k * U) b a)
          / ((E b - E a : ℝ) : ℂ) ^ 2
      = (Uᴴ * matrixDeriv (1, 0) P k * U) a b * (Uᴴ * matrixDeriv (0, 1) P k * U) b a
        - (Uᴴ * matrixDeriv (0, 1) P k * U) a b
          * (Uᴴ * matrixDeriv (1, 0) P k * U) b a := by
    intro a ha b hb
    have χa : χ a = 1 := by simp [hχ, ha]
    have χb : χ b = 0 := by simp [hχ, hb]
    have h1 : ∀ e, (Uᴴ * matrixDeriv e H k * U) a b
        = ((E a : ℂ) - E b) * (Uᴴ * matrixDeriv e P k * U) a b := by
      intro e
      have := hrel e a b
      rw [χa, χb, mul_zero, zero_add, one_mul] at this
      linear_combination -this
    have h2 : ∀ e, (Uᴴ * matrixDeriv e H k * U) b a
        = ((E a : ℂ) - E b) * (Uᴴ * matrixDeriv e P k * U) b a := by
      intro e
      have := hrel e b a
      rw [χa, χb, mul_one, zero_mul, add_zero] at this
      linear_combination this
    have h0 : ((E b - E a : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (sub_ne_zero.2 (h.gap a ha b hb).symm)
    rw [div_eq_iff (pow_ne_zero 2 h0), h1, h1, h2, h2]
    push_cast
    ring
  -- the sum over filled and empty states is a trace
  have hsum : ∀ A B : Matrix n n ℂ, (∑ a ∈ S, ∑ b ∈ Sᶜ, A a b * B b a)
      = (diagonal χ * A * (1 - diagonal χ) * B).trace := by
    intro A B
    have h1 : (1 : Matrix n n ℂ) - diagonal χ = diagonal fun b => 1 - χ b := by
      rw [← diagonal_one, diagonal_sub]
    rw [h1, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply (N := B), Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by simp [hχ, ha]]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun b _ hb => by
      rw [Finset.mem_compl, not_not] at hb
      simp [hχ, hb]]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_compl] at hb
    simp [hχ, ha, hb]
  -- `P (∂P) P = 0`
  have hPdP : ∀ e, P k * matrixDeriv e P k * P k = 0 := by
    intro e
    have h1 : matrixDeriv e P k = matrixDeriv e P k * P k + P k * matrixDeriv e P k := by
      rw [← matrixDeriv_mul dP dP]
      exact congrArg (fun M => matrixDeriv e M k) (funext fun q => (hidem q).symm)
    have h2 := congrArg (fun M => P k * M * P k) h1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hidem k] at h2
    rw [← Matrix.mul_assoc (P k) (P k), hidem k] at h2
    rw [Matrix.mul_assoc]
    exact left_eq_add.1 h2
  have htr : ∀ e f, (∑ a ∈ S, ∑ b ∈ Sᶜ,
        (Uᴴ * matrixDeriv e P k * U) a b * (Uᴴ * matrixDeriv f P k * U) b a)
      = (P k * matrixDeriv e P k * matrixDeriv f P k).trace := by
    intro e f
    have h1 : (1 : Matrix n n ℂ) - diagonal χ = Uᴴ * (1 - P k) * U := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h.unitary, hQ]
    rw [hsum, h1, ← hQ, ← hmul, ← hmul, ← hmul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPdP,
      sub_zero]
  rw [kuboSum, Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    hentry a ha b (Finset.mem_compl.1 hb)]
  simp only [Finset.sum_sub_distrib]
  rw [htr, htr, berryCurvature, projectionCurvature, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The Hall conductance** `σ = σ_yx` **is `-(e²/h)` times the Chern number** of the filled band,
with `h = 2πħ`. -/
theorem hallConductivity_eq (e ħ : ℝ) {H P : ℝ × ℝ → Matrix n n ℂ}
    {U : ℝ × ℝ → Matrix n n ℂ} {E : ℝ × ℝ → n → ℝ} {S : ℝ × ℝ → Finset n}
    (hH : ∀ k, SmoothMatrixAt 1 H k) (hP : IsBand P) (hcomm : ∀ k, H k * P k = P k * H k)
    (h : ∀ k, IsEigenbasis (H k) (P k) (U k) (E k) (S k)) :
    hallConductivity e ħ H U E S = -(e ^ 2 / (2 * π * ħ) : ℝ) * chernNumber P := by
  have hk : ∀ k, kuboSum H (U k) (E k) (S k) k = berryCurvature P k := fun k =>
    kuboSum_eq_berryCurvature (hH k) ((hP.smooth k).of_le one_le_two) hP.idem hcomm (h k)
  simp only [hallConductivity, hk, chernNumber_eq_integral, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  rw [I_sq]
  ring

/-- A **gapped Bloch Hamiltonian**: Hermitian matrices `H(k)`, twice continuously differentiable
and of period `2π`, none of which has the eigenvalue `μ` (the Fermi energy). -/
structure IsGappedHamiltonian (H : ℝ × ℝ → Matrix n n ℂ) (μ : ℝ) : Prop where
  /-- The entries of `H` are twice continuously differentiable. -/
  smooth : ∀ k, SmoothMatrixAt 2 H k
  /-- The Hamiltonian is Hermitian. -/
  isHermitian : ∀ k, (H k).IsHermitian
  /-- Period `2π` in the first component of the momentum. -/
  periodic_fst : ∀ k, H (k + (2 * π, 0)) = H k
  /-- Period `2π` in the second component of the momentum. -/
  periodic_snd : ∀ k, H (k + (0, 2 * π)) = H k
  /-- **There is a gap at `μ`.** -/
  gap : ∀ k, (H k - (μ : ℂ) • (1 : Matrix n n ℂ)).det ≠ 0

namespace IsGappedHamiltonian

variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}

/-- The projection on the filled states, those with an energy below `μ`. -/
noncomputable def filledBand (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) : Matrix n n ℂ :=
  spectralProjection (H k) (hH.isHermitian k) μ

/-- The eigenvectors of `H(k)`, as the columns of a unitary matrix. -/
noncomputable def eigenvectors (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) : Matrix n n ℂ :=
  (hH.isHermitian k).eigenvectorUnitary

/-- The energies of `H(k)`. -/
noncomputable def energies (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) : n → ℝ :=
  (hH.isHermitian k).eigenvalues

/-- The filled states of `H(k)`. -/
noncomputable def filled (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) : Finset n :=
  Finset.univ.filter fun a => hH.energies k a < μ

theorem filledBand_eq_of_eq (hH : IsGappedHamiltonian H μ) {k k' : ℝ × ℝ} (h : H k = H k') :
    hH.filledBand k = hH.filledBand k' :=
  spectralProjection_congr _ _ h μ

/-- **The filled states of a gapped Hamiltonian form a band.** -/
theorem isBand (hH : IsGappedHamiltonian H μ) : IsBand hH.filledBand where
  smooth := smoothMatrixAt_spectralProjection hH.isHermitian (N := 2) hH.smooth hH.gap
  idem _ := spectralProjection_mul_self _ _
  periodic_fst k := hH.filledBand_eq_of_eq (hH.periodic_fst k)
  periodic_snd k := hH.filledBand_eq_of_eq (hH.periodic_snd k)
  isHermitian _ := isHermitian_spectralProjection _ _

theorem isEigenbasis (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) :
    IsEigenbasis (H k) (hH.filledBand k) (hH.eigenvectors k) (hH.energies k) (hH.filled k) where
  unitary := conjTranspose_eigenvectorUnitary_mul _
  eigen := by
    have h1 : (hH.eigenvectors k)ᴴ * hH.eigenvectors k = 1 :=
      conjTranspose_eigenvectorUnitary_mul _
    have h2 : H k = hH.eigenvectors k * diagonal (fun a => (hH.energies k a : ℂ))
        * (hH.eigenvectors k)ᴴ := (eigenbasisDiagonal_eigenvalues (hH.isHermitian k)).symm
    conv_lhs => rw [h2]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  proj := by
    rw [filledBand, spectralProjection, eigenbasisDiagonal]
    congr 3
    funext a
    have hm : a ∈ hH.filled k ↔ hH.energies k a < μ := by simp [filled]
    change ((if hH.energies k a < μ then (1 : ℝ) else 0 : ℝ) : ℂ)
      = if a ∈ hH.filled k then 1 else 0
    simp only [hm]
    split_ifs <;> simp
  gap a ha b hb := by
    simp [filled] at ha hb
    exact (ha.trans_le hb).ne

theorem commute_filledBand (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) :
    H k * hH.filledBand k = hH.filledBand k * H k := by
  have h : H k = eigenbasisDiagonal (hH.isHermitian k) (hH.isHermitian k).eigenvalues :=
    (eigenbasisDiagonal_eigenvalues _).symm
  conv_lhs => arg 1; rw [h]
  conv_rhs => arg 2; rw [h]
  rw [filledBand, spectralProjection, eigenbasisDiagonal_mul, eigenbasisDiagonal_mul, mul_comm]

/-- **The Hall conductance of a gapped system**, given by the Kubo formula, is `-(e²/h)` times the
Chern number of the filled states. -/
theorem hallConductivity_eq (hH : IsGappedHamiltonian H μ) (e ħ : ℝ) :
    hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      = -(e ^ 2 / (2 * π * ħ) : ℝ) * chernNumber hH.filledBand :=
  ChernInsulators.hallConductivity_eq e ħ (fun k => (hH.smooth k).of_le one_le_two) hH.isBand
    hH.commute_filledBand hH.isEigenbasis

/-- **The Hall conductance is quantized**: it is an integer multiple of `e²/h`, `h = 2πħ`. -/
theorem exists_hallConductivity_eq (hH : IsGappedHamiltonian H μ) (e ħ : ℝ) :
    ∃ m : ℤ, hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      = (e ^ 2 / (2 * π * ħ) : ℝ) * m := by
  obtain ⟨C, hC⟩ := hH.isBand.exists_chernNumber_eq
  refine ⟨-C, ?_⟩
  rw [hH.hallConductivity_eq, hC]
  push_cast
  ring

end IsGappedHamiltonian

/-- The number of filled states at `k` is the trace of the projection on them. -/
theorem trace_filledBand {m : Type*} [Fintype m] [DecidableEq m] {H : ℝ × ℝ → Matrix m m ℂ}
    {μ : ℝ} (hH : IsGappedHamiltonian H μ) (k : ℝ × ℝ) :
    (hH.filledBand k).trace = (hH.filled k).card := by
  have h := hH.isEigenbasis k
  rw [h.proj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul,
    trace_diagonal, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-! ### Two-band Hamiltonians -/

namespace IsGappedTwoBand

variable {d : ℝ × ℝ → Fin 3 → ℝ}

theorem twoBandHamiltonian_mul_self (k : ℝ × ℝ) :
    twoBandHamiltonian d k * twoBandHamiltonian d k = ((dNorm d k ^ 2 : ℝ) : ℂ) • 1 := by
  rw [twoBandHamiltonian, sigmaDot_mul_self, radiusSq, dNorm_sq]

/-- A gapped two-band model is a gapped Hamiltonian, with the Fermi energy `0`. -/
theorem isGappedHamiltonian (hd : IsGappedTwoBand d) :
    IsGappedHamiltonian (twoBandHamiltonian d) 0 where
  smooth k := by
    have h : ∀ i, ContDiffAt ℝ 2 (fun q => (d q i : ℂ)) k := fun i => hd.contDiffAt_ofReal_d i k
    unfold twoBandHamiltonian
    simp only [sigmaDot_eq_of]
    intro i j
    fin_cases i <;> fin_cases j
    · exact h 2
    · exact (h 0).sub (contDiffAt_const.mul (h 1))
    · exact (h 0).add (contDiffAt_const.mul (h 1))
    · exact (h 2).neg
  isHermitian _ := isHermitian_sigmaDot _
  periodic_fst k := by rw [twoBandHamiltonian, twoBandHamiltonian, hd.periodic_fst]
  periodic_snd k := by rw [twoBandHamiltonian, twoBandHamiltonian, hd.periodic_snd]
  gap k := by
    rw [ofReal_zero, zero_smul, sub_zero]
    intro h
    have h' := congrArg Matrix.det (twoBandHamiltonian_mul_self (d := d) k)
    rw [det_mul, h, mul_zero, det_smul, det_one, mul_one] at h'
    exact pow_ne_zero _ (ofReal_ne_zero.2 (pow_ne_zero 2 (hd.dNorm_pos k).ne')) h'.symm

/-- **The filled band of `d(k) · σ`** at the Fermi energy `0` is `(1 - n·σ) / 2`. -/
theorem filledBand_eq_lowerBand (hd : IsGappedTwoBand d) :
    hd.isGappedHamiltonian.filledBand = lowerBand d := by
  funext k
  ext i j
  have hH := hd.isGappedHamiltonian
  rw [IsGappedHamiltonian.filledBand,
    (spectralProjection_eq_integral (hH.isHermitian k) (hH.gap k)).2 i j]
  simp only [ofReal_zero, zero_smul, sub_zero]
  set A := twoBandHamiltonian d k with hA
  set r := dNorm d k with hr
  have hr0 : 0 < r := hd.dNorm_pos k
  set q : ℝ → ℝ := fun θ => Real.cos θ ^ 2 * r ^ 2 + Real.sin θ ^ 2 with hq
  have hq0 : ∀ θ, q θ ≠ 0 := by
    intro θ
    have h1 : 0 < r ^ 2 := pow_pos hr0 2
    rcases eq_or_ne (Real.sin θ) 0 with hs | hs
    · have hc : Real.cos θ ^ 2 = 1 := by rw [Real.cos_sq', hs]; ring
      simp only [hq, hc, hs]
      positivity
    · have := pow_two_pos_of_ne_zero hs
      simp only [hq]
      positivity
  have hD : ∀ θ, signDenominator A θ = ((q θ : ℝ) : ℂ) • 1 := by
    intro θ
    rw [signDenominator, hA, twoBandHamiltonian_mul_self, ← hr, smul_smul, ← add_smul]
    congr 1
    simp only [hq]
    push_cast
    ring
  have hint : ∀ θ, (A * (signDenominator A θ)⁻¹) i j
      = A i j / r * ((r / (Real.cos θ ^ 2 * r ^ 2 + Real.sin θ ^ 2) : ℝ) : ℂ) := by
    intro θ
    have hinv : (signDenominator A θ)⁻¹ = (((q θ)⁻¹ : ℝ) : ℂ) • 1 := by
      refine inv_eq_right_inv ?_
      rw [hD, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← ofReal_mul,
        mul_inv_cancel₀ (hq0 θ), ofReal_one, one_smul]
    rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
    change _ = A i j / r * ((r / q θ : ℝ) : ℂ)
    push_cast
    field_simp
  rw [intervalIntegral.integral_congr (g := fun θ => A i j / r
      * ((r / (Real.cos θ ^ 2 * r ^ 2 + Real.sin θ ^ 2) : ℝ) : ℂ)) fun θ _ => hint θ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_div_sq_cos_sq_add_sin_sq_of_pos hr0]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hu : A i j / r = sigmaDot (unitVector d k) i j := by
    rw [div_eq_iff h0, hA, twoBandHamiltonian]
    fin_cases i <;> fin_cases j <;> simp [sigmaDot_eq_of, unitVector, ← hr] <;> field_simp
  rw [hu, lowerBand, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  field_simp

end IsGappedTwoBand

end PhysicsMath.CondensedMatter.ChernInsulators
