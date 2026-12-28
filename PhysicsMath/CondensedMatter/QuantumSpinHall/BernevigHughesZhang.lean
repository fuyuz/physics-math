module

public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang
public import PhysicsMath.CondensedMatter.QuantumSpinHall.FuKane
public import PhysicsMath.CondensedMatter.QuantumSpinHall.Topological

/-!
# The model of Bernevig, Hughes and Zhang

Two copies of the Qi–Wu–Zhang model, one for each spin, related by time reversal:
`H(k) = h(k) ⊕ h̄(-k)` with `h = d · σ`, `Θ(x, y) = (-ȳ, x̄)` and inversion `Π = σ_z ⊕ σ_z`.
For `0 < |m| < 2` the invariant is `(-1)^ν = -1`: a **topological insulator** whose Hall
conductance vanishes, while the two spins have the Hall conductances `±e²/h`. For `|m| > 2` it is
`1`. The invariant stays `-1` under every perturbation with time reversal symmetry that is smaller
than the gap, also if it mixes the two spins and breaks inversion symmetry.

## Physical assumptions
Non-interacting electrons with two orbitals and two spin states per site of a square lattice. The
Hamiltonian is an input that describes the system: a simplified form of the model of HgTe quantum
wells, without the terms proportional to the identity and without coupling of the two spins.

## Main definitions
- `bhzHamiltonian m`, `timeReversalMatrix`, `inversionMatrix`, `bhzBand m`

## Main results
- `filledBand_eq_bhzBand`: the filled states
- `z2Invariant_of_abs_lt_two`: **`(-1)^ν = -1` for `0 < |m| < 2`**
- `z2Invariant_of_two_lt_abs`: `(-1)^ν = 1` for `|m| > 2`
- `hallConductivity_bhz`: the Hall conductance of the model vanishes
- `chernNumber_spinDown`: the Chern numbers of the two spins are opposite
- `hallConductivity_spins`: they give the Hall conductances `∓e²/h` and `±e²/h`
- `z2Invariant_perturbed`: **stability** against symmetric perturbations smaller than the gap

## Not covered
Disorder, interactions; the spin Hall conductance if the spin is not conserved, which is not
quantized.

## References
- B. A. Bernevig, T. L. Hughes, S.-C. Zhang, *Quantum spin Hall effect and topological phase
  transition in HgTe quantum wells*, Science **314**, 1757 (2006)
- M. König et al., *Quantum spin Hall insulator state in HgTe quantum wells*, Science **318**, 766
  (2007)
- L. Fu, C. L. Kane, *Topological insulators with inversion symmetry*, Phys. Rev. B **76**,
  045302 (2007)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall.BHZ

open Matrix Complex Set
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang (d)
open scoped Real ComplexConjugate

/-- The Hamiltonian of the spin up, `h(k) = d(k) · σ` of the Qi–Wu–Zhang model. -/
noncomputable def spinUp (m : ℝ) : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := twoBandHamiltonian (d m)

/-- The Hamiltonian of the spin down, `h̄(-k)`. -/
noncomputable def spinDown (m : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (spinUp m (-k)).map (starRingEnd ℂ)

/-- The **Hamiltonian** `h(k) ⊕ h̄(-k)`. -/
noncomputable def bhzHamiltonian (m : ℝ) (k : ℝ × ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (spinUp m k) 0 0 (spinDown m k)

/-- The unitary part of time reversal, `Θ(x, y) = (-ȳ, x̄)`. -/
def timeReversalMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 0 (-1) 1 0

/-- Inversion, `Π = σ_z ⊕ σ_z`. -/
def inversionMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (pauliSigma 2) 0 0 (pauliSigma 2)

/-- The projection on the filled states, the lower bands of the two spins. -/
noncomputable def bhzBand (m : ℝ) (k : ℝ × ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (lowerBand (d m) k) 0 0 ((lowerBand (d m) (-k)).map (starRingEnd ℂ))

variable {m : ℝ}

theorem conjTranspose_timeReversalMatrix_mul : timeReversalMatrixᴴ * timeReversalMatrix = 1 := by
  simp [timeReversalMatrix, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem timeReversalMatrix_mul_map_conj :
    timeReversalMatrix * timeReversalMatrix.map (starRingEnd ℂ) = -1 := by
  have h : timeReversalMatrix.map (starRingEnd ℂ) = timeReversalMatrix := by
    rw [timeReversalMatrix, fromBlocks_map, Matrix.map_zero _ (map_zero _),
      Matrix.map_one _ (map_zero _) (map_one _)]
    congr 1
    ext i j
    simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  rw [h, timeReversalMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

/-- `W (A ⊕ B) W† = B ⊕ A`. -/
private theorem timeReversalMatrix_conj (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    timeReversalMatrix * fromBlocks A 0 0 B * timeReversalMatrixᴴ = fromBlocks B 0 0 A := by
  simp [timeReversalMatrix, fromBlocks_conjTranspose, fromBlocks_multiply]

private theorem map_map_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := by
  ext
  simp

private theorem symm_blocks {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ} (k : ℝ × ℝ) :
    timeReversalMatrix * (fromBlocks (A k) 0 0 ((A (-k)).map (starRingEnd ℂ))).map (starRingEnd ℂ)
        * timeReversalMatrixᴴ
      = fromBlocks (A (-k)) 0 0 ((A (-(-k))).map (starRingEnd ℂ)) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero _), map_map_conj, timeReversalMatrix_conj, neg_neg]

/-- **Time reversal symmetry**: `W H̄(k) W† = H(-k)`. -/
theorem symm_bhzHamiltonian (m : ℝ) (k : ℝ × ℝ) :
    timeReversalMatrix * (bhzHamiltonian m k).map (starRingEnd ℂ) * timeReversalMatrixᴴ
      = bhzHamiltonian m (-k) :=
  symm_blocks (A := spinUp m) k

theorem d_neg (m : ℝ) (k : ℝ × ℝ) : d m (-k) = ![-d m k 0, -d m k 1, d m k 2] := by
  funext i
  fin_cases i <;> simp [d]

theorem dNorm_neg (m : ℝ) (k : ℝ × ℝ) : dNorm (d m) (-k) = dNorm (d m) k := by
  simp only [dNorm, d_neg, Fin.sum_univ_three, cons_val, neg_sq]

private theorem spinDown_mul_self (m : ℝ) (k : ℝ × ℝ) :
    spinDown m k * spinDown m k = ((dNorm (d m) k ^ 2 : ℝ) : ℂ) • 1 := by
  rw [spinDown, ← Matrix.map_mul, spinUp, IsGappedTwoBand.twoBandHamiltonian_mul_self, dNorm_neg]
  ext i j
  simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]

/-- `H(k)² = |d(k)|²`. -/
theorem bhzHamiltonian_mul_self (m : ℝ) (k : ℝ × ℝ) :
    bhzHamiltonian m k * bhzHamiltonian m k = ((dNorm (d m) k ^ 2 : ℝ) : ℂ) • 1 := by
  rw [bhzHamiltonian, fromBlocks_multiply, spinDown_mul_self, spinUp,
    IsGappedTwoBand.twoBandHamiltonian_mul_self, ← fromBlocks_one, fromBlocks_smul]
  simp

theorem isHermitian_bhzHamiltonian (m : ℝ) (k : ℝ × ℝ) : (bhzHamiltonian m k).IsHermitian := by
  refine IsHermitian.fromBlocks (isHermitian_pauliVector _) conjTranspose_zero ?_
  exact (isHermitian_pauliVector _).map _ fun _ => rfl

private theorem det_ne_zero_of_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) (h : A * A = c • 1) : A.det ≠ 0 := by
  intro h0
  have := congrArg det h
  rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ hc this.symm

section Gapped

variable (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2)
include h1 h2 h3

/-- The spin down is gapped. -/
theorem isGappedHamiltonian_spinDown : IsGappedHamiltonian (spinDown m) 0 := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  have hH := hd.isGappedHamiltonian
  refine ⟨fun k i j => ?_, fun k => (isHermitian_pauliVector _).map _ fun _ => rfl,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k
      ((hH.smooth (-k) i j).comp k contDiff_neg.contDiffAt)
  · have h : spinUp m (-(k + (2 * π, 0))) = spinUp m (-k) := by
      rw [spinUp, ← hH.periodic_fst (-(k + (2 * π, 0)))]
      congr 1
      abel
    rw [spinDown, spinDown, h]
  · have h : spinUp m (-(k + (0, 2 * π))) = spinUp m (-k) := by
      rw [spinUp, ← hH.periodic_snd (-(k + (0, 2 * π)))]
      congr 1
      abel
    rw [spinDown, spinDown, h]
  · rw [ofReal_zero, zero_smul, sub_zero]
    exact det_ne_zero_of_mul_self
      (ofReal_ne_zero.2 (pow_ne_zero 2 (hd.dNorm_pos k).ne')) (spinDown_mul_self m k)

/-- The model is gapped at the Fermi energy `0` for `m ∉ {-2, 0, 2}`. -/
theorem isGappedHamiltonian_bhz : IsGappedHamiltonian (bhzHamiltonian m) 0 := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  have hu := hd.isGappedHamiltonian
  have hw := isGappedHamiltonian_spinDown h1 h2 h3
  refine ⟨fun k i j => ?_, isHermitian_bhzHamiltonian m, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    exacts [hu.smooth k i j, contDiffAt_const, contDiffAt_const, hw.smooth k i j]
  · rw [bhzHamiltonian, bhzHamiltonian, spinUp, hu.periodic_fst, hw.periodic_fst]
  · rw [bhzHamiltonian, bhzHamiltonian, spinUp, hu.periodic_snd, hw.periodic_snd]
  · rw [ofReal_zero, zero_smul, sub_zero]
    exact det_ne_zero_of_mul_self
      (ofReal_ne_zero.2 (pow_ne_zero 2 (hd.dNorm_pos k).ne')) (bhzHamiltonian_mul_self m k)

/-- `(1 - H/|d|) / 2` is the block matrix of the lower bands. -/
theorem bhzBand_eq (k : ℝ × ℝ) : bhzBand m k
    = (2 : ℂ)⁻¹ • (1 - (dNorm (d m) k : ℂ)⁻¹ • bhzHamiltonian m k) := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  have h : ∀ q, pauliVector (unitVector (d m) q) = (dNorm (d m) q : ℂ)⁻¹ • spinUp m q := by
    intro q
    have h0 : (dNorm (d m) q : ℂ) ≠ 0 := ofReal_ne_zero.2 (hd.dNorm_pos q).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinUp, twoBandHamiltonian, pauliVector, unitVector] <;> field_simp
  have h' : (lowerBand (d m) (-k)).map (starRingEnd ℂ)
      = (2 : ℂ)⁻¹ • (1 - (dNorm (d m) k : ℂ)⁻¹ • spinDown m k) := by
    rw [lowerBand, h, dNorm_neg, spinDown]
    ext i j
    simp [Matrix.one_apply, apply_ite (starRingEnd ℂ), map_ofNat]
  rw [bhzBand, h', lowerBand, h, bhzHamiltonian, ← fromBlocks_one, fromBlocks_smul,
    sub_eq_add_neg (fromBlocks _ _ _ _), fromBlocks_neg, fromBlocks_add, fromBlocks_smul]
  simp [sub_eq_add_neg]

/-- **The filled states** of the model. -/
theorem filledBand_eq_bhzBand :
    (isGappedHamiltonian_bhz h1 h2 h3).filledBand = bhzBand m := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  funext k
  rw [bhzBand_eq h1 h2 h3, IsGappedHamiltonian.filledBand,
    spectralProjection_of_mul_self _ (hd.dNorm_pos k) (bhzHamiltonian_mul_self m k)]

/-- The filled states form a band with time reversal symmetry. -/
theorem isTimeReversalBand_bhz : IsTimeReversalBand timeReversalMatrix (bhzBand m) := by
  rw [← filledBand_eq_bhzBand h1 h2 h3]
  exact isTimeReversalBand_filledBand _ conjTranspose_timeReversalMatrix_mul
    timeReversalMatrix_mul_map_conj (symm_bhzHamiltonian m)

/-- The model has inversion symmetry. -/
theorem isInversionSymmetric_bhz :
    IsInversionSymmetric timeReversalMatrix inversionMatrix (bhzBand m) := by
  have hz : pauliSigma 2 * pauliSigma 2 = 1 := pauliSigma_mul_self 2
  have hzc : (pauliSigma 2).map (starRingEnd ℂ) = pauliSigma 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have hsq : inversionMatrix * inversionMatrix = 1 := by
    rw [inversionMatrix, fromBlocks_multiply, ← fromBlocks_one]
    simp [hz]
  have hH : ∀ k, inversionMatrix * bhzHamiltonian m k * inversionMatrix
      = bhzHamiltonian m (-k) := by
    intro k
    have hu : ∀ q, pauliSigma 2 * spinUp m q * pauliSigma 2 = spinUp m (-q) := by
      intro q
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinUp, twoBandHamiltonian, pauliVector, pauliSigma, d_neg, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring
    have hw : pauliSigma 2 * spinDown m k * pauliSigma 2 = spinDown m (-k) := by
      rw [spinDown, spinDown, ← hu (-k), Matrix.map_mul, Matrix.map_mul, hzc]
    rw [inversionMatrix, bhzHamiltonian, bhzHamiltonian, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [hu, hw]
  refine ⟨?_, hsq, ?_, fun k => ?_⟩
  · exact IsHermitian.fromBlocks (isHermitian_pauliSigma 2) conjTranspose_zero
      (isHermitian_pauliSigma 2)
  · rw [inversionMatrix, timeReversalMatrix, fromBlocks_map, Matrix.map_zero _ (map_zero _), hzc,
      fromBlocks_multiply, fromBlocks_multiply]
    simp
  · rw [bhzBand_eq h1 h2 h3, bhzBand_eq h1 h2 h3, dNorm_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hsq, Matrix.mul_smul, Matrix.smul_mul, hH]

/-- At a momentum `Γ = -Γ` the two filled states have `Π = -1` if `d₃(Γ) > 0`, and `Π = 1` if
`d₃(Γ) < 0`. -/
theorem oddStates_bhz {Γ : ℝ × ℝ} (hs1 : Real.sin Γ.1 = 0) (hs2 : Real.sin Γ.2 = 0) :
    oddStates inversionMatrix (bhzBand m) Γ = ((if 0 < d m Γ 2 then 2 else 0 : ℕ) : ℂ) := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  have h0 : d m Γ 0 = 0 := by simpa [d] using hs1
  have h0' : d m Γ 1 = 0 := by simpa [d] using hs2
  have hn : dNorm (d m) Γ = |d m Γ 2| := by
    rw [dNorm, Fin.sum_univ_three, h0, h0', zero_pow two_ne_zero, zero_add, zero_add,
      Real.sqrt_sq_eq_abs]
  have hne : d m Γ 2 ≠ 0 := abs_pos.1 (hn ▸ hd.dNorm_pos Γ)
  have hup : ∀ q : ℝ × ℝ, d m q 0 = 0 → d m q 1 = 0 →
      spinUp m q = (d m q 2 : ℂ) • pauliSigma 2 := by
    intro q hq0 hq1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinUp, twoBandHamiltonian, pauliVector, pauliSigma, hq0, hq1]
  have hzc : (pauliSigma 2).map (starRingEnd ℂ) = pauliSigma 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have hH : bhzHamiltonian m Γ = (d m Γ 2 : ℂ) • inversionMatrix := by
    have hw : spinDown m Γ = (d m Γ 2 : ℂ) • pauliSigma 2 := by
      have h2' : d m (-Γ) 2 = d m Γ 2 := by rw [d_neg]; rfl
      rw [spinDown, hup (-Γ) (by simp [d_neg, h0]) (by simp [d_neg, h0']), h2']
      ext i j
      have h := congrFun₂ hzc i j
      rw [map_apply] at h
      simp [h]
    rw [bhzHamiltonian, inversionMatrix, fromBlocks_smul, hup Γ h0 h0', hw, smul_zero]
  have hsq : inversionMatrix * inversionMatrix = 1 :=
    (isInversionSymmetric_bhz h1 h2 h3).sq
  have htr : inversionMatrix.trace = 0 := by
    simp [inversionMatrix, Matrix.trace, Fintype.sum_sum_type, pauliSigma, Fin.sum_univ_two]
  have h4 : (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).trace = 4 := by
    rw [trace_one, Fintype.card_sum, Fintype.card_fin]
    norm_num
  set s : ℂ := (dNorm (d m) Γ : ℂ)⁻¹ * (d m Γ 2 : ℂ) with hs
  have e : oddStates inversionMatrix (bhzBand m) Γ = 1 + s := by
    have hprod : (1 - s • inversionMatrix) * (1 - inversionMatrix)
        = 1 - inversionMatrix - s • inversionMatrix + s • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, hsq]
      abel
    rw [oddStates, bhzBand_eq h1 h2 h3, hH, smul_smul, ← hs, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hprod]
    simp only [trace_smul, trace_add, trace_sub, htr, h4, smul_eq_mul]
    ring
  rw [e, hs, hn]
  have hc : (d m Γ 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [ite_eq_right (not_lt.2 h.le), abs_of_neg h, ofReal_neg, inv_neg, neg_mul,
      inv_mul_cancel₀ hc]
    norm_num
  · rw [ite_eq_left h, abs_of_pos h, inv_mul_cancel₀ hc]
    norm_num

/-- `(-1)^ν = ∏_Γ (-1)^{[d₃(Γ) > 0]}`. -/
theorem z2Invariant_bhz : z2Invariant timeReversalMatrix (bhzBand m)
    = (if 2 < m then -1 else 1) * (if 0 < m then -1 else 1) * (if 0 < m then -1 else 1)
      * (if -2 < m then -1 else 1) := by
  have h := z2Invariant_eq_fuKane (isTimeReversalBand_bhz h1 h2 h3).isKramersFamily
    (isInversionSymmetric_bhz h1 h2 h3)
    (oddStates_bhz h1 h2 h3 Real.sin_zero Real.sin_zero)
    (oddStates_bhz h1 h2 h3 Real.sin_pi Real.sin_zero)
    (oddStates_bhz h1 h2 h3 Real.sin_zero Real.sin_pi)
    (oddStates_bhz h1 h2 h3 Real.sin_pi Real.sin_pi)
  have hpow : ∀ (p : Prop) [Decidable p],
      (-1 : ℂ) ^ ((if p then 2 else 0) / 2) = if p then -1 else 1 := by
    intro p _
    split_ifs <;> simp
  have e00 : 0 < d m (0, 0) 2 ↔ 2 < m := by
    simp only [d, cons_val, Real.cos_zero]
    constructor <;> intro h <;> linarith
  have e10 : 0 < d m (π, 0) 2 ↔ 0 < m := by simp [d]
  have e01 : 0 < d m (0, π) 2 ↔ 0 < m := by simp [d]
  have e11 : 0 < d m (π, π) 2 ↔ -2 < m := by
    simp only [d, cons_val, Real.cos_pi]
    constructor <;> intro h <;> linarith
  rw [h.2, hpow, hpow, hpow, hpow]
  simp only [e00, e10, e01, e11]

end Gapped

/-- **The model is a topological insulator for `0 < |m| < 2`**: `(-1)^ν = -1`. -/
theorem z2Invariant_of_abs_lt_two (h0 : m ≠ 0) (h : |m| < 2) :
    z2Invariant timeReversalMatrix (bhzBand m) = -1 := by
  obtain ⟨hl, hu⟩ := abs_lt.1 h
  rw [z2Invariant_bhz hl.ne' h0 hu.ne, ite_eq_right (not_lt.2 hu.le), ite_eq_left hl]
  split_ifs <;> norm_num

/-- **It is an ordinary insulator for `|m| > 2`**: `(-1)^ν = 1`. -/
theorem z2Invariant_of_two_lt_abs (h : 2 < |m|) :
    z2Invariant timeReversalMatrix (bhzBand m) = 1 := by
  rcases lt_abs.1 h with h | h
  · have h0 : 0 < m := by linarith
    rw [z2Invariant_bhz (by linarith) h0.ne' h.ne', ite_eq_left h, ite_eq_left h0,
      ite_eq_left (by linarith : -2 < m)]
    norm_num
  · have h0 : ¬0 < m := by linarith
    rw [z2Invariant_bhz (by linarith) (by linarith) (by linarith),
      ite_eq_right (by linarith : ¬2 < m), ite_eq_right h0,
      ite_eq_right (by linarith : ¬-2 < m)]
    norm_num

/-- **The Hall conductance of the model vanishes**, also in the topological phase. -/
theorem hallConductivity_bhz (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) (e ħ : ℝ) :
    let hH := isGappedHamiltonian_bhz h1 h2 h3
    hallConductivity e ħ (bhzHamiltonian m) hH.eigenvectors hH.energies hH.filled = 0 :=
  hallConductivity_eq_zero_of_timeReversal _ conjTranspose_timeReversalMatrix_mul
    timeReversalMatrix_mul_map_conj (symm_bhzHamiltonian m) e ħ

/-! ### The two spins -/

/-- The filled states of the spin down are the time reversed ones of the spin up. -/
theorem filledBand_spinDown (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) :
    (isGappedHamiltonian_spinDown h1 h2 h3).filledBand
      = timeReversed 1 (lowerBand (d m)) := by
  have hd := QiWuZhang.isGapped h1 h2 h3
  funext k
  have h := congrArg toBlocks₂₂ (bhzBand_eq h1 h2 h3 k)
  rw [bhzBand, toBlocks_fromBlocks₂₂] at h
  rw [timeReversed, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, h,
    IsGappedHamiltonian.filledBand,
    spectralProjection_of_mul_self _ (hd.dNorm_pos k) (spinDown_mul_self m k)]
  ext i j
  simp [bhzHamiltonian, toBlocks₂₂, Matrix.one_apply]

/-- **The two spins have opposite Chern numbers.** -/
theorem chernNumber_spinDown (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) :
    chernNumber (isGappedHamiltonian_spinDown h1 h2 h3).filledBand
      = -chernNumber (lowerBand (d m)) := by
  rw [filledBand_spinDown h1 h2 h3, chernNumber_timeReversed (by rw [conjTranspose_one, Matrix.mul_one])
    (QiWuZhang.isGapped h1 h2 h3).isBand]

/-- **Quantized spin Hall conductance for conserved spin**: for `0 < m < 2` the Hall
conductance `σ_yx` of the spin up is `-e²/h` and that of the spin down `e²/h`; for `-2 < m < 0`
the signs are reversed (replace `m` by `-m` in the Chern number). -/
theorem hallConductivity_spins (h0 : 0 < |m|) (h : |m| < 2) (e ħ : ℝ) :
    let h1 : m ≠ -2 := (abs_lt.1 h).1.ne'
    let h2 : m ≠ 0 := abs_pos.1 h0
    let h3 : m ≠ 2 := (abs_lt.1 h).2.ne
    let hu := (QiWuZhang.isGapped h1 h2 h3).isGappedHamiltonian
    let hw := isGappedHamiltonian_spinDown h1 h2 h3
    let s : ℝ := if 0 < m then 1 else -1
    hallConductivity e ħ (spinUp m) hu.eigenvectors hu.energies hu.filled
        = -(s * e ^ 2 / (2 * π * ħ) : ℝ)
      ∧ hallConductivity e ħ (spinDown m) hw.eigenvectors hw.energies hw.filled
        = (s * e ^ 2 / (2 * π * ħ) : ℝ) := by
  intro h1 h2 h3 hu hw s
  have hC : chernNumber (lowerBand (d m)) = (s : ℂ) := by
    obtain ⟨hl, hr⟩ := abs_lt.1 h
    rcases lt_or_gt_of_ne h2 with hm | hm
    · rw [QiWuZhang.chernNumber_of_neg_two_lt_of_neg hl hm]
      simp [s, not_lt.2 hm.le]
    · rw [QiWuZhang.chernNumber_of_pos_of_lt_two hm hr]
      simp [s, hm]
  have hCu : chernNumber hu.filledBand = (s : ℂ) := by
    rw [← hC, ← (QiWuZhang.isGapped h1 h2 h3).filledBand_eq_lowerBand]
  have hCw : chernNumber hw.filledBand = -(s : ℂ) := by
    rw [chernNumber_spinDown h1 h2 h3, hC]
  constructor
  · change hallConductivity e ħ (twoBandHamiltonian (d m)) _ _ _ = _
    rw [hu.hallConductivity_eq, hCu]
    push_cast
    ring
  · rw [hw.hallConductivity_eq, hCw]
    push_cast
    ring

/-! ### Stability -/

section Stability

open scoped Matrix.Norms.L2Operator

/-- A perturbation smaller than the gap does not close it. -/
private theorem det_add_ne_zero (k : ℝ × ℝ) {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hA : ‖A‖ < dNorm (d m) k) : (bhzHamiltonian m k + A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  set c := dNorm (d m) k
  have hc : 0 < c := (norm_nonneg _).trans_lt hA
  set B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := (c : ℂ)⁻¹ • bhzHamiltonian m k with hB
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hBu : Bᴴ * B = 1 := by
    have h : Bᴴ = B := by
      rw [hB, conjTranspose_smul, (isHermitian_bhzHamiltonian m k).eq, star_inv₀,
        Complex.star_def, conj_ofReal]
    rw [h, hB, Matrix.smul_mul, Matrix.mul_smul, bhzHamiltonian_mul_self, smul_smul, smul_smul]
    have e : (c : ℂ)⁻¹ * (c : ℂ)⁻¹ * ((c ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp
    rw [e, one_smul]
  have hBv : B *ᵥ v = ((-(c : ℂ)⁻¹) • A) *ᵥ v := by
    rw [add_mulVec] at hv
    rw [hB, smul_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul]
  have h1 : ‖WithLp.toLp 2 (B *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := by
    have h : (B *ᵥ v) ⬝ᵥ star (B *ᵥ v) = v ⬝ᵥ star v := by
      rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hBu, one_mulVec,
        dotProduct_comm]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp,
      EuclideanSpace.inner_toLp_toLp, h]
  have h2 : ‖WithLp.toLp 2 (((-(c : ℂ)⁻¹) • A) *ᵥ v)‖
      ≤ ‖(-(c : ℂ)⁻¹) • A‖ * ‖WithLp.toLp 2 v‖ :=
    l2_opNorm_mulVec _ (WithLp.toLp 2 v)
  rw [← hBv, h1, norm_smul, norm_neg, norm_inv, norm_real, Real.norm_of_nonneg hc.le] at h2
  have h4 : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.2 fun h => hv0 (congrArg WithLp.ofLp h)
  have h5 : c⁻¹ * ‖A‖ < 1 := by rwa [inv_mul_lt_one₀ hc]
  exact absurd h2 (not_le.2 (mul_lt_of_lt_one_left h4 h5))

/-- **The invariant is stable**: a perturbation `V(k)` with time reversal symmetry that is smaller
than the gap `|d(k)|` at every momentum keeps the system gapped and does not change `(-1)^ν`. It
may couple the two spins and break inversion symmetry. -/
theorem z2Invariant_perturbed (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2)
    {V : ℝ × ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hs : ∀ k, SmoothMatrixAt 2 V k) (hh : ∀ k, (V k).IsHermitian)
    (hp₁ : ∀ k, V (k + (2 * π, 0)) = V k) (hp₂ : ∀ k, V (k + (0, 2 * π)) = V k)
    (hsym : ∀ k, timeReversalMatrix * (V k).map (starRingEnd ℂ) * timeReversalMatrixᴴ = V (-k))
    (hsmall : ∀ k, ‖V k‖ < dNorm (d m) k) :
    ∃ hH : IsGappedHamiltonian (fun k => bhzHamiltonian m k + V k) 0,
      z2Invariant timeReversalMatrix hH.filledBand
        = z2Invariant timeReversalMatrix (bhzBand m) := by
  have h0 := isGappedHamiltonian_bhz h1 h2 h3
  have hG : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      IsGappedHamiltonian (fun k => bhzHamiltonian m k + (t : ℂ) • V k) 0 := by
    intro t ht
    refine ⟨fun k i j => (h0.smooth k i j).add (contDiffAt_const.mul (hs k i j)),
      fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · refine (h0.isHermitian k).add ?_
      rw [Matrix.IsHermitian, conjTranspose_smul, (hh k).eq, Complex.star_def, conj_ofReal]
    · simp only [h0.periodic_fst, hp₁]
    · simp only [h0.periodic_snd, hp₂]
    · rw [ofReal_zero, zero_smul, sub_zero]
      refine det_add_ne_zero k (lt_of_le_of_lt ?_ (hsmall k))
      rw [norm_smul, norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h := z2Invariant_filledBand_add (H := bhzHamiltonian m) (V := V) (μ := 0) hG
    (continuous_matrix fun i j => continuous_iff_continuousAt.2 fun k =>
      (h0.smooth k i j).continuousAt)
    (continuous_matrix fun i j => continuous_iff_continuousAt.2 fun k => (hs k i j).continuousAt)
    conjTranspose_timeReversalMatrix_mul timeReversalMatrix_mul_map_conj (symm_bhzHamiltonian m)
    hsym
  have e : ∀ (A B : ℝ × ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
      (hA : IsGappedHamiltonian A 0) (hB : IsGappedHamiltonian B 0), A = B →
      hA.filledBand = hB.filledBand := by
    rintro A _ hA hB rfl
    rfl
  have e1 : (fun k => bhzHamiltonian m k + ((1 : ℝ) : ℂ) • V k)
      = fun k => bhzHamiltonian m k + V k := by
    funext k
    rw [ofReal_one, one_smul]
  have e0 : (fun k => bhzHamiltonian m k + ((0 : ℝ) : ℂ) • V k) = bhzHamiltonian m := by
    funext k
    rw [ofReal_zero, zero_smul, add_zero]
  have hH : IsGappedHamiltonian (fun k => bhzHamiltonian m k + V k) 0 :=
    e1 ▸ hG 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hH, ?_⟩
  rw [e _ _ hH (hG 1 (right_mem_Icc.2 zero_le_one)) e1.symm, h,
    e _ _ (hG 0 (left_mem_Icc.2 zero_le_one)) h0 e0, filledBand_eq_bhzBand h1 h2 h3]

end Stability

end PhysicsMath.CondensedMatter.QuantumSpinHall.BHZ
