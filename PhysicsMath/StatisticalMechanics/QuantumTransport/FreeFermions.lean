module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import PhysicsMath.Mathematics.CoinTosses
public import PhysicsMath.Mathematics.ExteriorMatrix
public import PhysicsMath.Mathematics.FermiIntegrals
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Basic

/-!
# Independent fermions in finitely many modes

A fermion can be in one of finitely many modes, the elements of `ι`. The basis states of the Fock
space are the sets `S : Finset ι` of occupied modes, as in
`CondensedMatter/TopologicalChains/Fermions`, and operators on the Fock space are matrices in this
basis. A one-particle operator `A`, a matrix on the modes, has two second quantizations: the
multiplicative one `Γ(A) = exteriorMatrix A`, whose entries are the minors of `A` (for a unitary
`A` this is the evolution of many fermions, each of which evolves by `A`), and the additive one
`dΓ(A) = exteriorDeriv A`, the derivative of `Γ(1 + t A)` at `t = 0`.

For a Hermitian matrix `C` on the modes, `fermionState C` is the state of the Fock space in which
the eigenmodes of `C` are occupied independently, with the eigenvalues of `C` as probabilities.

## Physical assumptions
None is added. That the particles are fermions which do not interact, and that their state is
`fermionState C` for a given occupation matrix `0 ≤ C ≤ 1`, describes the system. Mean values are
`Tr (ρ X)`.

Not covered: interactions of the particles; states that are not of this form (superconductors);
infinitely many modes; the relation of `dΓ(A)` to the sum `∑ A_ij c_i† c_j`; the unitary
equivalence with `QuantumFieldTheory/FermionicFock`.

## Main definitions
- `IsOccupationMatrix`: `0 ≤ C ≤ 1`
- `fermionState C`

## Main results
- `trace_fermionState_mul_exteriorMatrix`: `Tr (ρ_C Γ(A)) = det (1 + C (A - 1))`
- `posSemidef_fermionState`, `trace_fermionState`
- `fermionState_eq_det_smul`: `ρ_C = det (1 - C) Γ(C (1 - C)⁻¹)` for `C < 1`
- `fermionState_conj`: a change of basis of the modes
- `fermionState_fermi`: the grand canonical state of `H = ∑ ε_k n_k` has Fermi's occupations
- `trace_fermionState_mul_exteriorDeriv`: `⟨dΓ(A)⟩ = Tr (C A)`
- `covariance_exteriorDeriv`: `⟨dΓ(A) dΓ(B)⟩ - ⟨dΓ(A)⟩⟨dΓ(B)⟩ = Tr (C A (1 - C) B)`

## References
- I. Klich, *An elementary derivation of Levitov's formula*, in *Quantum Noise in Mesoscopic
  Physics* (2003), p. 397
-/

@[expose] public section

open Matrix Finset Filter Topology PhysicsMath.Mathematics
open scoped ComplexOrder

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {C A B U : Matrix ι ι ℂ}

/-! ### Diagonalization -/

/-- A Hermitian matrix in terms of its eigenvectors and eigenvalues. -/
theorem exists_eq_mul_diagonal_mul (hC : C.IsHermitian) :
    ∃ U : Matrix ι ι ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      C = U * diagonal (fun i => (hC.eigenvalues i : ℂ)) * Uᴴ :=
  ⟨hC.eigenvectorUnitary, Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _,
    hC.spectral_theorem⟩

private theorem conj_diagonal_mul (hU : Uᴴ * U = 1) (a b : ι → ℂ) :
    U * diagonal a * Uᴴ * (U * diagonal b * Uᴴ) = U * diagonal (fun i => a i * b i) * Uᴴ := by
  rw [← diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

private theorem one_sub_conj_diagonal (hU : U * Uᴴ = 1) (a : ι → ℂ) :
    1 - U * diagonal a * Uᴴ = U * diagonal (fun i => 1 - a i) * Uᴴ := by
  rw [← diagonal_sub, diagonal_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]

private theorem det_conj_diagonal (hU : U * Uᴴ = 1) (a : ι → ℂ) :
    (U * diagonal a * Uᴴ).det = ∏ i, a i := by
  rw [det_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.one_mul, det_diagonal]

/-! ### The state -/

/-- The occupation matrices: `0 ≤ C ≤ 1`. -/
structure IsOccupationMatrix (C : Matrix ι ι ℂ) : Prop where
  /-- No mode has a negative mean occupation. -/
  nonneg : C.PosSemidef
  /-- No mode holds more than one fermion. -/
  le_one : (1 - C).PosSemidef

omit [Fintype ι] in
theorem IsOccupationMatrix.isHermitian (hC : IsOccupationMatrix C) : C.IsHermitian :=
  hC.nonneg.isHermitian

/-- The eigenvalues of an occupation matrix are probabilities. -/
theorem IsOccupationMatrix.eigenvalues_mem_Icc (hC : IsOccupationMatrix C) (i : ι) :
    hC.isHermitian.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hC.nonneg.eigenvalues_nonneg i, ?_⟩
  set v := hC.isHermitian.eigenvectorBasis i
  have h := hC.le_one.re_dotProduct_nonneg (⇑v)
  have hv : star (⇑v) ⬝ᵥ ⇑v = 1 := by
    have h1 := hC.isHermitian.eigenvectorBasis.inner_eq_one i
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  rw [sub_mulVec, one_mulVec, hC.isHermitian.mulVec_eigenvectorBasis, dotProduct_sub,
    dotProduct_smul, hv] at h
  simpa using h

omit [Fintype ι] in
/-- A diagonal matrix of probabilities is an occupation matrix. -/
theorem isOccupationMatrix_diagonal {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) :
    IsOccupationMatrix (diagonal fun i => (p i : ℂ)) := by
  constructor
  · refine PosSemidef.diagonal fun i => ?_
    change (0 : ℂ) ≤ (p i : ℂ)
    exact Complex.zero_le_real.2 (h0 i)
  · rw [← diagonal_one, diagonal_sub]
    refine PosSemidef.diagonal fun i => ?_
    change (0 : ℂ) ≤ 1 - (p i : ℂ)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 (h1 i))

open Classical in
/-- The **state of independent fermions** with the occupation matrix `C`: the eigenmodes of `C`
are occupied independently, with the eigenvalues as probabilities. It is zero if `C` is not
Hermitian. -/
noncomputable def fermionState (C : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  if h : C.IsHermitian then
    exteriorMatrix (h.eigenvectorUnitary : Matrix ι ι ℂ)
      * diagonal (coinWeight fun i => (h.eigenvalues i : ℂ))
      * (exteriorMatrix (h.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ
  else 0

private theorem isHermitian_conj_diagonal (U : Matrix ι ι ℂ) (p : ι → ℝ) :
    (U * diagonal (fun i => (p i : ℂ)) * Uᴴ).IsHermitian :=
  isHermitian_mul_mul_conjTranspose U
    (isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (p i)))

private theorem exteriorMatrix_conj_eq_det_smul (hU : U * Uᴴ = 1) (p : ι → ℂ)
    (hp : ∀ i, 1 - p i ≠ 0) :
    exteriorMatrix U * diagonal (coinWeight p) * (exteriorMatrix U)ᴴ
      = (1 - U * diagonal p * Uᴴ).det • exteriorMatrix
          (U * diagonal p * Uᴴ * (1 - U * diagonal p * Uᴴ)⁻¹) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  have hinv : (1 - U * diagonal p * Uᴴ)⁻¹ = U * diagonal (fun i => (1 - p i)⁻¹) * Uᴴ := by
    refine inv_eq_right_inv ?_
    rw [one_sub_conj_diagonal hU, conj_diagonal_mul hU']
    simp only [mul_inv_cancel₀ (hp _), diagonal_one, Matrix.mul_one, hU]
  have hw : coinWeight p = (∏ i, (1 - p i)) • fun S => ∏ i ∈ S, p i * (1 - p i)⁻¹ := by
    funext S
    rw [Pi.smul_apply, smul_eq_mul, coinWeight, ← prod_mul_prod_compl S fun i => 1 - p i,
      prod_mul_distrib, prod_inv_distrib]
    field_simp [prod_ne_zero_iff.2 fun i (_ : i ∈ S) => hp i]
  rw [hinv, conj_diagonal_mul hU', det_one_sub_eq hU, exteriorMatrix_mul, exteriorMatrix_mul,
    exteriorMatrix_diagonal, exteriorMatrix_conjTranspose, hw, diagonal_smul, Matrix.mul_smul,
    Matrix.smul_mul]
where
  det_one_sub_eq (hU : U * Uᴴ = 1) : (1 - U * diagonal p * Uᴴ).det = ∏ i, (1 - p i) := by
    rw [one_sub_conj_diagonal hU, det_conj_diagonal hU]

/-- **The state does not depend on the choice of the eigenbasis.** -/
theorem fermionState_eq_of_diagonal (hU : U * Uᴴ = 1) (p : ι → ℝ)
    (hC : C = U * diagonal (fun i => (p i : ℂ)) * Uᴴ) :
    fermionState C
      = exteriorMatrix U * diagonal (coinWeight fun i => (p i : ℂ)) * (exteriorMatrix U)ᴴ := by
  have hh : C.IsHermitian := hC ▸ isHermitian_conj_diagonal U p
  obtain ⟨V, hV, -, hCV⟩ := exists_eq_mul_diagonal_mul hh
  set q := hh.eigenvalues
  have hstate : fermionState C
      = exteriorMatrix (hh.eigenvectorUnitary : Matrix ι ι ℂ)
        * diagonal (coinWeight fun i => (q i : ℂ))
        * (exteriorMatrix (hh.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := dite_eq_left hh
  set W := (hh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : W * Wᴴ = 1 := Unitary.coe_mul_star_self _
  have hCW : C = W * diagonal (fun i => (q i : ℂ)) * Wᴴ := hh.spectral_theorem
  rw [hstate]
  -- Both sides are limits of the same function of `(1 - ε) C`.
  set F : Matrix ι ι ℂ → (ι → ℝ) → ℝ → Matrix (Finset ι) (Finset ι) ℂ := fun V r ε =>
    exteriorMatrix V * diagonal (coinWeight fun i => (((1 - ε) * r i : ℝ) : ℂ))
      * (exteriorMatrix V)ᴴ with hF
  have hlim : ∀ V r, Tendsto (F V r) (𝓝[>] 0) (𝓝 (exteriorMatrix V
      * diagonal (coinWeight fun i => (r i : ℂ)) * (exteriorMatrix V)ᴴ)) := by
    intro V r
    have hc : Continuous (F V r) := by
      refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
        continuous_const
      refine continuous_pi fun S => ?_
      unfold coinWeight
      fun_prop
    have h0 := hc.tendsto 0
    simp only [hF, sub_zero, one_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ r : ι → ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 1 - (((1 - ε) * r i : ℝ) : ℂ) ≠ 0 := by
    intro r
    rw [eventually_all]
    intro i
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε) * r i ≠ 1 := by
      by_cases hr : r i = 1
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [hr, mul_one]
        exact (sub_lt_self 1 hε).ne
      · have h0 : Tendsto (fun ε : ℝ => (1 - ε) * r i) (𝓝 0) (𝓝 (r i)) := by
          have hc : Continuous fun ε : ℝ => (1 - ε) * r i := by fun_prop
          simpa using hc.tendsto 0
        exact (h0.eventually_ne hr).filter_mono nhdsWithin_le_nhds
    filter_upwards [h] with ε hε
    rw [sub_ne_zero]
    exact_mod_cast hε.symm
  have hscale : ∀ (V : Matrix ι ι ℂ) (r : ι → ℝ), C = V * diagonal (fun i => (r i : ℂ)) * Vᴴ →
      ∀ ε : ℝ, V * diagonal (fun i => (((1 - ε) * r i : ℝ) : ℂ)) * Vᴴ = ((1 - ε : ℝ) : ℂ) • C := by
    intro V r h ε
    have hd : (fun i => (((1 - ε) * r i : ℝ) : ℂ)) = ((1 - ε : ℝ) : ℂ) • fun i => (r i : ℂ) := by
      funext i
      rw [Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
    rw [hd, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, ← h]
  refine tendsto_nhds_unique ((hlim W q).congr' ?_) (hlim U p)
  filter_upwards [hev q, hev p] with ε hq hp
  simp only [hF]
  rw [exteriorMatrix_conj_eq_det_smul hW _ hq, exteriorMatrix_conj_eq_det_smul hU _ hp,
    hscale W q hCW, hscale U p hC]

/-- The state of diagonal occupations is the product distribution on the occupation basis. -/
theorem fermionState_diagonal (p : ι → ℝ) :
    fermionState (diagonal fun i => (p i : ℂ)) = diagonal (coinWeight fun i => (p i : ℂ)) := by
  rw [fermionState_eq_of_diagonal (U := 1) (by simp) p (by simp)]
  simp

/-- **A change of the basis of the modes** changes the state by `Γ(U)`. -/
theorem fermionState_conj (hU : U * Uᴴ = 1) (hC : C.IsHermitian) :
    fermionState (U * C * Uᴴ)
      = exteriorMatrix U * fermionState C * (exteriorMatrix U)ᴴ := by
  obtain ⟨V, hV, -, hCV⟩ := exists_eq_mul_diagonal_mul hC
  have hUV : (U * V) * (U * V)ᴴ = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, hU]
  rw [fermionState_eq_of_diagonal hUV hC.eigenvalues, fermionState_eq_of_diagonal hV
    hC.eigenvalues hCV, exteriorMatrix_mul, conjTranspose_mul]
  · simp only [Matrix.mul_assoc]
  · rw [conjTranspose_mul]
    conv_lhs => rw [hCV]
    simp only [Matrix.mul_assoc]

/-- **The trace formula**: `Tr (ρ_C Γ(A)) = det (1 + C (A - 1))`. -/
theorem trace_fermionState_mul_exteriorMatrix (hC : C.IsHermitian) (A : Matrix ι ι ℂ) :
    (fermionState C * exteriorMatrix A).trace = (1 + C * (A - 1)).det := by
  obtain ⟨U, hU, hU', hCU⟩ := exists_eq_mul_diagonal_mul hC
  set p : ι → ℂ := fun i => (hC.eigenvalues i : ℂ)
  rw [fermionState_eq_of_diagonal hU hC.eigenvalues hCU, ← exteriorMatrix_conjTranspose]
  have h1 : (exteriorMatrix U * diagonal (coinWeight p) * exteriorMatrix Uᴴ
        * exteriorMatrix A).trace
      = (diagonal (coinWeight p) * exteriorMatrix (Uᴴ * A * U)).trace := by
    rw [exteriorMatrix_mul, exteriorMatrix_mul]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : (diagonal (coinWeight p) * exteriorMatrix (Uᴴ * A * U)).trace
      = (diagonal (fun i => 1 - p i) + diagonal p * (Uᴴ * A * U)).det := by
    rw [det_diagonal_add_diagonal_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [diag_apply, diagonal_mul, coinWeight, mul_comm (∏ i ∈ S, p i)]
  have h3 : diagonal (fun i => 1 - p i) + diagonal p * (Uᴴ * A * U)
      = Uᴴ * (1 + C * (A - 1)) * U := by
    have h : Uᴴ * C = diagonal p * Uᴴ := by
      rw [hCU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ C, h, Matrix.add_mul, hU',
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc (diagonal p) Uᴴ U, hU',
      Matrix.mul_one, ← diagonal_sub, diagonal_one]
    simp only [Matrix.mul_assoc]
    abel
  rw [h1, h2, h3, det_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- The state is positive. -/
theorem posSemidef_fermionState (hC : IsOccupationMatrix C) : (fermionState C).PosSemidef := by
  obtain ⟨U, hU, -, hCU⟩ := exists_eq_mul_diagonal_mul hC.isHermitian
  rw [fermionState_eq_of_diagonal hU _ hCU]
  refine (PosSemidef.diagonal fun S => ?_).mul_mul_conjTranspose_same _
  have h := hC.eigenvalues_mem_Icc
  have hw : (coinWeight fun i => (hC.isHermitian.eigenvalues i : ℂ)) S
      = ((coinWeight hC.isHermitian.eigenvalues S : ℝ) : ℂ) :=
    (map_coinWeight Complex.ofRealHom _ S).symm
  rw [Pi.zero_apply, hw, Complex.zero_le_real]
  exact mul_nonneg (prod_nonneg fun i _ => (h i).1)
    (prod_nonneg fun i _ => sub_nonneg.2 (h i).2)

/-- The state is normalized. -/
theorem trace_fermionState (hC : C.IsHermitian) : (fermionState C).trace = 1 := by
  have h := trace_fermionState_mul_exteriorMatrix hC 1
  rwa [exteriorMatrix_one, Matrix.mul_one, sub_self, Matrix.mul_zero, add_zero, det_one] at h

/-- For `C < 1` the state is `det (1 - C) Γ(C (1 - C)⁻¹)`. -/
theorem fermionState_eq_det_smul (hC : C.IsHermitian) (h1 : (1 - C).PosDef) :
    fermionState C = (1 - C).det • exteriorMatrix (C * (1 - C)⁻¹) := by
  obtain ⟨U, hU, -, hCU⟩ := exists_eq_mul_diagonal_mul hC
  have hp : ∀ i, 1 - (hC.eigenvalues i : ℂ) ≠ 0 := by
    have hdet : (1 - C).det = ∏ i, (1 - (hC.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hCU]
      rw [one_sub_conj_diagonal hU, det_conj_diagonal hU]
    intro i
    exact prod_ne_zero_iff.1 (hdet ▸ h1.det_pos.ne') i (mem_univ i)
  rw [fermionState_eq_of_diagonal hU _ hCU, exteriorMatrix_conj_eq_det_smul hU _ hp, ← hCU]

/-! ### Thermal equilibrium -/

open StatisticalMechanics.Canonical StatisticalMechanics.GrandCanonical Real in
/-- **Fermi's distribution**: the grand canonical state of the Hamiltonian `∑ ε_k n_k` is the
state of independent fermions whose occupation matrix is Fermi's function of the one-particle
Hamiltonian `diag ε`. -/
theorem fermionState_fermi (ε : ι → ℝ) (β μ : ℝ) :
    fermionState (diagonal fun i => (fermi (β * (ε i - μ)) : ℂ))
      = diagonal fun S => (grandCanonical (fun T => ∑ i ∈ T, ε i)
          (fun T => (T.card : ℝ)) β μ S : ℂ) := by
  rw [fermionState_diagonal]
  congr 1
  funext S
  have hw : (coinWeight fun i => (fermi (β * (ε i - μ)) : ℂ)) S
      = ((coinWeight (fun i => fermi (β * (ε i - μ))) S : ℝ) : ℂ) :=
    (map_coinWeight Complex.ofRealHom _ S).symm
  rw [hw, Complex.ofReal_inj]
  set x : ι → ℝ := fun i => exp (-(β * (ε i - μ))) with hx
  have hx1 : ∀ i, 1 + x i ≠ 0 := fun i => (add_pos one_pos (exp_pos _)).ne'
  have hf : ∀ i, fermi (β * (ε i - μ)) = x i * (1 + x i)⁻¹ ∧
      1 - fermi (β * (ε i - μ)) = (1 + x i)⁻¹ := by
    intro i
    have h : fermi (β * (ε i - μ)) = x i * (1 + x i)⁻¹ := by
      rw [fermi, hx]
      simp only [exp_neg]
      field_simp
    refine ⟨h, ?_⟩
    rw [h]
    field_simp [hx1 i]
    ring
  have hweight : ∀ T : Finset ι,
      exp (-β * grandEnergy (fun T => ∑ i ∈ T, ε i) (fun T => (T.card : ℝ)) μ T)
        = ∏ i ∈ T, x i := by
    intro T
    rw [← exp_sum]
    congr 1
    simp only [grandEnergy, sum_neg_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hZ : ∑ T : Finset ι, ∏ i ∈ T, x i = ∏ i, (1 + x i) := by
    rw [prod_one_add, powerset_univ]
  rw [grandCanonical, canonical, partitionFunction]
  simp only [hweight]
  rw [hZ, coinWeight, prod_congr rfl fun i _ => (hf i).1, prod_congr rfl fun i _ => (hf i).2,
    prod_mul_distrib, mul_assoc, prod_mul_prod_compl S fun i => (1 + x i)⁻¹, prod_inv_distrib,
    div_eq_mul_inv]

/-! ### One-particle observables -/

/-- **The mean value of a one-particle observable**: `⟨dΓ(A)⟩ = Tr (C A)`. -/
theorem trace_fermionState_mul_exteriorDeriv (hC : C.IsHermitian) (A : Matrix ι ι ℂ) :
    (fermionState C * exteriorDeriv A).trace = (C * A).trace := by
  have h1 : HasDerivAt (fun t : ℂ => (fermionState C * exteriorMatrix (1 + t • A)).trace)
      (fermionState C * exteriorDeriv A).trace 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun S _ => HasDerivAt.fun_sum fun T _ =>
      (hasDerivAt_exteriorMatrix_one_add_smul A T S).const_mul _
  have h2 : (fun t : ℂ => (fermionState C * exteriorMatrix (1 + t • A)).trace)
      = fun t => (1 + t • (C * A)).det := by
    funext t
    rw [trace_fermionState_mul_exteriorMatrix hC, add_sub_cancel_left, Matrix.mul_smul]
  exact h1.unique (h2 ▸ hasDerivAt_det_one_add_smul (C * A))
where
  hasDerivAt_det_one_add_smul (M : Matrix ι ι ℂ) :
      HasDerivAt (fun t : ℂ => (1 + t • M).det) M.trace 0 := by
    have h : ∀ t : ℂ, (1 + t • M).det
        = (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C).det.eval t := by
      intro t
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      split_ifs <;> simp
    rw [funext h, ← derivative_det_one_add_X_smul M]
    exact Polynomial.hasDerivAt _ 0

omit [LinearOrder ι] in
private theorem hasDerivAt_trace_mul {X Y : ℂ → Matrix ι ι ℂ} {X' Y' : Matrix ι ι ℂ} {s : ℂ}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) s)
    (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) s) :
    HasDerivAt (fun s => (X s * Y s).trace) ((X' * Y s).trace + (X s * Y').trace) s := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ← sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hX i j).mul (hY j i)

/-- Jacobi's formula at an invertible matrix. -/
private theorem hasDerivAt_det_add_smul {M : Matrix ι ι ℂ} (hM : M.det ≠ 0) (N : Matrix ι ι ℂ) :
    HasDerivAt (fun t : ℂ => (M + t • N).det) (M.adjugate * N).trace 0 := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hM
  have h : (fun t : ℂ => (M + t • N).det) = fun t => M.det * (1 + t • (M⁻¹ * N)).det := by
    funext t
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      mul_nonsing_inv_cancel_left M N hu]
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  rw [h, hadj, Matrix.smul_mul, trace_smul, smul_eq_mul]
  exact (trace_fermionState_mul_exteriorDeriv.hasDerivAt_det_one_add_smul _).const_mul _

omit [Fintype ι] [LinearOrder ι] in
private theorem hasDerivAt_smul_apply (X : Matrix ι ι ℂ) (s : ℂ) (i j : ι) :
    HasDerivAt (fun s : ℂ => (s • X) i j) (X i j) s := by
  simpa using (hasDerivAt_id' s).mul_const (X i j)

/-- The derivative of the adjugate at the identity. -/
private theorem hasDerivAt_adjugate_one_add_smul (A : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun s : ℂ => (1 + s • A).adjugate i j)
      ((A.trace • (1 : Matrix ι ι ℂ) - A) i j) 0 := by
  set M : ℂ → Matrix ι ι ℂ := fun s => 1 + s • A with hM
  have hMd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0 := fun i j =>
    (hasDerivAt_smul_apply A 0 i j).const_add _
  have hadj : ∀ i j, DifferentiableAt ℂ (fun s => (M s).adjugate i j) 0 := by
    intro i j
    simp only [adjugate_apply, det_apply']
    refine DifferentiableAt.fun_sum fun σ _ => (DifferentiableAt.fun_finsetProd
      fun k _ => ?_).const_mul _
    simp only [updateRow_apply]
    split_ifs
    · exact differentiableAt_const _
    · exact (hMd _ _).differentiableAt
  set D : Matrix ι ι ℂ := Matrix.of fun i j => deriv (fun s => (M s).adjugate i j) 0
  have hD : ∀ i j, HasDerivAt (fun s => (M s).adjugate i j) (D i j) 0 := fun i j =>
    (hadj i j).hasDerivAt
  have hDval : D = A.trace • 1 - A := by
    have h : A + D = A.trace • 1 := by
      ext i j
      have hM0 : M 0 = 1 := by simp [hM]
      have h1 : HasDerivAt (fun s => (M s * (M s).adjugate) i j)
          ((A * (M 0).adjugate) i j + (M 0 * D) i j) 0 := by
        simp only [Matrix.mul_apply, ← sum_add_distrib]
        exact HasDerivAt.fun_sum fun k _ => (hMd i k).mul (hD k j)
      have h2 : (fun s => (M s * (M s).adjugate) i j)
          = fun s => (M s).det * (1 : Matrix ι ι ℂ) i j := by
        funext s
        rw [mul_adjugate, Matrix.smul_apply, smul_eq_mul]
      rw [hM0, adjugate_one, Matrix.mul_one, Matrix.one_mul] at h1
      exact h1.unique (h2 ▸ (trace_fermionState_mul_exteriorDeriv.hasDerivAt_det_one_add_smul
        A).mul_const _)
    exact eq_sub_of_add_eq' h
  rw [← hDval]
  exact hD i j

/-- The expectation value of `Γ(1 + s A) dΓ(B)`, where `1 + s C A` is invertible. -/
private theorem trace_fermionState_mul_exteriorDeriv_eq_adjugate (hC : C.IsHermitian)
    (A B : Matrix ι ι ℂ) {s : ℂ} (hs : (1 + s • (C * A)).det ≠ 0) :
    (fermionState C * exteriorMatrix (1 + s • A) * exteriorDeriv B).trace
      = ((1 + s • (C * A)).adjugate * (C * ((1 + s • A) * B))).trace := by
  set ρ := fermionState C
  have h1 : HasDerivAt
      (fun t : ℂ => (ρ * exteriorMatrix (1 + s • A) * exteriorMatrix (1 + t • B)).trace)
      (ρ * exteriorMatrix (1 + s • A) * exteriorDeriv B).trace 0 := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply (N := exteriorMatrix _),
      Matrix.mul_apply (N := exteriorDeriv B)]
    exact HasDerivAt.fun_sum fun S _ => HasDerivAt.fun_sum fun T _ =>
      (hasDerivAt_exteriorMatrix_one_add_smul B T S).const_mul _
  have h2 : (fun t : ℂ => (ρ * exteriorMatrix (1 + s • A) * exteriorMatrix (1 + t • B)).trace)
      = fun t => ((1 + s • (C * A)) + t • (C * ((1 + s • A) * B))).det := by
    funext t
    have h : (1 + s • A) * (1 + t • B) - 1 = s • A + t • ((1 + s • A) * B) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      abel
    rw [Matrix.mul_assoc, ← exteriorMatrix_mul, trace_fermionState_mul_exteriorMatrix hC, h,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← add_assoc]
  exact h1.unique (h2 ▸ hasDerivAt_det_add_smul hs _)

/-- **The covariance of two one-particle observables**:
`⟨dΓ(A) dΓ(B)⟩ - ⟨dΓ(A)⟩ ⟨dΓ(B)⟩ = Tr (C A (1 - C) B)`. -/
theorem covariance_exteriorDeriv (hC : C.IsHermitian) (A B : Matrix ι ι ℂ) :
    (fermionState C * (exteriorDeriv A * exteriorDeriv B)).trace
        - (fermionState C * exteriorDeriv A).trace * (fermionState C * exteriorDeriv B).trace
      = (C * A * (1 - C) * B).trace := by
  set ρ := fermionState C
  set M : ℂ → Matrix ι ι ℂ := fun s => 1 + s • (C * A) with hM
  set N : ℂ → Matrix ι ι ℂ := fun s => C * ((1 + s • A) * B) with hN
  -- the derivative in the second variable
  set G : ℂ → ℂ := fun s => (ρ * exteriorMatrix (1 + s • A) * exteriorDeriv B).trace with hG
  have hNd : ∀ i j, HasDerivAt (fun s => N s i j) ((C * (A * B)) i j) 0 := by
    intro i j
    have h : (fun s => N s i j) = fun s => (C * B) i j + (s • (C * (A * B))) i j := by
      funext s
      rw [hN]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_apply]
    rw [h]
    exact (hasDerivAt_smul_apply (C * (A * B)) 0 i j).const_add _
  have hdetM : HasDerivAt (fun s => (M s).det) (C * A).trace 0 :=
    trace_fermionState_mul_exteriorDeriv.hasDerivAt_det_one_add_smul _
  have hM0 : M 0 = 1 := by simp [hM]
  have hN0 : N 0 = C * B := by simp [hN]
  have hne : ∀ᶠ s in 𝓝 (0 : ℂ), (M s).det ≠ 0 :=
    hdetM.continuousAt.eventually_ne (by rw [hM0, det_one]; exact one_ne_zero)
  have hGadj : G =ᶠ[𝓝 0] fun s => ((M s).adjugate * N s).trace := by
    filter_upwards [hne] with s hs
    exact trace_fermionState_mul_exteriorDeriv_eq_adjugate hC A B hs
  have hD := hasDerivAt_adjugate_one_add_smul (C * A)
  have hG' : HasDerivAt G (ρ * (exteriorDeriv A * exteriorDeriv B)).trace 0 := by
    simp only [hG, ← Matrix.mul_assoc ρ (exteriorDeriv A)]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply (N := exteriorDeriv B),
      Matrix.mul_apply (M := ρ)]
    exact HasDerivAt.fun_sum fun S _ => HasDerivAt.fun_sum fun T _ =>
      (HasDerivAt.fun_sum fun R _ =>
        (hasDerivAt_exteriorMatrix_one_add_smul A R T).const_mul _).mul_const _
  have h := (hasDerivAt_trace_mul (X := fun s => (M s).adjugate) hD hNd).congr_of_eventuallyEq hGadj
  rw [hG'.unique h, trace_fermionState_mul_exteriorDeriv hC,
    trace_fermionState_mul_exteriorDeriv hC, hM0, hN0, adjugate_one, Matrix.one_mul,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub]
  simp only [Matrix.mul_assoc]
  ring

end PhysicsMath.StatisticalMechanics.QuantumTransport
