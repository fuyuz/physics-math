module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.QuantumMechanics.ManyElectrons.Exchange
public import PhysicsMath.QuantumMechanics.ManyElectrons.GroundState

/-!
# The equation of Hartree and Fock

The energy `ℰ(γ)` is stationary under the unitary changes `γ ↦ e^{tA} γ e^{-tA}` of the orbitals
exactly if the **Fock operator**

`F_γ = h + ∑_y W(·, y) γ(y, y) - W γ` (the last product entrywise)

commutes with `γ`. Then the orbitals can be chosen as eigenvectors, `F_γ φ_i = ε_i φ_i`, and
`ℰ = ½ ∑_i (ε_i + ⟨φ_i, h φ_i⟩)`.

## Physical assumptions
Those of `HartreeFock.lean`; in particular `ℰ` is the energy in **the approximation of Hartree and
Fock**.

## Main definitions
- `fockMatrix h W γ`
- `IsHartreeFockMinimum h W Φ`

## Main results
- `hartreeFockEnergy_add`: the energy is quadratic in `γ`, with the gradient `F_γ`
- `hasDerivAt_hartreeFockEnergy_rotate`, `stationary_iff_commute`: **the equation of Hartree and
  Fock** `[F_γ, γ] = 0`
- `exists_eigenorbitals`, `hartreeFockEnergy_eq_sum_eigenvalues`
- `exists_isHartreeFockMinimum`, `IsHartreeFockMinimum.commute`,
  `groundEnergy_le_hartreeFockEnergy`

## References
- V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*,
  Z. Phys. 61, 126 (1930)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X] {Φ : Matrix X (Fin N) ℂ}
  {γ δ h : Matrix X X ℂ} {W : X → X → ℝ}

/-- The **Fock operator** of the density matrix `γ`. -/
noncomputable def fockMatrix (h : Matrix X X ℂ) (W : X → X → ℝ) (γ : Matrix X X ℂ) :
    Matrix X X ℂ :=
  h + diagonal (fun x => ∑ y, (W x y : ℂ) * γ y y) - Matrix.of fun x y => (W x y : ℂ) * γ x y

theorem isHermitian_fockMatrix (hh : h.IsHermitian) (hW : ∀ x y, W x y = W y x)
    (hγ : γ.IsHermitian) : (fockMatrix h W γ).IsHermitian := by
  refine (hh.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => ?_))).sub
    (Matrix.IsHermitian.ext fun x y => ?_)
  · simp only [Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
    exact sum_congr rfl fun y _ => by rw [← Complex.star_def, hγ.apply]
  · rw [of_apply, of_apply, star_mul', hγ.apply, Complex.star_def, Complex.conj_ofReal, hW]

/-- The trace of `F_γ δ` in terms of the interaction form. -/
theorem trace_fockMatrix_mul (h : Matrix X X ℂ) (hW : ∀ x y, W x y = W y x)
    (γ δ : Matrix X X ℂ) :
    trace (fockMatrix h W γ * δ) = trace (h * δ) + exchangeForm W γ δ := by
  have direct : trace (diagonal (fun x => ∑ y, (W x y : ℂ) * γ y y) * δ)
      = ∑ x, ∑ y, (W x y : ℂ) * (γ x x * δ y y) := by
    simp only [trace, diag_apply, diagonal_mul, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hW y x]; ring
  have exch : trace ((Matrix.of fun x y => (W x y : ℂ) * γ x y) * δ)
      = ∑ x, ∑ y, (W x y : ℂ) * (γ x y * δ y x) := by
    simp only [trace, diag_apply, Matrix.mul_apply, of_apply, mul_assoc]
  rw [fockMatrix, Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, direct, exch,
    exchangeForm, add_sub_assoc]
  simp only [mul_sub, sum_sub_distrib]

omit [DecidableEq X] in
theorem exchangeForm_comm (hW : ∀ x y, W x y = W y x) (γ δ : Matrix X X ℂ) :
    exchangeForm W γ δ = exchangeForm W δ γ := by
  unfold exchangeForm
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hW y x]; ring

/-- **The energy is quadratic in `γ`**, and its gradient is the Fock operator. -/
theorem hartreeFockEnergy_add (hW : ∀ x y, W x y = W y x) (γ δ : Matrix X X ℂ) :
    hartreeFockEnergy h W (γ + δ)
      = hartreeFockEnergy h W γ + (trace (fockMatrix h W γ * δ)).re
        + (exchangeForm W δ δ).re / 2 := by
  have e : exchangeForm W (γ + δ) (γ + δ)
      = exchangeForm W γ γ + exchangeForm W γ δ + exchangeForm W δ γ + exchangeForm W δ δ := by
    simp only [exchangeForm, Matrix.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [hartreeFockEnergy, hartreeFockEnergy, e, trace_fockMatrix_mul h hW,
    exchangeForm_comm hW δ γ, Matrix.mul_add, trace_add]
  simp only [Complex.add_re]
  ring

/-! ### Stationarity -/

private theorem hasDerivAt_entry {f : ℝ → Matrix X X ℂ} {f' : Matrix X X ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (x y : X) : HasDerivAt (fun s => f s x y) (f' x y) t := by
  have c : Continuous (Matrix.entryLinearMap ℝ ℂ x y) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (ContinuousLinearMap.mk (Matrix.entryLinearMap ℝ ℂ x y) c).hasFDerivAt.comp_hasDerivAt
    t hf

omit [DecidableEq X] in
private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

/-- **The derivative of the energy** along `e^{tA} γ e^{-tA}` is `Re tr(F_γ [A, γ])`. -/
theorem hasDerivAt_hartreeFockEnergy_rotate (hW : ∀ x y, W x y = W y x) (A γ : Matrix X X ℂ) :
    HasDerivAt (fun t : ℝ => hartreeFockEnergy h W (exp (t • A) * γ * exp (t • -A)))
      (trace (fockMatrix h W γ * (A * γ - γ * A))).re 0 := by
  set g : ℝ → Matrix X X ℂ := fun t => exp (t • A) * γ * exp (t • -A) - γ with hg
  have g0 : g 0 = 0 := by simp [hg]
  have dg : HasDerivAt g (A * γ - γ * A) 0 := by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (0 : ℝ)
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (0 : ℝ)
    refine (((h1.mul_const γ).mul h2).sub_const γ).congr_deriv ?_
    simp only [zero_smul, exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg]
  have e : (fun t : ℝ => hartreeFockEnergy h W (exp (t • A) * γ * exp (t • -A)))
      = fun t => hartreeFockEnergy h W γ + (trace (fockMatrix h W γ * g t)).re
        + (exchangeForm W (g t) (g t)).re / 2 := by
    funext t
    rw [← hartreeFockEnergy_add hW]
    simp only [hg, add_sub_cancel]
  rw [e]
  have d1 : HasDerivAt (fun t => trace (fockMatrix h W γ * g t))
      (trace (fockMatrix h W γ * (A * γ - γ * A))) 0 := by
    simp only [trace, diag_apply, Matrix.mul_apply (M := fockMatrix h W γ)]
    exact HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      (hasDerivAt_entry dg y x).const_mul _
  have d2 : HasDerivAt (fun t => exchangeForm W (g t) (g t)) 0 0 := by
    unfold exchangeForm
    have z : (∑ x : X, ∑ y : X, (0 : ℂ)) = 0 := by simp only [sum_const_zero]
    rw [← z]
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    have m := fun a b c d => (hasDerivAt_entry dg a b).mul (hasDerivAt_entry dg c d)
    refine (((m x x y y).sub (m x y y x)).const_mul (W x y : ℂ)).congr_deriv ?_
    simp only [g0, Matrix.zero_apply, mul_zero, zero_mul, add_zero, sub_self]
  refine (((hasDerivAt_re d1).const_add _).add ((hasDerivAt_re d2).div_const 2)).congr_deriv ?_
  simp

/-- **The equation of Hartree and Fock**: `ℰ(e^{tA} γ e^{-tA})` is stationary for all
anti-Hermitian `A` exactly if the Fock operator commutes with `γ`. -/
theorem stationary_iff_commute (hh : h.IsHermitian) (hW : ∀ x y, W x y = W y x)
    (hγ : γ.IsHermitian) :
    (∀ A : Matrix X X ℂ, Aᴴ = -A →
      HasDerivAt (fun t : ℝ => hartreeFockEnergy h W (exp (t • A) * γ * exp (t • -A))) 0 0)
      ↔ Commute (fockMatrix h W γ) γ := by
  set F := fockMatrix h W γ with hF
  have cyc : ∀ A : Matrix X X ℂ, trace (F * (A * γ - γ * A)) = trace ((γ * F - F * γ) * A) := by
    intro A
    rw [Matrix.mul_sub, Matrix.sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc F A γ,
      trace_mul_comm (F * A), ← Matrix.mul_assoc γ F A, ← Matrix.mul_assoc F γ A]
  constructor
  · intro H
    set C := γ * F - F * γ with hC
    have skew : Cᴴ = -C := by
      rw [hC, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hγ.eq,
        (isHermitian_fockMatrix hh hW hγ).eq, neg_sub]
    have zero := (hasDerivAt_hartreeFockEnergy_rotate (h := h) hW C γ).unique (H C skew)
    rw [← hF, cyc] at zero
    have : trace (Cᴴ * C) = 0 := by
      have nn := (posSemidef_conjTranspose_mul_self C).trace_nonneg
      refine Complex.ext ?_ (Complex.le_def.1 nn).2.symm
      rw [skew, Matrix.neg_mul, trace_neg, Complex.neg_re, zero, neg_zero, Complex.zero_re]
    rw [trace_conjTranspose_mul_self_eq_zero_iff, hC, sub_eq_zero] at this
    exact this.symm
  · intro H A _
    refine (hasDerivAt_hartreeFockEnergy_rotate hW A γ).congr_deriv ?_
    rw [← hF, cyc, H.eq, sub_self, Matrix.zero_mul, trace_zero, Complex.zero_re]

/-! ### The orbitals as eigenvectors -/

omit [DecidableEq X] in
/-- If `F_γ` commutes with `γ = Φ Φᴴ`, the orbitals can be chosen as eigenvectors of `F_γ`
without changing `γ`. -/
theorem exists_eigenorbitals {F : Matrix X X ℂ} (hF : F.IsHermitian) (hΦ : Φᴴ * Φ = 1)
    (hc : Commute F (densityMatrix Φ)) :
    ∃ (Ψ : Matrix X (Fin N) ℂ) (ε : Fin N → ℝ), Ψᴴ * Ψ = 1
      ∧ densityMatrix Ψ = densityMatrix Φ ∧ F * Ψ = Ψ * diagonal fun i => (ε i : ℂ) := by
  have hM : (Φᴴ * F * Φ).IsHermitian := isHermitian_conjTranspose_mul_mul Φ hF
  set U : Matrix (Fin N) (Fin N) ℂ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hU
  have U1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hM.eigenvectorUnitary.2
  have U2 : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hM.eigenvectorUnitary.2
  have FΦ : F * Φ = Φ * (Φᴴ * F * Φ) := by
    calc F * Φ = F * densityMatrix Φ * Φ := by
          rw [densityMatrix, Matrix.mul_assoc, Matrix.mul_assoc, hΦ, Matrix.mul_one]
      _ = Φ * (Φᴴ * F * Φ) := by
          rw [hc.eq, densityMatrix]
          simp only [Matrix.mul_assoc]
  have diag : Φᴴ * F * Φ * U = U * diagonal fun i => (hM.eigenvalues i : ℂ) := by
    have s := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at s
    conv_lhs => arg 1; rw [s]
    rw [Matrix.mul_assoc, star_eq_conjTranspose, ← hU, U1, Matrix.mul_one]
    rfl
  refine ⟨Φ * U, hM.eigenvalues, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᴴ, hΦ, Matrix.one_mul, U1]
  · rw [densityMatrix, densityMatrix, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, U2, Matrix.one_mul]
  · calc F * (Φ * U) = F * Φ * U := (Matrix.mul_assoc _ _ _).symm
      _ = Φ * (Φᴴ * F * Φ) * U := congrArg (· * U) FΦ
      _ = Φ * (Φᴴ * F * Φ * U) := Matrix.mul_assoc _ _ _
      _ = Φ * (U * diagonal fun i => (hM.eigenvalues i : ℂ)) := congrArg (Φ * ·) diag
      _ = Φ * U * diagonal fun i => (hM.eigenvalues i : ℂ) := (Matrix.mul_assoc _ _ _).symm

/-- **The energy of the self-consistent orbitals**: `ℰ = ½ ∑_i (ε_i + ⟨φ_i, h φ_i⟩)`. -/
theorem hartreeFockEnergy_eq_sum_eigenvalues (hW : ∀ x y, W x y = W y x) (hΦ : Φᴴ * Φ = 1)
    {ε : Fin N → ℝ}
    (he : fockMatrix h W (densityMatrix Φ) * Φ = Φ * diagonal fun i => (ε i : ℂ)) :
    hartreeFockEnergy h W (densityMatrix Φ) = (∑ i, (ε i + ((Φᴴ * h * Φ) i i).re)) / 2 := by
  have t1 : trace (fockMatrix h W (densityMatrix Φ) * densityMatrix Φ) = ∑ i, (ε i : ℂ) := by
    rw [densityMatrix, ← Matrix.mul_assoc, trace_mul_comm, ← densityMatrix, he, ← Matrix.mul_assoc,
      hΦ, Matrix.one_mul, trace_diagonal]
  have t2 : trace (h * densityMatrix Φ) = ∑ i, (Φᴴ * h * Φ) i i := by
    rw [densityMatrix, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    rfl
  rw [trace_fockMatrix_mul h hW] at t1
  have := congrArg Complex.re t1
  rw [Complex.add_re, Complex.re_sum] at this
  rw [hartreeFockEnergy, t2, Complex.re_sum, sum_add_distrib]
  rw [t2, Complex.re_sum] at this
  simp only [Complex.ofReal_re] at this
  linear_combination this / 2

/-! ### Minima -/

/-- A **minimum of the energy of Hartree and Fock**: orthonormal orbitals such that no others
have a lower energy. -/
structure IsHartreeFockMinimum (h : Matrix X X ℂ) (W : X → X → ℝ) (Φ : Matrix X (Fin N) ℂ) :
    Prop where
  /-- The orbitals are orthonormal. -/
  orthonormal : Φᴴ * Φ = 1
  /-- No orthonormal orbitals have a lower energy. -/
  le : ∀ Ψ : Matrix X (Fin N) ℂ, Ψᴴ * Ψ = 1 →
    hartreeFockEnergy h W (densityMatrix Φ) ≤ hartreeFockEnergy h W (densityMatrix Ψ)

/-- **The energy of Hartree and Fock is an upper bound** for the ground state energy. -/
theorem groundEnergy_le_hartreeFockEnergy (hΦ : Φᴴ * Φ = 1) :
    groundEnergy h W N ≤ hartreeFockEnergy h W (densityMatrix Φ) :=
  energy_slater hΦ h W ▸ groundEnergy_le (isState_slater hΦ)

/-- **There is a minimum** if there are at least `N` basis states. -/
theorem exists_isHartreeFockMinimum (hN : N ≤ Fintype.card X) (h : Matrix X X ℂ)
    (W : X → X → ℝ) : ∃ Φ : Matrix X (Fin N) ℂ, IsHartreeFockMinimum h W Φ := by
  set S : Set (X → Fin N → ℂ) := {Φ | (Matrix.of Φ)ᴴ * Matrix.of Φ = 1} with hS
  have closed : IsClosed S :=
    isClosed_eq (Continuous.matrix_mul (Continuous.matrix_conjTranspose continuous_id)
      continuous_id) continuous_const
  have bounded : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun Φ hΦ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have col : ∑ y, ‖Φ y i‖ ^ 2 = 1 := by
      have := congrFun (congrFun hΦ i) i
      rw [Matrix.mul_apply, one_apply_eq] at this
      refine Complex.ofReal_injective ?_
      rw [Complex.ofReal_one, ← this, Complex.ofReal_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [conjTranspose_apply, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
      rfl
    exact (sq_le_one_iff₀ (norm_nonneg _)).1
      (col ▸ single_le_sum (fun y _ => sq_nonneg ‖Φ y i‖) (mem_univ x))
  have cont : Continuous fun Φ : X → Fin N → ℂ =>
      hartreeFockEnergy h W (densityMatrix (Matrix.of Φ)) := by
    unfold hartreeFockEnergy exchangeForm densityMatrix trace Matrix.diag
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply]
    fun_prop
  have ne : S.Nonempty := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N) (β := X) (by simpa using hN)
    refine ⟨(1 : Matrix X X ℂ).submatrix id f, ?_⟩
    change ((1 : Matrix X X ℂ).submatrix id f)ᴴ * (1 : Matrix X X ℂ).submatrix id f = 1
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      one_mul, submatrix_one _ f.injective]
  obtain ⟨Φ, hΦ, hmin⟩ := (Metric.isCompact_of_isClosed_isBounded closed bounded).exists_isMinOn
    ne cont.continuousOn
  exact ⟨Matrix.of Φ, hΦ, fun Ψ hΨ => hmin (show Matrix.of.symm Ψ ∈ S from hΨ)⟩

/-- **A minimum solves the equation of Hartree and Fock.** -/
theorem IsHartreeFockMinimum.commute (hh : h.IsHermitian) (hW : ∀ x y, W x y = W y x)
    (hm : IsHartreeFockMinimum h W Φ) :
    Commute (fockMatrix h W (densityMatrix Φ)) (densityMatrix Φ) := by
  refine (stationary_iff_commute hh hW (isHermitian_densityMatrix Φ)).1 fun A hA => ?_
  have rot : ∀ t : ℝ, hartreeFockEnergy h W (densityMatrix Φ)
      ≤ hartreeFockEnergy h W (exp (t • A) * densityMatrix Φ * exp (t • -A)) := by
    intro t
    have star : (exp (t • A))ᴴ = exp (t • -A) := by
      rw [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, hA]
    have unit : exp (t • -A) * exp (t • A) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _
        (((Commute.refl A).neg_left.smul_left t).smul_right t), ← smul_add, neg_add_cancel,
        smul_zero, exp_zero]
    have orth : (exp (t • A) * Φ)ᴴ * (exp (t • A) * Φ) = 1 := by
      rw [conjTranspose_mul, star, Matrix.mul_assoc, ← Matrix.mul_assoc (exp (t • -A)), unit,
        Matrix.one_mul, hm.orthonormal]
    have e : densityMatrix (exp (t • A) * Φ)
        = exp (t • A) * densityMatrix Φ * exp (t • -A) := by
      rw [densityMatrix, densityMatrix, conjTranspose_mul, star]
      simp only [Matrix.mul_assoc]
    exact e ▸ hm.le _ orth
  have d := hasDerivAt_hartreeFockEnergy_rotate (h := h) hW A (densityMatrix Φ)
  have min : IsLocalMin (fun t : ℝ => hartreeFockEnergy h W
      (exp (t • A) * densityMatrix Φ * exp (t • -A))) 0 :=
    Filter.Eventually.of_forall fun t => by
      simpa only [zero_smul, exp_zero, Matrix.one_mul, Matrix.mul_one] using rot t
  exact min.hasDerivAt_eq_zero d ▸ d

end PhysicsMath.QuantumMechanics.ManyElectrons
