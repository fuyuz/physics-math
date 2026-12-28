module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.GaugeTheory.YangMills.GaugeGroups
public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.ParticlePhysics.Electroweak.Goldstone

/-!
# The Higgs doublet and its potential

The Higgs field takes values in `ℂ²`, regarded as a real space with `⟪φ, ψ⟫ = Re (φ† ψ)`. The
gauge algebra `su(2) ⊕ u(1)` acts on it by `ρ(a, b) = ∑ a_i i σ_i/2 + i b/2` (hypercharge `1/2`).
The potential is `V(φ) = λ (|φ|² - v²/2)²` with `λ > 0`. Its minima are the sphere
`|φ|² = v²/2`, on which `SU(2)` acts transitively, so one may take `φ₀ = (0, v/√2)`.

## Physical assumptions
None. The potential is the input that describes the system; a vacuum is a minimum of it.

## Main definitions
- `Doublet`, `ElectroweakAlgebra`, `ewRep`
- `higgsPotential lam v`, `vacuum v`

## Main results
- `mem_su2_iff`: the coordinates `a` describe all of `su(2)`
- `isMinOn_higgsPotential_iff`: the vacua are the sphere `|φ|² = v²/2`
- `exists_specialUnitary_mulVec`: `SU(2)` maps every doublet to every doublet of the same length
- `hessian_higgsPotential`: the second derivative of the potential

## References
- S. Weinberg, *A model of leptons*, Phys. Rev. Lett. 19, 1264 (1967)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.1
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped InnerProductSpace ContDiff ComplexConjugate

namespace PhysicsMath.ParticlePhysics.Electroweak

/-- The values of the Higgs field. -/
abbrev Doublet := EuclideanSpace ℂ (Fin 2)

/-- The coordinates `(a, b)` of an element of `su(2) ⊕ u(1)`. -/
abbrev ElectroweakAlgebra := (Fin 3 → ℝ) × ℝ

/-- The matrix `∑ a_i i σ_i/2 + i b/2` that acts on a doublet of hypercharge `1/2`. -/
noncomputable def ewMatrix (X : ElectroweakAlgebra) : CMatrix 2 :=
  ∑ i, (I / 2 * X.1 i) • pauliSigma i + (I / 2 * X.2) • 1

theorem ewMatrix_eq (X : ElectroweakAlgebra) :
    ewMatrix X = !![I / 2 * (X.2 + X.1 2), I / 2 * (X.1 0 - I * X.1 1);
      I / 2 * (X.1 0 + I * X.1 1), I / 2 * (X.2 - X.1 2)] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ewMatrix, pauliSigma, Fin.sum_univ_three] <;> ring

/-- The representation of `su(2) ⊕ u(1)` on the Higgs doublet. -/
noncomputable def ewRep : ElectroweakAlgebra →ₗ[ℝ] Doublet →L[ℝ] Doublet where
  toFun X := (toEuclideanCLM (𝕜 := ℂ) (ewMatrix X)).restrictScalars ℝ
  map_add' X Y := by
    have h : ewMatrix (X + Y) = ewMatrix X + ewMatrix Y := by
      simp only [ewMatrix, Prod.fst_add, Prod.snd_add, Pi.add_apply, ofReal_add, mul_add,
        add_smul, Finset.sum_add_distrib]
      abel
    ext1 φ
    rw [_root_.add_apply]
    simp only [ContinuousLinearMap.coe_restrictScalars', h, map_add, _root_.add_apply]
  map_smul' c X := by
    have h : ewMatrix (c • X) = (c : ℂ) • ewMatrix X := by
      simp only [ewMatrix, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ofReal_mul,
        smul_add, Finset.smul_sum, smul_smul]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]
      · rw [mul_left_comm]
    ext1 φ
    rw [RingHom.id_apply, _root_.smul_apply]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    rw [h, map_smul, _root_.smul_apply, coe_smul]

theorem ofLp_ewRep (X : ElectroweakAlgebra) (φ : Doublet) :
    (ewRep X φ).ofLp = ewMatrix X *ᵥ φ.ofLp :=
  ofLp_toEuclideanCLM _ _

/-- The coordinates `a` describe the Lie algebra `su(2)`: its elements are the matrices
`∑ a_i i σ_i/2`. -/
theorem mem_su2_iff (B : CMatrix 2) :
    B ∈ (specialUnitaryAlgebra 2).carrier ↔ ∃ a : Fin 3 → ℝ, B = ewMatrix (a, 0) := by
  rw [mem_specialUnitaryAlgebra]
  constructor
  · rintro ⟨hs, ht⟩
    have h : ∀ i j, conj (B j i) = -B i j := fun i j => congrFun (congrFun hs i) j
    have h11 : B 1 1 = -B 0 0 := by
      rw [trace_fin_two] at ht
      exact eq_neg_of_add_eq_zero_right ht
    have h00 : (B 0 0).re = 0 := by
      have := congrArg re (h 0 0)
      rw [conj_re, neg_re] at this
      linarith
    have h10r : (B 1 0).re = -(B 0 1).re := by simpa using congrArg re (h 0 1)
    have h10i : (B 1 0).im = (B 0 1).im := by simpa using congrArg im (h 0 1)
    refine ⟨![2 * (B 0 1).im, 2 * (B 0 1).re, 2 * (B 0 0).im], ?_⟩
    rw [ewMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h00, h10r, h10i, h11]
  · rintro ⟨a, rfl⟩
    rw [ewMatrix_eq]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
    · rw [trace_fin_two_of, ofReal_zero]
      ring

/-! ### The potential -/

/-- The Higgs potential `λ (|φ|² - v²/2)²`. -/
noncomputable def higgsPotential (lam v : ℝ) (φ : Doublet) : ℝ :=
  lam * (‖φ‖ ^ 2 - v ^ 2 / 2) ^ 2

/-- The doublet `(0, v/√2)`. -/
noncomputable def vacuum (v : ℝ) : Doublet := !₂[0, ((v / √2 : ℝ) : ℂ)]

variable {lam v : ℝ}

theorem norm_sq_doublet (φ : Doublet) : ‖φ‖ ^ 2 = normSq (φ 0) + normSq (φ 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, normSq_eq_norm_sq, normSq_eq_norm_sq]

theorem norm_vacuum_sq (v : ℝ) : ‖vacuum v‖ ^ 2 = v ^ 2 / 2 := by
  have h0 : vacuum v 0 = 0 := rfl
  have h1 : vacuum v 1 = ((v / √2 : ℝ) : ℂ) := rfl
  rw [norm_sq_doublet, h0, h1, map_zero, zero_add, normSq_ofReal, ← sq, div_pow,
    Real.sq_sqrt zero_le_two]

/-- **The vacua**, the minima of the potential, form the sphere `|φ|² = v²/2`. -/
theorem isMinOn_higgsPotential_iff (hlam : 0 < lam) (v : ℝ) (φ : Doublet) :
    IsMinOn (higgsPotential lam v) Set.univ φ ↔ ‖φ‖ ^ 2 = v ^ 2 / 2 := by
  have hnonneg : ∀ ψ, 0 ≤ higgsPotential lam v ψ := fun ψ => mul_nonneg hlam.le (sq_nonneg _)
  have hzero : ∀ ψ, ‖ψ‖ ^ 2 = v ^ 2 / 2 → higgsPotential lam v ψ = 0 := fun ψ h => by
    rw [higgsPotential, h, sub_self, zero_pow two_ne_zero, mul_zero]
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    have h0 : higgsPotential lam v φ = 0 :=
      le_antisymm ((h (vacuum v)).trans_eq (hzero _ (norm_vacuum_sq v))) (hnonneg φ)
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 h0).resolve_left hlam.ne'))
  · intro h ψ
    rw [hzero φ h]
    exact hnonneg ψ

/-! ### The action of `SU(2)` -/

/-- Every doublet is obtained from `(0, |φ|)` by an element of `SU(2)`. -/
theorem exists_specialUnitary_mulVec (φ : Doublet) :
    ∃ U ∈ specialUnitary 2, φ.ofLp = (U : CMatrix 2) *ᵥ ![0, (‖φ‖ : ℂ)] := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · refine ⟨1, one_mem _, ?_⟩
    ext i
    fin_cases i <;> simp
  have hr : (‖φ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hφ)
  have hsq : (‖φ‖ : ℂ) ^ 2 = φ 0 * conj (φ 0) + φ 1 * conj (φ 1) := by
    rw [mul_conj, mul_conj, ← ofReal_pow, ← ofReal_add, norm_sq_doublet]
  set M : CMatrix 2 := !![conj (φ 1) / ‖φ‖, φ 0 / ‖φ‖; -conj (φ 0) / ‖φ‖, φ 1 / ‖φ‖]
    with hM
  have hU : M ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM, Matrix.mul_apply, Fin.sum_univ_two, conj_ofReal] <;> field_simp
    · linear_combination -hsq
    · ring
    · ring
    · linear_combination -hsq
  refine ⟨⟨M, hU⟩, ?_, ?_⟩
  · rw [mem_specialUnitary]
    change M.det = 1
    rw [hM, det_fin_two_of]
    field_simp
    linear_combination -hsq
  · change φ.ofLp = M *ᵥ ![0, (‖φ‖ : ℂ)]
    ext i
    fin_cases i <;> simp [hM, mulVec, dotProduct, Fin.sum_univ_two, hr]

/-- **`SU(2)` acts transitively** on the doublets of a given length, in particular on the
vacua. -/
theorem exists_specialUnitary_mulVec_eq {φ ψ : Doublet} (h : ‖φ‖ = ‖ψ‖) :
    ∃ U ∈ specialUnitary 2, (U : CMatrix 2) *ᵥ φ.ofLp = ψ.ofLp := by
  obtain ⟨U, hU, hφ⟩ := exists_specialUnitary_mulVec φ
  obtain ⟨W, hW, hψ⟩ := exists_specialUnitary_mulVec ψ
  refine ⟨W * U⁻¹, mul_mem hW (inv_mem hU), ?_⟩
  have h1 : (((W * U⁻¹ : unitaryGroup (Fin 2) ℂ)) : CMatrix 2) * (U : CMatrix 2)
      = (W : CMatrix 2) := by
    rw [← UnitaryGroup.mul_val, inv_mul_cancel_right]
  rw [hφ, mulVec_mulVec, h1, h, ← hψ]

/-! ### Derivatives of the potential -/

theorem contDiff_higgsPotential (lam v : ℝ) {n : ℕ∞ω} : ContDiff ℝ n (higgsPotential lam v) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)

theorem hasFDerivAt_higgsPotential (lam v : ℝ) (φ : Doublet) :
    HasFDerivAt (higgsPotential lam v)
      ((4 * lam * (‖φ‖ ^ 2 - v ^ 2 / 2)) • innerSL ℝ φ) φ := by
  have h := ((((hasStrictFDerivAt_norm_sq φ).hasFDerivAt).sub_const (v ^ 2 / 2)).pow 2).const_mul
    lam
  refine h.congr_fderiv ?_
  ext w
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem fderiv_higgsPotential (lam v : ℝ) :
    fderiv ℝ (higgsPotential lam v)
      = fun φ => (4 * lam * (‖φ‖ ^ 2 - v ^ 2 / 2)) • innerSL ℝ φ :=
  funext fun φ => (hasFDerivAt_higgsPotential lam v φ).fderiv

/-- The second derivative `V''(u, w) = 4λ (|φ|² - v²/2) ⟪u, w⟫ + 8λ ⟪φ, u⟫ ⟪φ, w⟫`. -/
theorem hessian_higgsPotential (lam v : ℝ) (φ u w : Doublet) :
    fderiv ℝ (fderiv ℝ (higgsPotential lam v)) φ u w
      = 4 * lam * (‖φ‖ ^ 2 - v ^ 2 / 2) * ⟪u, w⟫_ℝ + 8 * lam * ⟪φ, u⟫_ℝ * ⟪φ, w⟫_ℝ := by
  have h1 := (((hasStrictFDerivAt_norm_sq φ).hasFDerivAt).sub_const (v ^ 2 / 2)).const_mul
    (4 * lam)
  have h2 := h1.smul ((innerSL ℝ (E := Doublet)).hasFDerivAt (x := φ))
  have h3 : HasFDerivAt (fun ψ : Doublet => (4 * lam * (‖ψ‖ ^ 2 - v ^ 2 / 2)) • innerSL ℝ ψ) _ φ :=
    h2
  rw [fderiv_higgsPotential, h3.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, nsmul_eq_mul]
  rw [innerSL_apply_apply ℝ φ u, innerSL_apply_apply ℝ φ w, innerSL_apply_apply ℝ u w]
  push_cast
  ring

/-- The potential is invariant under the gauge algebra: `ρ(X)` is antisymmetric. -/
theorem inner_ewRep_self (X : ElectroweakAlgebra) (φ : Doublet) : ⟪φ, ewRep X φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  have h : ∀ i, (ewRep X φ) i = (ewMatrix X *ᵥ φ.ofLp) i := fun i =>
    congrFun (ofLp_ewRep X φ) i
  rw [h, h, ewMatrix_eq, Complex.inner, Complex.inner]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem fderiv_higgsPotential_ewRep (lam v : ℝ) (X : ElectroweakAlgebra) (φ : Doublet) :
    fderiv ℝ (higgsPotential lam v) φ (ewRep X φ) = 0 := by
  rw [fderiv_higgsPotential]
  simp only [_root_.smul_apply, innerSL_apply_apply, inner_ewRep_self, smul_zero]

/-- A vacuum is a critical point. -/
theorem fderiv_higgsPotential_of_norm {φ : Doublet} (h : ‖φ‖ ^ 2 = v ^ 2 / 2) :
    fderiv ℝ (higgsPotential lam v) φ = 0 := by
  rw [fderiv_higgsPotential]
  simp only [h, sub_self, mul_zero, zero_smul]

end PhysicsMath.ParticlePhysics.Electroweak
