module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import PhysicsMath.Mathematics.Antiunitary
public import PhysicsMath.Mathematics.MatrixDiagonalizable

/-!
# Reality of the spectrum from a symmetry

A non-Hermitian generator `K` of `i ψ̇ = K ψ` can have a real spectrum. Two mechanisms, in finite
dimension: an antiunitary symmetry `Θ K Θ⁻¹ = K` (such as `PT`), which pairs the eigenvalues with
their conjugates, and a conserved scalar product `η`.

## Physical assumptions
The generator `K` and the symmetry `Θ` or the metric `η` are inputs that describe the system.

## Main results
- `hasEigenvalue_conj_iff`: the spectrum is symmetric under complex conjugation
- `im_eq_zero_iff_of_finrank_eigenspace`: **a simple eigenvalue is real iff its eigenvector is
  invariant under `Θ` up to a phase**
- `hasDerivAt_metricNorm`: **if `η K = K† η`, then `⟨ψ, η ψ⟩` is conserved**
- `hasRealDiagonalization_iff_exists_posDef` (in `Mathematics`): `K` is diagonalizable with real
  spectrum iff there is such an `η` that is positive definite

## References
- C. M. Bender, S. Boettcher, *Real spectra in non-Hermitian Hamiltonians having PT symmetry*,
  Phys. Rev. Lett. **80**, 5243 (1998)
- A. Mostafazadeh, *Pseudo-Hermiticity versus PT symmetry: The necessary condition for the reality
  of the spectrum of a non-Hermitian Hamiltonian*, J. Math. Phys. **43**, 205 (2002)
-/

@[expose] public section

open Matrix Module.End
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

section Antiunitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Θ : H ≃ₗᵢ⋆[ℂ] H} {K : H →ₗ[ℂ] H}

/-- With `Θ K = K Θ`, `Θ` maps an eigenvector with `E` to one with `conj E`. -/
theorem apply_antiunitary_eigenvector (h : ∀ x, Θ (K x) = K (Θ x)) {E : ℂ} {ψ : H}
    (hψ : K ψ = E • ψ) : K (Θ ψ) = conj E • Θ ψ := by
  rw [← h, hψ, Θ.map_smulₛₗ]

/-- **The spectrum is symmetric under complex conjugation.** -/
theorem hasEigenvalue_conj_iff (h : ∀ x, Θ (K x) = K (Θ x)) (E : ℂ) :
    HasEigenvalue K (conj E) ↔ HasEigenvalue K E := by
  have key : ∀ F : ℂ, HasEigenvalue K F → HasEigenvalue K (conj F) := fun F hF => by
    obtain ⟨ψ, hψ⟩ := hF.exists_hasEigenvector
    refine hasEigenvalue_of_hasEigenvector (x := Θ ψ) ⟨mem_eigenspace_iff.mpr
      (apply_antiunitary_eigenvector h hψ.apply_eq_smul), fun h0 => hψ.2 ?_⟩
    exact Θ.injective (by rw [h0, map_zero])
  exact ⟨fun hE => by simpa using key _ hE, key _⟩

/-- **A simple eigenvalue is real iff its eigenvector is invariant up to a phase.** -/
theorem im_eq_zero_iff_of_finrank_eigenspace (h : ∀ x, Θ (K x) = K (Θ x)) {E : ℂ} {ψ : H}
    (hψ : K ψ = E • ψ) (hψ0 : ψ ≠ 0) (hsimple : Module.finrank ℂ (eigenspace K E) = 1) :
    E.im = 0 ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ Θ ψ = c • ψ := by
  have hΘ := apply_antiunitary_eigenvector h hψ
  have hΘ0 : Θ ψ ≠ 0 := fun h0 => hψ0 (Θ.injective (by rw [h0, map_zero]))
  constructor
  · intro hE
    rw [Complex.conj_eq_iff_im.mpr hE] at hΘ
    have hv : (⟨ψ, mem_eigenspace_iff.mpr hψ⟩ : eigenspace K E) ≠ 0 :=
      fun h0 => hψ0 (congrArg Subtype.val h0)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp hsimple
      ⟨Θ ψ, mem_eigenspace_iff.mpr hΘ⟩
    have hc' : c • ψ = Θ ψ := congrArg Subtype.val hc
    refine ⟨c, ?_, hc'.symm⟩
    have := congrArg norm hc'
    rw [norm_smul, Θ.norm_map] at this
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hψ0) (this.trans (one_mul _).symm)
  · rintro ⟨c, -, hc⟩
    have h1 : K (Θ ψ) = E • Θ ψ := by rw [hc, map_smul, hψ, smul_comm]
    exact Complex.conj_eq_iff_im.mp (smul_left_injective ℂ hΘ0 (hΘ.symm.trans h1))

end Antiunitary

section Metric

variable {m : Type*} [Fintype m]

/-- **A metric `η` with `η K = K† η` gives a conserved quantity**: for every solution of
`i ψ̇ = K ψ` the number `⟨ψ, η ψ⟩` is constant. -/
theorem hasDerivAt_metricNorm {K η : Matrix m m ℂ} (h : η * K = Kᴴ * η) {ψ : ℝ → m → ℂ} {t : ℝ}
    (hψ : HasDerivAt ψ (-Complex.I • (K *ᵥ ψ t)) t) :
    HasDerivAt (fun s => star (ψ s) ⬝ᵥ (η *ᵥ ψ s)) 0 t := by
  set d := -Complex.I • (K *ᵥ ψ t) with hd
  have h1 := hasDerivAt_pi.mp hψ
  have h2 : ∀ i, HasDerivAt (fun s => (η *ᵥ ψ s) i) ((η *ᵥ d) i) t := fun i => by
    simpa only [mulVec, dotProduct] using
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).const_mul (η i j)
  have h3 : HasDerivAt (fun s => ∑ i, star (ψ s i) * (η *ᵥ ψ s) i)
      (∑ i, (star (d i) * (η *ᵥ ψ t) i + star (ψ t i) * (η *ᵥ d) i)) t :=
    HasDerivAt.fun_sum fun i _ => (h1 i).star.mul (h2 i)
  refine h3.congr_deriv ?_
  have h4 : star d ⬝ᵥ (η *ᵥ ψ t) + star (ψ t) ⬝ᵥ (η *ᵥ d) = 0 := by
    have e1 : star d ⬝ᵥ (η *ᵥ ψ t) = Complex.I * (star (ψ t) ⬝ᵥ ((Kᴴ * η) *ᵥ ψ t)) := by
      rw [hd, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, smul_dotProduct,
        star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, smul_eq_mul]
    have e2 : star (ψ t) ⬝ᵥ (η *ᵥ d) = -Complex.I * (star (ψ t) ⬝ᵥ ((η * K) *ᵥ ψ t)) := by
      rw [hd, mulVec_smul, dotProduct_smul, mulVec_mulVec, smul_eq_mul]
    rw [e1, e2, h]
    ring
  rw [Finset.sum_add_distrib]
  exact h4

end Metric

end PhysicsMath.CondensedMatter.NonHermitian
