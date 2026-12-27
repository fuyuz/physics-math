module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Branch
public import PhysicsMath.QuantumMechanics.PerturbationTheory.Variational

/-!
# The perturbation expansion of a simple level

Coefficients of the expansion of the branch of `Branch` in `λ`, with an orthonormal eigenbasis
`H₀ bᵢ = eᵢ bᵢ` and the perturbed level `n₀`, `ψ₀` being the state with the energy `E₀ = e_{n₀}`:

* `E'(0) = ⟨ψ₀, V ψ₀⟩`
* `φ'(0) = -∑_{i ≠ n₀} ⟨bᵢ, V ψ₀⟩/(eᵢ - E₀) bᵢ`
* `E''(0)/2 = -∑_{i ≠ n₀} |⟨bᵢ, V ψ₀⟩|²/(eᵢ - E₀)`

## Main results
- `IsPerturbationBranch.hasDerivAt_energy`, `hasDerivAt_vector`, `deriv_deriv_energy`
- `IsPerturbationBranch.deriv_deriv_energy_nonpos`: the second-order shift of a ground state is
  not positive
- `IsPerturbationBranch.hasDerivAt_normalized`: to first order the normalized eigenvector changes
  like `φ`
- `IsPerturbationBranch.isBigO_energy`:
  `E(λ) = E₀ + λ ⟨V⟩ + λ² E''(0)/2 + O(λ³)` as `λ → 0`
- `IsPerturbationBranch.isBigO_vector`: `φ(λ) = ψ₀ + λ φ'(0) + O(λ²)`

The error bounds are asymptotic: no explicit constant and no radius of convergence are given.

## Not covered
Infinite dimension, continuous spectrum, coefficients beyond second order, explicit error
constants and the radius of convergence.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §5.1
-/

@[expose] public section

open scoped InnerProductSpace Topology ContDiff
open Filter Asymptotics

namespace PhysicsMath.QuantumMechanics.PerturbationTheory

open Foundations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {H₀ V : Observable H} {E₀ : ℝ} {ψ₀ : State H}

/-- A simple level appears in the eigenbasis of `H₀`. -/
theorem IsSimpleLevel.exists_eigenvalues_eq (h : IsSimpleLevel H₀ E₀ ψ₀) :
    ∃ n₀, H₀.2.isSymmetric.eigenvalues rfl n₀ = E₀ := by
  by_contra! hne
  set b := H₀.2.isSymmetric.eigenvectorBasis rfl with hb
  have h0 : ∀ i, ⟪b i, ψ₀.vec⟫_ℂ = 0 := fun i => by
    have hs : ⟪b i, (H₀ : H →L[ℂ] H) ψ₀.vec⟫_ℂ = ⟪(H₀ : H →L[ℂ] H) (b i), ψ₀.vec⟫_ℂ :=
      (H₀.2.isSymmetric (b i) ψ₀.vec).symm
    have hbi : (H₀ : H →L[ℂ] H) (b i) = (H₀.2.isSymmetric.eigenvalues rfl i : ℂ) • b i :=
      H₀.2.isSymmetric.apply_eigenvectorBasis rfl i
    rw [h.eigen, hbi, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at hs
    have : ((E₀ : ℂ) - H₀.2.isSymmetric.eigenvalues rfl i) * ⟪b i, ψ₀.vec⟫_ℂ = 0 := by
      linear_combination hs
    refine (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ?_)
    exact_mod_cast (hne i).symm
  have : ψ₀.vec = 0 := by
    rw [← b.sum_repr' ψ₀.vec]
    exact Finset.sum_eq_zero fun i _ => by rw [h0, zero_smul]
  have h1 := ψ₀.norm_vec
  rw [this, norm_zero] at h1
  exact zero_ne_one h1

section Eigenbasis

variable {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ H} {e : ι → ℝ} {n₀ : ι}

omit [FiniteDimensional ℂ H] in
/-- The eigenvector of the level `n₀` of the eigenbasis is a phase times `ψ₀`, and the other
eigenvectors have other energies and are orthogonal to `ψ₀`. -/
theorem IsSimpleLevel.eigenbasis (h : IsSimpleLevel H₀ E₀ ψ₀)
    (hb : ∀ i, (H₀ : H →L[ℂ] H) (b i) = (e i : ℂ) • b i) (h₀ : e n₀ = E₀) :
    (∃ d : ℂ, b n₀ = d • ψ₀.vec) ∧ ∀ i ≠ n₀, e i ≠ E₀ ∧ ⟪b i, ψ₀.vec⟫_ℂ = 0 := by
  obtain ⟨d, hd⟩ := h.simple (b n₀) (by rw [hb, h₀])
  have hd0 : d ≠ 0 := fun h0 => b.orthonormal.ne_zero n₀ (by rw [hd, h0, zero_smul])
  have horth : ∀ i ≠ n₀, ⟪b i, ψ₀.vec⟫_ℂ = 0 := fun i hi => by
    have : ⟪b i, b n₀⟫_ℂ = 0 := b.orthonormal.2 hi
    rw [hd, inner_smul_right] at this
    exact (mul_eq_zero.mp this).resolve_left hd0
  refine ⟨⟨d, hd⟩, fun i hi => ⟨fun hei => ?_, horth i hi⟩⟩
  obtain ⟨c, hc⟩ := h.simple (b i) (by rw [hb, hei])
  have h1 := horth i hi
  rw [hc, inner_smul_left, inner_vec_self, mul_one, map_eq_zero] at h1
  exact b.orthonormal.ne_zero i (by rw [hc, h1, zero_smul])

end Eigenbasis

namespace IsPerturbationBranch

variable {E : ℝ → ℝ} {φ : ℝ → H}

omit [FiniteDimensional ℂ H] in
/-- **The eigenvalue equation to first order**: `H₀ φ' + V ψ₀ = E' ψ₀ + E₀ φ'`. -/
theorem first_order (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) :
    (H₀ : H →L[ℂ] H) (deriv φ 0) + (V : H →L[ℂ] H) ψ₀.vec
      = ((deriv E 0 : ℝ) : ℂ) • ψ₀.vec + (E₀ : ℂ) • deriv φ 0 := by
  have hφ : HasDerivAt φ (deriv φ 0) 0 := hb.analytic_vector.differentiableAt.hasDerivAt
  have hE : HasDerivAt (fun l => (E l : ℂ)) ((deriv E 0 : ℝ) : ℂ) 0 :=
    hb.analytic_energy.differentiableAt.hasDerivAt.ofReal_comp
  have hl : HasDerivAt (fun l : ℝ => (l : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hH : ∀ A : H →L[ℂ] H, HasDerivAt (fun l => A (φ l)) (A (deriv φ 0)) 0 := fun A =>
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hφ
  have h1 := (hH (H₀ : H →L[ℂ] H)).add (hl.smul (hH (V : H →L[ℂ] H)))
  have h2 := hE.smul hφ
  have h3 := h1.congr_of_eventuallyEq (f₁ := fun l => (E l : ℂ) • φ l)
    (hb.eigen.mono fun l h => h.symm)
  have h4 := h2.unique h3
  rw [hb.energy_zero, hb.vector_zero, Complex.ofReal_zero, zero_smul, zero_add, one_smul] at h4
  rw [← h4, add_comm]

omit [FiniteDimensional ℂ H] in
/-- The first-order change of the eigenvector is orthogonal to `ψ₀`. -/
theorem inner_deriv_vector (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) :
    ⟪ψ₀.vec, deriv φ 0⟫_ℂ = 0 := by
  have hφ : HasDerivAt φ (deriv φ 0) 0 := hb.analytic_vector.differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun l => ⟪ψ₀.vec, φ l⟫_ℂ) ⟪ψ₀.vec, deriv φ 0⟫_ℂ 0 :=
    ((innerSL ℂ ψ₀.vec).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hφ
  have h2 : HasDerivAt (fun l => ⟪ψ₀.vec, φ l⟫_ℂ) 0 0 :=
    (hasDerivAt_const 0 (1 : ℂ)).congr_of_eventuallyEq hb.overlap
  exact h1.unique h2

omit [FiniteDimensional ℂ H] in
/-- The first-order equation in the direction of an eigenvector `χ` of `H₀` with energy `e`. -/
theorem sub_mul_inner_deriv_vector (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) {χ : H} {e : ℝ}
    (hχ : (H₀ : H →L[ℂ] H) χ = (e : ℂ) • χ) :
    ((e : ℂ) - E₀) * ⟪χ, deriv φ 0⟫_ℂ
      = ((deriv E 0 : ℝ) : ℂ) * ⟪χ, ψ₀.vec⟫_ℂ - ⟪χ, (V : H →L[ℂ] H) ψ₀.vec⟫_ℂ := by
  have h := congrArg (fun v => ⟪χ, v⟫_ℂ) hb.first_order
  have hs : ⟪χ, (H₀ : H →L[ℂ] H) (deriv φ 0)⟫_ℂ = ⟪(H₀ : H →L[ℂ] H) χ, deriv φ 0⟫_ℂ :=
    (H₀.2.isSymmetric χ _).symm
  simp only [inner_add_right, inner_smul_right, hs, hχ, inner_smul_left, Complex.conj_ofReal] at h
  linear_combination h

omit [FiniteDimensional ℂ H] in
/-- **First-order energy shift** (Hellmann–Feynman): `E'(0) = ⟨ψ₀, V ψ₀⟩`. -/
theorem hasDerivAt_energy (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ)
    (h : IsSimpleLevel H₀ E₀ ψ₀) :
    HasDerivAt E (expectation (V : H →L[ℂ] H) ψ₀.vec) 0 := by
  have h1 := hb.sub_mul_inner_deriv_vector h.eigen
  rw [sub_self, zero_mul, inner_vec_self, mul_one, inner_apply_eq_expectation V] at h1
  have h2 : deriv E 0 = expectation (V : H →L[ℂ] H) ψ₀.vec := by
    exact_mod_cast sub_eq_zero.mp h1.symm
  rw [← h2]
  exact hb.analytic_energy.differentiableAt.hasDerivAt

section Eigenbasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : OrthonormalBasis ι ℂ H} {e : ι → ℝ} {n₀ : ι}

omit [FiniteDimensional ℂ H] in
/-- **First-order change of the state**:
`φ'(0) = -∑_{i ≠ n₀} ⟨bᵢ, V ψ₀⟩/(eᵢ - E₀) bᵢ`. -/
theorem hasDerivAt_vector (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) (h : IsSimpleLevel H₀ E₀ ψ₀)
    (hbasis : ∀ i, (H₀ : H →L[ℂ] H) (b i) = (e i : ℂ) • b i) (h₀ : e n₀ = E₀) :
    HasDerivAt φ (-∑ i ∈ Finset.univ.erase n₀,
      (⟪b i, (V : H →L[ℂ] H) ψ₀.vec⟫_ℂ / ((e i : ℂ) - E₀)) • b i) 0 := by
  obtain ⟨⟨d, hd⟩, hother⟩ := h.eigenbasis hbasis h₀
  have h0 : ⟪b n₀, deriv φ 0⟫_ℂ = 0 := by
    rw [hd, inner_smul_left, hb.inner_deriv_vector, mul_zero]
  have hcoef : ∀ i ∈ Finset.univ.erase n₀, ⟪b i, deriv φ 0⟫_ℂ • b i
      = -((⟪b i, (V : H →L[ℂ] H) ψ₀.vec⟫_ℂ / ((e i : ℂ) - E₀)) • b i) := fun i hi => by
    obtain ⟨hne, horth⟩ := hother i (Finset.ne_of_mem_erase hi)
    have h1 := hb.sub_mul_inner_deriv_vector (hbasis i)
    rw [horth, mul_zero, zero_sub] at h1
    have h2 : (e i : ℂ) - E₀ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    rw [← neg_smul, ← neg_div, ← h1, mul_div_cancel_left₀ _ h2]
  have h1 : deriv φ 0 = -∑ i ∈ Finset.univ.erase n₀,
      (⟪b i, (V : H →L[ℂ] H) ψ₀.vec⟫_ℂ / ((e i : ℂ) - E₀)) • b i := by
    conv_lhs => rw [← b.sum_repr' (deriv φ 0)]
    rw [← Finset.sum_erase Finset.univ (f := fun i => ⟪b i, deriv φ 0⟫_ℂ • b i) (a := n₀)
        (by rw [h0, zero_smul]),
      Finset.sum_congr rfl hcoef, Finset.sum_neg_distrib]
  rw [← h1]
  exact hb.analytic_vector.differentiableAt.hasDerivAt

omit [FiniteDimensional ℂ H] in
/-- **Second-order energy shift**: `E''(0) = -2 ∑_{i ≠ n₀} |⟨bᵢ, V ψ₀⟩|²/(eᵢ - E₀)`, that is,
`E(λ) = E₀ + λ⟨V⟩ - λ² ∑ |⟨bᵢ, V ψ₀⟩|²/(eᵢ - E₀) + …`. -/
theorem deriv_deriv_energy (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) (h : IsSimpleLevel H₀ E₀ ψ₀)
    (hbasis : ∀ i, (H₀ : H →L[ℂ] H) (b i) = (e i : ℂ) • b i) (h₀ : e n₀ = E₀) :
    deriv (deriv E) 0 = -2 * ∑ i ∈ Finset.univ.erase n₀,
      ‖⟪b i, (V : H →L[ℂ] H) ψ₀.vec⟫_ℂ‖ ^ 2 / (e i - E₀) := by
  set w := (V : H →L[ℂ] H) ψ₀.vec with hw
  set L : H →L[ℝ] ℂ := (innerSL ℂ w).restrictScalars ℝ with hL
  -- the energy in terms of the eigenvector: `E = E₀ + λ ⟨V ψ₀, φ⟩`
  have hrepr : ∀ᶠ l in 𝓝 0, E l = (E₀ + (l : ℂ) * L (φ l)).re := by
    filter_upwards [hb.eigen, hb.overlap] with l h1 h2
    have h3 := congrArg (fun v => ⟪ψ₀.vec, v⟫_ℂ) h1
    have hs₀ : ⟪ψ₀.vec, (H₀ : H →L[ℂ] H) (φ l)⟫_ℂ = ⟪(H₀ : H →L[ℂ] H) ψ₀.vec, φ l⟫_ℂ :=
      (H₀.2.isSymmetric _ _).symm
    have hs₁ : ⟪ψ₀.vec, (V : H →L[ℂ] H) (φ l)⟫_ℂ = ⟪w, φ l⟫_ℂ := (V.2.isSymmetric _ _).symm
    simp only [perturbed, add_apply, smul_apply, inner_add_right, inner_smul_right, hs₀, hs₁,
      h.eigen, inner_smul_left, Complex.conj_ofReal, h2, mul_one] at h3
    change E l = (E₀ + (l : ℂ) * ⟪w, φ l⟫_ℂ).re
    rw [h3, Complex.ofReal_re]
  have hl : ∀ l : ℝ, HasDerivAt (fun l : ℝ => (l : ℂ)) 1 l := fun l => by
    simpa using (hasDerivAt_id l).ofReal_comp
  have hderiv : deriv E =ᶠ[𝓝 0]
      fun l => (L (φ l) + (l : ℂ) * L (deriv φ l)).re := by
    have han : ∀ᶠ l in 𝓝 0, DifferentiableAt ℝ φ l :=
      hb.analytic_vector.eventually_analyticAt.mono fun l h => h.differentiableAt
    filter_upwards [eventually_eventually_nhds.mpr hrepr, han] with l h1 h2
    have h3 : HasDerivAt (fun s => L (φ s)) (L (deriv φ l)) l :=
      L.hasFDerivAt.comp_hasDerivAt l h2.hasDerivAt
    have h4 := ((hl l).mul h3).const_add (E₀ : ℂ)
    have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt l h4
    rw [one_mul] at h5
    exact (h5.congr_of_eventuallyEq h1).deriv
  have h2nd : HasDerivAt (fun l => (L (φ l) + (l : ℂ) * L (deriv φ l)).re)
      (2 * (L (deriv φ 0)).re) 0 := by
    have h3 : HasDerivAt (fun s => L (φ s)) (L (deriv φ 0)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hb.analytic_vector.differentiableAt.hasDerivAt
    have h4 : HasDerivAt (fun s => L (deriv φ s)) (L (deriv (deriv φ) 0)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hb.analytic_vector.deriv.differentiableAt.hasDerivAt
    have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.add ((hl 0).mul h4))
    refine h5.congr_deriv ?_
    simp [two_mul]
  rw [hderiv.deriv_eq, h2nd.deriv, (hb.hasDerivAt_vector h hbasis h₀).deriv, neg_mul]
  change 2 * (⟪w, -∑ i ∈ Finset.univ.erase n₀, (⟪b i, w⟫_ℂ / ((e i : ℂ) - E₀)) • b i⟫_ℂ).re = _
  rw [inner_neg_right, inner_sum, Complex.neg_re, Complex.re_sum, mul_neg]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, div_mul_eq_mul_div, ← inner_conj_symm w (b i), Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

end Eigenbasis

/-- **The second-order shift of a ground state is not positive**. -/
theorem deriv_deriv_energy_nonpos (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ)
    (h : IsSimpleLevel H₀ E₀ ψ₀) (hg : E₀ = groundEnergy H₀) : deriv (deriv E) 0 ≤ 0 := by
  obtain ⟨n₀, h₀⟩ := h.exists_eigenvalues_eq
  have hbasis : ∀ i, (H₀ : H →L[ℂ] H) (H₀.2.isSymmetric.eigenvectorBasis rfl i)
      = (H₀.2.isSymmetric.eigenvalues rfl i : ℂ) • H₀.2.isSymmetric.eigenvectorBasis rfl i :=
    fun i => H₀.2.isSymmetric.apply_eigenvectorBasis rfl i
  rw [hb.deriv_deriv_energy h hbasis h₀, neg_mul, neg_nonpos]
  refine mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ?_)
  rw [sub_nonneg, hg]
  exact groundEnergy_le_eigenvalues H₀ i

omit [FiniteDimensional ℂ H] in
/-- To first order the normalized eigenvector changes in the same way as `φ`. -/
theorem hasDerivAt_normalized (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) :
    HasDerivAt (fun l => ‖φ l‖⁻¹ • φ l) (deriv φ 0) 0 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hφ : HasDerivAt φ (deriv φ 0) 0 := hb.analytic_vector.differentiableAt.hasDerivAt
  have hn0 : ‖φ 0‖ = 1 := by rw [hb.vector_zero, ψ₀.norm_vec]
  have hsq : HasDerivAt (fun l => ‖φ l‖ ^ 2) 0 0 := by
    refine hφ.norm_sq.congr_deriv ?_
    rw [real_inner_eq_re_inner ℂ, hb.vector_zero, hb.inner_deriv_vector, map_zero, mul_zero]
  have hnorm : HasDerivAt (fun l => ‖φ l‖) 0 0 := by
    have h1 := hsq.sqrt (by rw [hn0]; norm_num)
    rw [zero_div] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hinv := hnorm.inv (by rw [hn0]; exact one_ne_zero)
  rw [neg_zero, zero_div] at hinv
  refine (hinv.smul hφ).congr_deriv ?_
  change ‖φ 0‖⁻¹ • deriv φ 0 + (0 : ℝ) • φ 0 = deriv φ 0
  rw [hn0, inv_one, one_smul, zero_smul, add_zero]

omit [FiniteDimensional ℂ H] in
/-- **Error bound for the energy**: `E(λ) - (E₀ + λ E₁ + λ² E''(0)/2) = O(λ³)` with
`E₁ = ⟨ψ₀, V ψ₀⟩`. -/
theorem isBigO_energy (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) (h : IsSimpleLevel H₀ E₀ ψ₀) :
    (fun l => E l - (E₀ + l * expectation (V : H →L[ℂ] H) ψ₀.vec + l ^ 2 * (deriv (deriv E) 0 / 2)))
      =O[𝓝 0] fun l => l ^ 3 := by
  have h1 := hb.analytic_energy.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  refine (h1.trans (isBigO_of_le _ fun l => by simp)).congr_left fun l => ?_
  rw [zero_add, FormalMultilinearSeries.partialSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_zero, iteratedDeriv_succ,
    (hb.hasDerivAt_energy h).deriv, hb.energy_zero, smul_eq_mul, Nat.factorial, pow_zero,
    pow_one]
  push_cast
  ring

omit [FiniteDimensional ℂ H] in
/-- **Error bound for the eigenvector**: `φ(λ) - (ψ₀ + λ φ'(0)) = O(λ²)`. -/
theorem isBigO_vector (hb : IsPerturbationBranch H₀ V E₀ ψ₀ E φ) :
    (fun l => φ l - (ψ₀.vec + l • deriv φ 0)) =O[𝓝 0] fun l => l ^ 2 := by
  obtain ⟨p, hp⟩ := hb.analytic_vector
  have h1 := hp.isBigO_sub_partialSum_pow 2
  refine (h1.trans (isBigO_of_le _ fun l => by simp)).congr_left fun l => ?_
  have h0 : p 0 (fun _ => l) = ψ₀.vec := by
    rw [← hb.vector_zero]
    exact hp.coeff_zero _
  have h2 : p 1 (fun _ => l) = l • deriv φ 0 := by
    have : (fun _ : Fin 1 => l) = fun _ => l • (1 : ℝ) := by simp
    rw [this, hp.deriv]
    exact (p 1).map_smul_univ (fun _ => l) (fun _ => 1) |>.trans (by simp)
  rw [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h2]

end IsPerturbationBranch

end PhysicsMath.QuantumMechanics.PerturbationTheory
