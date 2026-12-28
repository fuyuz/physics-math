module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.BlockCommutator
public import PhysicsMath.Mathematics.ConjugationFlow
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic

/-!
# The adiabatic theorem for a group of levels

`AdiabaticTheorem/Basic.lean` treats one energy level. Here a whole group of levels is separated
from the rest of the spectrum, such as the filled bands of a crystal: `P` is the projection on the
group, and no energy of `K` occurs both on the range of `P` and on its complement. The density
matrix that starts as `P` stays within `C ħ / T` of `P`. The family may depend on a parameter `x`,
and `C` is uniform for `x` in a compact set.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here. The family `K` and the
projections `P` describe the system (`IsSeparatedBands`).

## Main definitions
- `IsSeparatedBands K P`: a smooth family of Hamiltonians with a separated group of levels

## Main results
- `IsSeparatedBands.exists_norm_conj_sub_le`: `‖U P(x, 0) U† - P(x, t/T)‖ ≤ C ħ / T`

The proof is T. Kato's commutator trick with a solution `Y` of `[K, Y] = ∂_s P`.

## Not covered
Infinite-dimensional spaces, crossings between the group and the rest, errors smaller than `ħ / T`
for a smooth switching on.

## References
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
- J. E. Avron, R. Seiler, L. G. Yaffe, *Adiabatic theorems and applications to the quantum Hall
  effect*, Commun. Math. Phys. **110**, 33 (1987)
-/

@[expose] public section

open Set

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A twice continuously differentiable family of Hamiltonians `K (x, s)` with the projections
`P (x, s)` on a group of levels that shares no energy with the rest of the spectrum. This describes
the system; it is not a postulate. -/
structure IsSeparatedBands (K : ℝ × ℝ → Observable H) (P : ℝ × ℝ → H →L[ℂ] H) : Prop where
  /-- The Hamiltonian is twice continuously differentiable. -/
  contDiff_K : ContDiff ℝ 2 fun q => (K q : H →L[ℂ] H)
  /-- The projection is twice continuously differentiable. -/
  contDiff_P : ContDiff ℝ 2 P
  /-- `P q` is an orthogonal projection. -/
  proj : ∀ q, IsStarProjection (P q)
  /-- The Hamiltonian commutes with the projection. -/
  comm : ∀ q, Commute (K q : H →L[ℂ] H) (P q)
  /-- **The gap**: nothing that maps between the group and the rest commutes with the
  Hamiltonian. -/
  separated : ∀ q (Z : H →L[ℂ] H), Commute (K q : H →L[ℂ] H) Z → P q * Z * P q = 0 →
    (1 - P q) * Z * (1 - P q) = 0 → Z = 0

namespace IsSeparatedBands

variable {K : ℝ × ℝ → Observable H} {P : ℝ × ℝ → H →L[ℂ] H}

theorem isBlockSeparated (h : IsSeparatedBands K P) (q : ℝ × ℝ) :
    IsBlockSeparated (K q : H →L[ℂ] H) (P q) :=
  ⟨(h.proj q).isIdempotentElem, h.comm q, h.separated q⟩

theorem differentiable_P (h : IsSeparatedBands K P) : Differentiable ℝ P :=
  h.contDiff_P.differentiable two_ne_zero

theorem differentiable_K (h : IsSeparatedBands K P) :
    Differentiable ℝ fun q => (K q : H →L[ℂ] H) :=
  h.contDiff_K.differentiable two_ne_zero

theorem contDiff_deriv_P (h : IsSeparatedBands K P) (e : ℝ × ℝ) :
    ContDiff ℝ 1 fun q => fderiv ℝ P q e :=
  (h.contDiff_P.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- The hypotheses are preserved by a smooth change of the parameters. -/
theorem comp (h : IsSeparatedBands K P) {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ 2 f) :
    IsSeparatedBands (fun q => K (f q)) (fun q => P (f q)) where
  contDiff_K := h.contDiff_K.comp hf
  contDiff_P := h.contDiff_P.comp hf
  proj q := h.proj (f q)
  comm q := h.comm (f q)
  separated q := h.separated (f q)

/-- `∂P = ∂P P + P ∂P`. -/
theorem deriv_P_eq (h : IsSeparatedBands K P) (e q : ℝ × ℝ) :
    fderiv ℝ P q e = fderiv ℝ P q e * P q + P q * fderiv ℝ P q e := by
  have h1 : HasDerivAt _ _ _ := (h.differentiable_P q).hasFDerivAt.hasLineDerivAt e
  have h2 : HasDerivAt (fun t : ℝ => P (q + t • e) * P (q + t • e))
      (fderiv ℝ P q e * P q + P q * fderiv ℝ P q e) 0 := by
    refine (h1.mul h1).congr_deriv ?_
    rw [zero_smul, add_zero]
  have h3 : (fun t : ℝ => P (q + t • e) * P (q + t • e)) = fun t => P (q + t • e) :=
    funext fun t => (h.proj _).isIdempotentElem.eq
  rw [h3] at h2
  exact h1.unique h2

/-- The derivative of `K P = P K`. -/
theorem deriv_comm (h : IsSeparatedBands K P) (e q : ℝ × ℝ) :
    fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q e * P q + (K q : H →L[ℂ] H) * fderiv ℝ P q e
      = fderiv ℝ P q e * (K q : H →L[ℂ] H)
        + P q * fderiv ℝ (fun q => (K q : H →L[ℂ] H)) q e := by
  have h1 : HasDerivAt _ _ _ := (h.differentiable_P q).hasFDerivAt.hasLineDerivAt e
  have h2 : HasDerivAt _ _ _ := (h.differentiable_K q).hasFDerivAt.hasLineDerivAt e
  have h3 := h2.mul h1
  have h4 := h1.mul h2
  have h5 : ((fun t : ℝ => (K (q + t • e) : H →L[ℂ] H)) * fun t => P (q + t • e))
      = (fun t => P (q + t • e)) * fun t => (K (q + t • e) : H →L[ℂ] H) :=
    funext fun t => (h.comm _).eq
  rw [h5] at h3
  simpa using h3.unique h4

/-- **The adiabatic theorem for a group of levels**: the density matrix that is the projection
`P (x, 0)` at the time `0` stays within `C ħ / T` of `P (x, t / T)`, uniformly in the parameter. -/
theorem exists_norm_conj_sub_le [FiniteDimensional ℂ H] (h : IsSeparatedBands K P)
    {S : Set ℝ} (hS : IsCompact S) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ S, ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T,
      ‖propagator ħ (slowHamiltonian (fun s => K (x, s)) T) t * P (x, 0)
          * star (propagator ħ (slowHamiltonian (fun s => K (x, s)) T) t) - P (x, t / T)‖
        ≤ C * ħ / T := by
  set D : ℝ × ℝ → H →L[ℂ] H := fun q => fderiv ℝ P q (0, 1) with hD
  set Y : ℝ × ℝ → H →L[ℂ] H := fun q => offDiagonalSolution (K q : H →L[ℂ] H) (P q) (D q) with hY
  have hYs : ContDiff ℝ 1 Y := contDiff_iff_contDiffAt.2 fun q =>
    contDiffAt_offDiagonalSolution (h.isBlockSeparated q)
      (h.contDiff_K.of_le one_le_two).contDiffAt (h.contDiff_P.of_le one_le_two).contDiffAt
      (h.contDiff_deriv_P (0, 1)).contDiffAt
  have hcomm : ∀ q, (K q : H →L[ℂ] H) * Y q - Y q * (K q : H →L[ℂ] H) = D q := fun q =>
    (h.isBlockSeparated q).commutator_offDiagonalSolution
      (offDiagonalPart_deriv (h.proj q).isIdempotentElem (h.deriv_P_eq _ q))
  have hcpt : IsCompact (S ×ˢ Icc (0 : ℝ) 1) := hS.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hYs.continuous.continuousOn
  obtain ⟨M', hM'⟩ := hcpt.exists_bound_of_continuousOn
    ((hYs.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).continuousOn
  refine ⟨2 * max M 0 + max M' 0, by positivity, fun x hx ħ T hħ hT t ht => ?_⟩
  set ε : ℝ := ħ / T with hεdef
  have hε : 0 < ε := div_pos hħ hT
  set Kx : ℝ → Observable H := fun s => K (x, s) with hKx
  have hKc : Continuous fun s => (Kx s : H →L[ℂ] H) :=
    h.contDiff_K.continuous.comp (continuous_const.prodMk continuous_id)
  set Ham := slowHamiltonian Kx T with hHam
  have hcont : Continuous fun t => (Ham t : H →L[ℂ] H) := hKc.comp (continuous_id.div_const T)
  set V : ℝ → H →L[ℂ] H := fun s => propagator ħ Ham (s * T) with hVdef
  have hV : ∀ s, HasDerivAt V (((-(Complex.I / ε)) • (Kx s : H →L[ℂ] H)) * V s) s :=
    hasDerivAt_slowPropagator hKc ħ hT.ne'
  have hunit : ∀ s, star (V s) * V s = 1 := fun s => star_propagator_mul_self hcont _
  have hline : ∀ u : ℝ, HasDerivAt (fun u : ℝ => (x, u)) ((0 : ℝ), (1 : ℝ)) u := fun u =>
    (hasDerivAt_const u x).prodMk (hasDerivAt_id u)
  have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  set s := t / T with hsdef
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (x, u) ∈ S ×ˢ Icc (0 : ℝ) 1 := fun u hu => ⟨hx, hu⟩
  have hV0 : V 0 = 1 := by
    rw [hVdef]
    simp only [zero_mul, propagator_zero]
  have hZs : ‖star (V s) * P (x, s) * V s - P (x, 0)‖ ≤ (2 * max M 0 + max M' 0) * ε :=
    norm_conj_sub_le_of_commutator_eq (K := fun u => (Kx u : H →L[ℂ] H))
      (P := fun u => P (x, u)) (P' := fun u => D (x, u)) (Y := fun u => Y (x, u))
      (Y' := fun u => fderiv ℝ Y (x, u) (0, 1)) (fun u => (Kx u).2) hε hV0 (fun u _ => hV u)
      (fun u _ => hunit u)
      (fun u _ => (h.differentiable_P (x, u)).hasFDerivAt.comp_hasDerivAt u (hline u))
      (fun u _ => ((hYs.differentiable one_ne_zero) (x, u)).hasFDerivAt.comp_hasDerivAt u
        (hline u))
      (fun u _ => sub_eq_zero.2 (h.comm (x, u)).eq) (fun u _ => hcomm (x, u))
      (fun u hu => (hM _ (hmem u hu)).trans (le_max_left _ _))
      (fun u hu => (hM' _ (hmem u hu)).trans (le_max_left _ _)) hs
  set Z : ℝ → H →L[ℂ] H := fun u => star (V u) * P (x, u) * V u with hZ
  have hVt : V s = propagator ħ Ham t := by
    rw [hVdef]
    simp only [hsdef, div_mul_cancel₀ t hT.ne']
  have hco : V s * star (V s) = 1 := by
    rw [hVt]
    exact propagator_mul_star_self hcont t
  have h1 : V s * P (x, 0) * star (V s) - P (x, s) = -(V s * (Z s - P (x, 0)) * star (V s)) := by
    have h2 : V s * Z s * star (V s) = P (x, s) := by
      simp only [hZ, ← mul_assoc, hco, one_mul]
      rw [mul_assoc, hco, mul_one]
    rw [mul_sub, sub_mul, h2, neg_sub]
  have hVu : V s ∈ unitary (H →L[ℂ] H) := Unitary.mem_iff.mpr ⟨hunit s, hco⟩
  rw [← hVt, h1, norm_neg, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hVu),
    CStarRing.norm_mem_unitary_mul _ hVu, mul_div_assoc]
  exact hZs

end IsSeparatedBands

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
