module

public import PhysicsMath.CondensedMatter.WeylSemimetals.NielsenNinomiya
public import PhysicsMath.Mathematics.LatticeFourierSmooth

/-!
# Two-orbital tight-binding models

Electrons with two orbitals per cell and the hopping matrices `t_R` between cells separated by the
lattice vector `R ∈ ℤ³` have the Bloch Hamiltonian `H(k) = ∑_R t_R e^{i k·R}`. It is Hermitian if
`t_{-R} = t_R†`, and it is `d₀ + d·σ` with `d` of class `C²` and period `2π` if
`∑ (1 + |R|)² ‖t_R‖ < ∞`, in particular for hoppings of finite range. So the theorem of Nielsen
and Ninomiya holds for all these models whose band touchings are Weyl points.

## Physical assumptions
Non-interacting electrons in a perfect crystal with two orbitals per cell. The hoppings are inputs
that describe the crystal. Lattice vectors are written in the basis of the lattice, and momenta in
the dual basis, so that the Brillouin zone is the cube of side `2π`.

## Main definitions
- `blochHamiltonian t`, `hoppingVector t`, `hoppingShift t`

## Main results
- `blochHamiltonian_eq_weylHamiltonian`
- `contDiff_hoppingVector`, `isBoxPeriodic_hoppingVector`
- `sum_chirality_hoppingVector_eq_zero`: **the chiralities of a tight-binding model add up to
  zero**

## References
- H. B. Nielsen, M. Ninomiya, *Absence of neutrinos on a lattice*, Nucl. Phys. B **185**, 20
  (1981)
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real ComplexConjugate

variable {t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ}

/-- The Bloch Hamiltonian `H(k) = ∑_R t_R e^{i k·R}` of the hoppings `t`. -/
noncomputable def blochHamiltonian (t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => latticeSeries (fun R => t R a b) k

/-- The vector `d(k)` of the Pauli decomposition of the Bloch Hamiltonian. -/
noncomputable def hoppingVector (t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ![(blochHamiltonian t k 1 0).re, (blochHamiltonian t k 1 0).im,
    (blochHamiltonian t k 0 0 - blochHamiltonian t k 1 1).re / 2]

/-- The part `d₀(k)` proportional to the identity. -/
noncomputable def hoppingShift (t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3 → ℝ) :
    ℝ :=
  (blochHamiltonian t k 0 0 + blochHamiltonian t k 1 1).re / 2

/-- With `t_{-R} = t_R†` the Bloch Hamiltonian is Hermitian. -/
theorem isHermitian_blochHamiltonian (ht : ∀ R, t (-R) = (t R)ᴴ) (k : Fin 3 → ℝ) :
    (blochHamiltonian t k).IsHermitian := by
  ext a b
  rw [conjTranspose_apply, blochHamiltonian, of_apply, of_apply, latticeSeries, latticeSeries,
    tsum_star]
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq fun R => t R a b * exp (I * (∑ j, k j * R j : ℝ))]
  refine tsum_congr fun R => ?_
  have h : (∑ j, k j * ((-R) j : ℤ)) = -(∑ j, k j * (R j : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Pi.neg_apply, Int.cast_neg, mul_neg]
  rw [Equiv.neg_apply, h, ht, conjTranspose_apply, star_mul', Complex.star_def,
    ← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, neg_mul, mul_neg]

theorem blochHamiltonian_eq_weylHamiltonian (ht : ∀ R, t (-R) = (t R)ᴴ) (k : Fin 3 → ℝ) :
    blochHamiltonian t k = weylHamiltonian (hoppingShift t) (hoppingVector t) k := by
  have h := isHermitian_blochHamiltonian ht k
  have h00 : conj (blochHamiltonian t k 0 0) = blochHamiltonian t k 0 0 := h.apply 0 0
  have h11 : conj (blochHamiltonian t k 1 1) = blochHamiltonian t k 1 1 := h.apply 1 1
  have h01 : blochHamiltonian t k 0 1 = conj (blochHamiltonian t k 1 0) := (h.apply 0 1).symm
  have e00 : ((blochHamiltonian t k 0 0).re : ℂ) = blochHamiltonian t k 0 0 :=
    conj_eq_iff_re.1 h00
  have e11 : ((blochHamiltonian t k 1 1).re : ℂ) = blochHamiltonian t k 1 1 :=
    conj_eq_iff_re.1 h11
  have e10 := re_add_im (blochHamiltonian t k 1 0)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [weylHamiltonian, hoppingShift, hoppingVector, sigmaDot_eq_of, Matrix.add_apply,
      Matrix.smul_apply, one_apply_eq, one_apply_ne (zero_ne_one (α := Fin 2)),
      one_apply_ne (one_ne_zero (α := Fin 2)), of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul, mul_one, mul_zero,
      zero_add]
  · simp only [add_re, sub_re, ofReal_div, ofReal_add, ofReal_sub, ofReal_ofNat, e00, e11]
    ring
  · rw [h01]
    conv_lhs => rw [← e10]
    rw [map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    ring
  · conv_lhs => rw [← e10]
    ring
  · simp only [add_re, sub_re, ofReal_div, ofReal_add, ofReal_sub, ofReal_ofNat, e00, e11]
    ring

/-- The summability condition on the hoppings. -/
abbrev IsShortRange (t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ a b, Summable fun R => (1 + latticeWeight R) ^ 2 * ‖t R a b‖

/-- Hoppings of finite range are short ranged. -/
theorem isShortRange_of_finite_support (ht : (Function.support t).Finite) : IsShortRange t :=
  fun a b => summable_weight_of_finite_support
    (ht.subset fun R hR h => hR (by simp [h]))

theorem contDiff_hoppingVector (ht : IsShortRange t) : ContDiff ℝ 2 (hoppingVector t) := by
  have h : ∀ a b, ContDiff ℝ 2 fun k => blochHamiltonian t k a b := fun a b =>
    contDiff_two_latticeSeries (ht a b)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact reCLM.contDiff.comp (h 1 0)
  · exact imCLM.contDiff.comp (h 1 0)
  · exact (reCLM.contDiff.comp ((h 0 0).sub (h 1 1))).div_const 2

theorem isBoxPeriodic_hoppingVector (t : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ) :
    IsBoxPeriodic (fun _ => 2 * π) (hoppingVector t) := fun i k => by
  have h : blochHamiltonian t (k + Pi.single i (2 * π)) = blochHamiltonian t k := by
    ext a b
    exact latticeSeries_add_two_pi _ i k
  simp only [hoppingVector, h]

/-- **The theorem of Nielsen and Ninomiya for tight-binding models**: if all band touchings are
Weyl points, their chiralities add up to zero. -/
theorem sum_chirality_hoppingVector_eq_zero (ht : IsShortRange t)
    (h : ∀ k, hoppingVector t k = 0 → IsWeylPoint (hoppingVector t) k)
    {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox (fun _ => 2 * π) ∧ hoppingVector t z = 0) :
    ∑ z ∈ Z, chirality (hoppingVector t) z = 0 :=
  sum_chirality_eq_zero (fun _ => Real.two_pi_pos) (contDiff_hoppingVector ht)
    (isBoxPeriodic_hoppingVector t) h hZ

end PhysicsMath.CondensedMatter.WeylSemimetals
