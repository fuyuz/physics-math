module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Two layers of graphene with Bernal stacking

Near a Dirac point the electrons of one layer have the Hamiltonian `[[0, π̄], [π, 0]]` with
`π = v (p_x + i p_y)`. Two layers are stacked so that the site `B₁` of the first lies above the
site `A₂` of the second, coupled by `γ > 0`, and an electric field across the layers gives them
the potentials `±u/2`. In the basis `(A₁, B₁, A₂, B₂)`, with units in which `v = 1`,

`H = [[u/2, π̄, 0, 0], [π, u/2, γ, 0], [0, γ, -u/2, π̄], [0, 0, π, -u/2]]`,

and with `p = |π|` the four energies obey
`E² = p² + u²/4 + γ²/2 ± √(γ⁴/4 + p² (u² + γ²))`.

Without the field the two middle bands touch at `p = 0` and are `±p²/γ`: electrons with the mass
`γ/(2v²)` instead of massless ones. A field opens a gap `|u| γ / √(u² + γ²)`, always smaller than
`γ` and close to `|u|` for a weak field.

## Physical assumptions
Non-interacting electrons in the given continuum Hamiltonian, valid near one of the two Dirac
points; only the coupling `γ` between the layers, and no trigonal warping, spin or screening of
the field. The Hamiltonian is an input.

## Main definitions
- `bilayerHamiltonian`
- `bilayerUpper`, `bilayerLower`: the two non-negative energies at momentum `p`

## Main results
- `charpoly_bilayerHamiltonian`: the four energies
- `exists_bilayer_eigenvector_iff`: these are the energies of the states
- `bilayerLower_zero_field`, `abs_bilayerLower_sub_sq_div_le`: massive particles,
  `|E - p²/γ| ≤ p⁴/γ³`
- `isLeast_bilayerEnergy`: **an electric field opens a gap**
- `bilayerLower_eq_gap_iff`: the band edge is a circle of momenta
- `two_mul_bilayerGap_lt`, `abs_sub_two_mul_bilayerGap_le`: the size of the gap

## Not covered
Trigonal warping and the other couplings between the layers, the dependence of `u` on the density.

## References
- E. McCann, V. I. Fal'ko, *Landau-Level Degeneracy and Quantum Hall Effect in a Graphite
  Bilayer*, Phys. Rev. Lett. **96**, 086805 (2006)
- H. Min, B. Sahu, S. K. Banerjee, A. H. MacDonald, *Ab initio theory of gate induced gaps in
  graphene bilayers*, Phys. Rev. B **75**, 155115 (2007)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Matrix Complex Polynomial Set
open scoped ComplexConjugate

/-- The Hamiltonian of two layers with Bernal stacking near a Dirac point, in the basis
`(A₁, B₁, A₂, B₂)`; `w` is the complex momentum `π = v (p_x + i p_y)`, `γ` the coupling between
the layers and `u` their potential difference. -/
noncomputable def bilayerHamiltonian (γ u : ℝ) (w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(u / 2 : ℝ), conj w, 0, 0;
    w, (u / 2 : ℝ), γ, 0;
    0, γ, (-(u / 2) : ℝ), conj w;
    0, 0, w, (-(u / 2) : ℝ)]

theorem isHermitian_bilayerHamiltonian (γ u : ℝ) (w : ℂ) :
    (bilayerHamiltonian γ u w).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [bilayerHamiltonian]

/-- The radicand `γ⁴/4 + p² (u² + γ²)`. -/
noncomputable def bilayerRoot (γ u p : ℝ) : ℝ := √(γ ^ 4 / 4 + p ^ 2 * (u ^ 2 + γ ^ 2))

/-- The energy of the outer band at momentum `p`. -/
noncomputable def bilayerUpper (γ u p : ℝ) : ℝ :=
  √(p ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 + bilayerRoot γ u p)

/-- The energy of the inner band at momentum `p`. -/
noncomputable def bilayerLower (γ u p : ℝ) : ℝ :=
  √(p ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 - bilayerRoot γ u p)

theorem bilayerRoot_sq (γ u p : ℝ) :
    bilayerRoot γ u p ^ 2 = γ ^ 4 / 4 + p ^ 2 * (u ^ 2 + γ ^ 2) :=
  Real.sq_sqrt (by positivity)

private theorem lower_radicand_nonneg (γ u p : ℝ) :
    0 ≤ p ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 - bilayerRoot γ u p := by
  rw [sub_nonneg]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  linear_combination sq_nonneg (p ^ 2 - u ^ 2 / 4) + (1 / 4 : ℝ) * sq_nonneg (u * γ)

theorem bilayerUpper_sq (γ u p : ℝ) :
    bilayerUpper γ u p ^ 2 = p ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 + bilayerRoot γ u p :=
  Real.sq_sqrt (by unfold bilayerRoot; positivity)

theorem bilayerLower_sq (γ u p : ℝ) :
    bilayerLower γ u p ^ 2 = p ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 - bilayerRoot γ u p :=
  Real.sq_sqrt (lower_radicand_nonneg γ u p)

/-- The secular determinant of the two layers. -/
theorem det_bilayerHamiltonian_sub (γ u : ℝ) (w : ℂ) (E : ℂ) :
    (bilayerHamiltonian γ u w - E • 1).det
      = (E ^ 2 - (‖w‖ : ℂ) ^ 2 - u ^ 2 / 4 - γ ^ 2 / 2) ^ 2
        - (γ ^ 4 / 4 + (‖w‖ : ℂ) ^ 2 * (u ^ 2 + γ ^ 2)) := by
  have h : (‖w‖ : ℂ) ^ 2 = w * conj w := (mul_conj' w).symm
  rw [h]
  simp [bilayerHamiltonian, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Matrix.one_apply]
  ring

private theorem det_eq_prod (γ u : ℝ) (w : ℂ) (E : ℂ) :
    (bilayerHamiltonian γ u w - E • 1).det
      = (E ^ 2 - (bilayerUpper γ u ‖w‖ : ℂ) ^ 2) * (E ^ 2 - (bilayerLower γ u ‖w‖ : ℂ) ^ 2) := by
  have a : (bilayerUpper γ u ‖w‖ : ℂ) ^ 2
      = (‖w‖ : ℂ) ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 + bilayerRoot γ u ‖w‖ := by
    exact_mod_cast bilayerUpper_sq γ u ‖w‖
  have b : (bilayerLower γ u ‖w‖ : ℂ) ^ 2
      = (‖w‖ : ℂ) ^ 2 + u ^ 2 / 4 + γ ^ 2 / 2 - bilayerRoot γ u ‖w‖ := by
    exact_mod_cast bilayerLower_sq γ u ‖w‖
  have c : (bilayerRoot γ u ‖w‖ : ℂ) ^ 2 = γ ^ 4 / 4 + (‖w‖ : ℂ) ^ 2 * (u ^ 2 + γ ^ 2) := by
    exact_mod_cast bilayerRoot_sq γ u ‖w‖
  rw [det_bilayerHamiltonian_sub, a, b]
  linear_combination c

/-- **The four energies of two layers** are `±bilayerUpper` and `±bilayerLower`. -/
theorem charpoly_bilayerHamiltonian (γ u : ℝ) (w : ℂ) :
    (bilayerHamiltonian γ u w).charpoly
      = (X - C (bilayerUpper γ u ‖w‖ : ℂ)) * (X + C (bilayerUpper γ u ‖w‖ : ℂ))
        * ((X - C (bilayerLower γ u ‖w‖ : ℂ)) * (X + C (bilayerLower γ u ‖w‖ : ℂ))) := by
  refine Polynomial.funext fun E => ?_
  have h : (bilayerHamiltonian γ u w).charpoly.eval E
      = (bilayerHamiltonian γ u w - E • 1).det := by
    rw [eval_charpoly, ← neg_sub, det_neg, Fintype.card_fin, smul_one_eq_diagonal]
    norm_num [Matrix.scalar_apply]
  rw [h, det_eq_prod]
  simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]
  ring

/-- **The energies of the states**: `Hψ = Eψ` has a nonzero solution exactly for the four values
`±bilayerUpper` and `±bilayerLower`. -/
theorem exists_bilayer_eigenvector_iff (γ u : ℝ) (w : ℂ) (E : ℝ) :
    (∃ ψ ≠ 0, bilayerHamiltonian γ u w *ᵥ ψ = (E : ℂ) • ψ)
      ↔ E ^ 2 = bilayerUpper γ u ‖w‖ ^ 2 ∨ E ^ 2 = bilayerLower γ u ‖w‖ ^ 2 := by
  have h : ∀ ψ : Fin 4 → ℂ, bilayerHamiltonian γ u w *ᵥ ψ = (E : ℂ) • ψ
      ↔ (bilayerHamiltonian γ u w - (E : ℂ) • 1) *ᵥ ψ = 0 := fun ψ => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  simp only [h]
  rw [exists_mulVec_eq_zero_iff, det_eq_prod, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  norm_cast

/-! ### Without a field: massive particles -/

theorem bilayerLower_zero_field {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) :
    bilayerLower γ 0 p = √(γ ^ 2 / 4 + p ^ 2) - γ / 2 := by
  have hs : √(γ ^ 2 / 4 + p ^ 2) ^ 2 = γ ^ 2 / 4 + p ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : γ / 2 ≤ √(γ ^ 2 / 4 + p ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    linear_combination sq_nonneg p
  have hr : bilayerRoot γ 0 p = γ * √(γ ^ 2 / 4 + p ^ 2) := by
    rw [bilayerRoot, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hs]
    ring
  rw [bilayerLower, hr, Real.sqrt_eq_iff_eq_sq ?_ (sub_nonneg.2 h0)]
  · linear_combination -hs
  · have := lower_radicand_nonneg γ 0 p
    rwa [hr] at this

theorem bilayerUpper_zero_field {γ : ℝ} (hγ : 0 ≤ γ) (p : ℝ) :
    bilayerUpper γ 0 p = √(γ ^ 2 / 4 + p ^ 2) + γ / 2 := by
  have hs : √(γ ^ 2 / 4 + p ^ 2) ^ 2 = γ ^ 2 / 4 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hr : bilayerRoot γ 0 p = γ * √(γ ^ 2 / 4 + p ^ 2) := by
    rw [bilayerRoot, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hs]
    ring
  rw [bilayerUpper, hr, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination -hs

/-- **Massive particles**: without a field the inner bands are `±p²/γ` up to `p⁴/γ³`, the
energy `p²/2m` of a particle of mass `m = γ/2` (in units with `v = 1`). -/
theorem abs_bilayerLower_sub_sq_div_le {γ : ℝ} (hγ : 0 < γ) (p : ℝ) :
    |bilayerLower γ 0 p - p ^ 2 / γ| ≤ p ^ 4 / γ ^ 3 := by
  set s := √(γ ^ 2 / 4 + p ^ 2) with hs
  have s2 : s ^ 2 = γ ^ 2 / 4 + p ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : γ / 2 ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    linear_combination sq_nonneg p
  set E := s - γ / 2 with hE
  have hE0 : 0 ≤ E := sub_nonneg.2 h0
  have key : p ^ 2 = E * (E + γ) := by
    rw [hE]
    linear_combination -s2
  have le : E ≤ p ^ 2 / γ := by
    rw [le_div_iff₀ hγ, key]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hE0) hE0
  have diff : p ^ 2 / γ - E = E ^ 2 / γ := by
    rw [key]
    field_simp
    ring
  rw [bilayerLower_zero_field hγ.le, ← hs, ← hE, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 le), diff]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hE0 le 2) hγ.le).trans_eq ?_
  field_simp

/-! ### The gap in an electric field -/

/-- Half the gap, `|u| γ / (2 √(u² + γ²))`. -/
noncomputable def bilayerGap (γ u : ℝ) : ℝ := |u| * γ / (2 * √(u ^ 2 + γ ^ 2))

theorem bilayerGap_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (u : ℝ) : 0 ≤ bilayerGap γ u := by
  unfold bilayerGap
  positivity

/-- The square of the inner energy is a perfect square plus the square of half the gap. -/
theorem bilayerLower_sq_eq {γ : ℝ} (hγ : γ ≠ 0) (u p : ℝ) :
    bilayerLower γ u p ^ 2
      = (bilayerRoot γ u p - (u ^ 2 + γ ^ 2) / 2) ^ 2 / (u ^ 2 + γ ^ 2)
        + bilayerGap γ u ^ 2 := by
  have hK : 0 < u ^ 2 + γ ^ 2 := by positivity
  have hsK : √(u ^ 2 + γ ^ 2) ^ 2 = u ^ 2 + γ ^ 2 := Real.sq_sqrt hK.le
  rw [bilayerLower_sq, bilayerGap, div_pow, mul_pow, mul_pow, sq_abs, hsK]
  field_simp
  linear_combination (-16) * bilayerRoot_sq γ u p

theorem bilayerUpper_nonneg (γ u p : ℝ) : 0 ≤ bilayerUpper γ u p := Real.sqrt_nonneg _

theorem bilayerLower_nonneg (γ u p : ℝ) : 0 ≤ bilayerLower γ u p := Real.sqrt_nonneg _

/-- **The band edge** is reached exactly on the circle
`p² = (u²/4) (u² + 2γ²) / (u² + γ²)`. -/
theorem bilayerLower_eq_gap_iff {γ : ℝ} (hγ : 0 < γ) (u p : ℝ) :
    bilayerLower γ u p = bilayerGap γ u
      ↔ p ^ 2 = u ^ 2 / 4 * (u ^ 2 + 2 * γ ^ 2) / (u ^ 2 + γ ^ 2) := by
  have hK : 0 < u ^ 2 + γ ^ 2 := by positivity
  have h1 : bilayerLower γ u p = bilayerGap γ u ↔ bilayerRoot γ u p = (u ^ 2 + γ ^ 2) / 2 := by
    rw [← sq_eq_sq₀ (bilayerLower_nonneg γ u p) (bilayerGap_nonneg hγ.le u),
      bilayerLower_sq_eq hγ.ne', add_eq_right, div_eq_zero_iff, or_iff_left hK.ne',
      sq_eq_zero_iff, sub_eq_zero]
  rw [h1, bilayerRoot, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    eq_div_iff hK.ne']
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

theorem bilayerGap_le_bilayerLower (γ u p : ℝ) : bilayerGap γ u ≤ bilayerLower γ u p := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simpa [bilayerGap] using bilayerLower_nonneg 0 u p
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (bilayerLower_nonneg γ u p))
  rw [bilayerLower_sq_eq hγ]
  exact le_add_of_nonneg_left (by positivity)

/-- **An electric field opens a gap**: the smallest non-negative energy of a state, over all
momenta, is `|u| γ / (2 √(u² + γ²))`. -/
theorem isLeast_bilayerEnergy {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    IsLeast {E : ℝ | 0 ≤ E ∧ ∃ w : ℂ, ∃ ψ ≠ 0, bilayerHamiltonian γ u w *ᵥ ψ = (E : ℂ) • ψ}
      (bilayerGap γ u) := by
  constructor
  · set p := √(u ^ 2 / 4 * (u ^ 2 + 2 * γ ^ 2) / (u ^ 2 + γ ^ 2)) with hp
    have h : bilayerLower γ u p = bilayerGap γ u :=
      (bilayerLower_eq_gap_iff hγ u p).2 (Real.sq_sqrt (by positivity))
    have n : ‖(p : ℂ)‖ = p := by rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨bilayerGap_nonneg hγ.le u, p, (exists_bilayer_eigenvector_iff γ u p _).2 ?_⟩
    rw [n, h]
    exact Or.inr rfl
  · rintro E ⟨hE, w, hψ⟩
    have low := bilayerGap_le_bilayerLower γ u ‖w‖
    have le : bilayerLower γ u ‖w‖ ≤ bilayerUpper γ u ‖w‖ := by
      refine Real.sqrt_le_sqrt ?_
      have : 0 ≤ bilayerRoot γ u ‖w‖ := Real.sqrt_nonneg _
      linarith
    have l0 := bilayerLower_nonneg γ u ‖w‖
    rcases (exists_bilayer_eigenvector_iff γ u w E).1 hψ with h | h
    · rw [sq_eq_sq₀ hE (l0.trans le)] at h
      exact h ▸ low.trans le
    · rw [sq_eq_sq₀ hE l0] at h
      exact h ▸ low

/-- **The gap is smaller than the coupling `γ`.** -/
theorem two_mul_bilayerGap_lt {γ : ℝ} (hγ : 0 < γ) (u : ℝ) : 2 * bilayerGap γ u < γ := by
  have hK : 0 < √(u ^ 2 + γ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h : |u| < √(u ^ 2 + γ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right _ (by positivity))
  have e : 2 * bilayerGap γ u = |u| / √(u ^ 2 + γ ^ 2) * γ := by
    rw [bilayerGap]
    field_simp
  rw [e]
  exact mul_lt_of_lt_one_left hγ ((div_lt_one hK).2 h)

/-- **For a weak field the gap is close to `|u|`.** -/
theorem abs_sub_two_mul_bilayerGap_le {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    |(|u| - 2 * bilayerGap γ u)| ≤ |u| ^ 3 / (2 * γ ^ 2) := by
  set K := √(u ^ 2 + γ ^ 2) with hK
  have K2 : K ^ 2 = u ^ 2 + γ ^ 2 := Real.sq_sqrt (by positivity)
  have γK : γ ≤ K := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg u))
  have K0 : 0 < K := hγ.trans_le γK
  have e : |u| - 2 * bilayerGap γ u = |u| * ((K - γ) / K) := by
    rw [bilayerGap, ← hK]
    field_simp
  have nonneg : 0 ≤ (K - γ) / K := div_nonneg (sub_nonneg.2 γK) K0.le
  have bound : (K - γ) / K ≤ u ^ 2 / (2 * γ ^ 2) := by
    rw [div_le_div_iff₀ K0 (by positivity)]
    have h : u ^ 2 = (K - γ) * (K + γ) := by linear_combination -K2
    have h2 : 2 * γ ^ 2 ≤ K * (K + γ) := by
      nlinarith [mul_le_mul γK γK hγ.le K0.le, mul_le_mul_of_nonneg_right γK hγ.le]
    rw [h, mul_assoc (K - γ), mul_comm (K + γ)]
    exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 γK)
  rw [e, abs_of_nonneg (mul_nonneg (abs_nonneg u) nonneg)]
  refine (mul_le_mul_of_nonneg_left bound (abs_nonneg u)).trans_eq ?_
  rw [← sq_abs u]
  ring

end PhysicsMath.CondensedMatter.GrapheneLayers
