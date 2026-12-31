module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.CondensedMatter.Electrons.Bloch

/-!
# The tight-binding band of the cubic lattice

One orbital per site of the `d`-dimensional cubic lattice and hopping with the matrix element `-t`
between nearest neighbours. By Bloch's theorem the energies of the periodic crystal of `N^d` sites
are `E(θ) = -2t ∑ᵢ cos θᵢ` at `θ = 2πκ/N`.

## Physical assumptions
None beyond the description of the system: non-interacting electrons in the given hopping
Hamiltonian.

## Main results
- `charpoly_hopping`: the spectrum of the finite crystal
- `range_tightBindingEnergy`: the band is `[-2d|t|, 2d|t|]`
- `abs_tightBindingEnergy_sub_quadratic`: near `θ = 0` the band is parabolic
- `groupVelocity_chainBand`: the group velocity `2ta sin (ka)/ħ`
- `effectiveMass_chainBand`: the effective mass `ħ²/(2ta²)` at `k = 0`, the bottom of the band for
  `t > 0`

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 10 and 12
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex Polynomial Set
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open scoped Real

variable {d N : ℕ}

/-- The band `E(θ) = -2t ∑ᵢ cos θᵢ`. -/
noncomputable def tightBindingEnergy (t : ℝ) (θ : Fin d → ℝ) : ℝ :=
  -(2 * t) * ∑ i, Real.cos (θ i)

/-- Hopping with the matrix element `-t` between nearest neighbours of the periodic lattice. -/
noncomputable def hoppingHamiltonian (t : ℝ) :
    Matrix (Site d N × Fin 1) (Site d N × Fin 1) ℂ :=
  Matrix.of fun p q =>
    -(t : ℂ) * ∑ i, ((if q.1 = p.1 + step i then 1 else 0)
      + if q.1 = p.1 - step i then 1 else 0)

theorem isTranslationInvariant_hopping (t : ℝ) :
    IsTranslationInvariant (hoppingHamiltonian (d := d) (N := N) t) := by
  intro a x y i j
  have plus : ∀ k, (y + a = x + a + step k) = (y = x + step k) := by
    intro k
    rw [add_right_comm, add_left_inj]
  have minus : ∀ k, (y + a = x + a - step k) = (y = x - step k) := by
    intro k
    rw [add_sub_right_comm, add_left_inj]
  simp only [hoppingHamiltonian, of_apply, plus, minus]

theorem isHermitian_hopping (t : ℝ) :
    (hoppingHamiltonian (d := d) (N := N) t).IsHermitian := by
  refine Matrix.IsHermitian.ext fun p q => ?_
  have h : ∀ k, (p.1 = q.1 + step k) = (q.1 = p.1 - step k) := fun k =>
    propext ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h' : ∀ k, (p.1 = q.1 - step k) = (q.1 = p.1 + step k) := fun k =>
    propext ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  simp only [hoppingHamiltonian, of_apply, star_mul', star_neg, star_sum, star_add,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, RCLike.star_def, conj_ofReal, h, h',
    add_comm]

variable [NeZero N]

/-- The Bloch matrix of nearest-neighbour hopping is the number `-2t ∑ᵢ cos (2πκᵢ/N)`. -/
theorem blochMatrix_hopping (t : ℝ) (κ : Site d N) :
    blochMatrix (hoppingHamiltonian t) κ
      = Matrix.of fun _ _ => (tightBindingEnergy t (fun i => 2 * π * latticePoint κ i) : ℂ) := by
  have phase : ∀ i, planeWave κ (step i) + planeWave κ (-step i)
      = 2 * (Real.cos (2 * π * latticePoint κ i) : ℂ) := by
    intro i
    rw [planeWave_neg, planeWave_step_eq_exp, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg,
      ← neg_mul, ofReal_cos, two_cos]
  have plus : ∀ (i : Fin d) (R : Site d N), ((0 : Site d N) = R + step i) = (R = -step i) :=
    fun i R => propext (by rw [eq_comm, add_eq_zero_iff_eq_neg])
  have minus : ∀ (i : Fin d) (R : Site d N), ((0 : Site d N) = R - step i) = (R = step i) :=
    fun i R => propext (by rw [eq_comm, sub_eq_zero])
  ext a b
  simp only [blochMatrix, hoppingHamiltonian, of_apply, plus, minus, mul_assoc, ← Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, neg_neg]
  rw [← Finset.sum_add_distrib, tightBindingEnergy]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phase]
  push_cast
  ring_nf

/-- **The spectrum of the finite crystal** is `E(2πκ/N)`, `κ ∈ (ℤ/N)^d`. -/
theorem charpoly_hopping (t : ℝ) :
    (hoppingHamiltonian (d := d) (N := N) t).charpoly
      = ∏ κ : Site d N,
        (X - C (tightBindingEnergy t (fun i => 2 * π * latticePoint κ i) : ℂ)) := by
  rw [charpoly_eq_prod_blochMatrix (isTranslationInvariant_hopping t)]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [blochMatrix_hopping, charpoly, det_fin_one, charmatrix_apply_eq, of_apply]

/-- **The band** is the interval `[-2d|t|, 2d|t|]`, so its width is `4d|t|`. -/
theorem range_tightBindingEnergy (t : ℝ) :
    range (tightBindingEnergy (d := d) t) = Icc (-(2 * d * |t|)) (2 * d * |t|) := by
  have diag : ∀ φ : ℝ,
      tightBindingEnergy (d := d) t (fun _ => φ) = -(2 * d * t) * Real.cos φ := by
    intro φ
    simp only [tightBindingEnergy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  apply Subset.antisymm
  · rintro E ⟨θ, rfl⟩
    have h : |tightBindingEnergy t θ| ≤ 2 * d * |t| := by
      have hs : |∑ i, Real.cos (θ i)| ≤ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => Real.abs_cos_le_one (θ i)).trans ?_
        simp
      rw [tightBindingEnergy, abs_mul, abs_neg, abs_mul, abs_two]
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
    exact abs_le.1 h
  · intro E hE
    have sub : Icc (-(2 * d * |t|)) (2 * d * |t|)
        ⊆ (fun φ => -(2 * d * t) * Real.cos φ) '' Icc 0 π := by
      have h := intermediate_value_uIcc (a := 0) (b := π)
        (f := fun φ => -(2 * d * t) * Real.cos φ) (by fun_prop)
      rw [uIcc_of_le Real.pi_nonneg] at h
      refine Subset.trans ?_ h
      rw [Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one, neg_neg]
      intro y hy
      have hd : (0 : ℝ) ≤ 2 * d := by positivity
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht] at hy
        exact Icc_subset_uIcc hy
      · rw [abs_of_nonpos ht, mul_neg, neg_neg] at hy
        rw [uIcc_comm]
        exact Icc_subset_uIcc hy
    obtain ⟨φ, -, hφ⟩ := sub hE
    exact ⟨fun _ => φ, (diag φ).trans hφ⟩

/-- **Near `θ = 0` the band is parabolic**: `E(θ) = -2dt + t |θ|² + O(θ⁴)`. -/
theorem abs_tightBindingEnergy_sub_quadratic (t : ℝ) {θ : Fin d → ℝ} (hθ : ∀ i, |θ i| ≤ 1) :
    |tightBindingEnergy t θ - (-(2 * d * t) + t * ∑ i, θ i ^ 2)|
      ≤ 5 / 48 * |t| * ∑ i, θ i ^ 4 := by
  have h : tightBindingEnergy t θ - (-(2 * d * t) + t * ∑ i, θ i ^ 2)
      = -(2 * t) * ∑ i, (Real.cos (θ i) - (1 - θ i ^ 2 / 2)) := by
    have one : ∑ _i : Fin d, (1 : ℝ) = d := by simp
    rw [tightBindingEnergy, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      one]
    ring
  have hs : |∑ i, (Real.cos (θ i) - (1 - θ i ^ 2 / 2))| ≤ 5 / 96 * ∑ i, θ i ^ 4 := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Real.cos_bound (hθ i)).trans_eq ?_
    rw [Even.pow_abs (by decide), mul_comm]
  rw [h, abs_mul, abs_neg, abs_mul, abs_two]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

/-- The band of the chain with lattice constant `a`, as a function of the wave number. -/
noncomputable def chainBand (t a k : ℝ) : ℝ := -(2 * t) * Real.cos (k * a)

/-- The **group velocity** `E'(k)/ħ` of a band. -/
noncomputable def groupVelocity (ħ : ℝ) (band : ℝ → ℝ) (k : ℝ) : ℝ := deriv band k / ħ

/-- The **effective mass** `ħ²/E''(k)` of a band. -/
noncomputable def effectiveMass (ħ : ℝ) (band : ℝ → ℝ) (k : ℝ) : ℝ := ħ ^ 2 / deriv (deriv band) k

theorem hasDerivAt_chainBand (t a k : ℝ) :
    HasDerivAt (chainBand t a) (2 * t * a * Real.sin (k * a)) k := by
  have h := ((hasDerivAt_mul_const (x := k) a).cos).const_mul (-(2 * t))
  exact h.congr_deriv (by ring)

theorem groupVelocity_chainBand (ħ t a k : ℝ) :
    groupVelocity ħ (chainBand t a) k = 2 * t * a * Real.sin (k * a) / ħ := by
  rw [groupVelocity, (hasDerivAt_chainBand t a k).deriv]

/-- **The effective mass at `k = 0`** is `ħ²/(2ta²)`; for `t > 0` this is the bottom of the
band. -/
theorem effectiveMass_chainBand (ħ t a : ℝ) :
    effectiveMass ħ (chainBand t a) 0 = ħ ^ 2 / (2 * t * a ^ 2) := by
  have h1 : deriv (chainBand t a) = fun k => 2 * t * a * Real.sin (k * a) :=
    funext fun k => (hasDerivAt_chainBand t a k).deriv
  have h2 : HasDerivAt (fun k => 2 * t * a * Real.sin (k * a)) (2 * t * a ^ 2) 0 := by
    have h := ((hasDerivAt_mul_const (x := (0 : ℝ)) a).sin).const_mul (2 * t * a)
    refine h.congr_deriv ?_
    rw [zero_mul, Real.cos_zero]
    ring
  rw [effectiveMass, h1, h2.deriv]

end PhysicsMath.CondensedMatter.Electrons
