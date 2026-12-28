module

public import PhysicsMath.CondensedMatter.AndersonLocalization.Dynamics
public import PhysicsMath.Mathematics.CubeDistanceSum

/-!
# Absence of diffusion on the cubic lattice

A cube of the `d`-dimensional cubic lattice with side `N`, hopping `-1` between nearest
neighbours, and a random potential at each site. An electron that starts at the site `y` has, for
`q = 2d C/λ^s ≤ 1/8`,

`E sup_t ∑_x |x - y|₁² p_t(x) ≤ (R/λ) · 2 (2d + λB) · 3^d`,

a bound that does not depend on `N` or on the time: the mean square displacement does not grow.
**The electron does not diffuse.** For the uniform distribution of the potential on `[-1, 1]` this
holds for `λ ≥ 2304 d²`, with the bound `2 · 3^d`.

## Physical assumptions
As in `Dynamics`; hopping to nearest neighbours in a cube with free boundaries.

## Not covered
Periodic boundary conditions, the infinite lattice, weak disorder. The threshold for `λ` is not
optimal.

## Main definitions
- `cubicHopping d N`: the tight-binding hopping on the cube
- `uniformDisorder`: the uniform distribution on `[-1, 1]`

## Main results
- `absence_of_diffusion`, `absence_of_diffusion_uniform`

## References
- P. W. Anderson, *Absence of diffusion in certain random lattices*, Phys. Rev. **109**, 1492
  (1958)
- J. Fröhlich, T. Spencer, *Absence of diffusion in the Anderson tight binding model for large
  disorder or low energy*, Commun. Math. Phys. **88**, 151 (1983)
- M. Aizenman, S. Molchanov, *Localization at large disorder and at extreme energies: an
  elementary derivation*, Commun. Math. Phys. **157**, 245 (1993)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory
open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations
open scoped ENNReal

variable {d N : ℕ}

/-- The distance `|x - y|₁ = ∑_i |x_i - y_i|` on the cube: the least number of bonds between two
sites. -/
def cubicDist (x y : Fin d → Fin N) : ℕ := ∑ i, Nat.dist (x i) (y i)

theorem cubicDist_self (x : Fin d → Fin N) : cubicDist x x = 0 := by
  simp [cubicDist, Nat.dist_self]

theorem cubicDist_comm (x y : Fin d → Fin N) : cubicDist x y = cubicDist y x :=
  Finset.sum_congr rfl fun _ _ => Nat.dist_comm _ _

/-- A site of the cube has at most `2d` nearest neighbours. -/
private theorem card_neighbours_le (x : Fin d → Fin N) :
    (Finset.univ.filter fun u => cubicDist x u = 1).card ≤ 2 * d := by
  -- the neighbour of `x` in the direction `i`, upwards or downwards
  set f : Fin d × Bool → (Fin d → Fin N) := fun p =>
    Function.update x p.1
      (if h : (if p.2 then (x p.1 : ℕ) + 1 else (x p.1 : ℕ) - 1) < N
        then ⟨_, h⟩ else x p.1) with hf
  have hsub : (Finset.univ.filter fun u => cubicDist x u = 1) ⊆ Finset.univ.image f := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hsum : ∑ j, Nat.dist (x j) (u j) = 1 := hu.2
    obtain ⟨i, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hsplit := Finset.sum_erase_add Finset.univ (fun j => Nat.dist (x j) (u j))
      (Finset.mem_univ i)
    rw [hsum] at hsplit
    have hi : Nat.dist (x i) (u i) = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, Nat.dist (x j) (u j) = 0 := by omega
    have hne : ∀ j, j ≠ i → u j = x j := fun j hj => by
      have h := Nat.eq_of_dist_eq_zero
        (Finset.sum_eq_zero_iff.1 hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
      exact (Fin.ext h).symm
    have hcase : (u i : ℕ) = x i + 1 ∨ (u i : ℕ) = x i - 1 := by
      simp only [Nat.dist] at hi
      omega
    refine Finset.mem_image.2 ⟨(i, decide ((u i : ℕ) = x i + 1)), Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      rw [hf]
      dsimp only
      rw [Function.update_self]
      have hval : (if decide ((u j : ℕ) = x j + 1) = true then (x j : ℕ) + 1
          else (x j : ℕ) - 1) = u j := by
        simp only [decide_eq_true_eq]
        split_ifs with h
        · exact h.symm
        · exact (hcase.resolve_left h).symm
      have hlt : (if decide ((u j : ℕ) = x j + 1) = true then (x j : ℕ) + 1
          else (x j : ℕ) - 1) < N := by
        rw [hval]
        exact (u j).isLt
      rw [dite_eq_left hlt]
      exact Fin.ext hval
    · rw [hf]
      dsimp only
      rw [Function.update_of_ne hj, hne j hj]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- The tight-binding hopping on the cube of side `N` in `d` dimensions: amplitude `-1` between
nearest neighbours. -/
def cubicHopping (d N : ℕ) : Hopping (Fin d → Fin N) (2 * d) where
  T := Matrix.of fun x y => if cubicDist x y = 1 then -1 else 0
  isHermitian := by
    refine IsHermitian.ext fun x y => ?_
    simp only [of_apply, cubicDist_comm y x]
    split_ifs <;> simp
  dist := cubicDist
  dist_self := cubicDist_self
  dist_le x u y _ h := by
    have h1 : cubicDist x u = 1 := by
      by_contra h1
      exact h (by simp [h1])
    have h2 : cubicDist x y ≤ cubicDist x u + cubicDist u y := by
      rw [cubicDist, cubicDist, cubicDist, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => Nat.dist.triangle_inequality _ _ _
    omega
  norm_le x u _ := by
    simp only [of_apply]
    split_ifs <;> simp
  card_le x := by
    refine (Finset.card_le_card fun u hu => ?_).trans (card_neighbours_le x)
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hu.1, ?_⟩
    by_contra h
    exact hu.2.2 (by simp [h])

/-- There is no potential in the hopping matrix of the cube. -/
theorem cubicHopping_T_self (x : Fin d → Fin N) : (cubicHopping d N).T x x = 0 := by
  simp [cubicHopping, cubicDist_self]

variable (P : Disorder) {lam ħ s B : ℝ}

/-- **Absence of diffusion**: at strong disorder, `2d C/λ^s ≤ 1/8`, the expected largest mean
square displacement over all times is bounded, uniformly in the size of the cube. -/
theorem absence_of_diffusion (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : ((2 * d : ℕ) : ℝ) * momentConstant P s / lam ^ s ≤ 1 / 8)
    (hB : ∀ᵐ v ∂P.ν, |v| ≤ B) {y : Fin d → Fin N}
    {ψ : ((Fin d → Fin N) → ℝ) → ℝ → EuclideanSpace ℂ (Fin d → Fin N)}
    (h : ∀ ω, IsSchrodingerEvolution ħ (hamiltonianObservable (cubicHopping d N) lam ω) (ψ ω))
    (h0 : ∀ ω, ψ ω 0 = EuclideanSpace.single y 1) :
    ∫⁻ ω, ⨆ t, ∑ x, (cubicDist x y : ℝ≥0∞) ^ 2 * ‖ψ ω t x‖ₑ ^ 2 ∂P.measure (Fin d → Fin N)
      ≤ ENNReal.ofReal (localizationConstant P (2 * d) lam 0 B * 3 ^ d) := by
  set M := cubicHopping d N
  set q := ((2 * d : ℕ) : ℝ) * momentConstant P s / lam ^ s with hqdef
  set K := localizationConstant P (2 * d) lam 0 B with hKdef
  have hq0 : 0 ≤ q := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (momentConstant_pos P hs1).le) (Real.rpow_nonneg hlam.le _)
  have hK0 : 0 ≤ K := zero_le_one.trans
    (one_le_localizationConstant P _ hlam le_rfl hB)
  have hτ : ∀ x, ‖M.T x x‖ ≤ 0 := fun x => by rw [cubicHopping_T_self, norm_zero]
  set A : (Fin d → Fin N) → ((Fin d → Fin N) → ℝ) → ℝ≥0∞ := fun x ω =>
    ⨆ t, ‖amplitude M lam ħ ω t x y‖ₑ with hA
  have hAm : ∀ x, Measurable (A x) := fun x => measurable_iSup_enorm_amplitude M lam ħ x y
  have hpt : ∀ ω, ⨆ t, ∑ x, (cubicDist x y : ℝ≥0∞) ^ 2 * ‖ψ ω t x‖ₑ ^ 2
      ≤ ∑ x, (cubicDist x y : ℝ≥0∞) ^ 2 * A x ω := fun ω =>
    iSup_le fun t => Finset.sum_le_sum fun x _ => by
      refine mul_le_mul_right ?_ _
      rw [apply_eq_amplitude M lam ħ (h ω) (h0 ω)]
      exact (pow_le_of_le_one zero_le (enorm_amplitude_le_one M lam ħ ω t x y)
        two_ne_zero).trans (le_iSup (fun t => ‖amplitude M lam ħ ω t x y‖ₑ) t)
  have hterm : ∀ x, ∫⁻ ω, (cubicDist x y : ℝ≥0∞) ^ 2 * A x ω ∂P.measure (Fin d → Fin N)
      ≤ ENNReal.ofReal (K * (1 / 2) ^ cubicDist x y) := by
    intro x
    have h1 := lintegral_iSup_amplitude_le M lam ħ P hlam hs hs1
      (hq.trans (by norm_num)) hτ hB x y
    have hmin : min (M.dist x y) (M.dist y x) = cubicDist x y := by
      change min (cubicDist x y) (cubicDist y x) = _
      rw [cubicDist_comm y x, min_self]
    rw [hmin] at h1
    rw [lintegral_const_mul _ (hAm x)]
    refine (mul_le_mul_right h1 _).trans ?_
    set n := cubicDist x y
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (n : ℝ) ^ 2 ≤ 4 ^ n := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h5 : (n : ℝ) ^ 2 * q ^ n ≤ (1 / 2) ^ n := by
      refine (mul_le_mul h4 (pow_le_pow_left₀ hq0 hq n) (pow_nonneg hq0 _)
        (by positivity)).trans_eq ?_
      rw [← mul_pow]
      norm_num
    calc (n : ℝ) ^ 2 * (K * q ^ n) = K * ((n : ℝ) ^ 2 * q ^ n) := by ring
      _ ≤ K * (1 / 2) ^ n := mul_le_mul_of_nonneg_left h5 hK0
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun x _ => (hAm x).const_mul _]
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg hK0 (by positivity),
    ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sum_cube_half_pow_le y) hK0)

/-! ### The uniform distribution -/

/-- The uniform distribution of the potential on `[-1, 1]`, with density `1/2`. -/
noncomputable def uniformDisorder : Disorder where
  ν := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1) 1)
  isProbability := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  R := 2⁻¹
  le_volume := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    refine Measure.le_iff.2 fun B _ => ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_le_self B) _

theorem abs_le_one_uniformDisorder : ∀ᵐ v ∂uniformDisorder.ν, |v| ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  exact abs_le.2 hv

/-- For the uniform distribution and `s = 1/2` the constant of the moment bound is `3`. -/
theorem momentConstant_uniformDisorder : momentConstant uniformDisorder 2⁻¹ = 3 := by
  have h : (2 : ℝ) * uniformDisorder.R = 1 := mul_inv_cancel₀ two_ne_zero
  rw [momentConstant, h, Real.one_rpow]
  norm_num

/-- **Anderson localization on the cubic lattice**: with a potential uniformly distributed on
`[-λ, λ]` and `λ ≥ 2304 d²`, the expected largest mean square displacement over all times is at
most `2 · 3^d`, in a cube of any size. -/
theorem absence_of_diffusion_uniform (hlam : 0 < lam) (hd : 2304 * (d : ℝ) ^ 2 ≤ lam)
    {y : Fin d → Fin N}
    {ψ : ((Fin d → Fin N) → ℝ) → ℝ → EuclideanSpace ℂ (Fin d → Fin N)}
    (h : ∀ ω, IsSchrodingerEvolution ħ (hamiltonianObservable (cubicHopping d N) lam ω) (ψ ω))
    (h0 : ∀ ω, ψ ω 0 = EuclideanSpace.single y 1) :
    ∫⁻ ω, ⨆ t, ∑ x, (cubicDist x y : ℝ≥0∞) ^ 2 * ‖ψ ω t x‖ₑ ^ 2
        ∂uniformDisorder.measure (Fin d → Fin N)
      ≤ ENNReal.ofReal (2 * 3 ^ d) := by
  have hsqrt : 48 * (d : ℝ) ≤ lam ^ (2⁻¹ : ℝ) := by
    rw [← one_div, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hd)
    ring
  have hq : ((2 * d : ℕ) : ℝ) * momentConstant uniformDisorder 2⁻¹ / lam ^ (2⁻¹ : ℝ)
      ≤ 1 / 8 := by
    rw [momentConstant_uniformDisorder, div_le_iff₀ (Real.rpow_pos_of_pos hlam _)]
    push_cast
    linarith
  refine (absence_of_diffusion uniformDisorder hlam (by norm_num) (by norm_num) hq
    abs_le_one_uniformDisorder h h0).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  have hd2 : 2 * (d : ℝ) ≤ lam := by
    refine le_trans ?_ hd
    rcases Nat.eq_zero_or_pos d with h0 | h1
    · simp [h0]
    · have h2 : (1 : ℝ) ≤ d := by exact_mod_cast h1
      nlinarith
  have hK : localizationConstant uniformDisorder (2 * d) lam 0 1 = (2 * d + lam) / lam := by
    have hR : uniformDisorder.R = 2⁻¹ := rfl
    rw [localizationConstant, hR]
    push_cast
    field_simp
    ring
  rw [hK, div_le_iff₀ hlam]
  linarith

end PhysicsMath.CondensedMatter.AndersonLocalization
