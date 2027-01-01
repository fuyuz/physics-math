module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Mathematics.ComplexificationRank
public import PhysicsMath.QuantumFieldTheory.GoldstoneModes.PlaneWaves

/-!
# How many Goldstone modes?

For the fields of `PlaneWaves.lean` the eigenvalues `λ_j` of `H = -iρ` come in pairs `±λ`, so the
rank of `ρ` is even. The positive frequencies are `ω_j(k) = (-λ_j + √(λ_j² + 4k²))/2`. The number
of them that vanish for `k → 0` is `n - ½ rank ρ`: `n - rank ρ` are linear in `k` and `½ rank ρ`
are quadratic in `k` (Watanabe, Murayama; Hidaka).

In a ferromagnet (`n = 2`, rank 2) there is one mode with a quadratic dispersion, as for the spin
waves; for `ρ = 0`, as in an antiferromagnet or a relativistic theory, there are `n` linear modes.

## Physical assumptions
As in `PlaneWaves.lean`.

## Main definitions
- `chargeEigenvalues hρ`: the `λ_j`
- `goldstoneFrequency λ k`: `(-λ + √(λ² + 4k²))/2`

## Main results
- `card_pos_eigenvalues_eq_card_neg`, `two_mul_card_pos_eigenvalues`: the eigenvalues come in
  pairs, and `rank ρ` is even
- `finrank_ker_modeMatrix_eq`: the positive frequencies are the `ω_j(k)`, with multiplicity
- `tendsto_goldstoneFrequency`, `tendsto_goldstoneFrequency_div_sq`
- `card_gapless`, `card_linear`, `card_quadratic`: **the counting rule**
- `ferromagnet_modes`, `relativistic_modes`

## Not covered
Goldstone's theorem for an exact quantum field; the derivation of the Lagrangian from a
microscopic system; interactions and the damping of the modes.

## References
- H. B. Nielsen, S. Chadha, *On how to count Goldstone bosons*, Nucl. Phys. B 105, 445 (1976)
- H. Watanabe, H. Murayama, *Unified Description of Nambu-Goldstone Bosons without Lorentz
  Invariance*, Phys. Rev. Lett. 108, 251602 (2012)
- Y. Hidaka, *Counting Rule for Nambu-Goldstone Modes in Nonrelativistic Systems*,
  Phys. Rev. Lett. 110, 091601 (2013)
-/

@[expose] public section

namespace PhysicsMath.QuantumFieldTheory.GoldstoneModes

open Matrix Complex Filter PhysicsMath.Mathematics
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℝ}

/-! ### The eigenvalues come in pairs -/

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_chargeMatrix (hρ : ρᵀ = -ρ) : (chargeMatrix ρ)ᵀ = -chargeMatrix ρ := by
  rw [chargeMatrix, transpose_smul, ← transpose_map, hρ, ← smul_neg]
  congr 1
  ext a b
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem isHermitian_chargeMatrix (hρ : ρᵀ = -ρ) : (chargeMatrix ρ).IsHermitian := by
  refine Matrix.ext fun a b => ?_
  have h : ρ b a = -ρ a b := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hρ a) b
  simp [chargeMatrix, h]

/-- The eigenvalues `λ_j` of `H = -iρ`. -/
noncomputable def chargeEigenvalues (hρ : ρᵀ = -ρ) : ι → ℝ :=
  (isHermitian_chargeMatrix hρ).eigenvalues

private theorem chargeMatrix_eq (hρ : ρᵀ = -ρ) :
    chargeMatrix ρ = (isHermitian_chargeMatrix hρ).eigenvectorUnitary.1
      * diagonal (fun j => (chargeEigenvalues hρ j : ℂ))
      * star (isHermitian_chargeMatrix hρ).eigenvectorUnitary.1 := by
  have h := (isHermitian_chargeMatrix hρ).spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply] at h

/-- The eigenvalues of `H` and of `-H` are the same, with multiplicities. -/
theorem map_neg_chargeEigenvalues (hρ : ρᵀ = -ρ) :
    Finset.univ.val.map (fun j => -chargeEigenvalues hρ j)
      = Finset.univ.val.map (chargeEigenvalues hρ) := by
  set V := (isHermitian_chargeMatrix hρ).eigenvectorUnitary with hV
  have hVV : V.1 * star V.1 = 1 := mem_unitaryGroup_iff.1 V.2
  have hVV' : star V.1 * V.1 = 1 := mem_unitaryGroup_iff'.1 V.2
  let u : (Matrix ι ι ℂ)ˣ := ⟨V.1, star V.1, hVV, hVV'⟩
  have hc : ∀ d : ι → ℂ, (V.1 * diagonal d * star V.1).charpoly
      = ∏ j, (Polynomial.X - Polynomial.C (d j)) := fun d => by
    have hinv : (u.val)⁻¹ = star V.1 := inv_eq_right_inv hVV
    rw [← hinv, show V.1 = u.val from rfl, charpoly_units_conj, charpoly_diagonal]
  have hneg : -chargeMatrix ρ
      = V.1 * diagonal (fun j => -(chargeEigenvalues hρ j : ℂ)) * star V.1 := by
    have h : diagonal (fun j => -(chargeEigenvalues hρ j : ℂ))
        = -diagonal (fun j => (chargeEigenvalues hρ j : ℂ)) := (diagonal_neg _).symm
    rw [h, Matrix.mul_neg, Matrix.neg_mul, ← chargeMatrix_eq]
  have h : (-chargeMatrix ρ).charpoly = (chargeMatrix ρ).charpoly := by
    rw [← transpose_chargeMatrix hρ, charpoly_transpose]
  rw [hneg, chargeMatrix_eq hρ, ← hV, hc, hc] at h
  have h' := congrArg Polynomial.roots h
  have hr : ∀ d : ι → ℝ, (∏ j, (Polynomial.X - Polynomial.C (d j : ℂ))).roots
      = (Finset.univ.val.map d).map Complex.ofReal := fun d => by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map,
      ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (Complex.ofReal ∘ d)),
      Multiset.map_map]
    rfl
  have e : ∀ j, -(chargeEigenvalues hρ j : ℂ) = ((-chargeEigenvalues hρ j : ℝ) : ℂ) := fun j => by
    rw [ofReal_neg]
  simp only [e] at h'
  rw [hr, hr] at h'
  exact Multiset.map_injective ofReal_injective h'

/-- **The eigenvalues come in pairs `±λ`**: as many are positive as negative. -/
theorem card_pos_eigenvalues_eq_card_neg (hρ : ρᵀ = -ρ) :
    (Finset.univ.filter fun j => 0 < chargeEigenvalues hρ j).card
      = (Finset.univ.filter fun j => chargeEigenvalues hρ j < 0).card := by
  have h := congrArg (Multiset.countP fun x : ℝ => 0 < x) (map_neg_chargeEigenvalues hρ)
  simp only [Multiset.countP_map, neg_pos] at h
  exact h.symm

/-- **The rank of `ρ` is even**: it is twice the number of positive eigenvalues. -/
theorem two_mul_card_pos_eigenvalues (hρ : ρᵀ = -ρ) :
    2 * (Finset.univ.filter fun j => 0 < chargeEigenvalues hρ j).card = ρ.rank := by
  have h1 : (chargeMatrix ρ).rank = ρ.rank := by
    rw [chargeMatrix, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (neg_ne_zero.2 I_ne_zero)), rank_map_ofReal]
  have h2 := (isHermitian_chargeMatrix hρ).rank_eq_card_non_zero_eigs
  rw [h1, Fintype.card_subtype] at h2
  have h3 : (Finset.univ.filter fun j => chargeEigenvalues hρ j ≠ 0)
      = (Finset.univ.filter fun j => 0 < chargeEigenvalues hρ j)
        ∪ Finset.univ.filter fun j => chargeEigenvalues hρ j < 0 := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr fun j _ => by rw [ne_comm, ne_iff_lt_or_gt]
  rw [show (isHermitian_chargeMatrix hρ).eigenvalues = chargeEigenvalues hρ from rfl, h3,
    Finset.card_union_of_disjoint, ← card_pos_eigenvalues_eq_card_neg, ← two_mul] at h2
  · exact h2.symm
  · exact Finset.disjoint_filter.2 fun j _ h h' => lt_asymm h h'

/-! ### The frequencies -/

/-- The frequency `(-λ + √(λ² + 4k²))/2` of the branch with the eigenvalue `λ`, at the wave number
`k`. -/
noncomputable def goldstoneFrequency (l k : ℝ) : ℝ := (-l + √(l ^ 2 + 4 * k ^ 2)) / 2

theorem goldstoneFrequency_root (l k : ℝ) :
    goldstoneFrequency l k ^ 2 + l * goldstoneFrequency l k - k ^ 2 = 0 := by
  have h : √(l ^ 2 + 4 * k ^ 2) ^ 2 = l ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  rw [goldstoneFrequency]
  linear_combination (1 / 4 : ℝ) * h

theorem goldstoneFrequency_pos (l : ℝ) {k : ℝ} (hk : k ≠ 0) : 0 < goldstoneFrequency l k := by
  have h : |l| < √(l ^ 2 + 4 * k ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg l) (by linarith [pow_two_pos_of_ne_zero hk])
  exact half_pos (by linarith [le_abs_self l])

/-- It is the only possible positive solution of `ω² + λω - k² = 0`. -/
theorem eq_goldstoneFrequency_iff {l k ω : ℝ} (hω : 0 < ω) :
    ω ^ 2 + l * ω - k ^ 2 = 0 ↔ goldstoneFrequency l k = ω := by
  refine ⟨fun h => ?_, fun h => h ▸ goldstoneFrequency_root l k⟩
  have h1 := goldstoneFrequency_root l k
  -- the other root `-λ - ω(k)` is not positive
  have hsqrt : |l| ≤ √(l ^ 2 + 4 * k ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hw : 0 ≤ goldstoneFrequency l k + l := by
    unfold goldstoneFrequency
    linarith [neg_le_abs l]
  set w := goldstoneFrequency l k
  have hfac : (w - ω) * (w + ω + l) = 0 := by linear_combination h1 - h
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right (by linarith))

/-- **The positive frequencies are the `ω_j(k)`**, with multiplicity: the number of independent
amplitudes of frequency `ω > 0` at the wave number `k` is the number of `j` with
`ω_j(|k|) = ω`. -/
theorem finrank_ker_modeMatrix_eq (hρ : ρᵀ = -ρ) {k ω : ℝ} (hω : 0 < ω) :
    Module.finrank ℂ (LinearMap.ker (modeMatrix ρ ω (k ^ 2)).mulVecLin)
      = (Finset.univ.filter fun j => goldstoneFrequency (chargeEigenvalues hρ j) k = ω).card := by
  set V := (isHermitian_chargeMatrix hρ).eigenvectorUnitary with hV
  have hVV : V.1 * star V.1 = 1 := mem_unitaryGroup_iff.1 V.2
  set d : ι → ℂ := fun j => ((ω ^ 2 + chargeEigenvalues hρ j * ω - k ^ 2 : ℝ) : ℂ) with hd
  have hM : modeMatrix ρ ω (k ^ 2) = V.1 * diagonal d * star V.1 := by
    have h : diagonal d = ((ω : ℂ) ^ 2 - (k ^ 2 : ℝ)) • 1
        + (ω : ℂ) • diagonal (fun j => (chargeEigenvalues hρ j : ℂ)) := by
      rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_add]
      congr 1
      funext j
      simp only [hd, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [modeMatrix, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hVV, Matrix.mul_smul, Matrix.smul_mul, ← chargeMatrix_eq]
  have hdet : IsUnit V.1.det := isUnit_det_of_right_inverse hVV
  have hdet' : IsUnit (star V.1).det := isUnit_det_of_left_inverse hVV
  have hr : (modeMatrix ρ ω (k ^ 2)).rank = Fintype.card {j // d j ≠ 0} := by
    rw [hM, rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet,
      rank_diagonal]
  have h := (modeMatrix ρ ω (k ^ 2)).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, hr, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl] at h
  have hle := Fintype.card_subtype_le fun j => d j = 0
  have h' : Module.finrank ℂ (LinearMap.ker (modeMatrix ρ ω (k ^ 2)).mulVecLin)
      = Fintype.card {j // d j = 0} := by omega
  rw [h', Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr fun j _ => ?_
  rw [hd, ofReal_eq_zero, eq_goldstoneFrequency_iff hω]

/-! ### Long waves -/

/-- For `k → 0` the frequency tends to `0` if `λ ≥ 0` and to `|λ|` if `λ < 0`. -/
theorem tendsto_goldstoneFrequency (l : ℝ) :
    Tendsto (goldstoneFrequency l) (𝓝 0) (𝓝 (max (-l) 0)) := by
  have h : Continuous (goldstoneFrequency l) := by
    unfold goldstoneFrequency
    fun_prop
  refine h.tendsto' 0 _ ?_
  rw [goldstoneFrequency, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total l 0 with hl | hl
  · rw [abs_of_nonpos hl, max_eq_left (neg_nonneg.2 hl)]
    ring
  · rw [abs_of_nonneg hl, max_eq_right (neg_nonpos.2 hl), neg_add_cancel, zero_div]

/-- For `λ = 0` the dispersion is linear, `ω = |k|`. -/
theorem goldstoneFrequency_zero (k : ℝ) : goldstoneFrequency 0 k = |k| := by
  have h : √((0 : ℝ) ^ 2 + 4 * k ^ 2) = 2 * |k| := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [goldstoneFrequency, h]
  ring

/-- **For `λ > 0` the dispersion is quadratic**, `ω ≈ k²/λ`. -/
theorem tendsto_goldstoneFrequency_div_sq {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => goldstoneFrequency l k / k ^ 2) (𝓝[≠] 0) (𝓝 (1 / l)) := by
  have h : Tendsto (fun k : ℝ => 2 / (l + √(l ^ 2 + 4 * k ^ 2))) (𝓝 0) (𝓝 (1 / l)) := by
    have hc : ContinuousAt (fun k : ℝ => 2 / (l + √(l ^ 2 + 4 * k ^ 2))) 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      positivity
    have h0 : 2 / (l + √(l ^ 2 + 4 * (0 : ℝ) ^ 2)) = 1 / l := by
      rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq hl.le]
      field_simp
      ring
    exact h0 ▸ hc.tendsto
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : k ≠ 0)
  have hs : 0 < l + √(l ^ 2 + 4 * k ^ 2) := by positivity
  have hr : √(l ^ 2 + 4 * k ^ 2) ^ 2 = l ^ 2 + 4 * k ^ 2 := Real.sq_sqrt (by positivity)
  rw [goldstoneFrequency, div_eq_div_iff hs.ne' (pow_ne_zero 2 hk)]
  linear_combination (-1 / 2 : ℝ) * hr

/-- For `λ < 0` the frequency stays away from zero, so that `ω/k²` has no limit. -/
private theorem not_tendsto_div_sq {l c : ℝ} (hl : l ≤ 0) :
    ¬Tendsto (fun k => goldstoneFrequency l k / k ^ 2) (𝓝[≠] 0) (𝓝 c) := by
  intro h
  have hk : Tendsto (fun k : ℝ => k) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h1 := h.mul hk
  rw [mul_zero] at h1
  have h3 : ∀ᶠ k in 𝓝[>] (0 : ℝ), 1 ≤ goldstoneFrequency l k / k ^ 2 * k := by
    have h2' : ∀ᶠ k in 𝓝[>] (0 : ℝ), k ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    filter_upwards [h2'] with k hk
    have hge : k ≤ goldstoneFrequency l k := by
      have h4 : 2 * k ≤ √(l ^ 2 + 4 * k ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [sq_nonneg l]
      rw [goldstoneFrequency]
      linarith
    have e : goldstoneFrequency l k / k ^ 2 * k = goldstoneFrequency l k / k := by
      field_simp
    rw [e, one_le_div hk.1]
    exact hge
  have h5 := h1.mono_left (nhdsGT_le_nhdsNE 0)
  exact absurd (ge_of_tendsto h5 h3) (by norm_num)

/-! ### The counting rule -/

/-- **The number of gapless modes**, those with `ω → 0` for `k → 0`, is `n - ½ rank ρ`. -/
theorem card_gapless (hρ : ρᵀ = -ρ) :
    Nat.card {j // Tendsto (goldstoneFrequency (chargeEigenvalues hρ j)) (𝓝 0) (𝓝 0)}
      = Fintype.card ι - ρ.rank / 2 := by
  have h : ∀ j, Tendsto (goldstoneFrequency (chargeEigenvalues hρ j)) (𝓝 0) (𝓝 0)
      ↔ ¬chargeEigenvalues hρ j < 0 := by
    intro j
    refine ⟨fun h hl => ?_, fun hl => ?_⟩
    · have := tendsto_nhds_unique h (tendsto_goldstoneFrequency _)
      rw [max_eq_left (by linarith)] at this
      linarith
    · have h1 := tendsto_goldstoneFrequency (chargeEigenvalues hρ j)
      rwa [max_eq_right (by linarith [not_lt.1 hl])] at h1
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype, ← card_pos_eigenvalues_eq_card_neg,
    ← two_mul_card_pos_eigenvalues hρ, Nat.mul_div_cancel_left _ two_pos]

/-- **The number of linear modes**, `ω = |k|`, is `n - rank ρ`. -/
theorem card_linear (hρ : ρᵀ = -ρ) :
    Nat.card {j // ∀ k, goldstoneFrequency (chargeEigenvalues hρ j) k = |k|}
      = Fintype.card ι - ρ.rank := by
  have h : ∀ j, (∀ k, goldstoneFrequency (chargeEigenvalues hρ j) k = |k|)
      ↔ ¬chargeEigenvalues hρ j ≠ 0 := by
    intro j
    rw [not_not]
    refine ⟨fun h => ?_, fun h k => by rw [h, goldstoneFrequency_zero]⟩
    have h0 := goldstoneFrequency_root (chargeEigenvalues hρ j) 1
    rw [h 1, abs_one] at h0
    linarith
  have h2 := (isHermitian_chargeMatrix hρ).rank_eq_card_non_zero_eigs
  have h1 : (chargeMatrix ρ).rank = ρ.rank := by
    rw [chargeMatrix, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (neg_ne_zero.2 I_ne_zero)), rank_map_ofReal]
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, ← h1, h2]
  rfl

/-- **The number of quadratic modes**, `ω/k² → c > 0`, is `½ rank ρ`. -/
theorem card_quadratic (hρ : ρᵀ = -ρ) :
    Nat.card {j // ∃ c, 0 < c ∧ Tendsto
        (fun k => goldstoneFrequency (chargeEigenvalues hρ j) k / k ^ 2) (𝓝[≠] 0) (𝓝 c)}
      = ρ.rank / 2 := by
  have h : ∀ j, (∃ c, 0 < c ∧ Tendsto
        (fun k => goldstoneFrequency (chargeEigenvalues hρ j) k / k ^ 2) (𝓝[≠] 0) (𝓝 c))
      ↔ 0 < chargeEigenvalues hρ j := by
    intro j
    refine ⟨fun ⟨c, _, hc⟩ => ?_, fun hl => ⟨_, one_div_pos.2 hl,
      tendsto_goldstoneFrequency_div_sq hl⟩⟩
    by_contra hl
    exact not_tendsto_div_sq (not_lt.1 hl) hc
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← two_mul_card_pos_eigenvalues hρ, Nat.mul_div_cancel_left _ two_pos]

/-! ### Examples -/

/-- **A ferromagnet**: two broken rotations whose commutator has a nonzero density. There is one
gapless mode, and its dispersion is quadratic. -/
theorem ferromagnet_modes {r : ℝ} (hr : r ≠ 0) :
    ∃ hρ : (!![0, r; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, r; -r, 0],
      Nat.card {j // Tendsto (goldstoneFrequency (chargeEigenvalues hρ j)) (𝓝 0) (𝓝 0)} = 1
        ∧ Nat.card {j // ∃ c, 0 < c ∧ Tendsto
          (fun k => goldstoneFrequency (chargeEigenvalues hρ j) k / k ^ 2) (𝓝[≠] 0) (𝓝 c)}
          = 1 := by
  have hρ : (!![0, r; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, r; -r, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hrank : (!![0, r; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    refine (rank_of_isUnit _ ?_).trans (Fintype.card_fin 2)
    rw [isUnit_iff_isUnit_det, det_fin_two_of, isUnit_iff_ne_zero]
    simpa using hr
  refine ⟨hρ, ?_, ?_⟩
  · rw [card_gapless, hrank, Fintype.card_fin]
  · rw [card_quadratic, hrank]

/-- **An antiferromagnet or a relativistic theory**, `ρ = 0`: there are `n` linear modes. -/
theorem relativistic_modes :
    ∃ hρ : (0 : Matrix ι ι ℝ)ᵀ = -0,
      Nat.card {j // ∀ k, goldstoneFrequency (chargeEigenvalues hρ j) k = |k|}
        = Fintype.card ι := by
  refine ⟨by rw [transpose_zero, neg_zero], ?_⟩
  rw [card_linear, rank_zero, Nat.sub_zero]

end PhysicsMath.QuantumFieldTheory.GoldstoneModes
