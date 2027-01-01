module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import PhysicsMath.Mathematics.SquareGeometricSum

/-!
# The open chain of Hatano and Nelson: real spectrum and skin effect

A particle on `n` sites in a row hops with the amplitude `tR` from a site to its right neighbour and
with `tL` to its left neighbour. For `tR ≠ tL` the Hamiltonian is not Hermitian.

## Physical assumptions
One particle, nearest-neighbour hopping: the amplitudes `tR`, `tL > 0` are inputs that describe the
system (see `Loss` for a system that realizes them). Here `ħ = 1`.

## Main definitions
- `hoppingMatrix n tR tL`: the Hamiltonian
- `skinMode n tR tL k`: the eigenvectors

## Main results
- `hoppingMatrix_mul_diagonal`: **the imaginary gauge transformation**, a similarity to the
  Hermitian chain with the hopping `√(tR tL)`
- `hoppingMatrix_mulVec_skinMode`, `charpoly_hoppingMatrix`, `spectrum_hoppingMatrix`: **all
  eigenvalues are real**, `2 √(tR tL) cos(kπ/(n+1))`
- `skin_effect`: **all eigenvectors sit at the same end**: for `tL < tR` and `q = tL/tR`, the sites
  at a distance of at least `m` from the last site carry at most the fraction
  `(1+q)/(1-q)³ (m+1)² q^m` of `∑ |ψ|²`, for every eigenvector and every length
- `hoppingMatrix_submatrix_rev`: the reflection of the chain exchanges `tR` and `tL`

## References
- N. Hatano, D. R. Nelson, *Localization transitions in non-Hermitian quantum mechanics*, Phys.
  Rev. Lett. **77**, 570 (1996)
- S. Yao, Z. Wang, *Edge states and topological invariants of non-Hermitian systems*, Phys. Rev.
  Lett. **121**, 086803 (2018)
-/

@[expose] public section

open Matrix Finset Polynomial

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

variable (n : ℕ) (tR tL : ℝ)

/-- The **Hamiltonian of Hatano and Nelson** on an open chain: `tR` at `(i + 1, i)`, `tL` at
`(i, i + 1)`. -/
def hoppingMatrix : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if (i : ℕ) = j + 1 then (tR : ℂ) else if (j : ℕ) = i + 1 then (tL : ℂ) else 0

/-- The action on amplitudes `g (j + 1)` with `g 0 = 0`: the term `g (n + 1)` beyond the right end
is missing. -/
theorem hoppingMatrix_mulVec_of_left_boundary {g : ℕ → ℂ} (h0 : g 0 = 0) (i : Fin n) :
    (hoppingMatrix n tR tL *ᵥ fun j => g (j + 1)) i
      = tR * g i + tL * g (i + 2) - if (i : ℕ) + 1 = n then tL * g (n + 1) else 0 := by
  have hsplit : ∀ j : Fin n, hoppingMatrix n tR tL i j * g (j + 1)
      = (if (i : ℕ) = j + 1 then (tR : ℂ) * g (j + 1) else 0)
        + if (j : ℕ) = i + 1 then (tL : ℂ) * g (j + 1) else 0 := fun j => by
    rw [hoppingMatrix, of_apply]
    by_cases h : (i : ℕ) = j + 1
    · have h' : (j : ℕ) ≠ i + 1 := by omega
      rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', add_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_add, ite_mul, zero_mul]
  have hR : ∑ j : Fin n, (if (i : ℕ) = j + 1 then (tR : ℂ) * g (j + 1) else 0) = tR * g i := by
    rcases i with ⟨_ | i, hi⟩
    · simp [h0]
    · rw [sum_eq_single (⟨i, by omega⟩ : Fin n)]
      · simp
      · exact fun j _ hj => ite_eq_right fun h => hj (Fin.ext (Nat.succ_injective h.symm))
      · simp
  have hL : ∑ j : Fin n, (if (j : ℕ) = i + 1 then (tL : ℂ) * g (j + 1) else 0)
      = tL * g (i + 2) - if (i : ℕ) + 1 = n then tL * g (n + 1) else 0 := by
    by_cases h : (i : ℕ) + 1 < n
    · rw [ite_eq_right h.ne, sub_zero, sum_eq_single (⟨i + 1, h⟩ : Fin n)]
      · simp
      · exact fun j _ hj => ite_eq_right fun h' => hj (Fin.ext h')
      · simp
    · have h' : (i : ℕ) + 1 = n := by omega
      rw [ite_eq_left h', show (i : ℕ) + 2 = n + 1 by omega, sub_self]
      exact sum_eq_zero fun j _ => ite_eq_right fun hj => by omega
  simp only [mulVec, dotProduct, hsplit, sum_add_distrib, hR, hL]
  ring

/-- **The imaginary gauge transformation**: `H D = D H₀` with `D = diag (r^j)`, `r² = tR/tL`, and
the Hermitian chain `H₀` with the hopping `s = tL r`. -/
theorem hoppingMatrix_mul_diagonal {r s : ℝ} (hR : r * s = tR) (hL : tL * r = s) :
    hoppingMatrix n tR tL * diagonal (fun j : Fin n => (r : ℂ) ^ (j : ℕ))
      = diagonal (fun j : Fin n => (r : ℂ) ^ (j : ℕ)) * hoppingMatrix n s s := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [hoppingMatrix, of_apply]
  split_ifs with h1 h2
  · rw [h1, ← hR]
    push_cast
    ring
  · rw [h2, ← hL]
    push_cast
    ring
  · simp

/-- The eigenvector number `k`: `ψ j = r^j sin ((j+1)(k+1)π/(n+1))` with `r = √(tR/tL)`. -/
noncomputable def skinMode (k : ℕ) (j : Fin n) : ℂ :=
  (√(tR / tL) : ℂ) ^ (j : ℕ) * (Real.sin ((j + 1) * ((k + 1) * Real.pi / (n + 1))) : ℂ)

/-- The eigenvalue number `k`: `2 √(tR tL) cos ((k+1)π/(n+1))`. -/
noncomputable def chainEnergy (k : ℕ) : ℝ :=
  2 * √(tR * tL) * Real.cos ((k + 1) * Real.pi / (n + 1))

variable {n tR tL}

private theorem sqrt_ratio (hR : 0 < tR) (hL : 0 < tL) :
    √(tR / tL) * √(tR * tL) = tR ∧ tL * √(tR / tL) = √(tR * tL) := by
  have hsq : √(tR / tL) * √(tR * tL) = tR := by
    rw [← Real.sqrt_mul (by positivity), show tR / tL * (tR * tL) = tR ^ 2 by field_simp,
      Real.sqrt_sq hR.le]
  refine ⟨hsq, ?_⟩
  have h1 : √(tR / tL) ^ 2 = tR / tL := Real.sq_sqrt (by positivity)
  have h2 : 0 < √(tR / tL) := Real.sqrt_pos.mpr (by positivity)
  refine mul_left_cancel₀ h2.ne' ?_
  rw [hsq, show √(tR / tL) * (tL * √(tR / tL)) = tL * √(tR / tL) ^ 2 by ring, h1,
    mul_div_cancel₀ _ hL.ne']

theorem hoppingMatrix_mulVec_skinMode (hR : 0 < tR) (hL : 0 < tL) (k : ℕ) :
    hoppingMatrix n tR tL *ᵥ skinMode n tR tL k = (chainEnergy n tR tL k : ℂ) • skinMode n tR tL k
    := by
  obtain ⟨h1, h2⟩ := sqrt_ratio hR hL
  set r := √(tR / tL) with hr
  set s := √(tR * tL) with hs
  set θ : ℝ := (k + 1) * Real.pi / (n + 1) with hθ
  set g : ℕ → ℂ := fun j => (Real.sin (j * θ) : ℂ) with hg
  have hv : skinMode n tR tL k
      = diagonal (fun j : Fin n => (r : ℂ) ^ (j : ℕ)) *ᵥ fun j : Fin n => g (j + 1) := by
    funext j
    rw [mulVec_diagonal]
    simp only [skinMode, hg, Nat.cast_add_one, ← hθ, ← hr]
  have hsin : hoppingMatrix n s s *ᵥ (fun j : Fin n => g (j + 1))
      = (chainEnergy n tR tL k : ℂ) • fun j : Fin n => g (j + 1) := by
    funext i
    have hend : g (n + 1) = 0 := by
      have : ((n + 1 : ℕ) : ℝ) * θ = (k + 1 : ℕ) * Real.pi := by
        rw [hθ]
        push_cast
        field_simp
      simp only [hg, this, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    have htrig : Real.sin ((i : ℕ) * θ) + Real.sin (((i : ℕ) + 2 : ℕ) * θ)
        = 2 * Real.cos θ * Real.sin (((i : ℕ) + 1 : ℕ) * θ) := by
      push_cast
      rw [show ((i : ℕ) : ℝ) * θ = (((i : ℕ) : ℝ) + 1) * θ - θ by ring,
        show (((i : ℕ) : ℝ) + 2) * θ = (((i : ℕ) : ℝ) + 1) * θ + θ by ring, Real.sin_sub,
        Real.sin_add]
      ring
    rw [hoppingMatrix_mulVec_of_left_boundary _ _ _ (by simp [hg]), hend, mul_zero, ite_self,
      sub_zero, Pi.smul_apply, smul_eq_mul, ← mul_add, chainEnergy, ← hθ, ← hs]
    have := congrArg (fun x : ℝ => (s : ℂ) * (x : ℂ)) htrig
    push_cast at this ⊢
    simp only [hg]
    push_cast
    linear_combination this
  rw [hv, mulVec_mulVec, hoppingMatrix_mul_diagonal n tR tL h1 h2, ← mulVec_mulVec, hsin,
    mulVec_smul]

private theorem angle_mem {k : ℕ} (hk : k < n) :
    (k + 1) * Real.pi / (n + 1) ∈ Set.Ioo 0 Real.pi := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
  have : (k : ℝ) < n := by exact_mod_cast hk
  gcongr

theorem skinMode_zero_ne_zero {k : ℕ} (hk : k < n) :
    skinMode n tR tL k ⟨0, by omega⟩ ≠ 0 := by
  have h := Real.sin_pos_of_mem_Ioo (angle_mem hk)
  have h' : (√(tR / tL) : ℂ) ^ 0 * (Real.sin (((0 : ℕ) + 1) * ((k + 1) * Real.pi / (n + 1))) : ℂ)
      ≠ 0 := by
    rw [pow_zero, one_mul, Nat.cast_zero, zero_add, one_mul]
    exact Complex.ofReal_ne_zero.mpr h.ne'
  exact h'

/-- The `n` energies are different. -/
theorem chainEnergy_injective (hR : 0 < tR) (hL : 0 < tL) :
    Function.Injective fun k : Fin n => chainEnergy n tR tL k := by
  intro k l h
  have hs : (2 : ℝ) * √(tR * tL) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (mul_pos hR hL)).ne'
  have h1 := Real.injOn_cos (Set.Ioo_subset_Icc_self (angle_mem k.isLt))
    (Set.Ioo_subset_Icc_self (angle_mem l.isLt)) (mul_left_cancel₀ hs h)
  rw [div_left_inj₀ (by positivity), mul_left_inj' Real.pi_ne_zero, add_left_inj,
    Nat.cast_inj] at h1
  exact Fin.ext h1

/-- **The characteristic polynomial of the open chain.** -/
theorem charpoly_hoppingMatrix (hR : 0 < tR) (hL : 0 < tL) :
    (hoppingMatrix n tR tL).charpoly = ∏ k : Fin n, (X - C (chainEnergy n tR tL k : ℂ)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C (fun k : Fin n => (chainEnergy n tR tL k : ℂ))
      (univ : Finset (Fin n)))
    (charpoly_monic _) ?_ ?_
  · refine prod_dvd_of_coprime ?_ fun k _ => ?_
    · exact (pairwise_coprime_X_sub_C (Complex.ofReal_injective.comp
        (chainEnergy_injective hR hL))).set_pairwise _
    · rw [dvd_iff_isRoot, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
      refine ⟨skinMode n tR tL k,
        fun h => skinMode_zero_ne_zero k.isLt (congrFun h ⟨0, _⟩), ?_⟩
      rw [sub_mulVec, hoppingMatrix_mulVec_skinMode hR hL, scalar_apply, ← smul_one_eq_diagonal,
        smul_mulVec, one_mulVec, sub_self]
  · rw [charpoly_natDegree_eq_dim, natDegree_finsetProd_X_sub_C_eq_card, card_univ]

/-- **The open chain has a real spectrum**, whatever the ratio of `tR` and `tL`. -/
theorem spectrum_hoppingMatrix (hR : 0 < tR) (hL : 0 < tL) :
    spectrum ℂ (hoppingMatrix n tR tL)
      = Set.range fun k : Fin n => (chainEnergy n tR tL k : ℂ) := by
  ext E
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_hoppingMatrix hR hL, isRoot_prod]
  simp only [mem_univ, true_and, root_X_sub_C, Set.mem_range]

/-- An eigenvector is determined by its value at the left end. -/
theorem eq_zero_of_eigenvector_apply_zero (hL : tL ≠ 0) {E : ℂ} {ψ : Fin n → ℂ}
    (hψ : hoppingMatrix n tR tL *ᵥ ψ = E • ψ) (h0 : ∀ h : 0 < n, ψ ⟨0, h⟩ = 0) : ψ = 0 := by
  set g : ℕ → ℂ := fun j => if h : j - 1 < n ∧ 0 < j then ψ ⟨j - 1, h.1⟩ else 0 with hg
  have hgψ : ψ = fun j : Fin n => g (j + 1) := by
    funext j
    simp [hg, j.isLt]
  have hind : ∀ j, j ≤ n → g j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j with
      | 0 => simp [hg]
      | 1 => simp [hg, h0 (by omega)]
      | i + 2 =>
        have hi : i < n := by omega
        have h := congrFun hψ ⟨i, hi⟩
        rw [hgψ, hoppingMatrix_mulVec_of_left_boundary _ _ _ (by simp [hg]),
          ite_eq_right (show i + 1 ≠ n by omega)] at h
        simp only [Pi.smul_apply, smul_eq_mul, sub_zero] at h
        rw [ih i (by omega) (by omega), ih (i + 1) (by omega) (by omega)] at h
        simp only [mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hL)
  rw [hgψ]
  exact funext fun j => hind _ j.isLt

/-- Every eigenvector is a multiple of one of the `skinMode`. -/
theorem exists_eq_smul_skinMode (hR : 0 < tR) (hL : 0 < tL) {E : ℂ} {ψ : Fin n → ℂ}
    (hψ : hoppingMatrix n tR tL *ᵥ ψ = E • ψ) (hψ0 : ψ ≠ 0) :
    ∃ k < n, ∃ c : ℂ, ψ = c • skinMode n tR tL k := by
  have hE : E ∈ spectrum ℂ (hoppingMatrix n tR tL) := by
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨ψ, hψ0, ?_⟩
    rw [sub_mulVec, hψ, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, sub_self]
  rw [spectrum_hoppingMatrix hR hL] at hE
  obtain ⟨k, rfl⟩ := hE
  have hn : 0 < n := k.pos
  set c := ψ ⟨0, hn⟩ / skinMode n tR tL k ⟨0, hn⟩ with hc
  refine ⟨k, k.isLt, c, sub_eq_zero.mp (eq_zero_of_eigenvector_apply_zero (tR := tR) hL.ne'
    (E := (chainEnergy n tR tL k : ℂ)) ?_ fun _ => ?_)⟩
  · rw [mulVec_sub, mulVec_smul, hψ, hoppingMatrix_mulVec_skinMode hR hL, smul_sub, smul_comm]
  · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hc,
      div_mul_cancel₀ _ (skinMode_zero_ne_zero k.isLt), sub_self]

/-- The weight of `skinMode` at the site with the distance `i` from the right end, `i = 1` being
the last site. -/
private theorem norm_sq_skinMode (hR : 0 < tR) (hL : 0 < tL) (k : ℕ) (j : Fin n) :
    ‖skinMode n tR tL k j‖ ^ 2 = ((tL / tR) ^ n)⁻¹ * ((tL / tR) ^ (n - j)
      * Real.sin ((n - j : ℕ) * ((k + 1) * Real.pi / (n + 1))) ^ 2) := by
  set θ : ℝ := (k + 1) * Real.pi / (n + 1) with hθ
  have hq : tL / tR ≠ 0 := (div_pos hL hR).ne'
  have hsin : Real.sin ((j + 1) * θ) ^ 2 = Real.sin ((n - j : ℕ) * θ) ^ 2 := by
    have : ((j : ℕ) + 1) * θ = (k + 1 : ℕ) * Real.pi - (n - j : ℕ) * θ := by
      rw [Nat.cast_sub j.isLt.le, hθ]
      push_cast
      field_simp
      ring
    rw [this, Real.sin_nat_mul_pi_sub, neg_sq, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hpow : (√(tR / tL) ^ (j : ℕ)) ^ 2 = ((tL / tR) ^ n)⁻¹ * (tL / tR) ^ (n - j) := by
    have h1 : (tL / tR) ^ n = (tL / tR) ^ (n - j) * (tL / tR) ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
    rw [h1, _root_.mul_inv_rev, inv_mul_cancel_right₀ (pow_ne_zero _ hq), ← inv_pow, inv_div,
      ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (div_pos hR hL).le]
  rw [skinMode, ← hθ, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, mul_pow, sq_abs, hpow, hsin,
    mul_assoc]

/-- **The skin effect**: for `tL < tR` and `q = tL / tR`, the sites at a distance
of at least `m` from the last site carry at most the fraction
`(1 + q)/(1 - q)³ · (m + 1)² q^m` of the weight `∑ |ψ j|²` of any eigenvector, uniformly in the
length `n` and in the eigenvalue. -/
theorem skin_effect (hL : 0 < tL) (hlt : tL < tR) {E : ℂ} {ψ : Fin n → ℂ}
    (hψ : hoppingMatrix n tR tL *ᵥ ψ = E • ψ) (m : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) + m < n), ‖ψ j‖ ^ 2
      ≤ (1 + tL / tR) / (1 - tL / tR) ^ 3 * ((m + 1) ^ 2 * (tL / tR) ^ m)
        * ∑ j, ‖ψ j‖ ^ 2 := by
  have hR : 0 < tR := hL.trans hlt
  set q := tL / tR with hq
  have hq0 : 0 < q := div_pos hL hR
  have hq1 : q < 1 := (div_lt_one hR).mpr hlt
  set C := (1 + q) / (1 - q) ^ 3 with hC
  have hC0 : 0 ≤ C := by
    have : 0 < 1 - q := sub_pos.mpr hq1
    positivity
  rcases eq_or_ne ψ 0 with rfl | hψ0
  · simp
  obtain ⟨k, hk, c, rfl⟩ := exists_eq_smul_skinMode hR hL hψ hψ0
  set θ : ℝ := (k + 1) * Real.pi / (n + 1) with hθ
  set w : ℕ → ℝ := fun i => q ^ i * Real.sin (i * θ) ^ 2 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by positivity
  have hkey : ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) + m < n), w (n - j)
      ≤ C * ((m + 1) ^ 2 * q ^ m) * ∑ j : Fin n, w (n - j) := by
    have hn : 0 < n := by omega
    have hden : q * Real.sin θ ^ 2 ≤ ∑ j : Fin n, w (n - j) := by
      refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => hw0 _)
        (mem_univ (⟨n - 1, by omega⟩ : Fin n)))
      simp [hw, show n - (n - 1) = 1 by omega]
    have hnum : ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) + m < n), w (n - j)
        = ∑ s ∈ range (n - m), w (m + 1 + s) := by
      refine sum_bij' (fun j _ => n - j - (m + 1))
        (fun s hs => (⟨n - (m + 1 + s), by omega⟩ : Fin n)) (fun j hj => ?_) (fun s hs => ?_)
        (fun j hj => ?_) (fun s hs => ?_) fun j hj => ?_
      · simp only [mem_filter, mem_univ, true_and] at hj
        rw [mem_range]
        omega
      · rw [mem_range] at hs
        simp only [mem_filter, mem_univ, true_and]
        omega
      · simp only [mem_filter, mem_univ, true_and] at hj
        exact Fin.ext (by change n - (m + 1 + (n - j - (m + 1))) = j; omega)
      · rw [mem_range] at hs
        change n - (n - (m + 1 + s)) - (m + 1) = s
        omega
      · simp only [mem_filter, mem_univ, true_and] at hj
        rw [show m + 1 + (n - j - (m + 1)) = n - j by omega]
    have hterm : ∀ s, w (m + 1 + s)
        ≤ q * Real.sin θ ^ 2 * ((m + 1) ^ 2 * q ^ m) * (((s : ℝ) + 1) ^ 2 * q ^ s) := by
      intro s
      have h1 : Real.sin ((m + 1 + s : ℕ) * θ) ^ 2
          ≤ (((m : ℝ) + 1) * ((s : ℝ) + 1)) ^ 2 * Real.sin θ ^ 2 := by
        rw [← sq_abs, ← sq_abs (Real.sin θ), ← mul_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sin_nat_mul_le _ _).trans ?_) 2
        gcongr
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) s)]
      refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le _)).trans_eq ?_
      rw [pow_add, pow_add, pow_one]
      ring
    calc ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) + m < n), w (n - j)
        = ∑ s ∈ range (n - m), w (m + 1 + s) := hnum
      _ ≤ ∑ s ∈ range (n - m),
            q * Real.sin θ ^ 2 * ((m + 1) ^ 2 * q ^ m) * (((s : ℝ) + 1) ^ 2 * q ^ s) :=
          sum_le_sum fun s _ => hterm s
      _ ≤ q * Real.sin θ ^ 2 * ((m + 1) ^ 2 * q ^ m) * C := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_succ_sq_mul_pow_le hq0.le hq1 _) (by positivity)
      _ = C * ((m + 1) ^ 2 * q ^ m) * (q * Real.sin θ ^ 2) := by ring
      _ ≤ C * ((m + 1) ^ 2 * q ^ m) * ∑ j : Fin n, w (n - j) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hnorm : ∀ j : Fin n, ‖(c • skinMode n tR tL k) j‖ ^ 2
      = (‖c‖ ^ 2 * (q ^ n)⁻¹) * w (n - j) := fun j => by
    rw [Pi.smul_apply, norm_smul, mul_pow, norm_sq_skinMode hR hL, mul_assoc]
  simp only [hnorm, ← mul_sum]
  rw [mul_left_comm (C * _)]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

/-- The reflection of the chain exchanges the two hopping amplitudes: for `tR < tL` all
eigenvectors sit at the left end. -/
theorem hoppingMatrix_submatrix_rev :
    (hoppingMatrix n tR tL).submatrix Fin.rev Fin.rev = hoppingMatrix n tL tR := by
  ext i j
  have h1 : (i.rev : ℕ) = j.rev + 1 ↔ (j : ℕ) = i + 1 := by
    simp only [Fin.val_rev]
    omega
  have h2 : (j.rev : ℕ) = i.rev + 1 ↔ (i : ℕ) = j + 1 := by
    simp only [Fin.val_rev]
    omega
  simp only [hoppingMatrix, submatrix_apply, of_apply, h1, h2]
  by_cases h : (j : ℕ) = i + 1
  · rw [ite_eq_left h, ite_eq_right (show (i : ℕ) ≠ j + 1 by omega), ite_eq_left h]
  · simp [h]

end PhysicsMath.CondensedMatter.NonHermitian
