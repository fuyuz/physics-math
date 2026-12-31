module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.TwistedBilayer.FirstShell
public import PhysicsMath.Mathematics.EigenvalueWindow

/-!
# The velocity of the electrons at the first shell and the magic angle

To first order in `k` the states of the first shell near energy zero behave like Dirac fermions
with the velocity

`v*/v = (1 - 3α²) / (1 + 3α² (1 + r²))`

(for `r = 1`, `(1 - 3α²)/(1 + 6α²)`): the two eigenvalues of smallest modulus of the matrix are
`±v* |k| + O(|k|²)`. So **the velocity vanishes at `α = 1/√3`**. With `α = w/(ħ v k_θ)`,
`k_θ = (8π/3a) sin (θ/2)` and the values `w = 0.110 eV`, `ħv = 5.96 eV Å`, `a = 2.46 Å` this is
a twist angle between `1.0°` and `1.15°`.

## Physical assumptions
Those of `FirstShell.lean`.

## Main definitions
- `shellVelocity r α`

## Main results
- `exists_firstShell_eigenvalues`: **the two smallest energies are `±v* |k| + O(|k|²)`**
- `shellVelocity_eq_zero_iff`: the velocity vanishes exactly for `α² = 1/3`
- `magic_twist_angle`: the angle for the values of the parameters above

## Not covered
The values of the magic angles of the full model (the next one of the chiral model is not near a
root of this formula).

## References
- R. Bistritzer, A. H. MacDonald, *Moiré bands in twisted double-layer graphene*, Proc. Natl.
  Acad. Sci. USA **108**, 12233 (2011)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TwistedBilayer

open Matrix Complex Module
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate InnerProductSpace

/-! ### The effective velocity -/

/-- The velocity of the electrons at `k = 0` in units of that of one layer. -/
noncomputable def shellVelocity (r α : ℝ) : ℝ :=
  (1 - 3 * α ^ 2) / (1 + 3 * α ^ 2 * (1 + r ^ 2))

/-- The square of the norm of a zero mode, in units of that of `ψ`. -/
private noncomputable def weight (r α : ℝ) : ℝ := 1 + 3 * α ^ 2 * (1 + r ^ 2)

private theorem weight_pos (r α : ℝ) : 0 < weight r α := by
  unfold weight
  positivity

theorem abs_shellVelocity_le (r α : ℝ) : |shellVelocity r α| ≤ 1 := by
  have h : 0 < 1 + 3 * α ^ 2 * (1 + r ^ 2) := by positivity
  rw [shellVelocity, abs_div, abs_of_pos h, div_le_one h, abs_le]
  constructor <;> nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg α) (sq_nonneg r)]

/-- `⟨σ(q) u, M σ(q) v⟩` with Hermitian matrices moved to the right. -/
private theorem dot_mulVec_hermitian {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.IsHermitian)
    (u v : Fin 2 → ℂ) : star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (M *ᵥ v) := by
  rw [star_mulVec, hM.eq, dotProduct_mulVec]

private theorem inner_zeroMode_shell (r α : ℝ) (ψ χ : Fin 2 → ℂ)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) (h0 : site x 0 = N *ᵥ χ)
    (hs : ∀ j : Fin 3, site x j.succ = (α : ℂ) • (M j *ᵥ χ)) :
    ⟪zeroMode r α ψ, x⟫_ℂ = star ψ ⬝ᵥ ((N + (α : ℂ) ^ 2
      • ∑ j, tunnelMatrix r j * diracMatrix (shellMomentum j) * M j) *ᵥ χ) := by
  have term : ∀ j : Fin 3, star (site (zeroMode r α ψ) j.succ) ⬝ᵥ site x j.succ
      = (α : ℂ) ^ 2 * (star ψ ⬝ᵥ
        ((tunnelMatrix r j * diracMatrix (shellMomentum j) * M j) *ᵥ χ)) := by
    intro j
    rw [site_zeroMode_succ, hs, star_smul, Complex.star_def, conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
      dot_mulVec_hermitian (isHermitian_diracMatrix _),
      dot_mulVec_hermitian (isHermitian_tunnelMatrix r j), mulVec_mulVec, mulVec_mulVec]
  rw [inner_eq_sum_site, Fin.sum_univ_succ, site_zeroMode_zero, h0]
  simp only [term]
  rw [add_mulVec, smul_mulVec, sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sum,
    smul_eq_mul, Finset.mul_sum]

private theorem inner_zeroMode (r α : ℝ) (ψ χ : Fin 2 → ℂ) :
    ⟪zeroMode r α ψ, zeroMode r α χ⟫_ℂ = weight r α * (star ψ ⬝ᵥ χ) := by
  rw [inner_zeroMode_shell r α ψ χ (fun j => diracMatrix (shellMomentum j) * tunnelMatrix r j) 1
    (zeroMode r α χ) (by rw [one_mulVec]; rfl)
    (fun j => by rw [← mulVec_mulVec]; rfl)]
  have h : ∀ j : Fin 3, tunnelMatrix r j * diracMatrix (shellMomentum j)
      * (diracMatrix (shellMomentum j) * tunnelMatrix r j)
      = tunnelMatrix r j * tunnelMatrix r j := fun j => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (tunnelMatrix r j) (diracMatrix _),
      diracMatrix_mul_self, norm_shellMomentum, ofReal_one, one_pow, one_smul, Matrix.mul_one]
  have e : (1 : Matrix (Fin 2) (Fin 2) ℂ) + (α : ℂ) ^ 2 • (((3 * (1 + r ^ 2) : ℝ) : ℂ) • 1)
      = ((weight r α : ℝ) : ℂ) • 1 := by
    rw [weight, smul_smul]
    nth_rewrite 1 [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, sum_tunnel_sq, e, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The part of the Hamiltonian that depends on `k`: `σ(k)` on every site. -/
private noncomputable def kinetic (r α : ℝ) (k : ℂ) := shellOperator r α k - shellOperator r α 0

private theorem site_kinetic (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2))
    (s : Fin 4) : site (kinetic r α k x) s = diracMatrix k *ᵥ site x s := by
  have z : diracMatrix 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracMatrix]
  change site (shellOperator r α k x) s - site (shellOperator r α 0 x) s = _
  induction s using Fin.cases with
  | zero =>
    rw [site_shellOperator_zero, site_shellOperator_zero, z, zero_mulVec, zero_add,
      add_sub_cancel_right]
  | succ j =>
    rw [site_shellOperator_succ, site_shellOperator_succ, add_sub_add_left_eq_sub, ← sub_mulVec,
      ← diracMatrix_sub,
      sub_sub_sub_cancel_right, sub_zero]

private theorem norm_kinetic (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) :
    ‖kinetic r α k x‖ = ‖k‖ * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  have h : ⟪kinetic r α k x, kinetic r α k x⟫_ℂ = ((‖k‖ : ℂ) ^ 2) * ⟪x, x⟫_ℂ := by
    rw [inner_eq_sum_site, inner_eq_sum_site, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [site_kinetic, dot_mulVec_hermitian (isHermitian_diracMatrix k), mulVec_mulVec,
      diracMatrix_mul_self, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← mul_pow] at h
  rw [mul_pow, ← mul_pow]
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- **First-order perturbation theory**: between zero modes the kinetic part is
`(1 - 3α²) σ(k)`, that is `v* σ(k)` times their norm. -/
private theorem inner_zeroMode_kinetic (r α : ℝ) (k : ℂ) (ψ χ : Fin 2 → ℂ) :
    ⟪zeroMode r α ψ, kinetic r α k (zeroMode r α χ)⟫_ℂ
      = ⟪zeroMode r α ψ,
        zeroMode r α ((shellVelocity r α : ℂ) • (diracMatrix k *ᵥ χ))⟫_ℂ := by
  rw [inner_zeroMode, inner_zeroMode_shell r α ψ χ
    (fun j => diracMatrix k * diracMatrix (shellMomentum j) * tunnelMatrix r j) (diracMatrix k)
    (kinetic r α k (zeroMode r α χ)) (by rw [site_kinetic]; rfl)
    (fun j => by
      rw [site_kinetic, site_zeroMode_succ, mulVec_smul, mulVec_mulVec, mulVec_mulVec])]
  have h : ∑ j : Fin 3, tunnelMatrix r j * diracMatrix (shellMomentum j)
      * (diracMatrix k * diracMatrix (shellMomentum j) * tunnelMatrix r j)
      = (-3 : ℂ) • diracMatrix k := by
    rw [← sum_tunnel_reflect r k]
    simp only [Matrix.mul_assoc]
  have v : ((weight r α : ℝ) : ℂ) * shellVelocity r α = 1 - 3 * (α : ℂ) ^ 2 := by
    have : weight r α * shellVelocity r α = 1 - 3 * α ^ 2 :=
      mul_div_cancel₀ _ (weight_pos r α).ne'
    exact_mod_cast this
  have e : diracMatrix k + (α : ℂ) ^ 2 • ((-3 : ℂ) • diracMatrix k)
      = (1 - 3 * (α : ℂ) ^ 2) • diracMatrix k := by
    module
  rw [h, e, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    v]

/-- A spinor with `σ(k) ψ = ±|k| ψ`. -/
private theorem exists_dirac_eigenvector (k : ℂ) {s : ℝ} (hs : s ^ 2 = ‖k‖ ^ 2) :
    ∃ ψ : Fin 2 → ℂ, ψ ≠ 0 ∧ diracMatrix k *ᵥ ψ = (s : ℂ) • ψ := by
  rcases eq_or_ne k 0 with rfl | hk
  · have s0 : s = 0 := by simpa using hs
    refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    ext i
    fin_cases i <;> simp [diracMatrix, mulVec, dotProduct, s0]
  · refine ⟨![(s : ℂ), k], fun h => hk (congrFun h 1), ?_⟩
    have h : conj k * k = (s : ℂ) ^ 2 := by
      rw [conj_mul']
      exact_mod_cast hs.symm
    ext i
    fin_cases i
    · simp [diracMatrix, mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination h
    · simp [diracMatrix, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem norm_dirac_mulVec_zeroMode (r α : ℝ) (k : ℂ) (ψ : Fin 2 → ℂ) :
    ‖zeroMode r α (diracMatrix k *ᵥ ψ)‖ = ‖k‖ * ‖zeroMode r α ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  have h : ⟪zeroMode r α (diracMatrix k *ᵥ ψ), zeroMode r α (diracMatrix k *ᵥ ψ)⟫_ℂ
      = ((‖k‖ : ℂ) ^ 2) * ⟪zeroMode r α ψ, zeroMode r α ψ⟫_ℂ := by
    rw [inner_zeroMode, inner_zeroMode, dot_mulVec_hermitian (isHermitian_diracMatrix k),
      mulVec_mulVec, diracMatrix_mul_self, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      mul_left_comm]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← mul_pow] at h
  rw [mul_pow, ← mul_pow]
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- The trial states of first order. There is a gap `δ` of the Hamiltonian at `k = 0` above its
zero modes and, for every `k`, a correction `w ψ` of the zero mode of `ψ`, of size `|k|/δ`, on which
the Hamiltonian acts as `v* σ(k)` up to an error of size `|k|²/δ`. -/
private theorem exists_trial_states (r α : ℝ) :
    ∃ δ > 0,
      (∀ x ∈ (LinearMap.ker (shellOperator r α 0))ᗮ, δ * ‖x‖ ≤ ‖shellOperator r α 0 x‖) ∧
      ∀ k : ℂ, ∃ w : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2), ∀ ψ,
        ‖zeroMode r α ψ‖ ≤ ‖w ψ‖ ∧ ‖w ψ - zeroMode r α ψ‖ ≤ ‖k‖ / δ * ‖zeroMode r α ψ‖
          ∧ ‖shellOperator r α k (w ψ)
              - zeroMode r α ((shellVelocity r α : ℂ) • (diracMatrix k *ᵥ ψ))‖
            ≤ ‖k‖ ^ 2 / δ * ‖zeroMode r α ψ‖ := by
  obtain ⟨δ, G, δ0, Gmem, Gspec, gap⟩ := exists_inverse_orthogonal_ker
    (isSymmetric_toEuclideanLin_iff.2 (isHermitian_firstShell r α 0))
  change ∀ y, G y ∈ (LinearMap.ker (shellOperator r α 0))ᗮ at Gmem
  change ∀ y ∈ (LinearMap.ker (shellOperator r α 0))ᗮ, shellOperator r α 0 (G y) = y
    ∧ δ * ‖G y‖ ≤ ‖y‖ at Gspec
  change ∀ x ∈ (LinearMap.ker (shellOperator r α 0))ᗮ, δ * ‖x‖ ≤ ‖shellOperator r α 0 x‖ at gap
  refine ⟨δ, δ0, gap, fun k => ?_⟩
  set t := ‖k‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  set v := shellVelocity r α with hv
  set J := zeroMode r α with hJ
  have split : ∀ x, shellOperator r α k x = shellOperator r α 0 x + kinetic r α k x := fun x =>
    (add_sub_cancel _ _).symm
  -- the correction of first order
  set y : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) :=
    kinetic r α k ∘ₗ J - J ∘ₗ ((v : ℂ) • (diracMatrix k).mulVecLin) with hy
  have y_apply : ∀ ψ, y ψ = kinetic r α k (J ψ) - J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) :=
    fun ψ => rfl
  have ymem : ∀ ψ, y ψ ∈ (LinearMap.ker (shellOperator r α 0))ᗮ := fun ψ => by
    rw [ker_shellOperator_zero]
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨φ, rfl⟩
    rw [y_apply, inner_sub_right, inner_zeroMode_kinetic, sub_self]
  have orth : ∀ (ψ : Fin 2 → ℂ) (z), z ∈ (LinearMap.ker (shellOperator r α 0))ᗮ → ⟪J ψ, z⟫_ℂ = 0 :=
    fun ψ z hz => (Submodule.mem_orthogonal _ _).1 hz _
      (LinearMap.mem_ker.2 (shellOperator_zeroMode r α ψ))
  have pyth : ∀ (ψ : Fin 2 → ℂ) (z), z ∈ (LinearMap.ker (shellOperator r α 0))ᗮ →
      ‖J ψ + z‖ ^ 2 = ‖J ψ‖ ^ 2 + ‖z‖ ^ 2 := fun ψ z hz => by
    rw [sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth ψ z hz)
  have ynorm : ∀ ψ, ‖y ψ‖ ≤ t * ‖J ψ‖ := fun ψ => by
    have h := pyth ((v : ℂ) • (diracMatrix k *ᵥ ψ)) (y ψ) (ymem ψ)
    rw [y_apply, add_sub_cancel, norm_kinetic, ← ht, ← y_apply] at h
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg t0 (norm_nonneg _))).1 ?_
    rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set x : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) := -(G ∘ₗ y) with hx
  have xmem : ∀ ψ, x ψ ∈ (LinearMap.ker (shellOperator r α 0))ᗮ := fun ψ => neg_mem (Gmem _)
  have Ax : ∀ ψ, shellOperator r α 0 (x ψ) = -y ψ := fun ψ => by
    change shellOperator r α 0 (-(G (y ψ))) = _
    rw [map_neg, (Gspec _ (ymem ψ)).1]
  have xnorm : ∀ ψ, ‖x ψ‖ ≤ t / δ * ‖J ψ‖ := fun ψ => by
    change ‖-(G (y ψ))‖ ≤ _
    rw [norm_neg, div_mul_eq_mul_div, le_div_iff₀' δ0]
    exact (Gspec _ (ymem ψ)).2.trans (ynorm ψ)
  have Tw : ∀ ψ, shellOperator r α k (J ψ + x ψ)
      = J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) + kinetic r α k (x ψ) := fun ψ => by
    rw [map_add, split, split, hJ, shellOperator_zeroMode, ← hJ, Ax, y_apply]
    abel
  refine ⟨J + x, fun ψ => ⟨?_, ?_, ?_⟩⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [LinearMap.add_apply, pyth ψ _ (xmem ψ)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [LinearMap.add_apply, add_sub_cancel_left]
    exact xnorm ψ
  · rw [LinearMap.add_apply, Tw, add_sub_cancel_left, norm_kinetic, ← ht]
    refine (mul_le_mul_of_nonneg_left (xnorm ψ) t0).trans_eq ?_
    ring

/-- If exactly two numbers of a family are smaller than `ρ`, both at most `|c| + q`, and some are
within `2q` of `c` and of `-c`, then two of them are within `5q` of `c` and `-c`. -/
private theorem exists_pair_of_card_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ℝ}
    {c q ρ : ℝ} (q0 : 0 ≤ q) (hρ : |c| + 2 * q < ρ)
    (card : (Finset.univ.filter fun i => |E i| < ρ).card = 2)
    (small : ∀ i, |E i| < ρ → |E i| ≤ |c| + q) (near : ∃ l, |E l - c| ≤ 2 * q)
    (near' : ∃ l, |E l + c| ≤ 2 * q) :
    ∃ i j, i ≠ j ∧ |E i - c| ≤ 5 * q ∧ |E j + c| ≤ 5 * q
      ∧ ∀ l, l ≠ i → l ≠ j → ρ ≤ |E l| := by
  have mem : ∀ (d : ℝ) (l), |d| = |c| → |E l - d| ≤ 2 * q → |E l| < ρ := fun d l hd h => by
    have h1 := abs_sub_abs_le_abs_sub (E l) d
    linarith
  have far : ∀ i j, i ≠ j → |E i| < ρ → |E j| < ρ → ∀ l, l ≠ i → l ≠ j → ρ ≤ |E l| := by
    intro i j hij hi hj l li lj
    by_contra h
    have three : ({l, i, j} : Finset ι) ⊆ Finset.univ.filter fun i => |E i| < ρ := by
      intro m hm
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_filter_univ]
      rcases hm with rfl | rfl | rfl
      exacts [not_le.1 h, hi, hj]
    have := Finset.card_le_card three
    rw [card, Finset.card_insert_of_notMem (by simp [li, lj]), Finset.card_pair hij] at this
    omega
  by_cases hcase : 2 * q < |c|
  · -- the two numbers are distinct
    obtain ⟨i, hi⟩ := near
    obtain ⟨j, hj⟩ := near'
    have hj' : |E j - -c| ≤ 2 * q := by rwa [sub_neg_eq_add]
    have hij : i ≠ j := by
      rintro rfl
      have h : |2 * c| ≤ 2 * q + 2 * q := by
        have e : 2 * c = (E i + c) - (E i - c) := by ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add hj hi)
      rw [abs_mul, abs_two] at h
      linarith
    exact ⟨i, j, hij, hi.trans (by linarith), hj.trans (by linarith),
      far i j hij (mem c i rfl hi) (mem (-c) j (abs_neg c) hj')⟩
  · -- both small numbers are of second order
    obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.1 card
    have hi : |E i| < ρ :=
      (Finset.mem_filter_univ i).1 (h ▸ Finset.mem_insert_self _ _)
    have hj : |E j| < ρ := (Finset.mem_filter_univ j).1
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have bound : ∀ (l) (d : ℝ), |E l| < ρ → |d| = |c| → |E l - d| ≤ 5 * q :=
      fun l d hl hd => by
        refine (abs_sub _ _).trans ?_
        have := small l hl
        rw [hd]
        linarith [not_lt.1 hcase]
    refine ⟨i, j, hij, bound i _ hi rfl, ?_, far i j hij hi hj⟩
    rw [← sub_neg_eq_add]
    exact bound j _ hj (abs_neg c)

/-- **The two smallest energies of the first shell** are `±v* |k| + O(|k|²)`. There is a gap `δ`
and, for `|k| ≤ δ/4`, two eigenvalues (numbers `i` and `j`) within `5|k|²/δ` of `v* |k|` and
`-v* |k|`; all the others have a modulus of at least `δ/2`. -/
theorem exists_firstShell_eigenvalues (r α : ℝ) :
    ∃ δ > 0, ∀ k : ℂ, ‖k‖ ≤ δ / 4 →
      let E := (isHermitian_firstShell r α k).eigenvalues
      ∃ i j, i ≠ j ∧ |E i - shellVelocity r α * ‖k‖| ≤ 5 * ‖k‖ ^ 2 / δ
        ∧ |E j + shellVelocity r α * ‖k‖| ≤ 5 * ‖k‖ ^ 2 / δ
        ∧ ∀ l, l ≠ i → l ≠ j → δ / 2 ≤ |E l| := by
  obtain ⟨δ, δ0, gap, trial⟩ := exists_trial_states r α
  refine ⟨δ, δ0, fun k hk => ?_⟩
  intro E
  obtain ⟨w, hw⟩ := trial k
  set t := ‖k‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  set v := shellVelocity r α with hv
  set a := |v * t| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have av : a = |v| * t := by rw [ha, abs_mul, abs_of_nonneg t0]
  have at_ : a ≤ t := av ▸ mul_le_of_le_one_left t0 (abs_shellVelocity_le r α)
  have q0 : 0 ≤ t ^ 2 / δ := by positivity
  have td : t ^ 2 / δ ≤ t / 4 := by
    rw [div_le_iff₀ δ0]
    nlinarith
  set J := zeroMode r α with hJ
  set b := (isHermitian_firstShell r α k).eigenvectorBasis with hb
  have eig : ∀ i, shellOperator r α k (b i) = (E i : ℂ) • b i := fun i => by
    refine PiLp.ext fun p => ?_
    have h := congrFun ((isHermitian_firstShell r α k).mulVec_eigenvectorBasis i) p
    exact h.trans (Complex.real_smul ..)
  have inj : ∀ ψ, w ψ = 0 → ψ = 0 := fun ψ h => by
    have := (hw ψ).1
    rw [h, norm_zero] at this
    exact zeroMode_injective r α ((norm_le_zero_iff.1 this).trans (map_zero _).symm)
  -- an upper bound of the number of small eigenvalues
  have upper : (Finset.univ.filter fun i => |E i| < δ / 2).card ≤ 2 := by
    have h := card_eigenvalue_lt_le_finrank (μ := E) (b := b) eig
      (LinearMap.ker (shellOperator r α 0))
      (ρ := δ / 2) fun z hz => by
        have h1 := gap z hz
        have h2 : ‖shellOperator r α 0 z‖ ≤ ‖shellOperator r α k z‖ + t * ‖z‖ := by
          rw [ht, ← norm_kinetic r α k z]
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          rw [kinetic, LinearMap.sub_apply, sub_sub_cancel]
        have h3 : t * ‖z‖ ≤ δ / 4 * ‖z‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
        nlinarith [mul_nonneg δ0.le (norm_nonneg z)]
    rwa [ker_shellOperator_zero, LinearMap.finrank_range_of_inj (zeroMode_injective r α),
      finrank_fin_fun] at h
  -- a lower bound from the two trial states
  have ε0 : 0 ≤ a + t ^ 2 / δ := add_nonneg a0 q0
  have lower : 2 ≤ (Finset.univ.filter fun i => |E i| ≤ a + t ^ 2 / δ).card := by
    have h := finrank_le_card_eigenvalue_le (μ := E) (b := b) eig (LinearMap.range w) ε0
      fun z hz => by
        obtain ⟨ψ, rfl⟩ := hz
        have n : ‖J ((v : ℂ) • (diracMatrix k *ᵥ ψ))‖ = a * ‖J ψ‖ := by
          rw [map_smul, norm_smul, hJ, norm_dirac_mulVec_zeroMode, norm_real, Real.norm_eq_abs,
            av, mul_assoc]
        refine (norm_le_norm_add_norm_sub' _ (J ((v : ℂ) • (diracMatrix k *ᵥ ψ)))).trans ?_
        rw [n]
        refine (add_le_add le_rfl (hw ψ).2.2).trans ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left (hw ψ).1 ε0
    rwa [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero w).2 inj),
      finrank_fin_fun] at h
  have εδ : a + t ^ 2 / δ < δ / 2 := by linarith
  have sub : (Finset.univ.filter fun i => |E i| ≤ a + t ^ 2 / δ)
      ⊆ Finset.univ.filter fun i => |E i| < δ / 2 := fun i hi => by
    rw [Finset.mem_filter_univ] at hi ⊢
    exact hi.trans_lt εδ
  have same := Finset.eq_of_subset_of_card_le sub (upper.trans lower)
  have card : (Finset.univ.filter fun i => |E i| < δ / 2).card = 2 :=
    le_antisymm upper (lower.trans (Finset.card_le_card sub))
  have small : ∀ i, |E i| < δ / 2 → |E i| ≤ a + t ^ 2 / δ := fun i hi => by
    rw [← Finset.mem_filter_univ (p := fun i => |E i| ≤ a + t ^ 2 / δ), same,
      Finset.mem_filter_univ]
    exact hi
  -- near each of `±v* t` there is an eigenvalue
  have near : ∀ s : ℝ, s ^ 2 = t ^ 2 → ∃ l, |E l - v * s| ≤ 2 * (t ^ 2 / δ) := by
    intro s hs
    obtain ⟨ψ, ψ0, hψ⟩ := exists_dirac_eigenvector k hs
    have st : |s| = t := by
      rw [← abs_of_nonneg t0]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hs
    refine exists_abs_eigenvalue_sub_le (μ := E) (b := b) eig (mt (inj ψ) ψ0) (by positivity) ?_
    have res : shellOperator r α k (w ψ) - ((v * s : ℝ) : ℂ) • w ψ
        = (shellOperator r α k (w ψ) - J ((v : ℂ) • (diracMatrix k *ᵥ ψ)))
          - ((v * s : ℝ) : ℂ) • (w ψ - J ψ) := by
      have e : J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) = ((v * s : ℝ) : ℂ) • J ψ := by
        rw [hψ, smul_smul, map_smul, ofReal_mul]
      rw [e]
      module
    rw [res]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, st, ← av]
    have h1 : a * ‖w ψ - J ψ‖ ≤ t ^ 2 / δ * ‖J ψ‖ := by
      refine (mul_le_mul at_ (hw ψ).2.1 (norm_nonneg _) t0).trans_eq ?_
      ring
    refine (add_le_add (hw ψ).2.2 h1).trans ?_
    rw [← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_left (hw ψ).1 (by positivity)
  have near' : ∃ l, |E l + v * t| ≤ 2 * (t ^ 2 / δ) := by
    obtain ⟨l, hl⟩ := near (-t) (neg_sq t)
    exact ⟨l, by rwa [mul_neg, sub_neg_eq_add] at hl⟩
  rw [mul_div_assoc]
  exact exists_pair_of_card_eq_two q0 (by linarith) card small (near t rfl) near'

/-! ### The magic angle -/

/-- **The velocity vanishes** exactly for `α² = 1/3`. -/
theorem shellVelocity_eq_zero_iff (r α : ℝ) : shellVelocity r α = 0 ↔ α ^ 2 = 1 / 3 := by
  have h : (1 + 3 * α ^ 2 * (1 + r ^ 2)) ≠ 0 := by positivity
  rw [shellVelocity, div_eq_zero_iff, or_iff_left h]
  constructor <;> intro h <;> linarith

theorem shellVelocity_one (α : ℝ) :
    shellVelocity 1 α = (1 - 3 * α ^ 2) / (1 + 6 * α ^ 2) := by
  rw [shellVelocity]
  ring

/-- **The magic angle of the first shell**: with `w = 0.110 eV`, `ħv = 5.96 eV Å`, `a = 2.46 Å` and
`k_θ = (8π/3a) sin (θ/2)` the coupling `α = w/(ħ v k_θ) = 1/√3`, at which the velocity vanishes,
belongs to a twist angle between `1.0°` and `1.15°`. -/
theorem magic_twist_angle {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π)
    (h : 0.110 / (5.96 * (8 * π / (3 * 2.46) * Real.sin (θ / 2))) = 1 / √3) :
    1.0 * π / 180 < θ ∧ θ < 1.15 * π / 180 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have lo3 : 1.732 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hi3 : √3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have πlo := Real.pi_gt_d4
  have πhi := Real.pi_lt_d4
  have s0 : Real.sin (θ / 2) ≠ 0 := fun e => by
    rw [e, mul_zero, mul_zero, div_zero] at h
    exact absurd h.symm (by positivity)
  have key : Real.sin (θ / 2) * (8 * π * 5.96) = √3 * (0.110 * (3 * 2.46)) := by
    have := (div_eq_div_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by positivity) s0))
      (by positivity : (√3 : ℝ) ≠ 0)).1 h
    field_simp at this ⊢
    linear_combination -this
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ π / 2 → 0 ≤ y → y ≤ π / 2 → Real.sin x < Real.sin y →
      x < y := fun x y x0 x1 y0 y1 e =>
    (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [Real.pi_pos], x1⟩
      ⟨by linarith [Real.pi_pos], y1⟩).1 e
  have half : 0 ≤ θ / 2 ∧ θ / 2 ≤ π / 2 := ⟨by linarith, by linarith⟩
  have s_lo : 0.00938 < Real.sin (θ / 2) := by
    by_contra c
    push Not at c
    have : Real.sin (θ / 2) * (8 * π * 5.96) ≤ 0.00938 * (8 * 3.1416 * 5.96) :=
      mul_le_mul c (by linarith) (by positivity) (by norm_num)
    linarith
  have s_hi : Real.sin (θ / 2) < 0.0094 := by
    by_contra c
    push Not at c
    have : 0.0094 * (8 * 3.1415 * 5.96) ≤ Real.sin (θ / 2) * (8 * π * 5.96) :=
      mul_le_mul c (by linarith) (by norm_num) (le_trans (by norm_num) c)
    linarith
  constructor
  · have : 1.0 * π / 360 < θ / 2 := by
      refine mono _ _ (by positivity) (by linarith) half.1 half.2 ?_
      refine lt_of_le_of_lt (Real.sin_le (by positivity)) ?_
      linarith
    linarith
  · have : θ / 2 < 1.15 * π / 360 := by
      refine mono _ _ half.1 half.2 (by positivity) (by linarith) ?_
      refine s_hi.trans_le ?_
      have x0 : 0 ≤ 1.15 * π / 360 := by positivity
      have lo : 0.01 ≤ 1.15 * π / 360 := by linarith
      have hi : 1.15 * π / 360 ≤ 0.0101 := by linarith
      have c := pow_le_pow_left₀ x0 hi 3
      have s := Real.sin_ge_sub_cube x0
      norm_num at c
      linarith
    linarith

end PhysicsMath.CondensedMatter.TwistedBilayer
