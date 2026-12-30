module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.TwistedBilayer.Basic
public import PhysicsMath.Mathematics.EigenvalueWindow

/-!
# The first shell: the velocity of the electrons and the magic angle

Keep the momentum `k` of the first layer and the three momenta `k - q_j` of the second that it
couples to: an `8 × 8` matrix. At `k = 0` it has a two-dimensional space of states of energy zero,
`(ψ, α σ(q_j) T_j ψ)`. To first order in `k` they behave like Dirac fermions with the velocity

`v*/v = (1 - 3α²) / (1 + 3α² (1 + r²))`

(for `r = 1`, `(1 - 3α²)/(1 + 6α²)`): the two eigenvalues of smallest modulus of the matrix are
`±v* |k| + O(|k|²)`. So **the velocity vanishes at `α = 1/√3`**. With `α = w/(ħ v k_θ)`,
`k_θ = (8π/3a) sin (θ/2)` and the values `w = 0.110 eV`, `ħv = 5.96 eV Å`, `a = 2.46 Å` this is
a twist angle between `1.0°` and `1.15°`.

## Physical assumptions
Those of `Basic.lean`, and the truncation to the first shell of momenta, which is good for
small `α`.

## Main definitions
- `firstShell r α k`
- `shellVelocity r α`

## Main results
- `finrank_ker_firstShell`: two states of energy zero at `k = 0`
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

/-- The blocks of the first-shell Hamiltonian: the site `0` is the momentum `k` of the first
layer, the sites `1, 2, 3` are the momenta `k - q_j` of the second. -/
noncomputable def shellBlock (r α : ℝ) (k : ℂ) : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.cons (Fin.cons (diracMatrix k) fun j => (α : ℂ) • tunnelMatrix r j)
    fun i => Fin.cons ((α : ℂ) • tunnelMatrix r i)
      fun j => if i = j then diracMatrix (k - shellMomentum i) else 0

/-- **The first-shell Hamiltonian**, an `8 × 8` matrix. -/
noncomputable def firstShell (r α : ℝ) (k : ℂ) : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ :=
  Matrix.of fun p q => shellBlock r α k p.1 q.1 p.2 q.2

/-- The vector with the spinor `φ s` on the site `s`. -/
noncomputable def shellVec (φ : Fin 4 → Fin 2 → ℂ) : EuclideanSpace ℂ (Fin 4 × Fin 2) :=
  WithLp.toLp 2 fun p => φ p.1 p.2

/-- The spinor on the site `s`. -/
def site (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) (s : Fin 4) : Fin 2 → ℂ := fun a => x (s, a)

@[simp] theorem site_shellVec (φ : Fin 4 → Fin 2 → ℂ) (s : Fin 4) : site (shellVec φ) s = φ s :=
  rfl

theorem site_add (x y : EuclideanSpace ℂ (Fin 4 × Fin 2)) (s : Fin 4) :
    site (x + y) s = site x s + site y s := rfl

theorem site_smul (c : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) (s : Fin 4) :
    site (c • x) s = c • site x s := rfl

theorem shellVec_site (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) : shellVec (site x) = x := rfl

theorem isHermitian_firstShell (r α : ℝ) (k : ℂ) : (firstShell r α k).IsHermitian := by
  have block : ∀ s t, shellBlock r α k t s = (shellBlock r α k s t)ᴴ := by
    intro s t
    induction s using Fin.cases with
    | zero =>
      induction t using Fin.cases with
      | zero => simp [shellBlock, (isHermitian_diracMatrix k).eq]
      | succ j => simp [shellBlock, (isHermitian_tunnelMatrix r j).eq]
    | succ i =>
      induction t using Fin.cases with
      | zero => simp [shellBlock, (isHermitian_tunnelMatrix r i).eq]
      | succ j =>
        by_cases h : i = j
        · subst h
          simp [shellBlock, (isHermitian_diracMatrix _).eq]
        · simp [shellBlock, h, Ne.symm h]
  refine Matrix.IsHermitian.ext fun p q => ?_
  rw [firstShell, of_apply, of_apply, block p.1 q.1, conjTranspose_apply, star_star]

/-- The action of the matrix, site by site. -/
theorem firstShell_mulVec (r α : ℝ) (k : ℂ) (x : Fin 4 × Fin 2 → ℂ) (s : Fin 4) (a : Fin 2) :
    (firstShell r α k *ᵥ x) (s, a) = ∑ t, (shellBlock r α k s t *ᵥ fun b => x (t, b)) a := by
  simp only [mulVec, dotProduct, firstShell, of_apply, Fintype.sum_prod_type]

private noncomputable def op (r α : ℝ) (k : ℂ) :
    EuclideanSpace ℂ (Fin 4 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) :=
  toEuclideanLin (firstShell r α k)

private theorem site_op_zero (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) :
    site (op r α k x) 0 = diracMatrix k *ᵥ site x 0
      + ∑ j : Fin 3, (α : ℂ) • (tunnelMatrix r j *ᵥ site x j.succ) := by
  funext a
  change (firstShell r α k *ᵥ fun p => x p) (0, a) = _
  rw [firstShell_mulVec, Fin.sum_univ_succ]
  simp only [shellBlock, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply,
    smul_mulVec]
  rfl

private theorem site_op_succ (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2))
    (i : Fin 3) :
    site (op r α k x) i.succ = (α : ℂ) • (tunnelMatrix r i *ᵥ site x 0)
      + diracMatrix (k - shellMomentum i) *ᵥ site x i.succ := by
  funext a
  change (firstShell r α k *ᵥ fun p => x p) (i.succ, a) = _
  rw [firstShell_mulVec, Fin.sum_univ_succ]
  simp only [shellBlock, Fin.cons_zero, Fin.cons_succ, smul_mulVec]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hj
    simp only [hj.symm, ite_false, zero_mulVec, Pi.zero_apply]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem eq_of_site {x y : EuclideanSpace ℂ (Fin 4 × Fin 2)}
    (h : ∀ s, site x s = site y s) : x = y :=
  PiLp.ext fun p => congrFun (h p.1) p.2

private theorem inner_eq_sum_site (x y : EuclideanSpace ℂ (Fin 4 × Fin 2)) :
    ⟪x, y⟫_ℂ = ∑ s, star (site x s) ⬝ᵥ site y s := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

/-! ### The states of energy zero at `k = 0` -/

/-- The zero mode `(ψ, α σ(q_j) T_j ψ)`. -/
noncomputable def zeroMode (r α : ℝ) :
    (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) where
  toFun ψ := shellVec (Fin.cons ψ fun j =>
    (α : ℂ) • (diracMatrix (shellMomentum j) *ᵥ (tunnelMatrix r j *ᵥ ψ)))
  map_add' ψ χ := eq_of_site fun s => by
    rw [site_add]
    induction s using Fin.cases <;> simp [mulVec_add]
  map_smul' c ψ := eq_of_site fun s => by
    rw [RingHom.id_apply, site_smul]
    induction s using Fin.cases with
    | zero => simp
    | succ j => simp [mulVec_smul, smul_comm c]

private theorem site_zeroMode_zero (r α : ℝ) (ψ : Fin 2 → ℂ) : site (zeroMode r α ψ) 0 = ψ := rfl

private theorem site_zeroMode_succ (r α : ℝ) (ψ : Fin 2 → ℂ) (j : Fin 3) :
    site (zeroMode r α ψ) j.succ
      = (α : ℂ) • (diracMatrix (shellMomentum j) *ᵥ (tunnelMatrix r j *ᵥ ψ)) := rfl

theorem zeroMode_injective (r α : ℝ) : Function.Injective (zeroMode r α) := fun ψ χ h => by
  have := congrArg (site · 0) h
  simpa only [site_zeroMode_zero] using this

private theorem dirac_dirac (j : Fin 3) (v : Fin 2 → ℂ) :
    diracMatrix (shellMomentum j) *ᵥ (diracMatrix (shellMomentum j) *ᵥ v) = v := by
  rw [mulVec_mulVec, diracMatrix_mul_self, norm_shellMomentum, ofReal_one, one_pow, one_smul,
    one_mulVec]

private theorem dirac_neg (p : ℂ) : diracMatrix (0 - p) = -diracMatrix p := by
  rw [diracMatrix_sub]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diracMatrix]

private theorem sum_mulVec' (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ∑ j, M j *ᵥ v = (∑ j, M j) *ᵥ v := by
  rw [sum_mulVec]

private theorem op_zeroMode (r α : ℝ) (ψ : Fin 2 → ℂ) : op r α 0 (zeroMode r α ψ) = 0 := by
  refine eq_of_site fun s => ?_
  change _ = 0
  induction s using Fin.cases with
  | zero =>
    have h : ∑ j : Fin 3, (α : ℂ) • (tunnelMatrix r j *ᵥ site (zeroMode r α ψ) j.succ) = 0 := by
      simp only [site_zeroMode_succ, mulVec_smul, smul_smul, mulVec_mulVec]
      rw [← Finset.smul_sum, sum_mulVec']
      simp only [← Matrix.mul_assoc]
      rw [sum_tunnel_dirac_tunnel, zero_mulVec, smul_zero]
    have z : diracMatrix 0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diracMatrix]
    rw [site_op_zero, h, z, zero_mulVec, add_zero]
  | succ j =>
    rw [site_op_succ, site_zeroMode_succ, site_zeroMode_zero, dirac_neg, neg_mulVec, mulVec_smul,
      dirac_dirac, add_neg_cancel]

/-- Every state of energy zero at `k = 0` is one of these. -/
private theorem ker_op_zero (r α : ℝ) :
    LinearMap.ker (op r α 0) = LinearMap.range (zeroMode r α) := by
  refine le_antisymm (fun x hx => ⟨site x 0, eq_of_site fun s => ?_⟩) ?_
  swap
  · induction s using Fin.cases with
    | zero => rfl
    | succ j =>
      have h := congrArg (site · j.succ) (LinearMap.mem_ker.1 hx)
      simp only [site_op_succ] at h
      rw [dirac_neg, neg_mulVec, ← sub_eq_add_neg] at h
      have h' : (α : ℂ) • (tunnelMatrix r j *ᵥ site x 0)
          = diracMatrix (shellMomentum j) *ᵥ site x j.succ := sub_eq_zero.1 h
      rw [site_zeroMode_succ, ← mulVec_smul, h', dirac_dirac]
  · rintro _ ⟨ψ, rfl⟩
    exact op_zeroMode r α ψ

/-- **There are exactly two states of energy zero at `k = 0`.** -/
theorem finrank_ker_firstShell (r α : ℝ) :
    finrank ℂ (LinearMap.ker (firstShell r α 0).mulVecLin) = 2 := by
  have h : finrank ℂ (LinearMap.ker (op r α 0)) = 2 := by
    rw [ker_op_zero, LinearMap.finrank_range_of_inj (zeroMode_injective r α), finrank_fin_fun]
  let e := WithLp.linearEquiv 2 ℂ (Fin 4 × Fin 2 → ℂ)
  have m : (LinearMap.ker (op r α 0)).map (e : _ →ₗ[ℂ] _)
      = LinearMap.ker (firstShell r α 0).mulVecLin := by
    ext v
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    exact (WithLp.toLp_eq_zero 2)
  rw [← m, LinearEquiv.finrank_map_eq, h]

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
private noncomputable def kinetic (r α : ℝ) (k : ℂ) := op r α k - op r α 0

private theorem site_kinetic (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2))
    (s : Fin 4) : site (kinetic r α k x) s = diracMatrix k *ᵥ site x s := by
  have z : diracMatrix 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracMatrix]
  change site (op r α k x) s - site (op r α 0 x) s = _
  induction s using Fin.cases with
  | zero =>
    rw [site_op_zero, site_op_zero, z, zero_mulVec, zero_add, add_sub_cancel_right]
  | succ j =>
    rw [site_op_succ, site_op_succ, add_sub_add_left_eq_sub, ← sub_mulVec, ← diracMatrix_sub,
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

/-- **The two smallest energies of the first shell** are `±v* |k| + O(|k|²)`. There is a gap `δ`
and, for `|k| ≤ δ/4`, two eigenvalues (numbers `i` and `j`) within `5|k|²/δ` of `v* |k|` and
`-v* |k|`; all the others have a modulus of at least `δ/2`. -/
theorem exists_firstShell_eigenvalues (r α : ℝ) :
    ∃ δ > 0, ∀ k : ℂ, ‖k‖ ≤ δ / 4 →
      let E := (isHermitian_firstShell r α k).eigenvalues
      ∃ i j, i ≠ j ∧ |E i - shellVelocity r α * ‖k‖| ≤ 5 * ‖k‖ ^ 2 / δ
        ∧ |E j + shellVelocity r α * ‖k‖| ≤ 5 * ‖k‖ ^ 2 / δ
        ∧ ∀ l, l ≠ i → l ≠ j → δ / 2 ≤ |E l| := by
  obtain ⟨δ, G, δ0, Gmem, Gspec, gap⟩ := exists_inverse_orthogonal_ker
    (isSymmetric_toEuclideanLin_iff.2 (isHermitian_firstShell r α 0))
  change ∀ y, G y ∈ (LinearMap.ker (op r α 0))ᗮ at Gmem
  change ∀ y ∈ (LinearMap.ker (op r α 0))ᗮ, op r α 0 (G y) = y ∧ δ * ‖G y‖ ≤ ‖y‖ at Gspec
  change ∀ x ∈ (LinearMap.ker (op r α 0))ᗮ, δ * ‖x‖ ≤ ‖op r α 0 x‖ at gap
  refine ⟨δ, δ0, fun k hk => ?_⟩
  intro E
  set t := ‖k‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  set v := shellVelocity r α with hv
  set a := |v| * t with ha
  have a0 : 0 ≤ a := mul_nonneg (abs_nonneg _) t0
  have at_ : a ≤ t := mul_le_of_le_one_left t0 (abs_shellVelocity_le r α)
  have td : t ^ 2 / δ ≤ t / 4 := by
    rw [div_le_iff₀ δ0]
    nlinarith
  set J := zeroMode r α with hJ
  set b := (isHermitian_firstShell r α k).eigenvectorBasis with hb
  have eig : ∀ i, op r α k (b i) = (E i : ℂ) • b i := fun i => by
    refine PiLp.ext fun p => ?_
    have h := congrFun ((isHermitian_firstShell r α k).mulVec_eigenvectorBasis i) p
    exact h.trans (Complex.real_smul ..)
  have split : ∀ x, op r α k x = op r α 0 x + kinetic r α k x := fun x =>
    (add_sub_cancel _ _).symm
  -- the correction of first order
  set y : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) :=
    kinetic r α k ∘ₗ J - J ∘ₗ ((v : ℂ) • (diracMatrix k).mulVecLin) with hy
  have y_apply : ∀ ψ, y ψ = kinetic r α k (J ψ) - J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) :=
    fun ψ => rfl
  have ymem : ∀ ψ, y ψ ∈ (LinearMap.ker (op r α 0))ᗮ := fun ψ => by
    rw [ker_op_zero]
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨φ, rfl⟩
    rw [y_apply, inner_sub_right, inner_zeroMode_kinetic, sub_self]
  have orth : ∀ (ψ : Fin 2 → ℂ) (z), z ∈ (LinearMap.ker (op r α 0))ᗮ → ⟪J ψ, z⟫_ℂ = 0 :=
    fun ψ z hz => (Submodule.mem_orthogonal _ _).1 hz _ (LinearMap.mem_ker.2 (op_zeroMode r α ψ))
  have pyth : ∀ (ψ : Fin 2 → ℂ) (z), z ∈ (LinearMap.ker (op r α 0))ᗮ →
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
  have xmem : ∀ ψ, x ψ ∈ (LinearMap.ker (op r α 0))ᗮ := fun ψ => neg_mem (Gmem _)
  have Ax : ∀ ψ, op r α 0 (x ψ) = -y ψ := fun ψ => by
    change op r α 0 (-(G (y ψ))) = _
    rw [map_neg, (Gspec _ (ymem ψ)).1]
  have xnorm : ∀ ψ, ‖x ψ‖ ≤ t / δ * ‖J ψ‖ := fun ψ => by
    change ‖-(G (y ψ))‖ ≤ _
    rw [norm_neg, div_mul_eq_mul_div, le_div_iff₀' δ0]
    exact (Gspec _ (ymem ψ)).2.trans (ynorm ψ)
  set w : (Fin 2 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) := J + x with hw
  have wnorm : ∀ ψ, ‖J ψ‖ ≤ ‖w ψ‖ := fun ψ => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change _ ≤ ‖J ψ + x ψ‖ ^ 2
    rw [pyth ψ _ (xmem ψ)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have Tw : ∀ ψ, op r α k (w ψ)
      = J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) + kinetic r α k (x ψ) := fun ψ => by
    change op r α k (J ψ + x ψ) = _
    rw [map_add, split, split, hJ, op_zeroMode, ← hJ, Ax, y_apply]
    abel
  have bx : ∀ ψ, ‖kinetic r α k (x ψ)‖ ≤ t ^ 2 / δ * ‖J ψ‖ := fun ψ => by
    rw [norm_kinetic, ← ht]
    refine (mul_le_mul_of_nonneg_left (xnorm ψ) t0).trans_eq ?_
    ring
  -- an upper bound of the number of small eigenvalues
  have upper : (Finset.univ.filter fun i => |E i| < δ / 2).card ≤ 2 := by
    have h := card_eigenvalue_lt_le_finrank (μ := E) (b := b) eig (LinearMap.ker (op r α 0))
      (ρ := δ / 2) fun z hz => by
        have h1 := gap z hz
        have h2 : ‖op r α 0 z‖ ≤ ‖op r α k z‖ + t * ‖z‖ := by
          rw [ht, ← norm_kinetic r α k z]
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          rw [split, add_sub_cancel_right]
        have h3 : t * ‖z‖ ≤ δ / 4 * ‖z‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
        nlinarith [mul_nonneg δ0.le (norm_nonneg z)]
    rwa [ker_op_zero, LinearMap.finrank_range_of_inj (zeroMode_injective r α),
      finrank_fin_fun] at h
  -- a lower bound from the two trial states
  set ε := a + t ^ 2 / δ with hε
  have ε0 : 0 ≤ ε := add_nonneg a0 (by positivity)
  have lower : 2 ≤ (Finset.univ.filter fun i => |E i| ≤ ε).card := by
    have inj : Function.Injective w := by
      refine (injective_iff_map_eq_zero w).2 fun ψ h => ?_
      have := wnorm ψ
      rw [h, norm_zero] at this
      exact zeroMode_injective r α ((norm_le_zero_iff.1 this).trans (map_zero _).symm)
    have h := finrank_le_card_eigenvalue_le (μ := E) (b := b) eig (LinearMap.range w) ε0
      fun z hz => by
        obtain ⟨ψ, rfl⟩ := hz
        rw [Tw]
        refine (norm_add_le _ _).trans ?_
        have n : ‖J ((v : ℂ) • (diracMatrix k *ᵥ ψ))‖ = a * ‖J ψ‖ := by
          rw [map_smul, norm_smul, hJ, norm_dirac_mulVec_zeroMode, norm_real, Real.norm_eq_abs,
            ha, mul_assoc]
        rw [n]
        refine (add_le_add le_rfl (bx ψ)).trans ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_left (wnorm ψ) ε0
    rwa [LinearMap.finrank_range_of_inj inj, finrank_fin_fun] at h
  have εδ : ε < δ / 2 := by linarith
  have sub : (Finset.univ.filter fun i => |E i| ≤ ε)
      ⊆ Finset.univ.filter fun i => |E i| < δ / 2 := fun i hi => by
    rw [Finset.mem_filter_univ] at hi ⊢
    exact hi.trans_lt εδ
  have same := Finset.eq_of_subset_of_card_le sub (upper.trans lower)
  have card : (Finset.univ.filter fun i => |E i| < δ / 2).card = 2 :=
    le_antisymm upper (lower.trans (Finset.card_le_card sub))
  have small : ∀ i, |E i| < δ / 2 → |E i| ≤ ε := fun i hi => by
    have : i ∈ Finset.univ.filter fun i => |E i| ≤ ε := by
      rw [same, Finset.mem_filter_univ]
      exact hi
    rwa [Finset.mem_filter_univ] at this
  -- near each of `±v* t` there is an eigenvalue
  have near : ∀ s : ℝ, s ^ 2 = t ^ 2 → ∃ l, |E l - v * s| ≤ 2 * t ^ 2 / δ := by
    intro s hs
    obtain ⟨ψ, ψ0, hψ⟩ := exists_dirac_eigenvector k hs
    have w0 : w ψ ≠ 0 := fun h => by
      have := wnorm ψ
      rw [h, norm_zero] at this
      exact ψ0 (zeroMode_injective r α ((norm_le_zero_iff.1 this).trans (map_zero _).symm))
    have st : |s| = t := by
      rw [← abs_of_nonneg t0]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hs
    refine exists_abs_eigenvalue_sub_le (μ := E) (b := b) eig w0 (by positivity) ?_
    have res : op r α k (w ψ) - ((v * s : ℝ) : ℂ) • w ψ
        = kinetic r α k (x ψ) - ((v * s : ℝ) : ℂ) • x ψ := by
      have e : J ((v : ℂ) • (diracMatrix k *ᵥ ψ)) = ((v * s : ℝ) : ℂ) • J ψ := by
        rw [hψ, smul_smul, map_smul, ofReal_mul]
      rw [Tw, e]
      change _ - ((v * s : ℝ) : ℂ) • (J ψ + x ψ) = _
      module
    rw [res]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, st, ← ha]
    have h1 : a * ‖x ψ‖ ≤ t ^ 2 / δ * ‖J ψ‖ := by
      refine (mul_le_mul at_ (xnorm ψ) (norm_nonneg _) t0).trans_eq ?_
      ring
    refine (add_le_add (bx ψ) h1).trans ?_
    refine le_trans (le_of_eq (by ring : _ = 2 * t ^ 2 / δ * ‖J ψ‖)) ?_
    exact mul_le_mul_of_nonneg_left (wnorm ψ) (by positivity)
  have mem : ∀ (s : ℝ) (l), s ^ 2 = t ^ 2 → |E l - v * s| ≤ 2 * t ^ 2 / δ →
      |E l| < δ / 2 := fun s l hs h => by
    have st : |v * s| = a := by
      rw [abs_mul, ha, ← abs_of_nonneg t0, (sq_eq_sq_iff_abs_eq_abs _ _).1 hs]
    have h1 := abs_sub_abs_le_abs_sub (E l) (v * s)
    have h2 : 2 * t ^ 2 / δ = 2 * (t ^ 2 / δ) := by ring
    linarith
  have far : ∀ i j, i ≠ j → |E i| < δ / 2 → |E j| < δ / 2 → ∀ l, l ≠ i → l ≠ j →
      δ / 2 ≤ |E l| := by
    intro i j hij hi hj l li lj
    by_contra h
    have three : ({l, i, j} : Finset (Fin 4 × Fin 2))
        ⊆ Finset.univ.filter fun i => |E i| < δ / 2 := by
      intro m hm
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_filter_univ]
      rcases hm with rfl | rfl | rfl
      exacts [not_le.1 h, hi, hj]
    have := Finset.card_le_card three
    rw [card, Finset.card_insert_of_notMem (by simp [li, lj]), Finset.card_pair hij] at this
    omega
  have five : 5 * t ^ 2 / δ = 5 * (t ^ 2 / δ) := by ring
  have two : 2 * t ^ 2 / δ = 2 * (t ^ 2 / δ) := by ring
  have q0 : 0 ≤ t ^ 2 / δ := by positivity
  by_cases hcase : 2 * t ^ 2 / δ < a
  · -- the two eigenvalues are distinct
    obtain ⟨i, hi⟩ := near t rfl
    obtain ⟨j, hj⟩ := near (-t) (neg_sq t)
    rw [mul_neg, sub_neg_eq_add] at hj
    have hij : i ≠ j := by
      rintro rfl
      have h : |2 * (v * t)| ≤ 2 * t ^ 2 / δ + 2 * t ^ 2 / δ := by
        have e : 2 * (v * t) = (E i + v * t) - (E i - v * t) := by ring
        rw [e]
        exact (abs_sub _ _).trans (add_le_add hj hi)
      rw [abs_mul, abs_two, abs_mul, abs_of_nonneg t0, ← ha] at h
      linarith
    refine ⟨i, j, hij, hi.trans (by linarith), hj.trans (by linarith),
      far i j hij (mem t i rfl hi) (mem (-t) j (neg_sq t) ?_)⟩
    rwa [mul_neg, sub_neg_eq_add]
  · -- both small eigenvalues are of second order
    obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.1 card
    have hi : |E i| < δ / 2 := by
      have : i ∈ Finset.univ.filter fun i => |E i| < δ / 2 := by
        rw [h]
        exact Finset.mem_insert_self _ _
      rwa [Finset.mem_filter_univ] at this
    have hj : |E j| < δ / 2 := by
      have : j ∈ Finset.univ.filter fun i => |E i| < δ / 2 := by
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rwa [Finset.mem_filter_univ] at this
    have vt : |v * t| = a := by rw [abs_mul, abs_of_nonneg t0]
    have bound : ∀ (l) (s : ℝ), |E l| < δ / 2 → |s| = a → |E l - s| ≤ 5 * t ^ 2 / δ :=
      fun l s hl hs => by
        refine (abs_sub _ _).trans ?_
        have := small l hl
        rw [hs]
        linarith [not_lt.1 hcase]
    refine ⟨i, j, hij, bound i _ hi vt, ?_, far i j hij hi hj⟩
    rw [← sub_neg_eq_add]
    exact bound j _ hj (by rw [abs_neg, vt])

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

/-- **The first magic angle**: with `w = 0.110 eV`, `ħv = 5.96 eV Å`, `a = 2.46 Å` and
`k_θ = (8π/3a) sin (θ/2)` the velocity `α = w/(ħ v k_θ) = 1/√3` belongs to a twist angle between
`1.0°` and `1.15°`. -/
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
