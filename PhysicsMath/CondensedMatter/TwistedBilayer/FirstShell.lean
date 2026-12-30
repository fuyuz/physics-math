module

public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.CondensedMatter.TwistedBilayer.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The first shell of the twisted bilayer and its zero modes

Keep the momentum `k` of the first layer and the three momenta `k - q_j` of the second that it
couples to: an `8 × 8` matrix. At `k = 0` it has a two-dimensional space of states of energy zero,
`(ψ, α σ(q_j) T_j ψ)`; this follows from `∑_j T_j σ(q_j) T_j = 0`.

## Physical assumptions
Those of `Basic.lean`, and the truncation to the first shell of momenta, which is good for
small `α`.

## Main definitions
- `firstShell r α k`
- `zeroMode r α`

## Main results
- `isHermitian_firstShell`
- `finrank_ker_firstShell`: two states of energy zero at `k = 0`

## References
- R. Bistritzer, A. H. MacDonald, *Moiré bands in twisted double-layer graphene*, Proc. Natl.
  Acad. Sci. USA **108**, 12233 (2011)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TwistedBilayer

open Matrix Complex Module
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

/-- The first-shell Hamiltonian as an operator on the state space. -/
noncomputable def shellOperator (r α : ℝ) (k : ℂ) :
    EuclideanSpace ℂ (Fin 4 × Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 2) :=
  toEuclideanLin (firstShell r α k)

theorem site_shellOperator_zero (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2)) :
    site (shellOperator r α k x) 0 = diracMatrix k *ᵥ site x 0
      + ∑ j : Fin 3, (α : ℂ) • (tunnelMatrix r j *ᵥ site x j.succ) := by
  funext a
  change (firstShell r α k *ᵥ fun p => x p) (0, a) = _
  rw [firstShell_mulVec, Fin.sum_univ_succ]
  simp only [shellBlock, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply,
    smul_mulVec]
  rfl

theorem site_shellOperator_succ (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2))
    (i : Fin 3) :
    site (shellOperator r α k x) i.succ = (α : ℂ) • (tunnelMatrix r i *ᵥ site x 0)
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

theorem inner_eq_sum_site (x y : EuclideanSpace ℂ (Fin 4 × Fin 2)) :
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

theorem site_zeroMode_zero (r α : ℝ) (ψ : Fin 2 → ℂ) : site (zeroMode r α ψ) 0 = ψ := rfl

theorem site_zeroMode_succ (r α : ℝ) (ψ : Fin 2 → ℂ) (j : Fin 3) :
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

theorem shellOperator_zeroMode (r α : ℝ) (ψ : Fin 2 → ℂ) :
    shellOperator r α 0 (zeroMode r α ψ) = 0 := by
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
    rw [site_shellOperator_zero, h, z, zero_mulVec, add_zero]
  | succ j =>
    rw [site_shellOperator_succ, site_zeroMode_succ, site_zeroMode_zero, dirac_neg, neg_mulVec,
      mulVec_smul,
      dirac_dirac, add_neg_cancel]

/-- Every state of energy zero at `k = 0` is one of these. -/
theorem ker_shellOperator_zero (r α : ℝ) :
    LinearMap.ker (shellOperator r α 0) = LinearMap.range (zeroMode r α) := by
  refine le_antisymm (fun x hx => ⟨site x 0, eq_of_site fun s => ?_⟩) ?_
  swap
  · induction s using Fin.cases with
    | zero => rfl
    | succ j =>
      have h := congrArg (site · j.succ) (LinearMap.mem_ker.1 hx)
      simp only [site_shellOperator_succ] at h
      rw [dirac_neg, neg_mulVec, ← sub_eq_add_neg] at h
      have h' : (α : ℂ) • (tunnelMatrix r j *ᵥ site x 0)
          = diracMatrix (shellMomentum j) *ᵥ site x j.succ := sub_eq_zero.1 h
      rw [site_zeroMode_succ, ← mulVec_smul, h', dirac_dirac]
  · rintro _ ⟨ψ, rfl⟩
    exact shellOperator_zeroMode r α ψ

/-- **There are exactly two states of energy zero at `k = 0`.** -/
theorem finrank_ker_firstShell (r α : ℝ) :
    finrank ℂ (LinearMap.ker (firstShell r α 0).mulVecLin) = 2 := by
  have h : finrank ℂ (LinearMap.ker (shellOperator r α 0)) = 2 := by
    rw [ker_shellOperator_zero, LinearMap.finrank_range_of_inj (zeroMode_injective r α),
      finrank_fin_fun]
  let e := WithLp.linearEquiv 2 ℂ (Fin 4 × Fin 2 → ℂ)
  have m : (LinearMap.ker (shellOperator r α 0)).map (e : _ →ₗ[ℂ] _)
      = LinearMap.ker (firstShell r α 0).mulVecLin := by
    ext v
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    exact (WithLp.toLp_eq_zero 2)
  rw [← m, LinearEquiv.finrank_map_eq, h]

end PhysicsMath.CondensedMatter.TwistedBilayer
