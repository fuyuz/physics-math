module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Matrix.PosDef
public import PhysicsMath.Mathematics.PowerSumLike
public import PhysicsMath.Mathematics.ProductFormula
public import PhysicsMath.Mathematics.TracePower
public import PhysicsMath.QuantumMechanics.ManyBody.FiniteSizeCriterion.SiteProducts
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution

/-!
# Chains with reflection positive bond terms: the transfer matrix in the direction of space

A ring of `2L` units, each with the finite state space `ι`. The units are grouped in pairs
`(j, 0)`, `(j, 1)`, `j ∈ ℤ/L`, and the Hamiltonian is

`H_L = ∑_j [D(j,0) + D̂(j,1)] - ∑_j ∑_k A_k(j,0) Â_k(j,1) - ∑_j ∑_k C_k(j+1,0) Ĉ_k(j,1)`

with Hermitian matrices `D`, `A_k`, `C_k` and `X̂ = U X̄ U*` for a unitary `U` (the antiunitary
operator `v ↦ U v̄` mirrors a unit). The bond terms are then reflection positive about every bond.
For `L = 1` both bonds join the same two units.

For every `β > 0` the partition function `Z(L, β) = tr exp (-β H_L)` satisfies, as a function of
`L`, the inequalities of a sum `∑ₐ sₐ^L` with `sₐ ≥ 0`. Proof: by the product formula,
`Z(L, β)` is the limit of traces of powers of products of the factors of all sites and bonds. In
such a trace the sum over the terms of all bonds at all times factorizes over the sites, and it is
the trace of the `L`-th power of a positive semidefinite matrix (the transfer matrix in the
direction of space).

## Physical assumptions
None beyond the postulates of quantum mechanics. The Hamiltonian describes the system.

## Main definitions
- `ReflectionBonds ι K K'`: the data `D`, `A`, `C`, `U`
- `ReflectionBonds.hamiltonian L`: `H_L`, on the states of the pairs
- `ReflectionBonds.partitionSum β L`: `tr exp (-β H_L)`

## Main results
- `trace_pow_siteProduct_ring`: the trace of a time slice product is the trace of a power of the
  transfer matrix in the direction of space
- `ReflectionBonds.isPowerSumLike_partitionSum`

## References
- M. Suzuki, *Transfer-matrix method and Monte Carlo simulation in quantum spin systems*, Phys. Rev.
  B 31, 2957 (1985) (transfer matrices in the direction of space)
- T. Grover, *Extensions of the Haldane gap proof: higher dimensions, near degeneracy, fermions
  and tensor-network states*, arXiv:2611.07400 (2026)
- OpenAI, *The periodic spin-one Haldane gap*, preprint (24 September 2026),
  https://github.com/openai/math (family 268)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyBody

open Matrix Finset Filter Complex PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped Kronecker ComplexOrder ComplexConjugate Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The mirror image of an operator -/

/-- The mirror image `Θ X Θ⁻¹ = U X̄ U*` of a matrix under the antiunitary `Θ v = U v̄`. -/
noncomputable def mirror (U : unitaryGroup ι ℂ) : Matrix ι ι ℂ →+* Matrix ι ι ℂ :=
  (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U).toAlgEquiv.toAlgHom.toRingHom.comp
    (starRingEnd ℂ).mapMatrix

variable (U : unitaryGroup ι ℂ) (X : Matrix ι ι ℂ)

/-- `Θ X Θ⁻¹ = U X̄ U*`. -/
theorem mirror_apply :
    mirror U X = (U : Matrix ι ι ℂ) * X.map (starRingEnd ℂ) * star (U : Matrix ι ι ℂ) := rfl

/-- The mirror image is conjugate linear. -/
theorem mirror_smul (c : ℂ) : mirror U (c • X) = conj c • mirror U X := by
  rw [mirror_apply, mirror_apply]
  have h : (c • X).map (starRingEnd ℂ) = conj c • X.map (starRingEnd ℂ) := by
    ext i j
    simp
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

/-- The trace of the mirror image is the conjugate of the trace. -/
theorem trace_mirror : (mirror U X).trace = conj X.trace := by
  rw [mirror_apply, trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp only [trace, diag_apply, map_apply, map_sum]

/-- The mirror image of a Hermitian matrix is Hermitian. -/
theorem isHermitian_mirror {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (mirror U X).IsHermitian := by
  have h : (X.map (starRingEnd ℂ)).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_conj]
    rw [← hX.apply j i, Complex.star_def]
  exact isHermitian_mul_mul_conjTranspose (U : Matrix ι ι ℂ) h

/-! ### The trace of a ring of time slices -/

variable {κ : Type*} [Fintype κ]

private theorem sum_pow_eq_sum_prod_ofFn {R : Type*} [Semiring R] (f : κ → R) (n : ℕ) :
    (∑ x, f x) ^ n = ∑ h : Fin n → κ, (List.ofFn fun m => f (h m)).prod := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, sum_mul_sum, ← (Fin.consEquiv fun _ : Fin (n + 1) => κ).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]

private theorem prod_ofFn_kronecker (n : ℕ) (X Z : Fin n → Matrix ι ι ℂ) :
    (List.ofFn fun m => X m ⊗ₖ Z m).prod = (List.ofFn X).prod ⊗ₖ (List.ofFn Z).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, ← mul_kronecker_mul]

/-- **The transfer matrix in the direction of space.** A time slice is a sum over the labels
`e_j`, `o_j` of all bonds of product operators, in which the unit `(j,0)` carries `P e_j o_(j-1)`
and the unit `(j,1)` the mirror image of `P e_j o_j`. The trace of the `n`-th power of the slice
is the trace of the `L`-th power of `Yᵀ Ȳ`, where `Y e o` is the trace over one unit of the
product along the sequences of labels `e`, `o`. -/
theorem trace_pow_siteProduct_ring {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]
    [DecidableEq O] (P : E → O → Matrix ι ι ℂ) (n L : ℕ) [NeZero L] :
    ((∑ x : (ZMod L → E) × (ZMod L → O), siteProduct (Λ := ZMod L) fun j =>
        P (x.1 j) (x.2 (j - 1)) ⊗ₖ mirror U (P (x.1 j) (x.2 j))) ^ n).trace
      = (((Matrix.of fun (e : Fin n → E) (o : Fin n → O) =>
            (List.ofFn fun m => P (e m) (o m)).prod.trace)ᵀ
          * (Matrix.of fun (e : Fin n → E) (o : Fin n → O) =>
            (List.ofFn fun m => P (e m) (o m)).prod.trace).map (starRingEnd ℂ)) ^ L).trace := by
  set Y : Matrix (Fin n → E) (Fin n → O) ℂ :=
    Matrix.of fun e o => (List.ofFn fun m => P (e m) (o m)).prod.trace with hY
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hterm : ∀ h : Fin n → (ZMod (k + 1) → E) × (ZMod (k + 1) → O),
      (List.ofFn fun m => siteProduct (Λ := ZMod (k + 1)) fun j =>
          P ((h m).1 j) ((h m).2 (j - 1)) ⊗ₖ mirror U (P ((h m).1 j) ((h m).2 j))).prod.trace
        = ∏ j : ZMod (k + 1), Y (fun m => (h m).1 j) (fun m => (h m).2 (j - 1))
            * conj (Y (fun m => (h m).1 j) fun m => (h m).2 j) := by
    intro h
    rw [prod_ofFn_siteProduct, trace_siteProduct]
    refine prod_congr rfl fun j _ => ?_
    rw [prod_ofFn_kronecker, trace_kronecker]
    have hm : (List.ofFn fun m => mirror U (P ((h m).1 j) ((h m).2 j)))
        = (List.ofFn fun m => P ((h m).1 j) ((h m).2 j)).map (mirror U) := by
      rw [List.map_ofFn]
      rfl
    rw [hm, ← map_list_prod, trace_mirror]
    rfl
  rw [sum_pow_eq_sum_prod_ofFn, trace_sum]
  simp only [hterm]
  -- the sum over the labels, rearranged: first the units, then the times
  let swapE : (Fin n → (ZMod (k + 1) → E) × (ZMod (k + 1) → O))
      ≃ (ZMod (k + 1) → Fin n → E) × (ZMod (k + 1) → Fin n → O) :=
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _).trans
      (Equiv.prodCongr (Equiv.piComm _) (Equiv.piComm _))
  rw [show (∑ h : Fin n → (ZMod (k + 1) → E) × (ZMod (k + 1) → O),
        ∏ j : ZMod (k + 1), Y (fun m => (h m).1 j) (fun m => (h m).2 (j - 1))
          * conj (Y (fun m => (h m).1 j) fun m => (h m).2 j))
      = ∑ y : (ZMod (k + 1) → Fin n → E) × (ZMod (k + 1) → Fin n → O),
        ∏ j : ZMod (k + 1), Y (y.1 j) (y.2 (j - 1)) * conj (Y (y.1 j) (y.2 j))
      from Equiv.sum_comp swapE fun y => ∏ j : ZMod (k + 1),
        Y (y.1 j) (y.2 (j - 1)) * conj (Y (y.1 j) (y.2 j)),
    Fintype.sum_prod_type_right, trace_pow_eq_sum_cycles]
  -- the transfer matrix
  let shiftO : (ZMod (k + 1) → Fin n → O) ≃ (Fin (k + 1) → Fin n → O) :=
    Equiv.arrowCongr (Equiv.addRight (1 : Fin (k + 1))) (Equiv.refl _)
  refine Fintype.sum_equiv shiftO _ _ fun o => ?_
  have hs : ∀ t : Fin (k + 1), shiftO o t = o (t - 1 : Fin (k + 1)) := fun t =>
    congrArg o (sub_eq_add_neg t 1).symm
  have h1 : ∀ t : Fin (k + 1), shiftO o (t + 1) = o t := fun t =>
    (hs (t + 1)).trans (congrArg o (add_sub_cancel_right t 1))
  simp only [h1, hs, Matrix.mul_apply, transpose_apply, map_apply]
  exact (Fintype.prod_sum fun (j : ZMod (k + 1)) e =>
    Y e (o (j - 1)) * conj (Y e (o j))).symm

/-! ### The chain -/

/-- The data of a chain with reflection positive bond terms: the on-site term `D`, the operators
`A_k` of the even bonds and `C_k` of the odd bonds, and the unitary `U` of the mirror. -/
structure ReflectionBonds (ι K K' : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The term of a single unit. -/
  D : Matrix ι ι ℂ
  /-- The operators of the even bonds. -/
  A : K → Matrix ι ι ℂ
  /-- The operators of the odd bonds. -/
  C : K' → Matrix ι ι ℂ
  /-- The unitary of the antiunitary mirror `v ↦ U v̄`. -/
  U : unitaryGroup ι ℂ
  /-- The on-site term is Hermitian. -/
  isHermitian_D : D.IsHermitian
  /-- The operators of the even bonds are Hermitian. -/
  isHermitian_A : ∀ k, (A k).IsHermitian
  /-- The operators of the odd bonds are Hermitian. -/
  isHermitian_C : ∀ k, (C k).IsHermitian

namespace ReflectionBonds

variable {K K' : Type*} [Fintype K] [Fintype K'] (B : ReflectionBonds ι K K')

/-- The on-site terms `D ⊗ 1 + 1 ⊗ D̂` of a pair of units. -/
noncomputable def pairOnSite : Matrix (ι × ι) (ι × ι) ℂ :=
  B.D ⊗ₖ 1 + 1 ⊗ₖ mirror B.U B.D

/-- `∑_k A_k ⊗ Â_k`, the operator of an even bond (with the sign reversed). -/
noncomputable def evenBond : Matrix (ι × ι) (ι × ι) ℂ :=
  ∑ k, B.A k ⊗ₖ mirror B.U (B.A k)

/-- `∑_k C_k ⊗ Ĉ_k`, the operator of an odd bond (with the sign reversed). -/
noncomputable def oddBond : Matrix (ι × ι) (ι × ι) ℂ :=
  ∑ k, B.C k ⊗ₖ mirror B.U (B.C k)

/-- The regrouping of the units for the odd bonds: the pair `j` consists of `(j+1, 0)` and
`(j, 1)`. -/
def oddPairs {L : ℕ} : (ZMod L → ι × ι) ≃ (ZMod L → ι × ι) where
  toFun σ j := ((σ (j + 1)).1, (σ j).2)
  invFun σ j := ((σ (j - 1)).1, (σ j).2)
  left_inv σ := by
    funext j
    simp
  right_inv σ := by
    funext j
    simp

variable (L : ℕ) [NeZero L]

/-- The Hamiltonian of the ring of `2L` units, on the states of the `L` pairs. -/
noncomputable def hamiltonian : Op fun _ : ZMod L => ι × ι :=
  (∑ j, onSite (Q := fun _ => ι × ι) j B.pairOnSite)
    - (∑ j, onSite (Q := fun _ => ι × ι) j B.evenBond)
    - (∑ j, onSite (Q := fun _ => ι × ι) j B.oddBond).submatrix oddPairs oddPairs

omit [Fintype K] [Fintype K'] in
/-- The on-site terms are Hermitian. -/
theorem isHermitian_pairOnSite : B.pairOnSite.IsHermitian :=
  IsHermitian.add
    (by rw [IsHermitian, conjTranspose_kronecker, B.isHermitian_D, conjTranspose_one])
    (by rw [IsHermitian, conjTranspose_kronecker, isHermitian_mirror B.U B.isHermitian_D,
      conjTranspose_one])

private theorem isHermitian_sum_mirror {M : Type*} [Fintype M] {F : M → Matrix ι ι ℂ}
    (hF : ∀ k, (F k).IsHermitian) (V : unitaryGroup ι ℂ) :
    (∑ k, F k ⊗ₖ mirror V (F k)).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact sum_congr rfl fun k _ => by
    rw [conjTranspose_kronecker, (hF k).eq, (isHermitian_mirror V (hF k)).eq]

/-- The Hamiltonian is Hermitian. -/
theorem isHermitian_hamiltonian : (B.hamiltonian L).IsHermitian := by
  have h : ∀ V : Matrix (ι × ι) (ι × ι) ℂ, V.IsHermitian →
      (∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j V).IsHermitian := fun V hV => by
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun j _ => by
      rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hV.eq]
  exact ((h _ B.isHermitian_pairOnSite).sub (h _ (isHermitian_sum_mirror B.isHermitian_A B.U))).sub
    ((h _ (isHermitian_sum_mirror B.isHermitian_C B.U)).submatrix _)

/-! ### Time slices -/

/-- One time slice of the product formula: the factors of all units, all even bonds and all odd
bonds. -/
private noncomputable def slice (t : ℝ) : Op fun _ : ZMod L => ι × ι :=
  (siteProduct fun _ => (1 - (t : ℂ) • B.D) ⊗ₖ mirror B.U (1 - (t : ℂ) • B.D))
    * (siteProduct fun _ => 1 + (t : ℂ) • B.evenBond)
    * (siteProduct fun _ => 1 + (t : ℂ) • B.oddBond).submatrix oddPairs oddPairs

private theorem slice_zero : B.slice L 0 = 1 := by
  simp only [slice, ofReal_zero, zero_smul, sub_zero, add_zero, map_one, one_kronecker_one,
    siteProduct_one, submatrix_one_equiv, mul_one]

private theorem hasDerivAt_slice : HasDerivAt (B.slice L) (-B.hamiltonian L) 0 := by
  have hlin : ∀ a b : ℂ, HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const b).const_add a
  -- the derivative of a single product operator
  have key : ∀ (M : ℝ → Matrix (ι × ι) (ι × ι) ℂ) (M' : Matrix (ι × ι) (ι × ι) ℂ),
      (∀ a b, HasDerivAt (fun t => M t a b) (M' a b) 0) → M 0 = 1 →
      HasDerivAt (fun t => siteProduct fun _ : ZMod L => M t)
        (∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j M') 0 := by
    intro M M' hM h0
    refine hasDerivAt_pi.2 fun σ => hasDerivAt_pi.2 fun τ => ?_
    exact hasDerivAt_siteProduct (M := fun t _ => M t) (M' := fun _ => M') (fun _ => hM)
      (funext fun _ => h0) σ τ
  have hbond : ∀ V : Matrix (ι × ι) (ι × ι) ℂ,
      HasDerivAt (fun t : ℝ => siteProduct fun _ : ZMod L => 1 + (t : ℂ) • V)
        (∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j V) 0 := fun V =>
    key _ _ (fun a b => by
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        hlin ((1 : Matrix (ι × ι) (ι × ι) ℂ) a b) (V a b)) (by simp)
  have hunit : HasDerivAt (fun t : ℝ => siteProduct fun _ : ZMod L =>
        (1 - (t : ℂ) • B.D) ⊗ₖ mirror B.U (1 - (t : ℂ) • B.D))
      (∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j (-B.pairOnSite)) 0 := by
    refine key _ _ (fun a b => ?_) (by simp)
    have h1 : ∀ (X : Matrix ι ι ℂ) (i k : ι),
        HasDerivAt (fun t : ℝ => ((1 : Matrix ι ι ℂ) - (t : ℂ) • X) i k) (-X i k) 0 := by
      intro X i k
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_neg, ← sub_eq_add_neg]
        using hlin ((1 : Matrix ι ι ℂ) i k) (-X i k)
    have hm : ∀ t : ℝ, mirror B.U (1 - (t : ℂ) • B.D) = 1 - (t : ℂ) • mirror B.U B.D :=
      fun t => by rw [map_sub, map_one, mirror_smul, conj_ofReal]
    simp only [hm, kroneckerMap_apply]
    refine ((h1 B.D a.1 b.1).fun_mul (h1 (mirror B.U B.D) a.2 b.2)).congr_deriv ?_
    simp only [pairOnSite, ofReal_zero, zero_smul, sub_zero, Matrix.neg_apply, Matrix.add_apply,
      kroneckerMap_apply]
    ring
  have hodd : HasDerivAt (fun t : ℝ => (siteProduct fun _ : ZMod L =>
        1 + (t : ℂ) • B.oddBond).submatrix oddPairs oddPairs)
      ((∑ j : ZMod L, onSite (Q := fun _ => ι × ι) j B.oddBond).submatrix oddPairs oddPairs)
      0 := by
    refine hasDerivAt_pi.2 fun σ => hasDerivAt_pi.2 fun τ => ?_
    exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hbond B.oddBond) (oddPairs σ)) (oddPairs τ)
  refine ((hunit.fun_mul (hbond B.evenBond)).fun_mul hodd).congr_deriv ?_
  simp only [ofReal_zero, zero_smul, sub_zero, add_zero, map_one, one_kronecker_one,
    siteProduct_one, submatrix_one_equiv, mul_one, one_mul, map_neg, sum_neg_distrib,
    hamiltonian]
  abel

/-- The operator of one unit in a time slice with the bond labels `e` and `o`. -/
private noncomputable def unitFactor (t : ℝ) (e : Option K) (o : Option K') : Matrix ι ι ℂ :=
  (1 - (t : ℂ) • B.D) * e.elim 1 (fun k => (√t : ℂ) • B.A k)
    * o.elim 1 (fun k => (√t : ℂ) • B.C k)

omit [Fintype K] [Fintype K'] in
private theorem one_add_smul_bond {M : Type*} [Fintype M] (F : M → Matrix ι ι ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    (1 : Matrix (ι × ι) (ι × ι) ℂ) + (t : ℂ) • ∑ k, F k ⊗ₖ mirror B.U (F k)
      = ∑ e : Option M, (e.elim 1 fun k => (√t : ℂ) • F k)
          ⊗ₖ mirror B.U (e.elim 1 fun k => (√t : ℂ) • F k) := by
  rw [Fintype.sum_option, smul_sum]
  simp only [Option.elim, map_one, one_kronecker_one]
  refine congrArg _ (sum_congr rfl fun k _ => ?_)
  rw [mirror_smul, conj_ofReal, smul_kronecker, kronecker_smul, smul_smul, ← ofReal_mul,
    Real.mul_self_sqrt ht]

/-- A time slice as a sum over the labels of all bonds. -/
private theorem slice_eq_sum [DecidableEq K] [DecidableEq K'] {t : ℝ} (ht : 0 ≤ t) :
    B.slice L t = ∑ x : (ZMod L → Option K) × (ZMod L → Option K'),
      siteProduct fun j => B.unitFactor t (x.1 j) (x.2 (j - 1))
        ⊗ₖ mirror B.U (B.unitFactor t (x.1 j) (x.2 j)) := by
  set F : Option K → Matrix ι ι ℂ := fun e => e.elim 1 fun k => (√t : ℂ) • B.A k with hF
  set G : Option K' → Matrix ι ι ℂ := fun o => o.elim 1 fun k => (√t : ℂ) • B.C k with hG
  set g : Matrix ι ι ℂ := 1 - (t : ℂ) • B.D with hg
  have heven : (siteProduct fun _ : ZMod L => 1 + (t : ℂ) • B.evenBond)
      = ∑ e : ZMod L → Option K, siteProduct fun j => F (e j) ⊗ₖ mirror B.U (F (e j)) := by
    rw [show (1 : Matrix (ι × ι) (ι × ι) ℂ) + (t : ℂ) • B.evenBond
      = ∑ e, F e ⊗ₖ mirror B.U (F e) from B.one_add_smul_bond B.A ht, siteProduct_sum]
  -- the factors of the odd bonds, regrouped to the pairs of the even bonds
  have hodd : (siteProduct fun _ : ZMod L => 1 + (t : ℂ) • B.oddBond).submatrix
        oddPairs oddPairs
      = ∑ o : ZMod L → Option K', siteProduct fun j =>
          G (o (j - 1)) ⊗ₖ mirror B.U (G (o j)) := by
    rw [show (1 : Matrix (ι × ι) (ι × ι) ℂ) + (t : ℂ) • B.oddBond
      = ∑ o, G o ⊗ₖ mirror B.U (G o) from B.one_add_smul_bond B.C ht, siteProduct_sum]
    ext σ τ
    rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun o _ => ?_
    simp only [siteProduct_apply, kroneckerMap_apply, prod_mul_distrib, oddPairs, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_equiv (Equiv.addRight 1) _ _ fun j => by
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [slice, heven, hodd, mul_assoc, sum_mul_sum, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [siteProduct_mul, siteProduct_mul]
  congr 1
  funext j
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← map_mul, ← map_mul]
  simp only [unitFactor, hF, hG, mul_assoc]

/-! ### The partition function -/

/-- The **partition function** `Z(L, β) = tr exp (-β H_L)` of the ring of `2L` units, as the sum
over the eigenvalues. It is defined for `L ≥ 1`; the value `0` at `L = 0` is not used. -/
noncomputable def partitionSum (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | L + 1 => partitionFunction (B.isHermitian_hamiltonian (L + 1)).eigenvalues β

/-- `Z(L, β)` is the partition function of the eigenvalues of `H_L`. -/
theorem partitionSum_eq (β : ℝ) :
    B.partitionSum β L = partitionFunction (B.isHermitian_hamiltonian L).eigenvalues β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  rfl

/-- The partition function is positive. -/
theorem partitionSum_pos [Nonempty ι] (β : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    0 < B.partitionSum β L := by
  have : NeZero L := ⟨by omega⟩
  rw [B.partitionSum_eq]
  exact partitionFunction_pos _ _

/-- **Sum of powers in the direction of space**: as a function of the length, the partition
function of a chain with reflection positive bond terms satisfies the inequalities of a sum
`∑ₐ sₐ^L` with `sₐ ≥ 0`. -/
theorem isPowerSumLike_partitionSum [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    IsPowerSumLike (B.partitionSum β) := by
  classical
  -- the transfer matrix in the direction of space
  set Y : (n : ℕ) → Matrix (Fin n → Option K) (Fin n → Option K') ℂ := fun n =>
    Matrix.of fun e o => (List.ofFn fun m => B.unitFactor (β / n) (e m) (o m)).prod.trace with hY
  have hM : ∀ n, ((Y n)ᵀ * (Y n).map (starRingEnd ℂ)).PosSemidef := fun n => by
    have h : (Y n).map (starRingEnd ℂ) = (Y n)ᵀᴴ := by
      ext e o
      rfl
    rw [h]
    exact posSemidef_self_mul_conjTranspose _
  set F : ℕ → ℕ → ℝ := fun n L => ∑ a, (hM n).isHermitian.eigenvalues a ^ L with hF
  have hlim : ∀ L, 1 ≤ L → Tendsto (fun n => F n L) atTop (𝓝 (B.partitionSum β L)) := by
    intro L hL
    have : NeZero L := ⟨by omega⟩
    have htr : ∀ n : ℕ, (B.slice L (β / n) ^ n).trace = (F n L : ℂ) := fun n => by
      rw [B.slice_eq_sum L (div_nonneg hβ.le n.cast_nonneg), trace_pow_siteProduct_ring,
        trace_pow_eq_sum_eigenvalues (hM n).isHermitian, hF]
      simp only [ofReal_sum, ofReal_pow]
    have h := tendsto_pow_exp_of_hasDerivAt (B.hasDerivAt_slice L) (B.slice_zero L) β
    have hcont : Continuous fun M : Op fun _ : ZMod L => ι × ι => M.trace.re :=
      continuous_re.comp (continuous_id.matrix_trace)
    have h' := (hcont.tendsto _).comp h
    simp only [Function.comp_def, htr, ofReal_re] at h'
    have e : (NormedSpace.exp (β • -B.hamiltonian L)).trace.re = B.partitionSum β L := by
      have h1 : β • -B.hamiltonian L = (-β : ℂ) • B.hamiltonian L := by
        rw [smul_neg, neg_smul, Complex.coe_smul]
      rw [h1, trace_exp_neg_smul (B.isHermitian_hamiltonian L), ofReal_re, B.partitionSum_eq]
      rfl
    rwa [e] at h'
  have hev : ∀ᶠ n in atTop, IsPowerSumLike (F n) := by
    filter_upwards [(hlim 1 le_rfl).eventually_const_lt (B.partitionSum_pos β le_rfl)] with n hn
    refine isPowerSumLike_sum_pow (fun a => (hM n).eigenvalues_nonneg a) ?_
    by_contra h
    push Not at h
    simp only [hF, h, pow_one, sum_const_zero, lt_self_iff_false] at hn
  exact IsPowerSumLike.of_tendsto hev hlim fun L hL => B.partitionSum_pos β hL

end ReflectionBonds

end PhysicsMath.QuantumMechanics.ManyBody
