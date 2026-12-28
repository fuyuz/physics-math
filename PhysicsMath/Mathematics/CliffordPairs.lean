module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exponentials of commuting quadratic terms of a Clifford algebra

Let `γ_x` be matrices with `γ_x γ_y + γ_y γ_x = 2 δ_xy` whose labels are divided into pairs
`(x_j, y_j)`, and `B_j = i τ_j γ_(x_j) γ_(y_j)` with `τ_j = ±1`. The `B_j` commute and square to
one, so that `exp (θ ∑_j B_j) = ∏_j (cosh θ + sinh θ B_j)`; this product is `pairExp`.
Conjugation by it acts linearly on the `γ_x`: it is a hyperbolic rotation in each pair. Pure
mathematics; no physical assumption is used.

## Main definitions
- `majoranaLin γ v`: `∑ v_x γ_x`
- `pairExp γ e τ θ`: `∏_j (cosh θ + sinh θ i τ_j γ_(x_j) γ_(y_j))`, where `e` maps
  `Sum.inl j` to `x_j` and `Sum.inr j` to `y_j`
- `pairRotate e τ θ`: the linear map on the coefficients

## Main results
- `pairExp_mul_pairExp`: `pairExp θ * pairExp θ' = pairExp (θ + θ')`
- `pairExp_mul_majoranaLin`: `pairExp θ * γ(v) = γ(R v) * pairExp θ`
- `det_pairExp`: the determinant is `1`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Real Complex

variable {m ι κ : Type*} [Fintype m] [DecidableEq m]

/-- The linear combination `γ(v) = ∑ v_x γ_x`. -/
def majoranaLin [Fintype κ] (γ : κ → Matrix m m ℂ) (v : κ → ℂ) : Matrix m m ℂ := ∑ x, v x • γ x

/-- The hypotheses on the matrices `γ`: the relations of a Clifford algebra. -/
structure IsCliffordFamily [DecidableEq κ] (γ : κ → Matrix m m ℂ) : Prop where
  /-- Every generator is Hermitian. -/
  isHermitian : ∀ x, (γ x).IsHermitian
  /-- `γ_x γ_y + γ_y γ_x = 2 δ_xy`. -/
  anticomm : ∀ x y, γ x * γ y + γ y * γ x = if x = y then 2 else 0

namespace IsCliffordFamily

variable [DecidableEq κ] {γ : κ → Matrix m m ℂ} (hγ : IsCliffordFamily γ)

include hγ

theorem mul_self (x : κ) : γ x * γ x = 1 := by
  have h := hγ.anticomm x x
  rw [ite_eq_left rfl, ← two_smul ℂ] at h
  have h2 : (2 : Matrix m m ℂ) = (2 : ℂ) • 1 := by rw [two_smul, one_add_one_eq_two]
  rw [h2] at h
  exact smul_right_injective _ two_ne_zero h

theorem mul_eq_neg {x y : κ} (h : x ≠ y) : γ x * γ y = -(γ y * γ x) := by
  rw [eq_neg_iff_add_eq_zero, hγ.anticomm, ite_eq_right h]

/-- A generator commutes with a product of two others. -/
theorem commute_mul {x y z : κ} (hx : z ≠ x) (hy : z ≠ y) : Commute (γ z) (γ x * γ y) := by
  rw [commute_iff_eq, ← Matrix.mul_assoc, hγ.mul_eq_neg hx, Matrix.neg_mul, Matrix.mul_assoc,
    hγ.mul_eq_neg hy, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- `γ(v) γ(w) + γ(w) γ(v) = 2 ∑ v_x w_x`. -/
theorem majoranaLin_anticomm [Fintype κ] (v w : κ → ℂ) :
    majoranaLin γ v * majoranaLin γ w + majoranaLin γ w * majoranaLin γ v
      = (2 * ∑ x, v x * w x) • 1 := by
  have h2 : (2 : Matrix m m ℂ) = (2 : ℂ) • 1 := by rw [two_smul, one_add_one_eq_two]
  have hw : majoranaLin γ w * majoranaLin γ v
      = ∑ x, ∑ y, (v x * w y) • (γ y * γ x) := by
    rw [majoranaLin, majoranaLin, sum_mul_sum, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [smul_mul_smul_comm, mul_comm]
  have hv : majoranaLin γ v * majoranaLin γ w = ∑ x, ∑ y, (v x * w y) • (γ x * γ y) := by
    rw [majoranaLin, majoranaLin, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => smul_mul_smul_comm _ _ _ _
  rw [hv, hw, ← sum_add_distrib]
  simp only [← sum_add_distrib, ← smul_add, hγ.anticomm, smul_ite, smul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [mul_sum, sum_smul]
  exact sum_congr rfl fun x _ => by rw [h2, smul_smul, mul_comm]

theorem conjTranspose_majoranaLin [Fintype κ] (v : κ → ℂ) :
    (majoranaLin γ v)ᴴ = majoranaLin γ (star v) := by
  rw [majoranaLin, majoranaLin, conjTranspose_sum]
  exact sum_congr rfl fun x _ => by rw [conjTranspose_smul, (hγ.isHermitian x).eq, Pi.star_apply]

end IsCliffordFamily

section Pairs

variable (γ : κ → Matrix m m ℂ) (e : ι ⊕ ι ≃ κ) (τ : ι → ℝ)

/-- The quadratic term `B_j = i τ_j γ_(x_j) γ_(y_j)`. -/
def pairTerm (j : ι) : Matrix m m ℂ := (I * τ j) • (γ (e (.inl j)) * γ (e (.inr j)))

/-- `cosh θ + sinh θ B_j = exp (θ B_j)`. -/
noncomputable def pairFactor (θ : ℝ) (j : ι) : Matrix m m ℂ :=
  (Real.cosh θ : ℂ) • 1 + (Real.sinh θ : ℂ) • pairTerm γ e τ j

variable {γ e τ} [DecidableEq κ] (hγ : IsCliffordFamily γ) (hτ : ∀ j, τ j * τ j = 1)

include hγ

theorem commute_gen_pairTerm {x : κ} {j : ι} (hx : x ≠ e (.inl j)) (hy : x ≠ e (.inr j)) :
    Commute (γ x) (pairTerm γ e τ j) :=
  (hγ.commute_mul hx hy).smul_right _

theorem commute_pairTerm {j k : ι} (h : j ≠ k) :
    Commute (pairTerm γ e τ j) (pairTerm γ e τ k) := by
  refine Commute.smul_left ?_ _
  refine Commute.mul_left (commute_gen_pairTerm hγ ?_ ?_) (commute_gen_pairTerm hγ ?_ ?_) <;>
    simp [h]

theorem commute_pairFactor (θ θ' : ℝ) {j k : ι} (h : j ≠ k) :
    Commute (pairFactor γ e τ θ j) (pairFactor γ e τ θ' k) := by
  have hB := commute_pairTerm (e := e) (τ := τ) hγ h
  exact ((Commute.one_left _).smul_left _).add_left
    (((Commute.one_right _).smul_right _ |>.add_right (hB.smul_right _)).smul_left _)

/-- The first generator of a pair anticommutes with the term of the pair. -/
theorem gen_inl_mul_pairTerm (j : ι) :
    γ (e (.inl j)) * pairTerm γ e τ j = -(pairTerm γ e τ j * γ (e (.inl j))) := by
  have h : γ (e (.inr j)) * γ (e (.inl j)) = -(γ (e (.inl j)) * γ (e (.inr j))) :=
    hγ.mul_eq_neg (by simp)
  rw [pairTerm, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, Matrix.mul_assoc _ _ (γ _), h,
    Matrix.mul_neg, neg_neg]

theorem gen_inr_mul_pairTerm (j : ι) :
    γ (e (.inr j)) * pairTerm γ e τ j = -(pairTerm γ e τ j * γ (e (.inr j))) := by
  have h : γ (e (.inr j)) * γ (e (.inl j)) = -(γ (e (.inl j)) * γ (e (.inr j))) :=
    hγ.mul_eq_neg (by simp)
  rw [pairTerm, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← Matrix.mul_assoc, h,
    Matrix.neg_mul]

include hτ in
theorem pairTerm_mul_self (j : ι) : pairTerm γ e τ j * pairTerm γ e τ j = 1 := by
  have h : γ (e (.inl j)) * γ (e (.inr j)) * (γ (e (.inl j)) * γ (e (.inr j))) = -1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ (e (.inr j))),
      hγ.mul_eq_neg (x := e (.inr j)) (y := e (.inl j)) (by simp), Matrix.neg_mul,
      Matrix.mul_assoc, hγ.mul_self, Matrix.mul_one, Matrix.mul_neg, hγ.mul_self]
  have hc : I * (τ j : ℂ) * (I * τ j) = -1 := by
    have : (τ j : ℂ) * τ j = 1 := by exact_mod_cast hτ j
    linear_combination (τ j : ℂ) * τ j * I_mul_I - this
  rw [pairTerm, smul_mul_smul_comm, h, hc, neg_smul, one_smul, neg_neg]

include hτ in
theorem pairFactor_mul_pairFactor (θ θ' : ℝ) (j : ι) :
    pairFactor γ e τ θ j * pairFactor γ e τ θ' j = pairFactor γ e τ (θ + θ') j := by
  simp only [pairFactor, add_mul, mul_add, smul_mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    pairTerm_mul_self hγ hτ, Real.cosh_add, Real.sinh_add]
  push_cast
  module

theorem isHermitian_pairTerm (j : ι) : (pairTerm γ e τ j).IsHermitian := by
  have h : γ (e (.inr j)) * γ (e (.inl j)) = -(γ (e (.inl j)) * γ (e (.inr j))) :=
    hγ.mul_eq_neg (by simp)
  have hstar : star (I * (τ j : ℂ)) = -(I * τ j) := by simp
  rw [Matrix.IsHermitian, pairTerm, conjTranspose_smul, conjTranspose_mul,
    (hγ.isHermitian _).eq, (hγ.isHermitian _).eq, h, hstar, smul_neg, neg_smul, neg_neg]

theorem isHermitian_pairFactor (θ : ℝ) (j : ι) : (pairFactor γ e τ θ j).IsHermitian := by
  simp only [Matrix.IsHermitian, pairFactor, conjTranspose_add, conjTranspose_smul,
    conjTranspose_one, (isHermitian_pairTerm hγ j).eq, Complex.star_def, Complex.conj_ofReal]

include hτ in
/-- A single factor has determinant one. -/
theorem det_pairFactor (θ : ℝ) (j : ι) : (pairFactor γ e τ θ j).det = 1 := by
  have h0 : pairFactor γ e τ 0 j = 1 := by simp [pairFactor]
  set G := γ (e (.inl j)) with hG
  have hGG : G * G = 1 := hγ.mul_self _
  have hconj : G * pairFactor γ e τ (θ / 2) j * G = pairFactor γ e τ (-(θ / 2)) j := by
    have hB : G * pairTerm γ e τ j * G = -pairTerm γ e τ j := by
      rw [hG, gen_inl_mul_pairTerm hγ, Matrix.neg_mul, Matrix.mul_assoc, ← hG, hGG,
        Matrix.mul_one]
    simp only [pairFactor, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hGG, hB, Real.cosh_neg, Real.sinh_neg, smul_neg]
    push_cast
    rw [neg_smul]
  have hdet : (pairFactor γ e τ (-(θ / 2)) j).det = (pairFactor γ e τ (θ / 2) j).det := by
    rw [← hconj, det_mul, det_mul, mul_right_comm, ← det_mul G G, hGG, det_one, one_mul]
  have hsq : (pairFactor γ e τ (θ / 2) j).det * (pairFactor γ e τ (θ / 2) j).det = 1 := by
    nth_rewrite 2 [← hdet]
    rw [← det_mul, pairFactor_mul_pairFactor hγ hτ, add_neg_cancel, h0, det_one]
  rw [← add_halves θ, ← pairFactor_mul_pairFactor hγ hτ, det_mul, hsq]

variable [Fintype ι]

variable (γ e τ) in
/-- `pairExp θ = ∏_j (cosh θ + sinh θ B_j)`, the exponential of `θ ∑_j B_j`. -/
noncomputable def pairExp (θ : ℝ) : Matrix m m ℂ :=
  univ.noncommProd (pairFactor γ e τ θ) fun _ _ _ _ h => commute_pairFactor hγ θ θ h

theorem pairExp_zero : pairExp γ e τ hγ 0 = 1 := by
  have h : ∀ j : ι, pairFactor γ e τ 0 j = 1 := fun j => by simp [pairFactor]
  rw [pairExp]
  exact (noncommProd_eq_pow_card _ _ _ 1 fun j _ => h j).trans (one_pow _)

include hτ in
theorem pairExp_mul_pairExp (θ θ' : ℝ) :
    pairExp γ e τ hγ θ * pairExp γ e τ hγ θ' = pairExp γ e τ hγ (θ + θ') := by
  refine (noncommProd_mul_distrib (pairFactor γ e τ θ) (pairFactor γ e τ θ') _ _
    fun _ _ _ _ h => commute_pairFactor hγ θ' θ h).symm.trans ?_
  exact noncommProd_congr rfl (fun j _ => pairFactor_mul_pairFactor hγ hτ θ θ' j) _

theorem isHermitian_pairExp (θ : ℝ) : (pairExp γ e τ hγ θ).IsHermitian := by
  classical
  unfold pairExp
  generalize_proofs h
  revert h
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [Matrix.IsHermitian]
  | insert j s hj ih =>
    intro h
    have hcomm : Commute (pairFactor γ e τ θ j) (s.noncommProd (pairFactor γ e τ θ)
        fun _ _ _ _ h => commute_pairFactor hγ θ θ h) :=
      noncommProd_commute _ _ _ _ fun k hk =>
        commute_pairFactor hγ θ θ fun hjk => hj (hjk ▸ hk)
    rw [noncommProd_insert_of_notMem _ _ _ _ hj]
    rw [Matrix.IsHermitian, conjTranspose_mul, (isHermitian_pairFactor hγ θ j).eq, (ih _).eq]
    exact hcomm.symm.eq

include hτ in
theorem det_pairExp (θ : ℝ) : (pairExp γ e τ hγ θ).det = 1 := by
  refine noncommProd_induction univ (pairFactor γ e τ θ) _ (fun M => M.det = 1)
    (fun a b ha hb => ?_) det_one fun j _ => det_pairFactor hγ hτ θ j
  rw [det_mul, ha, hb, one_mul]

include hτ in
theorem isUnit_pairExp (θ : ℝ) : IsUnit (pairExp γ e τ hγ θ) := by
  rw [isUnit_iff_isUnit_det, det_pairExp hγ hτ]
  exact isUnit_one

/-- A matrix that commutes with every pair term commutes with `pairExp`. -/
theorem commute_pairExp {M : Matrix m m ℂ} (θ : ℝ)
    (h : ∀ j, Commute M (pairTerm γ e τ j)) : Commute M (pairExp γ e τ hγ θ) :=
  noncommProd_commute _ _ _ _ fun j _ =>
    ((Commute.one_right _).smul_right _).add_right ((h j).smul_right _)

/-- If every `B_j` acts as multiplication by a sign `m_j` on the vectors `Φ g`, then `pairExp θ`
acts on them as multiplication by `exp (θ ∑_j m_j)`. -/
theorem pairExp_mulVec {α : Type*} (Φ : (α → ℂ) → (m → ℂ)) (p : (α → ℂ) → Prop)
    (s : ι → α → ℝ) (hs : ∀ j a, s j a = 1 ∨ s j a = -1) (θ : ℝ)
    (hΦ : ∀ (c d : ℂ) (x y : α → ℂ), Φ (c • x + d • y) = c • Φ x + d • Φ y)
    (hp : ∀ j g, p g → p fun a => (Real.exp (θ * s j a) : ℂ) * g a)
    (hB : ∀ j g, p g → pairTerm γ e τ j *ᵥ Φ g = Φ fun a => (s j a : ℂ) * g a)
    {g : α → ℂ} (hg : p g) :
    pairExp γ e τ hγ θ *ᵥ Φ g = Φ fun a => (Real.exp (θ * ∑ j, s j a) : ℂ) * g a := by
  classical
  have hfac : ∀ j g, p g →
      pairFactor γ e τ θ j *ᵥ Φ g = Φ fun a => (Real.exp (θ * s j a) : ℂ) * g a := by
    intro j g hg
    have h : (fun a => (Real.exp (θ * s j a) : ℂ) * g a)
        = (Real.cosh θ : ℂ) • g + (Real.sinh θ : ℂ) • fun a => (s j a : ℂ) * g a := by
      funext a
      have hr : Real.exp (θ * s j a) = Real.cosh θ + Real.sinh θ * s j a := by
        rcases hs j a with h | h <;> rw [h]
        · rw [mul_one, mul_one, Real.cosh_add_sinh]
        · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]
      simp only [hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [h, hΦ, pairFactor, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hB j g hg]
  have key : ∀ t : Finset ι, ∀ g, p g →
      t.noncommProd (pairFactor γ e τ θ) (fun _ _ _ _ h => commute_pairFactor hγ θ θ h) *ᵥ Φ g
        = Φ fun a => (Real.exp (θ * ∑ j ∈ t, s j a) : ℂ) * g a := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
      intro g _
      have h1 : (∅ : Finset ι).noncommProd (pairFactor γ e τ θ)
          (fun _ _ _ _ h => commute_pairFactor hγ θ θ h) = 1 := Finset.noncommProd_empty _ _
      refine (congrArg (· *ᵥ Φ g) h1).trans ?_
      simp
    | cons j t hj ih =>
      intro g hg
      have h1 : (cons j t hj).noncommProd (pairFactor γ e τ θ)
            (fun _ _ _ _ h => commute_pairFactor hγ θ θ h)
          = t.noncommProd (pairFactor γ e τ θ) (fun _ _ _ _ h => commute_pairFactor hγ θ θ h)
            * pairFactor γ e τ θ j := Finset.noncommProd_cons' _ _ _ _ _
      refine (congrArg (· *ᵥ Φ g) h1).trans ?_
      rw [← mulVec_mulVec, hfac j g hg, ih _ (hp j g hg)]
      congr 1
      funext a
      rw [sum_cons, mul_add, Real.exp_add]
      push_cast
      ring
  exact key univ g hg

end Pairs

section Rotate

variable (e : ι ⊕ ι ≃ κ) (τ : ι → ℝ)

/-- The hyperbolic rotation by the angle `2θ` of the coefficients in every pair. -/
noncomputable def pairRotate (θ : ℝ) : (κ → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun v x := Sum.elim
    (fun j => Real.cosh (2 * θ) * v (e (.inl j))
      + I * τ j * Real.sinh (2 * θ) * v (e (.inr j)))
    (fun j => Real.cosh (2 * θ) * v (e (.inr j))
      - I * τ j * Real.sinh (2 * θ) * v (e (.inl j))) (e.symm x)
  map_add' v w := by
    funext x
    rcases h : e.symm x with j | j <;> simp [h] <;> ring
  map_smul' a v := by
    funext x
    rcases h : e.symm x with j | j <;> simp [h] <;> ring

theorem pairRotate_inl (θ : ℝ) (v : κ → ℂ) (j : ι) :
    pairRotate e τ θ v (e (.inl j)) = Real.cosh (2 * θ) * v (e (.inl j))
      + I * τ j * Real.sinh (2 * θ) * v (e (.inr j)) := by
  simp [pairRotate]

theorem pairRotate_inr (θ : ℝ) (v : κ → ℂ) (j : ι) :
    pairRotate e τ θ v (e (.inr j)) = Real.cosh (2 * θ) * v (e (.inr j))
      - I * τ j * Real.sinh (2 * θ) * v (e (.inl j)) := by
  simp [pairRotate]

variable {e τ} {γ : κ → Matrix m m ℂ} [DecidableEq κ] (hγ : IsCliffordFamily γ)
  (hτ : ∀ j, τ j * τ j = 1) [Fintype ι] [Fintype κ]

include hτ

omit hτ [Fintype κ] in
/-- Conjugation of one generator: only the factor of its pair acts. -/
private theorem pairExp_mul_gen [DecidableEq ι] (θ : ℝ) (k : ι) (G H : Matrix m m ℂ)
    (hH : ∀ j, j ≠ k → Commute H (pairTerm γ e τ j))
    (hk : pairFactor γ e τ θ k * G = H * pairFactor γ e τ θ k) :
    pairExp γ e τ hγ θ * G = H * pairExp γ e τ hγ θ := by
  set R := (univ.erase k).noncommProd (pairFactor γ e τ θ)
    fun _ _ _ _ h => commute_pairFactor hγ θ θ h with hR
  have hsplit : pairExp γ e τ hγ θ = R * pairFactor γ e τ θ k :=
    (noncommProd_erase_mul univ (mem_univ k) _ _).symm
  have hcomm : ∀ M : Matrix m m ℂ, (∀ j, j ≠ k → Commute M (pairTerm γ e τ j)) → Commute M R :=
    fun M hM => noncommProd_commute _ _ _ _ fun j hj =>
      ((Commute.one_right _).smul_right _).add_right
        ((hM j (ne_of_mem_erase hj)).smul_right _)
  rw [hsplit, Matrix.mul_assoc, hk, ← Matrix.mul_assoc, ← (hcomm H hH).eq, Matrix.mul_assoc]

/-- **Conjugation acts linearly on the generators**: `pairExp θ γ(v) = γ(R v) pairExp θ`. -/
theorem pairExp_mul_majoranaLin (θ : ℝ) (v : κ → ℂ) :
    pairExp γ e τ hγ θ * majoranaLin γ v
      = majoranaLin γ (pairRotate e τ θ v) * pairExp γ e τ hγ θ := by
  classical
  set E := pairExp γ e τ hγ θ with hE
  set c : ℂ := ((Real.cosh (2 * θ) : ℝ) : ℂ) with hc
  set s : ℂ := ((Real.sinh (2 * θ) : ℝ) : ℂ) with hs
  -- one factor moves the generator of its pair through itself
  have hfac : ∀ (k : ι) (G : Matrix m m ℂ),
      G * pairTerm γ e τ k = -(pairTerm γ e τ k * G) →
      pairFactor γ e τ θ k * G
        = (c • G - s • (G * pairTerm γ e τ k)) * pairFactor γ e τ θ k := by
    intro k G hG
    have h1 : pairFactor γ e τ θ k * G = G * pairFactor γ e τ (-θ) k := by
      simp only [pairFactor, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hG, Real.cosh_neg, Real.sinh_neg, smul_neg]
      push_cast
      rw [neg_smul, neg_neg]
    have h2 : c • G - s • (G * pairTerm γ e τ k) = G * pairFactor γ e τ (-(2 * θ)) k := by
      rw [pairFactor, Real.cosh_neg, Real.sinh_neg, mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, hc, hs, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
    have h3 : -(2 * θ) + θ = -θ := by ring
    rw [h1, h2, Matrix.mul_assoc, pairFactor_mul_pairFactor hγ hτ, h3]
  -- the two generators of a pair
  have hτc : ∀ k, I * (τ k : ℂ) * (I * τ k) = -1 := fun k => by
    have : (τ k : ℂ) * τ k = 1 := by exact_mod_cast hτ k
    linear_combination (τ k : ℂ) * τ k * I_mul_I - this
  have hxB : ∀ k, γ (e (.inl k)) * pairTerm γ e τ k = (I * τ k) • γ (e (.inr k)) := fun k => by
    rw [pairTerm, Matrix.mul_smul, ← Matrix.mul_assoc, hγ.mul_self, Matrix.one_mul]
  have hyB : ∀ k, γ (e (.inr k)) * pairTerm γ e τ k = -((I * τ k) • γ (e (.inl k))) := fun k => by
    have h : γ (e (.inr k)) * γ (e (.inl k)) = -(γ (e (.inl k)) * γ (e (.inr k))) :=
      hγ.mul_eq_neg (by simp)
    rw [pairTerm, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc,
      hγ.mul_self, Matrix.mul_one, smul_neg]
  have hcommx : ∀ k j, j ≠ k → Commute (γ (e (.inl k))) (pairTerm γ e τ j) := fun k j h =>
    commute_gen_pairTerm hγ (by simp [h.symm]) (by simp)
  have hcommy : ∀ k j, j ≠ k → Commute (γ (e (.inr k))) (pairTerm γ e τ j) := fun k j h =>
    commute_gen_pairTerm hγ (by simp) (by simp [h.symm])
  have hx : ∀ k, E * γ (e (.inl k))
      = (c • γ (e (.inl k)) - (s * (I * τ k)) • γ (e (.inr k))) * E := fun k => by
    refine pairExp_mul_gen hγ θ k _ _ (fun j h => ?_) ?_
    · exact ((hcommx k j h).smul_left _).sub_left ((hcommy k j h).smul_left _)
    · rw [hfac k _ (gen_inl_mul_pairTerm hγ k), hxB, smul_smul]
  have hy : ∀ k, E * γ (e (.inr k))
      = (c • γ (e (.inr k)) + (s * (I * τ k)) • γ (e (.inl k))) * E := fun k => by
    refine pairExp_mul_gen hγ θ k _ _ (fun j h => ?_) ?_
    · exact ((hcommy k j h).smul_left _).add_left ((hcommx k j h).smul_left _)
    · rw [hfac k _ (gen_inr_mul_pairTerm hγ k), hyB, smul_neg, sub_neg_eq_add, smul_smul]
  have hsum : ∀ w : κ → ℂ, majoranaLin γ w
      = ∑ k, (w (e (.inl k)) • γ (e (.inl k)) + w (e (.inr k)) • γ (e (.inr k))) := fun w => by
    rw [majoranaLin, ← e.sum_comp, Fintype.sum_sum_type, sum_add_distrib]
  rw [hsum, hsum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, hx, hy, pairRotate_inl, pairRotate_inr, ← hc,
    ← hs]
  simp only [← Matrix.smul_mul, ← add_mul]
  congr 1
  module

end Rotate

end PhysicsMath.Mathematics
