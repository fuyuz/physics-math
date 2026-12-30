module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.Fragmentation
public import PhysicsMath.Mathematics.MomentCascade
public import PhysicsMath.Mathematics.MomentEquations

/-!
# The solutions of a fragmentation

The moments of a solution of the equation of `Fragmentation.lean` obey `M' = A_m M`. Hence the
solution is unique. It is constructed in `FragmentationExistence.lean`. Pure analysis; nothing is
assumed about nature.

## Main definitions
- `Fragmentation.coefficient`, `Fragmentation.matrix`: the matrices of the moments
- `Fragmentation.IsSolution`: solutions of the equation

## Main results
- `Fragmentation.op_polynomial`: the operator of polynomials
- `Fragmentation.IsSolution.moments_eq`: the moments are `e^{τ A_m}` applied to the initial ones
- `Fragmentation.IsSolution.unique`: **uniqueness**
- `Fragmentation.IsSolution.mass_eq`: conservation of the total mass
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter Polynomial NormedSpace
open scoped Topology NNReal ENNReal

namespace Fragmentation

variable {σ J : Type*} (S : Fragmentation σ J) [Fintype J] [DecidableEq σ]

/-! ### The moments -/

/-- The change of the number of members of species `a` with weight `x ^ m` in the branching `j`. -/
def coefficient (m : ℕ) (j : J) (a : σ) (z : ℝ) : ℝ :=
  (if S.first j = a then z ^ (m + 1) else 0) + (if S.second j = a then (1 - z) ^ (m + 1) else 0)
    - if S.parent j = a then 1 else 0

/-- The matrix `A_m` of the moments `∫ y^m dq`. -/
noncomputable def matrix (m : ℕ) (a b : σ) : ℝ :=
  ∑ j, if S.parent j = b then ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z else 0

omit [Fintype J] in
/-- For monomials the change in a branching is a multiple of `y ^ m`. -/
private theorem split_monomial (m : ℕ) (a : σ) (j : J) (y z : ℝ) :
    S.split (fun c x => if c = a then x ^ m else 0) j y z = y ^ m * S.coefficient m j a z := by
  simp only [split, coefficient, mul_pow]
  split_ifs <;> ring

omit [Fintype J] in
/-- The integral of `rate · coefficient` converges. -/
theorem integrableOn_coefficient (m : ℕ) (j : J) (a : σ) :
    IntegrableOn (fun z => S.rate j z * S.coefficient m j a z) (Ioo 0 1) := by
  have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine (S.integrableOn_split (F := fun c x => if c = a then x ^ m else 0) (M := m + 1)
    (fun c => ?_) (fun c x hx y hy => ?_) (fun c => ?_) j (y := 1)
    (right_mem_Icc.2 zero_le_one)).congr_fun (fun z _ => ?_) measurableSet_Ioo
  · split_ifs <;> fun_prop
  · split_ifs
    · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := m)
        (f := fun x : ℝ => x ^ m) (fun x _ => (hasDerivAt_pow m x).hasDerivWithinAt)
        (fun x hx => by
          rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hx.1]
          exact mul_le_of_le_one_right h1 (pow_le_one₀ hx.1 hx.2)) hy hx
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg _))
    · rw [sub_self, abs_zero]
      positivity
  · split_ifs
    · rw [abs_pow, abs_zero]
      exact (pow_le_one₀ le_rfl zero_le_one).trans (le_add_of_nonneg_left h1)
    · rw [abs_zero]
      positivity
  · simp only [S.split_monomial, one_pow, one_mul]

/-- The operator of polynomials in terms of the matrices of the moments. -/
theorem op_polynomial [Fintype σ] (c : σ → ℕ → ℝ) (N : ℕ) (b : σ) {y : ℝ} :
    S.op (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) b y
      = ∑ a, ∑ m ∈ Finset.range N, c a m * S.matrix m a b * y ^ m := by
  have e : ∀ (j : J) (z : ℝ),
      S.rate j z * S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z
        = ∑ a, ∑ m ∈ Finset.range N, c a m * y ^ m * (S.rate j z * S.coefficient m j a z) := by
    intro j z
    have h : S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z
        = ∑ a, ∑ m ∈ Finset.range N,
          c a m * S.split (fun d x => if d = a then x ^ m else 0) j y z := by
      have h1 : ∀ (d : σ) (w : ℝ), ∑ a, ∑ m ∈ Finset.range N,
          c a m * (if d = a then w ^ m else 0) = ∑ m ∈ Finset.range N, c d m * w ^ m := by
        intro d w
        rw [Finset.sum_eq_single d (fun a _ h => by simp [Ne.symm h]) (by simp)]
        simp
      simp only [split, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_left_comm (c _ _) z, mul_left_comm (c _ _) (1 - z), ← Finset.mul_sum, h1]
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [S.split_monomial]
    ring
  have hi : ∀ (j : J) (a : σ) (m : ℕ), Integrable
      (fun z => c a m * y ^ m * (S.rate j z * S.coefficient m j a z))
      (volume.restrict (Ioo 0 1)) :=
    fun j a m => (S.integrableOn_coefficient m j a).const_mul _
  have h : ∀ j : J, (∫ z in Ioo (0 : ℝ) 1,
        S.rate j z * S.split (fun a x => ∑ m ∈ Finset.range N, c a m * x ^ m) j y z)
      = ∑ a, ∑ m ∈ Finset.range N,
        c a m * y ^ m * ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z := by
    intro j
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ => hi j a m]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun m _ => hi j a m]
    exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  have h2 : ∀ (a : σ) (m : ℕ), c a m * S.matrix m a b * y ^ m
      = ∑ j, if S.parent j = b then
        c a m * y ^ m * ∫ z in Ioo (0 : ℝ) 1, S.rate j z * S.coefficient m j a z else 0 := by
    intro a m
    rw [matrix, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp only [op, h, h2]
  symm
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-! ### Solutions -/

variable [Fintype σ]

/-- **A solution**: finite measures on `[0, 1]`, weighted with the fraction, that obey the balance
of gain and loss for all `C¹` test functions at the times `τ ≥ 0`. -/
structure IsSolution (q : ℝ → σ → Measure ℝ) : Prop where
  /-- The measures are finite. -/
  finite : ∀ τ a, IsFiniteMeasure (q τ a)
  /-- The fractions lie in `[0, 1]`. -/
  supported : ∀ τ a, ∀ᵐ x ∂q τ a, x ∈ Icc (0 : ℝ) 1
  /-- The balance of gain and loss. -/
  evolves : ∀ F : σ → ℝ → ℝ, (∀ a, ContDiffOn ℝ 1 (F a) (Icc 0 1)) → ∀ τ ∈ Ici (0 : ℝ),
    HasDerivWithinAt (fun τ => ∑ a, ∫ x, F a x ∂q τ a) (∑ a, ∫ x, S.op F a x ∂q τ a)
      (Ici 0) τ

variable {S} {q q' : ℝ → σ → Measure ℝ} {τ : ℝ}

/-- The moments of a solution obey `M' = A_m M`. -/
theorem IsSolution.hasDerivWithinAt_moments (h : S.IsSolution q) (m : ℕ) (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun τ => fun a => ∫ x, x ^ m ∂q τ a)
      (matrixOp (S.matrix m) fun a => ∫ x, x ^ m ∂q τ a) (Ici 0) τ := by
  refine hasDerivWithinAt_pi.2 fun a => ?_
  have h1 := h.evolves (fun c x => if c = a then x ^ m else 0)
    (fun c => by
      split_ifs
      exacts [(contDiff_id.pow m).contDiffOn, contDiffOn_const]) τ hτ
  have e1 : ∀ t, ∑ c, ∫ x, (if c = a then x ^ m else 0) ∂q t c = ∫ x, x ^ m ∂q t a := by
    intro t
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have e2 : ∀ (b : σ) (y : ℝ), S.op (fun c x => if c = a then x ^ m else 0) b y
      = S.matrix m a b * y ^ m := by
    intro b y
    rw [op, matrix, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [S.split_monomial, mul_left_comm (S.rate j _), integral_const_mul]
      ring
    · rw [zero_mul]
  simp only [e1, e2, integral_const_mul] at h1
  rwa [matrixOp_apply]

/-- **The moments of a solution** are `e^{τ A_m}` applied to those at the start. -/
theorem IsSolution.moments_eq (h : S.IsSolution q) (m : ℕ) (hτ : 0 ≤ τ) :
    (fun a => ∫ x, x ^ m ∂q τ a)
      = exp (τ • matrixOp (S.matrix m)) fun a => ∫ x, x ^ m ∂q 0 a :=
  eq_exp_smul_of_hasDerivWithinAt _ (f := fun τ => fun a => ∫ x, x ^ m ∂q τ a)
    (fun _ ht => h.hasDerivWithinAt_moments m ht) hτ

/-- **Uniqueness**: solutions with the same initial measures agree for all `τ ≥ 0`. -/
theorem IsSolution.unique (h : S.IsSolution q) (h' : S.IsSolution q') (h0 : q 0 = q' 0)
    (hτ : 0 ≤ τ) : q τ = q' τ := by
  funext a
  have := h.finite τ a
  have := h'.finite τ a
  refine measure_eq_of_moments_eq (h.supported τ a) (h'.supported τ a) fun m => ?_
  have e := (h.moments_eq m hτ).trans (h0 ▸ (h'.moments_eq m hτ).symm)
  exact congrFun e a

/-- **The total mass is conserved**: every branching conserves the sum of the fractions. -/
theorem IsSolution.mass_eq (h : S.IsSolution q) (hτ : 0 ≤ τ) :
    ∑ a, (q τ a).real univ = ∑ a, (q 0 a).real univ := by
  have e : ∀ (b : σ) (y : ℝ), S.op (fun _ _ => 1) b y = 0 := by
    intro b y
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∀ z : ℝ, S.split (fun _ _ => 1) j y z = 0 := fun z => by
      unfold split
      ring
    simp [this]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t => ∑ a, (q t a).real univ) 0 (Ici 0) t := by
    intro t ht
    have h1 := h.evolves (fun _ _ => 1) (fun _ => contDiffOn_const) t ht
    simpa [e] using h1
  have := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by rw [norm_zero]) self_mem_Ici hτ
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this

end Fragmentation

end PhysicsMath.Mathematics
