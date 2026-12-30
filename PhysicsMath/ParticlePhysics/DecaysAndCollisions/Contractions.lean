module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.VMinusA

/-!
# Contractions of gamma matrices, and chains of spinor products

The identities `γ^μ a̸ γ_μ = -2a̸` and its companions, for any matrices with the Clifford relations
of four dimensions of spacetime; the Dirac adjoint of a product; and the sums over the spins that
join products of spinors `ū Γ v` into one. Pure algebra; nothing is assumed about nature.

## Main definitions
- `gammaContract γ X = γ^μ X γ_μ`

## Main results
- `gammaContract_one`, `gammaContract_slash`, `gammaContract_two_slash`,
  `gammaContract_three_slash`
- `diracAdjoint_mul`, `diracAdjoint_add`, `diracAdjoint_smul`
- `conj_diracBar`, `sum_diracBar_mul_diracBar`, `sum_diracBar_self`
- `diracBar_slash_mul`, `diracBar_mul_slash`: `ū p̸ = M ū` and `p̸ v = M v` inside `ū Γ v`
- `diracBar_add`, `diracBar_sub`, `diracBar_smul`: linearity in the matrix

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.1, §5.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-! ### Contractions -/

/-- The contraction `γ^μ X γ_μ = ∑ η_μμ slash e_μ X slash e_μ`. -/
def gammaContract (γ : Fin 4 → Matrix m m ℂ) (X : Matrix m m ℂ) : Matrix m m ℂ :=
  ∑ μ, (metricSign μ : ℂ) • (slash γ (unitFour μ) * X * slash γ (unitFour μ))

omit [DecidableEq m] in
theorem gammaContract_add (X Y : Matrix m m ℂ) :
    gammaContract γ (X + Y) = gammaContract γ X + gammaContract γ Y := by
  simp only [gammaContract, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

omit [DecidableEq m] in
theorem gammaContract_smul (c : ℂ) (X : Matrix m m ℂ) :
    gammaContract γ (c • X) = c • gammaContract γ X := by
  simp only [gammaContract, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_comm c]

omit [Fintype m] [DecidableEq m] in
/-- `a̸ = a^μ slash e_μ`. -/
theorem slash_eq_sum_unitFour (a : FourVector) :
    slash γ a = ∑ μ, (a μ : ℂ) • slash γ (unitFour μ) := by
  have h : a = ∑ μ, a μ • unitFour μ := by
    funext ν
    simp [unitFour, Pi.single_apply]
  conv_lhs => rw [h]
  have := map_sum (slashLinear γ) (fun μ => a μ • unitFour μ) Finset.univ
  simp only [map_smul] at this
  simpa only [slashLinear, LinearMap.coe_mk, AddHom.coe_mk, Complex.coe_smul] using this

theorem minkowski_unitFour (a : FourVector) (μ : Fin 4) :
    minkowski a (unitFour μ) = metricSign μ * a μ := by
  rw [minkowski_eq_sum, Finset.sum_eq_single μ (fun ν _ hν => by
    rw [unitFour, Pi.single_eq_of_ne hν, mul_zero]) (by simp), unitFour, Pi.single_eq_same,
    mul_one]

private theorem ofReal_metricSign_mul_self (μ : Fin 4) :
    (metricSign μ : ℂ) * metricSign μ = 1 := by
  rw [← ofReal_mul, metricSign_mul_self μ, ofReal_one]

/-- `γ^μ γ_μ = 4`. -/
theorem gammaContract_one (h : IsClifford γ) : gammaContract γ 1 = (4 : ℂ) • 1 := by
  have h1 : ∀ μ, (metricSign μ : ℂ) • (slash γ (unitFour μ) * 1 * slash γ (unitFour μ))
      = 1 := by
    intro μ
    rw [Matrix.mul_one, h.slash_mul_self, minkowski_unitFour, unitFour, Pi.single_eq_same,
      mul_one, smul_smul, ofReal_metricSign_mul_self, one_smul]
  rw [gammaContract, Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]

/-- The recursion `γ^μ a̸ X γ_μ = 2 X a̸ - a̸ (γ^μ X γ_μ)`. -/
theorem gammaContract_slash_mul (h : IsClifford γ) (a : FourVector) (X : Matrix m m ℂ) :
    gammaContract γ (slash γ a * X)
      = (2 : ℂ) • (X * slash γ a) - slash γ a * gammaContract γ X := by
  have h1 : ∀ μ, (metricSign μ : ℂ) • (slash γ (unitFour μ) * (slash γ a * X)
        * slash γ (unitFour μ))
      = (2 : ℂ) • ((a μ : ℂ) • (X * slash γ (unitFour μ)))
        - slash γ a * ((metricSign μ : ℂ) • (slash γ (unitFour μ) * X
          * slash γ (unitFour μ))) := by
    intro μ
    have hs : slash γ (unitFour μ) * slash γ a
        = ((2 * (metricSign μ * a μ) : ℝ) : ℂ) • 1 - slash γ a * slash γ (unitFour μ) := by
      rw [← minkowski_unitFour, minkowski_comm]
      exact eq_sub_of_add_eq (h.slash_mul_slash_add _ _)
    rw [← Matrix.mul_assoc (slash γ (unitFour μ)), hs, Matrix.sub_mul, Matrix.sub_mul,
      smul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul, Matrix.mul_smul]
    congr 1
    · rw [smul_smul]
      congr 1
      push_cast
      linear_combination (2 * (a μ : ℂ)) * ofReal_metricSign_mul_self μ
    · simp only [Matrix.mul_assoc]
  rw [gammaContract, Finset.sum_congr rfl fun μ _ => h1 μ, Finset.sum_sub_distrib,
    ← Finset.smul_sum, ← Matrix.mul_sum, gammaContract]
  congr 2
  conv_rhs => rw [slash_eq_sum_unitFour a, Matrix.mul_sum]
  simp only [Matrix.mul_smul]

/-- **`γ^μ a̸ γ_μ = -2a̸`.** -/
theorem gammaContract_slash (h : IsClifford γ) (a : FourVector) :
    gammaContract γ (slash γ a) = (-2 : ℂ) • slash γ a := by
  have h1 := gammaContract_slash_mul h a 1
  rw [Matrix.mul_one, gammaContract_one h, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
  rw [h1]
  module

/-- **`γ^μ a̸ b̸ γ_μ = 4 a·b`.** -/
theorem gammaContract_two_slash (h : IsClifford γ) (a b : FourVector) :
    gammaContract γ (slash γ a * slash γ b) = ((4 * minkowski a b : ℝ) : ℂ) • 1 := by
  rw [gammaContract_slash_mul h, gammaContract_slash h, Matrix.mul_smul, neg_smul, sub_neg_eq_add,
    ← smul_add, add_comm, h.slash_mul_slash_add, smul_smul]
  congr 1
  push_cast
  ring

/-- **`γ^μ a̸ b̸ c̸ γ_μ = -2 c̸ b̸ a̸`.** -/
theorem gammaContract_three_slash (h : IsClifford γ) (a b c : FourVector) :
    gammaContract γ (slash γ a * slash γ b * slash γ c)
      = (-2 : ℂ) • (slash γ c * slash γ b * slash γ a) := by
  have hs : slash γ c * slash γ b
      = ((2 * minkowski b c : ℝ) : ℂ) • 1 - slash γ b * slash γ c :=
    eq_sub_of_add_eq (by rw [minkowski_comm]; exact h.slash_mul_slash_add c b)
  rw [Matrix.mul_assoc, gammaContract_slash_mul h, gammaContract_two_slash h, Matrix.mul_smul,
    Matrix.mul_one, hs, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  push_cast
  module

/-! ### The Dirac adjoint -/

omit [DecidableEq m] in
theorem diracAdjoint_add (A B : Matrix m m ℂ) :
    diracAdjoint γ (A + B) = diracAdjoint γ A + diracAdjoint γ B := by
  simp only [diracAdjoint, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq m] in
theorem diracAdjoint_smul (c : ℝ) (A : Matrix m m ℂ) :
    diracAdjoint γ ((c : ℂ) • A) = (c : ℂ) • diracAdjoint γ A := by
  rw [diracAdjoint, diracAdjoint, conjTranspose_smul, Complex.star_def, conj_ofReal,
    Matrix.mul_smul, Matrix.smul_mul]

theorem diracAdjoint_one (h : IsClifford γ) : diracAdjoint γ 1 = 1 := by
  rw [diracAdjoint, conjTranspose_one, Matrix.mul_one, h.gamma_zero_mul_self]

theorem diracAdjoint_mul (h : IsClifford γ) (A B : Matrix m m ℂ) :
    diracAdjoint γ (A * B) = diracAdjoint γ B * diracAdjoint γ A := by
  simp only [diracAdjoint, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (γ 0) (γ 0), h.gamma_zero_mul_self, Matrix.one_mul]

/-! ### Products of spinors -/

/-- `(ū Γ v)* = v̄ (γ⁰Γ†γ⁰) u`. -/
theorem conj_diracBar (h : IsGammaFamily γ) (u v : m → ℂ) (Γ : Matrix m m ℂ) :
    conj (diracBar γ u Γ v) = diracBar γ v (diracAdjoint γ Γ) u := by
  have e : γ 0 * diracAdjoint γ Γ = Γᴴ * γ 0 := by
    rw [diracAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.gamma_zero_mul_self,
      Matrix.one_mul]
  rw [starRingEnd_apply, diracBar, diracBar, star_dotProduct, star_star, star_mulVec,
    conjTranspose_mul, h.conjTranspose_gamma_zero, e, dotProduct_mulVec]

omit [DecidableEq m] in
/-- **The sum over the spins joins two products**: `∑_s (ū A u_s)(ū_s B v) = ū A (∑ u ū) B v`. -/
theorem sum_diracBar_mul_diracBar (a b : m → ℂ) (u : Fin 2 → m → ℂ)
    (A B : Matrix m m ℂ) :
    ∑ s, diracBar γ a A (u s) * diracBar γ (u s) B b
      = diracBar γ a (A * spinSum γ u * B) b := by
  have key : ∀ w : m → ℂ, diracBar γ a A w * diracBar γ w B b
      = diracBar γ a (A * (vecMulVec w (star w) * γ 0) * B) b := by
    intro w
    have h1 : γ 0 * (A * (vecMulVec w (star w) * γ 0) * B)
        = vecMulVec ((γ 0 * A) *ᵥ w) (star w ᵥ* (γ 0 * B)) := by
      rw [vecMulVec_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_mulVec, ← vecMul_vecMul,
        mul_vecMulVec]
    rw [diracBar, diracBar, diracBar, h1, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
      ← dotProduct_mulVec]
  simp only [key, spinSum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [diracBar, Matrix.mul_sum, sum_mulVec, dotProduct_sum]

omit [DecidableEq m] in
/-- `∑_s ū_s A u_s = tr (A ∑ u ū)`. -/
theorem sum_diracBar_self (u : Fin 2 → m → ℂ) (A : Matrix m m ℂ) :
    ∑ s, diracBar γ (u s) A (u s) = (A * spinSum γ u).trace := by
  have key : ∀ w : m → ℂ, diracBar γ w A w = (A * (vecMulVec w (star w) * γ 0)).trace := by
    intro w
    rw [trace_mul_comm, Matrix.mul_assoc, vecMulVec_mul, trace_vecMulVec, diracBar,
      dotProduct_comm w, ← dotProduct_mulVec, dotProduct_comm]
  simp only [key, spinSum, Matrix.mul_sum, trace_sum]

/-- **`ū p̸ = M ū`** for a solution `u` of `(p̸ - M) u = 0`. -/
theorem diracBar_slash_mul (h : IsGammaFamily γ) {p : FourVector} {M : ℝ} {u : m → ℂ}
    (hu : slash γ p *ᵥ u = (M : ℂ) • u) (X : Matrix m m ℂ) (v : m → ℂ) :
    diracBar γ u (slash γ p * X) v = M * diracBar γ u X v := by
  have h1 : γ 0 * slash γ p = (slash γ p)ᴴ * γ 0 := by
    rw [conjTranspose_slash h, Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.mul_one]
  have h2 : star u ᵥ* (slash γ p)ᴴ = (M : ℂ) • star u := by
    rw [← star_mulVec, hu, star_smul, Complex.star_def, conj_ofReal]
  rw [diracBar, diracBar, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec, h2, smul_dotProduct, smul_eq_mul]

omit [DecidableEq m] in
theorem diracBar_add (u v : m → ℂ) (X Y : Matrix m m ℂ) :
    diracBar γ u (X + Y) v = diracBar γ u X v + diracBar γ u Y v := by
  rw [diracBar, diracBar, diracBar, Matrix.mul_add, add_mulVec, dotProduct_add]

omit [DecidableEq m] in
theorem diracBar_sub (u v : m → ℂ) (X Y : Matrix m m ℂ) :
    diracBar γ u (X - Y) v = diracBar γ u X v - diracBar γ u Y v := by
  rw [diracBar, diracBar, diracBar, Matrix.mul_sub, sub_mulVec, dotProduct_sub]

omit [DecidableEq m] in
theorem diracBar_smul (u v : m → ℂ) (c : ℂ) (X : Matrix m m ℂ) :
    diracBar γ u (c • X) v = c * diracBar γ u X v := by
  rw [diracBar, diracBar, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq m] in
/-- `ū X p̸ v = M ū X v` for a solution `v` of `(p̸ - M) v = 0`. -/
theorem diracBar_mul_slash {p : FourVector} {M : ℝ} {v : m → ℂ}
    (hv : slash γ p *ᵥ v = (M : ℂ) • v) (u : m → ℂ) (X : Matrix m m ℂ) :
    diracBar γ u (X * slash γ p) v = M * diracBar γ u X v := by
  rw [diracBar, diracBar, ← Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
