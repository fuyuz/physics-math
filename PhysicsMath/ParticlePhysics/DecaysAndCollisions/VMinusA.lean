module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.SpinSums
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Traces

/-!
# The vertex `γ^μ (1 - γ⁵)`

The Dirac adjoints of the matrices that occur in the amplitudes of this theory: the vertex of a
vector current, `γ^μ`, and that of the `V - A` current, `a̸ (1 - γ⁵)`. Pure algebra; nothing is
assumed about nature.

## Main results
- `diracAdjoint_slash_chiral`: `γ⁰ (a̸(1-γ⁵))† γ⁰ = a̸(1-γ⁵)`
- `diracAdjoint_gamma_chiral`, `diracAdjoint_gamma`: the same for `γ^μ(1-γ⁵)` and `γ^μ`

## References
- R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, Phys. Rev. **109**, 193 (1958)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- `γ⁰ a̸† γ⁰ = a̸`. -/
theorem diracAdjoint_slash (h : IsGammaFamily γ) (a : FourVector) :
    diracAdjoint γ (slash γ a) = slash γ a := by
  rw [diracAdjoint, conjTranspose_slash h]
  simp only [Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.one_mul]

/-- `γ⁰ γ^μ† γ⁰ = γ^μ`. -/
theorem diracAdjoint_gamma (h : IsGammaFamily γ) (μ : Fin 4) :
    diracAdjoint γ (γ μ) = γ μ := by
  have h1 := h.conjTranspose_zero_mul μ
  rw [conjTranspose_mul, h.conjTranspose_gamma_zero] at h1
  rw [diracAdjoint, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h.gamma_zero_mul_self,
    Matrix.one_mul]

/-- **The `V - A` vertex is its own Dirac adjoint.** -/
theorem diracAdjoint_slash_chiral (h : IsGammaFamily γ) (a : FourVector) :
    diracAdjoint γ (slash γ a * (1 - gamma5 γ)) = slash γ a * (1 - gamma5 γ) := by
  have h0 : γ 0 * gamma5 γ = -(gamma5 γ * γ 0) := h.gamma_mul_gamma5 0
  have h1 : γ 0 * (1 - gamma5 γ) = (1 + gamma5 γ) * γ 0 := by
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, h0, sub_neg_eq_add]
  have h2 : (1 + gamma5 γ) * slash γ a = slash γ a * (1 - gamma5 γ) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      h.toIsClifford.slash_mul_gamma5, sub_neg_eq_add]
  have h3 := diracAdjoint_slash h a
  rw [diracAdjoint] at h3 ⊢
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, h.conjTranspose_gamma5,
    ← Matrix.mul_assoc, h1, Matrix.mul_assoc (1 + gamma5 γ), Matrix.mul_assoc (1 + gamma5 γ),
    h3, h2]

/-- `γ^μ (1 - γ⁵)` is its own Dirac adjoint. -/
theorem diracAdjoint_gamma_chiral (h : IsGammaFamily γ) (μ : Fin 4) :
    diracAdjoint γ (γ μ * (1 - gamma5 γ)) = γ μ * (1 - gamma5 γ) := by
  have hs : ∀ (c : ℝ) (X : Matrix m m ℂ),
      diracAdjoint γ ((c : ℂ) • X) = (c : ℂ) • diracAdjoint γ X := by
    intro c X
    rw [diracAdjoint, diracAdjoint, conjTranspose_smul, Complex.star_def, conj_ofReal,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [gamma_eq_smul_slash (γ := γ) μ, Matrix.smul_mul, hs, diracAdjoint_slash_chiral h]

/-- **A product of two currents** `∑_α η_αα (ū₁ γ^α V u₂)(ū₃ γ^α W u₄)` with vertices that are
their own Dirac adjoints, squared and summed over all four spins: the two traces can be written
with the slashed unit vectors, whose index signs cancel. -/
theorem sum_normSq_current_mul_current_unitFour (h : IsGammaFamily γ)
    (u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ) {V W : Matrix m m ℂ}
    (hV : ∀ β, diracAdjoint γ (γ β * V) = γ β * V)
    (hW : ∀ β, diracAdjoint γ (γ β * W) = γ β * W) :
    ((∑ a, ∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ) * diracBar γ (u₁ a) (γ α * V) (u₂ b)
        * diracBar γ (u₃ c) (γ α * W) (u₄ d)) : ℝ) : ℂ)
      = ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (slash γ (unitFour α) * V * spinSum γ u₂ * (slash γ (unitFour β) * V)
            * spinSum γ u₁).trace
        * (slash γ (unitFour α) * W * spinSum γ u₄ * (slash γ (unitFour β) * W)
            * spinSum γ u₃).trace := by
  rw [sum_normSq_current_mul_current h]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have hg : ∀ μ : Fin 4, γ μ = (metricSign μ : ℂ) • slash γ (unitFour μ) := fun μ => by
    rw [gamma_eq_smul_slash (γ := γ) μ, unitFour]
  have hab : ((metricSign α * metricSign β : ℝ) : ℂ)
      * ((metricSign α * metricSign β : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mul_mul_mul_comm, metricSign_mul_self, metricSign_mul_self, one_mul,
      ofReal_one]
  rw [hV, hW, hg α, hg β]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul] at hab ⊢
  linear_combination ((metricSign α : ℂ) * metricSign β
    * (slash γ (unitFour α) * V * spinSum γ u₂ * (slash γ (unitFour β) * V) * spinSum γ u₁).trace
    * (slash γ (unitFour α) * W * spinSum γ u₄ * (slash γ (unitFour β) * W)
        * spinSum γ u₃).trace) * hab

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
