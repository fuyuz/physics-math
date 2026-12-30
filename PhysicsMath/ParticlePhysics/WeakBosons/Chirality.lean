module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions

/-!
# Traces and sums over the spins for chiral vertices

The vertex `c_L P_L + c_R P_R` with `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`, between the spinors of
two particles. Pure algebra of the gamma matrices; nothing is assumed about nature.

## Main definitions
- `chiralVertex γ c_L c_R`

## Main results
- `trace_antichiral`: the trace of two currents with `1 + γ⁵`
- `trace_chiral_antichiral`, `trace_antichiral_chiral`: the mixed traces vanish
- `sum_normSq_chiralVertex`: `∑ |ū x̸ (c_L P_L + c_R P_R) v|²` for particles without mass

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The vertex `c_L P_L + c_R P_R` with the couplings of the two chiralities. -/
noncomputable def chiralVertex (γ : Fin 4 → Matrix n n ℂ) (cL cR : ℝ) : Matrix n n ℂ :=
  ((cL / 2 : ℝ) : ℂ) • (1 - gamma5 γ) + ((cR / 2 : ℝ) : ℂ) • (1 + gamma5 γ)

/-- `x̸ (1 + γ⁵)` is its own Dirac adjoint. -/
theorem diracAdjoint_slash_antichiral (h : IsGammaFamily γ) (x : FourVector) :
    diracAdjoint γ (slash γ x * (1 + gamma5 γ)) = slash γ x * (1 + gamma5 γ) := by
  have e : slash γ x * (1 + gamma5 γ)
      = ((2 : ℝ) : ℂ) • slash γ x + ((-1 : ℝ) : ℂ) • (slash γ x * (1 - gamma5 γ)) := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ofReal_neg, ofReal_one,
      show ((2 : ℝ) : ℂ) = 2 from rfl]
    module
  rw [e, diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul, diracAdjoint_slash h,
    diracAdjoint_slash_chiral h]

/-- **Two currents with `1 + γ⁵`** and particles without mass: the trace is that of two currents
with `1 - γ⁵`, with the momenta exchanged. -/
theorem trace_antichiral (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (a b p k : FourVector) :
    (slash γ a * (1 + gamma5 γ) * slash γ p * (slash γ b * (1 + gamma5 γ)) * slash γ k).trace
      = (slash γ a * (1 - gamma5 γ) * (slash γ k + (0 : ℂ) • 1) * (slash γ b * (1 - gamma5 γ))
        * (slash γ p + (0 : ℂ) • 1)).trace := by
  set G := gamma5 γ with hG
  have hsw : ∀ x, slash γ x * G = -(G * slash γ x) := h.slash_mul_gamma5
  have hPS : (1 + G) * slash γ p = slash γ p * (1 - G) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsw, sub_neg_eq_add]
  have hQS : (1 - G) * slash γ b = slash γ b * (1 + G) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsw, sub_eq_add_neg]
  have hPK : (1 + G) * slash γ k = slash γ k * (1 - G) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsw, sub_neg_eq_add]
  have hsq : (1 + G) * (1 + G) = (2 : ℂ) • (1 + G) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h.gamma5_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  have h1 : slash γ a * (1 + G) * slash γ p * (slash γ b * (1 + G)) * slash γ k
      = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * slash γ k * (1 - G)) := by
    have e1 : slash γ a * (1 + G) * slash γ p * (slash γ b * (1 + G))
        = slash γ a * slash γ p * ((1 - G) * slash γ b) * (1 + G) := by
      rw [Matrix.mul_assoc (slash γ a) (1 + G), hPS]
      simp only [Matrix.mul_assoc]
    have e3 : slash γ a * slash γ p * (slash γ b * (1 + G)) * (1 + G)
        = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * (1 + G)) := by
      rw [Matrix.mul_assoc (slash γ a * slash γ p), Matrix.mul_assoc (slash γ b), hsq,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (slash γ a * slash γ p)]
    rw [e1, hQS, e3, Matrix.smul_mul, Matrix.mul_assoc (slash γ a * slash γ p * slash γ b), hPK,
      ← Matrix.mul_assoc]
  have htr : ∀ X : Matrix n n ℂ, (X * (1 - G)).trace = X.trace - (G * X).trace := fun X => by
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, trace_mul_comm X G]
  rw [h1, trace_smul, htr, trace_four_slash h hcard, trace_gamma5_four_slash h hcard,
    trace_chiral_current h hcard]
  have hdet : fourDet a k b p = -fourDet a p b k := by
    simp [fourDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [hdet, smul_eq_mul, minkowski_comm k p, minkowski_comm b p, minkowski_comm k b]
  push_cast
  ring

/-- `x̸ (1 - γ⁵) k̸ y̸ (1 + γ⁵) = 0`: the two chiralities do not interfere if the particle of
momentum `k` has no mass. -/
theorem trace_chiral_antichiral (h : IsClifford γ) (x y k p : FourVector) :
    (slash γ x * (1 - gamma5 γ) * slash γ k * (slash γ y * (1 + gamma5 γ)) * slash γ p).trace
      = 0 := by
  have h1 : (1 - gamma5 γ) * slash γ k = slash γ k * (1 + gamma5 γ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h.slash_mul_gamma5,
      sub_eq_add_neg]
  have h2 : (1 + gamma5 γ) * slash γ y = slash γ y * (1 - gamma5 γ) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h.slash_mul_gamma5,
      sub_neg_eq_add]
  have h3 : (1 - gamma5 γ) * (1 + gamma5 γ) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h.gamma5_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have h0 : slash γ x * (1 - gamma5 γ) * slash γ k * (slash γ y * (1 + gamma5 γ)) = 0 := by
    rw [Matrix.mul_assoc (slash γ x), h1, ← Matrix.mul_assoc (slash γ x),
      Matrix.mul_assoc (slash γ x * slash γ k), ← Matrix.mul_assoc (1 + gamma5 γ), h2,
      Matrix.mul_assoc (slash γ y), h3, Matrix.mul_zero, Matrix.mul_zero]
  rw [h0, Matrix.zero_mul, trace_zero]

/-- The same with the chiralities exchanged. -/
theorem trace_antichiral_chiral (h : IsClifford γ) (x y k p : FourVector) :
    (slash γ x * (1 + gamma5 γ) * slash γ k * (slash γ y * (1 - gamma5 γ)) * slash γ p).trace
      = 0 := by
  have h1 : (1 + gamma5 γ) * slash γ k = slash γ k * (1 - gamma5 γ) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, h.slash_mul_gamma5,
      sub_neg_eq_add]
  have h2 : (1 - gamma5 γ) * slash γ y = slash γ y * (1 + gamma5 γ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h.slash_mul_gamma5,
      sub_eq_add_neg]
  have h3 : (1 + gamma5 γ) * (1 - gamma5 γ) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, h.gamma5_mul_self]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have h0 : slash γ x * (1 + gamma5 γ) * slash γ k * (slash γ y * (1 - gamma5 γ)) = 0 := by
    rw [Matrix.mul_assoc (slash γ x), h1, ← Matrix.mul_assoc (slash γ x),
      Matrix.mul_assoc (slash γ x * slash γ k), ← Matrix.mul_assoc (1 - gamma5 γ), h2,
      Matrix.mul_assoc (slash γ y), h3, Matrix.mul_zero, Matrix.mul_zero]
  rw [h0, Matrix.zero_mul, trace_zero]

/-- The trace of `x̸(1-γ⁵) (b̸ + M') x̸(1-γ⁵) (a̸ + M)`; the masses drop out. -/
theorem trace_chiral_square (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (x a b : FourVector) (M M' : ℂ) :
    (slash γ x * (1 - gamma5 γ) * (slash γ b + M' • 1) * (slash γ x * (1 - gamma5 γ))
        * (slash γ a + M • 1)).trace
      = ((8 * (2 * (minkowski x a * minkowski x b) - minkowski x x * minkowski a b) : ℝ) : ℂ) := by
  have hdet : fourDet x b x a = 0 := det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
  rw [trace_chiral_current h hcard, hdet, ofReal_zero, mul_zero, add_zero, minkowski_comm b a, minkowski_comm b x]
  congr 1
  ring

/-- **The square of a left handed current** summed over both spins, for any masses:
`∑ |ū x̸ (1 - γ⁵) v|² = 8 (2 (x·a)(x·b) - (x·x)(a·b))`, where `a`, `b` are the momenta in the sums
over the spins of `u` and `v`. -/
theorem sum_normSq_leftCurrent (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (x a b : FourVector) (M M' : ℂ) {u v : Fin 2 → n → ℂ}
    (hu : spinSum γ u = slash γ a + M • 1) (hv : spinSum γ v = slash γ b + M' • 1) :
    ∑ s, ∑ t, normSq (diracBar γ (u s) (slash γ x * (1 - gamma5 γ)) (v t))
      = 8 * (2 * (minkowski x a * minkowski x b) - minkowski x x * minkowski a b) := by
  apply ofReal_injective
  simp only [ofReal_sum, ← mul_conj]
  rw [sum_diracBar_mul_star h, diracAdjoint_slash_chiral h, hu, hv,
    trace_chiral_square h.toIsClifford hcard]

/-- **The sum over the spins for particles without mass**:
`∑ |ū x̸ (c_L P_L + c_R P_R) v|² = 2 (c_L² + c_R²) (2 (x·a)(x·b) - (x·x)(a·b))`. -/
theorem sum_normSq_chiralVertex (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (cL cR : ℝ)
    (x a b : FourVector) {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ a)
    (hv : spinSum γ v = slash γ b) :
    ∑ s, ∑ t, normSq (diracBar γ (u s) (slash γ x * chiralVertex γ cL cR) (v t))
      = 2 * (cL ^ 2 + cR ^ 2)
        * (2 * (minkowski x a * minkowski x b) - minkowski x x * minkowski a b) := by
  set L := slash γ x * (1 - gamma5 γ) with hL
  set R := slash γ x * (1 + gamma5 γ) with hR
  have hu' : spinSum γ u = slash γ a + (0 : ℂ) • 1 := by rw [hu, zero_smul, add_zero]
  have hv' : spinSum γ v = slash γ b + (0 : ℂ) • 1 := by rw [hv, zero_smul, add_zero]
  have hΓ : slash γ x * chiralVertex γ cL cR
      = ((cL / 2 : ℝ) : ℂ) • L + ((cR / 2 : ℝ) : ℂ) • R := by
    rw [chiralVertex, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hadj : diracAdjoint γ (slash γ x * chiralVertex γ cL cR)
      = slash γ x * chiralVertex γ cL cR := by
    rw [hΓ, diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul, hL, hR,
      diracAdjoint_slash_chiral h, diracAdjoint_slash_antichiral h]
  apply ofReal_injective
  simp only [ofReal_sum, ← mul_conj]
  rw [sum_diracBar_mul_star h, hadj, hu, hv, hΓ]
  have hLL : (L * slash γ b * L * slash γ a).trace
      = ((8 * (2 * (minkowski x a * minkowski x b) - minkowski x x * minkowski a b) : ℝ) : ℂ) := by
    have := trace_chiral_square h.toIsClifford hcard x a b 0 0
    simpa only [zero_smul, add_zero] using this
  have hRR : (R * slash γ b * R * slash γ a).trace
      = ((8 * (2 * (minkowski x a * minkowski x b) - minkowski x x * minkowski a b) : ℝ) : ℂ) := by
    rw [hR, trace_antichiral h.toIsClifford hcard,
      trace_chiral_square h.toIsClifford hcard, minkowski_comm b a,
      mul_comm (minkowski x b)]
  have hLR : (L * slash γ b * R * slash γ a).trace = 0 :=
    trace_chiral_antichiral h.toIsClifford _ _ _ _
  have hRL : (R * slash γ b * L * slash γ a).trace = 0 :=
    trace_antichiral_chiral h.toIsClifford _ _ _ _
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
    trace_smul, smul_eq_mul, hLL, hRR, hLR, hRL]
  push_cast
  ring

end PhysicsMath.ParticlePhysics.WeakBosons
