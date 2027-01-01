module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import PhysicsMath.StatisticalMechanics.HeatConduction.BathsAtEnds

/-!
# The exact second moments of a harmonic chain between two baths: the formulas

The formulas of Rieder, Lebowitz and Lieb for a harmonic chain of `N` particles between two
baths, without reversals of velocities. Let `cosh α = 1 + k/(2γ²)`, `α > 0`,
`φⱼ = sinh((N-j)α) / (γ sinh(Nα))`, `T̄ = (T_L + T_R)/2` and `Δ = T_L - T_R`. Then
`⟨qᵢpⱼ⟩ = (Δ/2) φ_{j-i}` for `i < j` and antisymmetric, and
`⟨pᵢpⱼ⟩ = T̄ δᵢⱼ + (Δ/2) (δᵢ₁δⱼ₁ - δᵢ_N δⱼ_N - (k/γ) φ_{i+j-1})`.
That these formulas solve the equations of the second moments is proved in `ExactSolution.lean`.

## Physical assumptions
As in `Basic.lean`, with `λ = 0`.

## Main definitions
- `BathsAtEnds.decay` (`α`), `BathsAtEnds.profile` (`φ`), `BathsAtEnds.exactMoments`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
-/

@[expose] public section

open Matrix

namespace PhysicsMath.StatisticalMechanics.HeatConduction

namespace BathsAtEnds

variable (P : BathsAtEnds) (N : ℕ)

/-- The rate `α` of decay: `cosh α = 1 + k/(2γ²)`. -/
noncomputable def decay : ℝ := Real.arcosh (1 + P.stiffness / (2 * P.friction ^ 2))

theorem cosh_decay : Real.cosh P.decay = 1 + P.stiffness / (2 * P.friction ^ 2) :=
  Real.cosh_arcosh (le_add_of_nonneg_right
    (div_nonneg P.stiffness_pos.le (mul_nonneg zero_le_two (sq_nonneg _))))

theorem decay_pos : 0 < P.decay :=
  Real.arcosh_pos (lt_add_of_pos_right 1
    (div_pos P.stiffness_pos (mul_pos zero_lt_two (pow_pos P.friction_pos 2))))

/-- `φⱼ = sinh((N-j)α) / (γ sinh(Nα))`. -/
noncomputable def profile (j : ℤ) : ℝ :=
  Real.sinh (((N : ℝ) - j) * P.decay) / (P.friction * Real.sinh (N * P.decay))

variable {P N}

theorem sinh_mul_decay_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh (x * P.decay) :=
  Real.sinh_pos_iff.2 (mul_pos hx P.decay_pos)

theorem profile_zero (hN : 1 ≤ N) : P.profile N 0 = 1 / P.friction := by
  have h : 0 < Real.sinh (N * P.decay) := sinh_mul_decay_pos (by exact_mod_cast hN)
  have hγ := P.friction_pos.ne'
  rw [profile, Int.cast_zero, sub_zero]
  field_simp

@[simp] theorem profile_length : P.profile N N = 0 := by simp [profile]

theorem profile_length_add (m : ℤ) : P.profile N (N + m) = -P.profile N (N - m) := by
  rw [profile, profile, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    show ((N : ℝ) - (N + m)) * P.decay = -((m : ℝ) * P.decay) by ring, Real.sinh_neg, neg_div]
  congr 3
  ring_nf

/-- The recurrence `φ_{j+1} + φ_{j-1} = (2 + k/γ²) φⱼ`. -/
theorem profile_add (j : ℤ) : P.profile N (j + 1) + P.profile N (j - 1)
    = (2 + P.stiffness / P.friction ^ 2) * P.profile N j := by
  have hc : 2 + P.stiffness / P.friction ^ 2 = 2 * Real.cosh P.decay := by
    rw [P.cosh_decay]
    ring
  rw [hc, profile, profile, profile, Int.cast_add, Int.cast_sub, Int.cast_one,
    show ((N : ℝ) - (j + 1)) * P.decay = ((N : ℝ) - j) * P.decay - P.decay by ring,
    show ((N : ℝ) - (j - 1)) * P.decay = ((N : ℝ) - j) * P.decay + P.decay by ring,
    Real.sinh_add, Real.sinh_sub]
  ring

variable (P N)

/-- The odd extension of `φ`, which is `0` at `0`. -/
noncomputable def oddProfile (d : ℤ) : ℝ := (d.sign : ℝ) * P.profile N |d|

/-- `⟨qₐpᵦ⟩` of the exact solution. -/
noncomputable def posVelExact (a b : ℕ) : ℝ :=
  (P.hot - P.cold) / 2 * P.oddProfile N ((b : ℤ) - a)

/-- `⟨pₐpᵦ⟩` of the exact solution. -/
noncomputable def velVelExact (a b : ℕ) : ℝ :=
  (P.hot + P.cold) / 2 * (if a = b then 1 else 0)
    + (P.hot - P.cold) / 2 * ((if a = 1 ∧ b = 1 then 1 else 0) - (if a = N ∧ b = N then 1 else 0)
      - P.stiffness / P.friction * P.profile N ((a : ℤ) + b - 1))

/-- `⟨qᵢpⱼ⟩` as a matrix. -/
noncomputable def posVelMatrix : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => P.posVelExact N (i + 1) (j + 1)

/-- `⟨pᵢpⱼ⟩` as a matrix. -/
noncomputable def velVelMatrix : Matrix (Fin N) (Fin N) ℝ :=
  of fun i j => P.velVelExact N (i + 1) (j + 1)

/-- `⟨qᵢqⱼ⟩` as a matrix, from `⟨pp⟩ - ⟨qq⟩K - ⟨qp⟩Γ = 0`. -/
noncomputable def posPosMatrix : Matrix (Fin N) (Fin N) ℝ :=
  (P.velVelMatrix N - P.posVelMatrix N * diagonal (P.chain N).friction)
    * greenMatrix N P.stiffness

/-- **The exact second moments** of the chain without reversals. -/
noncomputable def exactMoments : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks (P.posPosMatrix N) (P.posVelMatrix N) (P.posVelMatrix N)ᵀ (P.velVelMatrix N)

variable {P N}

theorem oddProfile_neg (d : ℤ) : P.oddProfile N (-d) = -P.oddProfile N d := by
  simp [oddProfile, Int.sign_neg, abs_neg]

theorem oddProfile_of_pos {d : ℤ} (hd : 0 < d) : P.oddProfile N d = P.profile N d := by
  rw [oddProfile, Int.sign_eq_one_of_pos hd, abs_of_pos hd, Int.cast_one, one_mul]

@[simp] theorem oddProfile_zero : P.oddProfile N 0 = 0 := by simp [oddProfile]

theorem posVelMatrix_transpose : (P.posVelMatrix N)ᵀ = -P.posVelMatrix N := by
  ext i j
  have : ((i.val + 1 : ℕ) : ℤ) - (j.val + 1 : ℕ) = -(((j.val + 1 : ℕ) : ℤ) - (i.val + 1 : ℕ)) := by
    ring
  simp only [transpose_apply, Matrix.neg_apply, posVelMatrix, of_apply, posVelExact]
  rw [this, oddProfile_neg, mul_neg]

theorem velVelExact_comm (a b : ℕ) : P.velVelExact N a b = P.velVelExact N b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  have h1 : ∀ c : ℕ, ¬(a = c ∧ b = c) := by omega
  have h2 : ∀ c : ℕ, ¬(b = c ∧ a = c) := by omega
  rw [velVelExact, velVelExact, ite_eq_right h, ite_eq_right h.symm, ite_eq_right (h1 1),
    ite_eq_right (h1 N), ite_eq_right (h2 1), ite_eq_right (h2 N), add_comm (a : ℤ)]

theorem velVelMatrix_transpose : (P.velVelMatrix N)ᵀ = P.velVelMatrix N := by
  ext i j
  exact velVelExact_comm _ _

/-- The first row of `⟨pp⟩`. -/
theorem velVelExact_one (hN : 2 ≤ N) {b : ℕ} :
    P.velVelExact N 1 b = (if b = 1 then P.hot else 0)
      - (P.hot - P.cold) / 2 * (P.stiffness / P.friction) * P.profile N b := by
  have h1 : (1 : ℕ) ≠ N := by omega
  rw [velVelExact, show ((1 : ℕ) : ℤ) + b - 1 = b by push_cast; ring]
  by_cases hb : b = 1
  · subst hb
    simp only [h1, and_self, ite_true, ite_false]
    ring
  · simp only [h1, hb, Ne.symm hb, and_false, false_and, ite_false]
    ring

/-- The last row of `⟨pp⟩`. -/
theorem velVelExact_length (hN : 2 ≤ N) {b : ℕ} :
    P.velVelExact N N b = (if b = N then P.cold else 0)
      + (P.hot - P.cold) / 2 * (P.stiffness / P.friction) * P.profile N (N + 1 - b) := by
  have h1 : N ≠ 1 := by omega
  rw [velVelExact, show (N : ℤ) + b - 1 = N + ((b : ℤ) - 1) by ring, profile_length_add,
    show (N : ℤ) - ((b : ℤ) - 1) = N + 1 - b by ring]
  by_cases hb : b = N
  · subst hb
    simp only [h1, and_self, ite_true, ite_false]
    ring
  · simp only [h1, hb, Ne.symm hb, and_false, false_and, ite_false]
    ring

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
