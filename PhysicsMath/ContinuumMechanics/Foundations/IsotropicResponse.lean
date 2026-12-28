module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import PhysicsMath.ContinuumMechanics.Foundations.Postulates
public import PhysicsMath.Mathematics.ProductRule

/-!
# Isotropic linear responses

A linear law `C` that gives the stress from the gradient `G` of the displacement or of the velocity,
and that has no preferred direction, is determined by three numbers, and by two if the stress is
symmetric.

## Physical assumptions
- Isotropy (`IsIsotropicResponse`).
- For two coefficients, in addition: the stress is symmetric, which the balance of angular momentum
  requires (`isAngularMomentumBalanced_iff_isSymm`). `isSymm_response_of_isSymm_gradient` shows that
  it is enough to require this for the gradients of smooth fields.

## Main results
- `isIsotropicResponse_iff`: `C G = lam (tr G) 1 + mu (G + Gᵀ) + kappa (G - Gᵀ)`
- `isIsotropicResponse_and_isSymm_iff`: with a symmetric stress, `kappa = 0`
- `isotropicStress_inj`: `lam` and `mu` are unique
- `rotation_invariant_iff`: a matrix that no rotation changes is a multiple of `1`
- `gradient_linearField`: every matrix is the gradient of a smooth vector field

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §4
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, §37
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped Matrix ContDiff

namespace PhysicsMath.ContinuumMechanics

/-! ### The rotations that are used -/

/-- `R` is a rotation: orthogonal with determinant one. -/
def IsRotation (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop := Rᵀ * R = 1 ∧ R.det = 1

/-- The matrix that maps the unit vector `e_k` to `ε_k e_(π k)`: it permutes the axes and changes
some of their directions. -/
def signedPerm (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun p k => if p = π k then ε k else 0

/-- Conjugation by a signed permutation permutes the entries and changes some signs. -/
theorem signedPerm_conj (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) :
    (signedPerm π ε * M * (signedPerm π ε)ᵀ) (π i) (π j) = ε i * M i j * ε j := by
  simp [signedPerm, Matrix.mul_apply, π.injective.eq_iff, ite_mul, mul_ite]

/-- The half turn about the first axis. -/
def halfTurn₁ : Matrix (Fin 3) (Fin 3) ℝ := signedPerm 1 ![1, -1, -1]

/-- The half turn about the second axis. -/
def halfTurn₂ : Matrix (Fin 3) (Fin 3) ℝ := signedPerm 1 ![-1, 1, -1]

/-- The rotation that permutes the three axes cyclically. -/
def cyclicTurn : Matrix (Fin 3) (Fin 3) ℝ := signedPerm (finRotate 3) 1

/-- The quarter turn about the third axis. -/
def quarterTurn : Matrix (Fin 3) (Fin 3) ℝ := signedPerm (Equiv.swap 0 1) ![1, -1, 1]

/-- The rotation about the third axis by the angle with cosine `3/5` and sine `4/5`. Unlike the
other four, it does not map the set of coordinate axes to itself. -/
noncomputable def tiltTurn : Matrix (Fin 3) (Fin 3) ℝ := !![3/5, -(4/5), 0; 4/5, 3/5, 0; 0, 0, 1]

theorem isRotation_halfTurn₁ : IsRotation halfTurn₁ := by
  have h : halfTurn₁ = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

theorem isRotation_halfTurn₂ : IsRotation halfTurn₂ := by
  have h : halfTurn₂ = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

theorem isRotation_cyclicTurn : IsRotation cyclicTurn := by
  have h : cyclicTurn = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

theorem isRotation_quarterTurn : IsRotation quarterTurn := by
  have h : quarterTurn = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

theorem isRotation_tiltTurn : IsRotation tiltTurn := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tiltTurn, Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  · simp [tiltTurn, Matrix.det_fin_three]
    norm_num

/-! ### Matrices that no rotation changes -/

/-- A matrix is not changed by any rotation if and only if it is a multiple of the identity. This is
why the stress of a fluid at rest is a pressure. -/
theorem rotation_invariant_iff (P : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 → R.det = 1 → R * P * Rᵀ = P)
      ↔ ∃ c : ℝ, P = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro h
    have key : ∀ (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), IsRotation (signedPerm π ε) →
        ∀ i j, P (π i) (π j) = ε i * P i j * ε j := by
      intro π ε hR i j
      rw [← signedPerm_conj, h _ hR.1 hR.2]
    -- the half turns: the entries off the diagonal vanish
    have off : ∀ i j : Fin 3, i ≠ j → P i j = 0 := by
      intro i j hij
      have h₁ := key _ _ isRotation_halfTurn₁ i j
      have h₂ := key _ _ isRotation_halfTurn₂ i j
      fin_cases i <;> fin_cases j <;> simp at hij h₁ h₂ ⊢ <;> linarith
    -- the cyclic turn: the entries on the diagonal agree
    have diag : ∀ i : Fin 3, P (i + 1) (i + 1) = P i i := by
      intro i
      simpa using key _ _ isRotation_cyclicTurn i i
    have d₁ : P 1 1 = P 0 0 := diag 0
    have d₂ : P 2 2 = P 0 0 := (diag 1).trans d₁
    refine ⟨P 0 0, ?_⟩
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · fin_cases i <;> simp [d₁, d₂]
    · simp [off i j hij, hij]
  · rintro ⟨c, rfl⟩ R hR _
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.1 hR]

/-! ### Isotropic linear responses -/

variable {C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ}

/-- The coefficients of `C`: the component `ij` of the response to the matrix with a single `1` at
`kl`. -/
def coeff (C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ) (i j k l : Fin 3) : ℝ :=
  C (Matrix.single k l 1) i j

/-- The response in components: `(C G)_ij = ∑_kl G_kl c_ijkl`. -/
theorem response_apply (C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    C G i j = ∑ k, ∑ l, G k l * coeff C i j k l := by
  have h : G = ∑ k, ∑ l, G k l • Matrix.single k l (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single G]
    simp [Matrix.smul_single]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coeff]

/-- Isotropy in components: the coefficients of an isotropic response are invariant under
rotations. -/
theorem coeff_rotate (hC : IsIsotropicResponse C) {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsRotation R) (i j k l : Fin 3) :
    ∑ p, ∑ q, R p k * R q l * coeff C i j p q
      = ∑ m, ∑ n, R i m * coeff C m n k l * R j n := by
  have hrot : ∀ p q, (R * Matrix.single k l (1 : ℝ) * Rᵀ) p q = R p k * R q l := by
    intro p q
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have h := congrFun₂ (hC R hR.1 hR.2 (Matrix.single k l 1)) i j
  rw [response_apply] at h
  simp only [hrot] at h
  rw [h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, coeff]
  exact Finset.sum_comm

/-- A signed permutation that is a rotation permutes the indices of the coefficients of an isotropic
response. -/
theorem coeff_signedPerm (hC : IsIsotropicResponse C) {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ}
    (hR : IsRotation (signedPerm π ε)) (i j k l : Fin 3) :
    ε k * ε l * coeff C (π i) (π j) (π k) (π l) = ε i * ε j * coeff C i j k l := by
  have h := coeff_rotate hC hR (π i) (π j) k l
  simp only [signedPerm, Matrix.of_apply, π.injective.eq_iff, ite_mul, mul_ite, zero_mul,
    mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  ring

/-- An isotropic response has no coefficient with an index that occurs an odd number of times: the
half turns change its sign. -/
theorem coeff_eq_zero_of_not_paired (hC : IsIsotropicResponse C) {i j k l : Fin 3}
    (h : ¬ (i = j ∧ k = l ∨ i = k ∧ j = l ∨ i = l ∧ j = k)) : coeff C i j k l = 0 := by
  have h₁ := coeff_signedPerm hC isRotation_halfTurn₁ i j k l
  have h₂ := coeff_signedPerm hC isRotation_halfTurn₂ i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | exact absurd (by decide) h
    | (simp at h₁ ⊢; linarith)
    | (simp at h₂ ⊢; linarith)

/-- The coefficients of an isotropic response:
`c_ijkl = a δ_ij δ_kl + b δ_ik δ_jl + c δ_il δ_jk`. -/
theorem coeff_eq_of_isotropic (hC : IsIsotropicResponse C) (i j k l : Fin 3) :
    coeff C i j k l
      = coeff C 0 0 1 1 * ((if i = j then 1 else 0) * (if k = l then 1 else 0))
        + coeff C 0 1 0 1 * ((if i = k then 1 else 0) * (if j = l then 1 else 0))
        + coeff C 0 1 1 0 * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have zero : ∀ i j k l : Fin 3,
      ¬ (i = j ∧ k = l ∨ i = k ∧ j = l ∨ i = l ∧ j = k) → coeff C i j k l = 0 :=
    fun _ _ _ _ h => coeff_eq_zero_of_not_paired hC h
  -- the cyclic and the quarter turn: the other coefficients do not depend on the choice of axes
  have cyc : ∀ i j k l : Fin 3,
      coeff C (i + 1) (j + 1) (k + 1) (l + 1) = coeff C i j k l := by
    intro i j k l
    simpa using coeff_signedPerm hC isRotation_cyclicTurn i j k l
  have swap : coeff C 1 1 0 0 = coeff C 0 0 1 1 ∧ coeff C 1 0 1 0 = coeff C 0 1 0 1
      ∧ coeff C 1 0 0 1 = coeff C 0 1 1 0 := by
    have Q := coeff_signedPerm hC isRotation_quarterTurn
    have q₁ := Q 0 0 1 1
    have q₂ := Q 0 1 0 1
    have q₃ := Q 0 1 1 0
    simp at q₁ q₂ q₃
    exact ⟨q₁, q₂, q₃⟩
  have c₁₁ : coeff C 1 1 1 1 = coeff C 0 0 0 0 := cyc 0 0 0 0
  have c₂₂ : coeff C 2 2 2 2 = coeff C 0 0 0 0 := (cyc 1 1 1 1).trans c₁₁
  have a₁ : coeff C 1 1 2 2 = coeff C 0 0 1 1 := cyc 0 0 1 1
  have a₂ : coeff C 2 2 0 0 = coeff C 0 0 1 1 := (cyc 1 1 2 2).trans a₁
  have a₃ : coeff C 1 1 0 0 = coeff C 0 0 1 1 := swap.1
  have a₄ : coeff C 2 2 1 1 = coeff C 0 0 1 1 := (cyc 1 1 0 0).trans a₃
  have a₅ : coeff C 0 0 2 2 = coeff C 0 0 1 1 := (cyc 2 2 1 1).trans a₄
  have b₁ : coeff C 1 2 1 2 = coeff C 0 1 0 1 := cyc 0 1 0 1
  have b₂ : coeff C 2 0 2 0 = coeff C 0 1 0 1 := (cyc 1 2 1 2).trans b₁
  have b₃ : coeff C 1 0 1 0 = coeff C 0 1 0 1 := swap.2.1
  have b₄ : coeff C 2 1 2 1 = coeff C 0 1 0 1 := (cyc 1 0 1 0).trans b₃
  have b₅ : coeff C 0 2 0 2 = coeff C 0 1 0 1 := (cyc 2 1 2 1).trans b₄
  have g₁ : coeff C 1 2 2 1 = coeff C 0 1 1 0 := cyc 0 1 1 0
  have g₂ : coeff C 2 0 0 2 = coeff C 0 1 1 0 := (cyc 1 2 2 1).trans g₁
  have g₃ : coeff C 1 0 0 1 = coeff C 0 1 1 0 := swap.2.2
  have g₄ : coeff C 2 1 1 2 = coeff C 0 1 1 0 := (cyc 1 0 0 1).trans g₃
  have g₅ : coeff C 0 2 2 0 = coeff C 0 1 1 0 := (cyc 2 1 1 2).trans g₄
  -- the tilted turn relates the coefficients with four equal indices to the others
  have diag : coeff C 0 0 0 0
      = coeff C 0 0 1 1 + coeff C 0 1 0 1 + coeff C 0 1 1 0 := by
    have tilt := coeff_rotate hC isRotation_tiltTurn 0 0 0 1
    have z₁ : coeff C 0 0 0 1 = 0 := zero _ _ _ _ (by decide)
    have z₂ : coeff C 0 0 1 0 = 0 := zero _ _ _ _ (by decide)
    have z₃ : coeff C 0 1 1 1 = 0 := zero _ _ _ _ (by decide)
    have z₄ : coeff C 1 0 1 1 = 0 := zero _ _ _ _ (by decide)
    have z₅ : coeff C 1 1 0 1 = 0 := zero _ _ _ _ (by decide)
    simp [tiltTurn, Fin.sum_univ_three, z₁, z₂, g₃] at tilt
    linarith
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first
    | (rw [zero _ _ _ _ (by decide)]; simp)
    | simp [diag, c₁₁, c₂₂, a₁, a₂, a₃, a₄, a₅, b₁, b₂, b₃, b₄, b₅, g₁, g₂, g₃, g₄, g₅]

/-- An isotropic response is `lam (tr G) 1 + b G + c Gᵀ`. -/
theorem response_eq_of_isotropic (hC : IsIsotropicResponse C) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    C G = (coeff C 0 0 1 1 * G.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + coeff C 0 1 0 1 • G
      + coeff C 0 1 1 0 • Gᵀ := by
  ext i j
  rw [response_apply]
  simp only [coeff_eq_of_isotropic hC i j, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- **Isotropic linear responses** are `lam (tr G) 1 + mu (G + Gᵀ) + kappa (G - Gᵀ)`. -/
theorem isIsotropicResponse_iff :
    IsIsotropicResponse C
      ↔ ∃ lam mu kappa : ℝ, ∀ G, C G = isotropicStress lam mu G + kappa • (G - Gᵀ) := by
  constructor
  · intro hC
    refine ⟨coeff C 0 0 1 1, (coeff C 0 1 0 1 + coeff C 0 1 1 0) / 2,
      (coeff C 0 1 0 1 - coeff C 0 1 1 0) / 2, fun G => ?_⟩
    rw [response_eq_of_isotropic hC, isotropicStress]
    module
  · rintro ⟨lam, mu, kappa, h⟩ R hR _ G
    have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
    have htr : (R * G * Rᵀ).trace = G.trace := by
      rw [Matrix.trace_mul_cycle, hR, Matrix.one_mul]
    have ht : (R * G * Rᵀ)ᵀ = R * Gᵀ * Rᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h, h, isotropicStress, isotropicStress, htr, ht]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hR']

/-- **Isotropic linear responses with a symmetric stress** are those of Hooke's law and of a
Newtonian fluid, `lam (tr G) 1 + mu (G + Gᵀ)`. -/
theorem isIsotropicResponse_and_isSymm_iff :
    IsIsotropicResponse C ∧ (∀ G, (C G).IsSymm)
      ↔ ∃ lam mu : ℝ, ∀ G, C G = isotropicStress lam mu G := by
  constructor
  · rintro ⟨hC, hsymm⟩
    obtain ⟨lam, mu, kappa, h⟩ := isIsotropicResponse_iff.1 hC
    have hk : kappa = 0 := by
      have h₁ := (hsymm (Matrix.single 0 1 1)).apply 0 1
      rw [h] at h₁
      simp [isotropicStress, Matrix.trace_single_eq_of_ne] at h₁
      linarith
    exact ⟨lam, mu, fun G => by rw [h, hk, zero_smul, add_zero]⟩
  · rintro ⟨lam, mu, h⟩
    refine ⟨isIsotropicResponse_iff.2 ⟨lam, mu, 0, fun G => by rw [h, zero_smul, add_zero]⟩,
      fun G => ?_⟩
    rw [h]
    exact isSymm_isotropicStress lam mu G

/-- The two coefficients of an isotropic stress are determined by the response. -/
theorem isotropicStress_inj {lam mu lam' mu' : ℝ}
    (h : ∀ G, isotropicStress lam mu G = isotropicStress lam' mu' G) : lam = lam' ∧ mu = mu' := by
  have h₁ := congrFun₂ (h (Matrix.single 0 1 1)) 0 1
  have h₂ := congrFun₂ (h 1) 0 0
  simp [isotropicStress, Matrix.trace_single_eq_of_ne] at h₁
  simp [isotropicStress] at h₂
  subst h₁
  exact ⟨by linarith, rfl⟩

/-! ### Every matrix is a gradient -/

/-- The linear vector field `u_i = G_ij x_j`, the same at all times. -/
def linearField (G : Matrix (Fin 3) (Fin 3) ℝ) : VectorField :=
  fun x i => ∑ j, G i j * x j.succ

theorem contDiff_linearField (G : Matrix (Fin 3) (Fin 3) ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (linearField G) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (contDiff_pi.1 (contDiff_id (E := Event)) j.succ)

/-- The gradient of the linear field of `G` is `G` at every event. -/
theorem gradient_linearField (G : Matrix (Fin 3) (Fin 3) ℝ) (x : Event) :
    gradient (linearField G) x = G := by
  ext i k
  have d : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Event => y j.succ) x := fun j =>
    differentiableAt_apply j.succ x
  simp only [gradient, linearField, Matrix.of_apply]
  rw [partialDeriv_sum fun j _ => (d j).const_mul (G i j)]
  simp only [partialDeriv_const_mul _ (d _), partialDeriv_coord]
  simp [Pi.single_apply]

/-- If the stress `C (∇u)` is symmetric for every smooth field `u`, then `C G` is symmetric for
every matrix `G`: every matrix is the gradient of a smooth field. -/
theorem isSymm_response_of_isSymm_gradient
    (h : ∀ u : VectorField, ContDiff ℝ ∞ u → ∀ x, (C (gradient u x)).IsSymm)
    (G : Matrix (Fin 3) (Fin 3) ℝ) : (C G).IsSymm := by
  simpa only [gradient_linearField] using h (linearField G) (contDiff_linearField G) 0

end PhysicsMath.ContinuumMechanics
