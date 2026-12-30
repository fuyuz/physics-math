module

public import PhysicsMath.AtomicPhysics.Transitions.WignerEckart

/-!
# The projection theorem

Inside one multiplet of angular momentum every vector operator is a multiple of the angular
momentum: `P V P = c P J P` with the projection `P` on the multiplet, and `c` is fixed by
`c ħ² j(j+1) = ⟨J·V⟩`. This is the basis of the vector model of the atom, and of Landé's factor.

## Physical assumptions
None beyond quantum mechanics. The angular momentum is an input, and the operators are bounded.

## Main results
- `exists_inner_vector_eq_mul`: **the projection theorem** for matrix elements
- `exists_starProjection_vector_eq`: `P V P = c P J P`
- `sum_inner_J_vector`: `⟨J·V⟩ = c ħ² j(j+1)`
- `exists_vector_eq_smul_J`: in a space of dimension `2j + 1` with `J² = ħ² j(j+1)`, `V = c J`

## Not covered
Unbounded vector operators, such as the position of an electron on `L²(ℝ³)`.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §107
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Transitions

open QuantumMechanics.AngularMomentum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {A : Triple ħ H} {n : ℕ} {V : Fin 3 → H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The components of a triple of operators from its spherical components. -/
theorem eq_sphericalComponent (V : Fin 3 → H →L[ℂ] H) :
    V 0 = ((√2 : ℝ) : ℂ)⁻¹ • (sphericalComponent V (-1) - sphericalComponent V 1) ∧
    V 1 = (Complex.I * ((√2 : ℝ) : ℂ)⁻¹) •
      (sphericalComponent V 1 + sphericalComponent V (-1)) ∧
    V 2 = sphericalComponent V 0 := by
  have s2 : (((√2 : ℝ)) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have p1 : sphericalComponent V 1 = -(((√2 : ℝ) : ℂ)⁻¹ • (V 0 + Complex.I • V 1)) := by
    simp [sphericalComponent]
  have p0 : sphericalComponent V 0 = V 2 := by simp [sphericalComponent]
  have pm : sphericalComponent V (-1) = ((√2 : ℝ) : ℂ)⁻¹ • (V 0 - Complex.I • V 1) := by
    simp [sphericalComponent]
  refine ⟨?_, ?_, p0.symm⟩
  · rw [p1, pm]
    match_scalars
    · linear_combination -2 * s2
    · ring
  · rw [p1, pm]
    match_scalars
    · linear_combination (2 * Complex.I ^ 2) * s2 + Complex.I_sq
    · ring

/-- A multiplet with `j = 0` is annihilated by the angular momentum. -/
private theorem J_vec_of_zero (M : Multiplet A 0) (i : Fin 3) : A.J i (M.vec 0) = 0 := by
  have h3 : A.J 2 (M.vec 0) = 0 := by simp [M.third 0 le_rfl]
  have hr : A.raise (M.vec 0) = 0 := by simp [M.raise 0 le_rfl, ladderCoeff_self]
  have hl : A.lower (M.vec 0) = 0 := by
    have e : ((0 : ℕ) : ℝ) / 2 - (0 : ℕ) - 1 = -(((0 : ℕ) : ℝ) / 2) - 1 := by simp
    rw [M.lower 0 le_rfl, e, ladderCoeff_neg_sub_one, mul_zero, Complex.ofReal_zero, zero_smul]
  have h0 : A.J 0 = (2⁻¹ : ℂ) • (A.raise + A.lower) := by
    rw [Triple.raise, Triple.lower]; module
  have h1 : A.J 1 = (-(Complex.I / 2)) • (A.raise - A.lower) := by
    rw [Triple.raise, Triple.lower]
    match_scalars <;> ring_nf
    simp
  fin_cases i
  · change A.J 0 (M.vec 0) = 0
    rw [h0, smul_apply, add_apply, hr, hl, add_zero, smul_zero]
  · change A.J 1 (M.vec 0) = 0
    rw [h1, smul_apply, sub_apply, hr, hl, sub_zero, smul_zero]
  · exact h3

/-- The projection theorem on the standard basis. -/
private theorem exists_basis (hV : IsVectorOperator A V) (M : Multiplet A n) :
    ∃ c : ℂ, ∀ i, ∀ k ≤ n, ∀ k' ≤ n,
      ⟪M.vec k', V i (M.vec k)⟫_ℂ = c * ⟪M.vec k', A.J i (M.vec k)⟫_ℂ := by
  have hT := hV.isTensorOperator
  have hJ := (isVectorOperator_J A).isTensorOperator
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun i k hk k' hk' => ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    obtain rfl : k' = 0 := Nat.le_zero.mp hk'
    have h0 : ∀ q : ℤ, -((1 : ℕ) : ℤ) ≤ q → q ≤ ((1 : ℕ) : ℤ) →
        ⟪M.vec 0, sphericalComponent V q (M.vec 0)⟫_ℂ = 0 := by
      intro q h1 h2
      by_contra h
      have := triangle_of_matrixElement_ne_zero hT M M h1 h2 le_rfl le_rfl h
      omega
    obtain ⟨e0, e1, e2⟩ := eq_sphericalComponent V
    have m1 := h0 (-1) (by norm_num) (by norm_num)
    have z := h0 0 (by norm_num) (by norm_num)
    have p1 := h0 1 (by norm_num) (by norm_num)
    rw [zero_mul]
    fin_cases i
    · change ⟪M.vec 0, V 0 (M.vec 0)⟫_ℂ = 0
      rw [e0, smul_apply, sub_apply, inner_smul_right, inner_sub_right, m1, p1, sub_self, mul_zero]
    · change ⟪M.vec 0, V 1 (M.vec 0)⟫_ℂ = 0
      rw [e1, smul_apply, add_apply, inner_smul_right, inner_add_right, m1, p1, add_zero, mul_zero]
    · change ⟪M.vec 0, V 2 (M.vec 0)⟫_ℂ = 0
      rw [e2, z]
  · have hne : ⟪M.vec 0, sphericalComponent A.J 0 (M.vec 0)⟫_ℂ ≠ 0 := by
      have e : sphericalComponent A.J 0 = A.J 2 := by simp [sphericalComponent]
      rw [e, M.third 0 (Nat.zero_le _), inner_smul_right, inner_self_eq_norm_sq_to_K,
        M.norm_vec 0 (Nat.zero_le _), Nat.cast_zero, sub_zero]
      rw [RCLike.ofReal_one, one_pow, mul_one]
      exact Complex.ofReal_ne_zero.mpr
        (mul_pos A.hbar_pos (div_pos (Nat.cast_pos.mpr hn) two_pos)).ne'
    obtain ⟨c, hc⟩ := exists_matrixElement_eq_mul hJ hT M M
      ⟨0, by norm_num, by norm_num, 0, Nat.zero_le _, 0, Nat.zero_le _, hne⟩
    refine ⟨c, fun i k hk k' hk' => ?_⟩
    have m1 := hc (-1) (by norm_num) (by norm_num) k hk k' hk'
    have z := hc 0 (by norm_num) (by norm_num) k hk k' hk'
    have p1 := hc 1 (by norm_num) (by norm_num) k hk k' hk'
    obtain ⟨e0, e1, e2⟩ := eq_sphericalComponent V
    obtain ⟨f0, f1, f2⟩ := eq_sphericalComponent A.J
    fin_cases i
    · change ⟪M.vec k', V 0 (M.vec k)⟫_ℂ = c * ⟪M.vec k', A.J 0 (M.vec k)⟫_ℂ
      rw [e0, f0]
      simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right, m1, p1]
      ring
    · change ⟪M.vec k', V 1 (M.vec k)⟫_ℂ = c * ⟪M.vec k', A.J 1 (M.vec k)⟫_ℂ
      rw [e1, f1]
      simp only [smul_apply, add_apply, inner_smul_right, inner_add_right, m1, p1]
      ring
    · change ⟪M.vec k', V 2 (M.vec k)⟫_ℂ = c * ⟪M.vec k', A.J 2 (M.vec k)⟫_ℂ
      rw [e2, f2, z]

/-- **The projection theorem**: for a vector operator `V` and a multiplet there is one number `c`
with `⟨w, V_i v⟩ = c ⟨w, J_i v⟩` for all vectors `v`, `w` of the multiplet. -/
theorem exists_inner_vector_eq_mul (hV : IsVectorOperator A V) (M : Multiplet A n) :
    ∃ c : ℂ, ∀ i, ∀ v ∈ M.space, ∀ w ∈ M.space, ⟪w, V i v⟫_ℂ = c * ⟪w, A.J i v⟫_ℂ := by
  obtain ⟨c, hc⟩ := exists_basis hV M
  refine ⟨c, fun i v hv w hw => ?_⟩
  have h1 : ∀ k ≤ n, ∀ w ∈ M.space,
      ⟪w, V i (M.vec k)⟫_ℂ = c * ⟪w, A.J i (M.vec k)⟫_ℂ := by
    intro k hk w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k', rfl⟩ := hx
      exact hc i k hk k' (Nat.le_of_lt_succ k'.2)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, inner_add_left, hx, hy, mul_add]
    | smul a x _ hx => rw [inner_smul_left, inner_smul_left, hx, mul_left_comm]
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact h1 k (Nat.le_of_lt_succ k.2) w hw
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, inner_add_right, inner_add_right, hx, hy, mul_add]
  | smul a x _ hx =>
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right, hx, mul_left_comm]

/-- **`P V P = c P J P`** with the orthogonal projection `P` on the multiplet. -/
theorem exists_starProjection_vector_eq (hV : IsVectorOperator A V) (M : Multiplet A n) :
    ∃ c : ℂ, ∀ i, ∀ x : H, M.space.starProjection (V i (M.space.starProjection x))
      = c • M.space.starProjection (A.J i (M.space.starProjection x)) := by
  obtain ⟨c, hc⟩ := exists_inner_vector_eq_mul hV M
  refine ⟨c, fun i x => ?_⟩
  set v := M.space.starProjection x with hv
  have hvm : v ∈ M.space := Submodule.starProjection_apply_mem _ _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  have h1 : ⟪w, M.space.starProjection (A.J i v)⟫_ℂ = ⟪w, A.J i v⟫_ℂ := by
    rw [← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr hw]
  have h2 : ⟪w, V i v - c • M.space.starProjection (A.J i v)⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, h1, hc i v hvm w hw, sub_self]
  rw [← inner_conj_symm, h2, map_zero]

/-- **The factor of the projection theorem**: if `V_i` acts as `c J_i` inside the multiplet, then
`⟨J·V⟩ = c ħ² j(j+1)` for every vector `v` of the multiplet (with `‖v‖² = 1` for a state). -/
theorem sum_inner_J_vector (M : Multiplet A n) {c : ℂ}
    (hc : ∀ i, ∀ v ∈ M.space, ∀ w ∈ M.space, ⟪w, V i v⟫_ℂ = c * ⟪w, A.J i v⟫_ℂ)
    [FiniteDimensional ℂ H] {v : H} (hv : v ∈ M.space) :
    ∑ i, ⟪v, A.J i (V i v)⟫_ℂ = c * casimir ħ n * (‖v‖ : ℂ) ^ 2 := by
  have h : ∀ i, ⟪v, A.J i (V i v)⟫_ℂ = c * ⟪v, A.J i (A.J i v)⟫_ℂ := fun i => by
    rw [← A.inner_J, ← A.inner_J, hc i v hv _ (M.J_mem_space i hv)]
  have hsq := M.isMultipletSpace.sq_apply v hv
  rw [Triple.sq, add_apply, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp] at hsq
  simp only [h, Fin.sum_univ_three]
  rw [← mul_add, ← mul_add, ← inner_add_right, ← inner_add_right, hsq, inner_smul_right,
    inner_self_eq_norm_sq_to_K, mul_assoc]
  rfl

/-- In a space of dimension `2j + 1` with `J² = ħ² j(j+1)` **every vector operator is a multiple of
the angular momentum**. -/
theorem exists_vector_eq_smul_J [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = n + 1)
    (hsq : ∀ v : H, A.sq v = casimir ħ n • v) (hV : IsVectorOperator A V) :
    ∃ c : ℂ, ∀ i, V i = c • A.J i := by
  have hS : A.IsMultipletSpace (casimir ħ n) ⊤ := ⟨fun _ _ _ => trivial, fun v _ => hsq v⟩
  have : Nontrivial H := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨M, -⟩ := exists_multiplet hS top_ne_bot
  have htop := M.space_eq_top hdim
  obtain ⟨c, hc⟩ := exists_inner_vector_eq_mul hV M
  refine ⟨c, fun i => ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_⟩
  rw [hc i v (htop ▸ trivial) w (htop ▸ trivial), smul_apply, inner_smul_right]

end PhysicsMath.AtomicPhysics.Transitions
