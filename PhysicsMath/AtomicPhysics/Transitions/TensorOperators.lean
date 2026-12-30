module

public import PhysicsMath.Mathematics.TensorMatrix
public import PhysicsMath.QuantumMechanics.AngularMomentum.Basic

/-!
# Vector operators and tensor operators

An observable of an atom behaves under rotations in a definite way, which is expressed by its
commutators with the angular momentum. A vector operator is a triple `V₁, V₂, V₃` with
`[J_i, V_j] = iħ ∑_k ε_ijk V_k`; the angular momentum itself is one. A tensor operator of rank `K`
is a family `T_q`, `q = -K, …, K`, with `[J₃, T_q] = ħq T_q` and
`[J_±, T_q] = ħ √(K(K+1) - q(q±1)) T_{q±1}`. These are descriptions of particular operators; no
physical law is added.

## Physical assumptions
None beyond quantum mechanics. The angular momentum is an input (`AngularMomentum.Triple`), and the
statements are about bounded operators; on a finite-dimensional space this is no restriction.

## Main definitions
- `IsVectorOperator A V`, `IsTensorOperator A K T`
- `sphericalComponent V`: the components `V_{±1} = ∓(V₁ ± iV₂)/√2`, `V_0 = V₃`
- `ladderCoeff j m = √(j(j+1) - m(m+1))`

## Main results
- `IsVectorOperator.isTensorOperator`: a vector operator is a tensor operator of rank `1`
- `isVectorOperator_J`: the angular momentum is a vector operator
- `inner_eq_zero_of_lie_third`: **the selection rule for `J₃`**
- `IsVectorOperator.inner_third_eq_zero`, `IsVectorOperator.inner_add_eq_zero`,
  `IsVectorOperator.inner_sub_eq_zero`: `V₃` connects only equal `m`, and `V₁ ± iV₂` only `m` with
  `m ± 1`
- `IsTensorOperator.adjoint`: `(-1)^q T_{-q}†` is a tensor operator of the same rank

## Not covered
Tensor operators of half-integer rank.

## References
- E. Wigner, *Einige Folgerungen aus der Schrödingerschen Theorie für die Termstrukturen*,
  Z. Phys. **43**, 624 (1927)
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.10
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §107
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Transitions

open QuantumMechanics.AngularMomentum Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ}

/-- The coefficient `√(j(j+1) - m(m+1))` of the ladder operators: `J₊` takes `m` to `m + 1` with the
factor `ħ` times this number, and `J₋` takes `m + 1` to `m` with the same factor. -/
noncomputable def ladderCoeff (j m : ℝ) : ℝ := √(j * (j + 1) - m * (m + 1))

/-- The ladder coefficient vanishes at the top. -/
theorem ladderCoeff_self (j : ℝ) : ladderCoeff j j = 0 := by
  rw [ladderCoeff, sub_self, Real.sqrt_zero]

/-- The ladder coefficient vanishes below the bottom. -/
theorem ladderCoeff_neg_sub_one (j : ℝ) : ladderCoeff j (-j - 1) = 0 := by
  rw [ladderCoeff, show j * (j + 1) - (-j - 1) * (-j - 1 + 1) = 0 by ring, Real.sqrt_zero]

/-- The ladder coefficient is not zero for `-j ≤ m < j`. -/
theorem ladderCoeff_ne_zero {j m : ℝ} (h₁ : -j ≤ m) (h₂ : m < j) : ladderCoeff j m ≠ 0 := by
  refine (Real.sqrt_pos.mpr ?_).ne'
  have h : j * (j + 1) - m * (m + 1) = (j - m) * (j + m + 1) := by ring
  rw [h]
  exact mul_pos (by linarith) (by linarith)

/-- A **tensor operator** of rank `K`: operators `T_q`, `q = -K, …, K`, that transform under
rotations like the states of angular momentum `K`. The values of `T` outside this range play no
role. -/
structure IsTensorOperator (A : Triple ħ H) (K : ℕ) (T : ℤ → H →L[ℂ] H) : Prop where
  /-- `[J₃, T_q] = ħq T_q`. -/
  third : ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K → ⁅A.J 2, T q⁆ = ((ħ * q : ℝ) : ℂ) • T q
  /-- `[J₊, T_q] = ħ √(K(K+1) - q(q+1)) T_{q+1}`. -/
  raise : ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K →
    ⁅A.raise, T q⁆ = ((ħ * ladderCoeff K q : ℝ) : ℂ) • T (q + 1)
  /-- `[J₋, T_q] = ħ √(K(K+1) - q(q-1)) T_{q-1}`. -/
  lower : ∀ q : ℤ, -(K : ℤ) ≤ q → q ≤ K →
    ⁅A.lower, T q⁆ = ((ħ * ladderCoeff K (q - 1) : ℝ) : ℂ) • T (q - 1)

/-- A **vector operator**: `[J_i, V_j] = iħ ∑_k ε_ijk V_k`. -/
def IsVectorOperator (A : Triple ħ H) (V : Fin 3 → H →L[ℂ] H) : Prop :=
  ∀ i j, ⁅A.J i, V j⁆ = (Complex.I * ħ) • ∑ k, leviCivita (R := ℂ) ![i, j, k] • V k

/-- The nine commutators of a vector operator. -/
theorem isVectorOperator_iff (A : Triple ħ H) (V : Fin 3 → H →L[ℂ] H) :
    IsVectorOperator A V ↔
      ⁅A.J 0, V 0⁆ = 0 ∧ ⁅A.J 1, V 1⁆ = 0 ∧ ⁅A.J 2, V 2⁆ = 0 ∧
      ⁅A.J 0, V 1⁆ = (Complex.I * ħ) • V 2 ∧ ⁅A.J 1, V 2⁆ = (Complex.I * ħ) • V 0 ∧
      ⁅A.J 2, V 0⁆ = (Complex.I * ħ) • V 1 ∧ ⁅A.J 1, V 0⁆ = -((Complex.I * ħ) • V 2) ∧
      ⁅A.J 2, V 1⁆ = -((Complex.I * ħ) • V 0) ∧ ⁅A.J 0, V 2⁆ = -((Complex.I * ħ) • V 1) := by
  have key : ∀ i j : Fin 3, (Complex.I * ħ) • ∑ k, leviCivita (R := ℂ) ![i, j, k] • V k
      = ![![0, (Complex.I * ħ) • V 2, -((Complex.I * ħ) • V 1)],
          ![-((Complex.I * ħ) • V 2), 0, (Complex.I * ħ) • V 0],
          ![(Complex.I * ħ) • V 1, -((Complex.I * ħ) • V 0), 0]] i j := by
    intro i j
    simp only [leviCivita, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, smul_neg]
  unfold IsVectorOperator
  simp only [key]
  constructor
  · intro h
    exact ⟨h 0 0, h 1 1, h 2 2, h 0 1, h 1 2, h 2 0, h 1 0, h 2 1, h 0 2⟩
  · rintro ⟨h00, h11, h22, h01, h12, h20, h10, h21, h02⟩ i j
    fin_cases i <;> fin_cases j
    exacts [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- The angular momentum is a vector operator. -/
theorem isVectorOperator_J (A : Triple ħ H) : IsVectorOperator A A.J := by
  have h : ∀ a b c : H →L[ℂ] H, ⁅a, b⁆ = c → ⁅b, a⁆ = -c := fun a b c h => by
    rw [← h, Ring.lie_def, Ring.lie_def, neg_sub]
  have h0 : ∀ a : H →L[ℂ] H, ⁅a, a⁆ = 0 := fun a => by rw [Ring.lie_def, sub_self]
  rw [isVectorOperator_iff]
  exact ⟨h0 _, h0 _, h0 _, A.comm₁₂, A.comm₂₃, A.comm₃₁, h _ _ _ A.comm₁₂, h _ _ _ A.comm₂₃,
    h _ _ _ A.comm₃₁⟩

/-- The spherical components `V_1 = -(V₁ + iV₂)/√2`, `V_0 = V₃`, `V_{-1} = (V₁ - iV₂)/√2` of a
triple of operators. -/
noncomputable def sphericalComponent (V : Fin 3 → H →L[ℂ] H) (q : ℤ) : H →L[ℂ] H :=
  if q = 1 then -(((√2 : ℝ) : ℂ)⁻¹ • (V 0 + Complex.I • V 1))
  else if q = 0 then V 2
  else if q = -1 then ((√2 : ℝ) : ℂ)⁻¹ • (V 0 - Complex.I • V 1)
  else 0

/-- **A vector operator is a tensor operator of rank `1`**. -/
theorem IsVectorOperator.isTensorOperator {A : Triple ħ H} {V : Fin 3 → H →L[ℂ] H}
    (hV : IsVectorOperator A V) : IsTensorOperator A 1 (sphericalComponent V) := by
  obtain ⟨h00, h11, h22, h01, h12, h20, h10, h21, h02⟩ := (isVectorOperator_iff A V).mp hV
  have hr : ∀ X : H →L[ℂ] H, ⁅A.raise, X⁆ = ⁅A.J 0, X⁆ + Complex.I • ⁅A.J 1, X⁆ := fun X => by
    simp only [Triple.raise, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    abel
  have hl : ∀ X : H →L[ℂ] H, ⁅A.lower, X⁆ = ⁅A.J 0, X⁆ - Complex.I • ⁅A.J 1, X⁆ := fun X => by
    simp only [Triple.lower, Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    abel
  have ladd : ∀ a b c : H →L[ℂ] H, ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := fun a b c => by
    simp only [Ring.lie_def, mul_add, add_mul]; abel
  have lsub : ∀ a b c : H →L[ℂ] H, ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := fun a b c => by
    simp only [Ring.lie_def, mul_sub, sub_mul]; abel
  have lsmul : ∀ (z : ℂ) (a b : H →L[ℂ] H), ⁅a, z • b⁆ = z • ⁅a, b⁆ := fun z a b => by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  have lneg : ∀ a b : H →L[ℂ] H, ⁅a, -b⁆ = -⁅a, b⁆ := fun a b => by
    simp only [Ring.lie_def, mul_neg, neg_mul]; abel
  have s2 : (((√2 : ℝ)) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have s0 : (((√2 : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
  have c0 : ladderCoeff 1 0 = √2 := by rw [ladderCoeff]; congr 1; norm_num
  have c1 : ladderCoeff 1 (-1) = √2 := by rw [ladderCoeff]; congr 1; norm_num
  have c2 : ladderCoeff 1 1 = 0 := ladderCoeff_self 1
  have c3 : ladderCoeff 1 (-2) = 0 := by
    rw [show (-2 : ℝ) = -1 - 1 by norm_num, ladderCoeff_neg_sub_one]
  have hcases : ∀ q : ℤ, -((1 : ℕ) : ℤ) ≤ q → q ≤ ((1 : ℕ) : ℤ) → q = -1 ∨ q = 0 ∨ q = 1 :=
    fun q h1 h2 => by omega
  have p1 : sphericalComponent V 1 = -(((√2 : ℝ) : ℂ)⁻¹ • (V 0 + Complex.I • V 1)) := by
    simp [sphericalComponent]
  have p0 : sphericalComponent V 0 = V 2 := by simp [sphericalComponent]
  have pm : sphericalComponent V (-1) = ((√2 : ℝ) : ℂ)⁻¹ • (V 0 - Complex.I • V 1) := by
    simp [sphericalComponent]
  refine ⟨fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩
  all_goals rcases hcases q h1 h2 with rfl | rfl | rfl
  · rw [pm, lsmul, lsub, lsmul, h20, h21]
    push_cast
    match_scalars <;> field_simp
    rw [Complex.I_sq, neg_one_mul]
  · rw [p0, h22]
    simp
  · rw [p1, lneg, lsmul, ladd, lsmul, h20, h21]
    push_cast
    match_scalars <;> field_simp
    rw [Complex.I_sq, neg_one_mul]
  · rw [pm, show (-1 : ℤ) + 1 = 0 by norm_num, p0, hr, lsmul, lsmul, lsub, lsub, lsmul, lsmul,
      h00, h01, h10, h11]
    push_cast
    rw [c1]
    match_scalars
    field_simp
    rw [Complex.I_sq, sq, s2]
    ring
  · rw [p0, show (0 : ℤ) + 1 = 1 by norm_num, p1, hr, h02, h12]
    push_cast
    rw [c0]
    match_scalars <;> field_simp
    rw [Complex.I_sq, neg_one_mul]
  · rw [p1, hr, lneg, lneg, lsmul, lsmul, ladd, ladd, lsmul, lsmul, h00, h01, h10, h11]
    push_cast
    rw [c2]
    match_scalars <;> field_simp <;> ring
  · rw [pm, hl, lsmul, lsmul, lsub, lsub, lsmul, lsmul, h00, h01, h10, h11]
    push_cast
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, c3]
    match_scalars <;> field_simp <;> ring
  · rw [p0, show (0 : ℤ) - 1 = -1 by norm_num, pm, hl, h02, h12]
    push_cast
    rw [zero_sub, c1]
    match_scalars <;> field_simp
    rw [Complex.I_sq, neg_one_mul, neg_neg]
  · rw [p1, show (1 : ℤ) - 1 = 0 by norm_num, p0, hl, lneg, lneg, lsmul, lsmul, ladd, ladd,
      lsmul, lsmul, h00, h01, h10, h11]
    push_cast
    rw [sub_self, c0]
    match_scalars
    field_simp
    rw [Complex.I_sq, sq, s2]
    ring

/-- **The selection rule for `J₃`**: an operator `X` with `[J₃, X] = a X` connects an eigenvector
of `J₃` with the eigenvalue `μ` only with those with the eigenvalue `μ + a`. -/
theorem inner_eq_zero_of_lie_third (A : Triple ħ H) {X : H →L[ℂ] H} {a μ ν : ℝ}
    (hX : ⁅A.J 2, X⁆ = (a : ℂ) • X) {u w : H} (hu : A.J 2 u = (μ : ℂ) • u)
    (hw : A.J 2 w = (ν : ℂ) • w) (h : ν ≠ μ + a) : ⟪w, X u⟫_ℂ = 0 := by
  have h1 := congrArg (fun Y : H →L[ℂ] H => ⟪w, Y u⟫_ℂ) hX
  simp only [Ring.lie_def, sub_apply, mul_apply_eq_comp, smul_apply, inner_sub_right,
    inner_smul_right] at h1
  rw [← A.inner_J, hw, hu, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((ν - μ - a : ℝ) : ℂ) * ⟪w, X u⟫_ℂ = 0 := by
    push_cast
    linear_combination h1
  refine (mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr fun h3 => h ?_)
  linarith

namespace IsVectorOperator

variable {A : Triple ħ H} {V : Fin 3 → H →L[ℂ] H} {m m' : ℝ} {u w : H}

/-- `V₃` connects only states with the same `m`. -/
theorem inner_third_eq_zero (hV : IsVectorOperator A V) (hu : A.J 2 u = ((ħ * m : ℝ) : ℂ) • u)
    (hw : A.J 2 w = ((ħ * m' : ℝ) : ℂ) • w) (h : m' ≠ m) : ⟪w, V 2 u⟫_ℂ = 0 := by
  have h22 := ((isVectorOperator_iff A V).mp hV).2.2.1
  refine inner_eq_zero_of_lie_third A (a := 0) (by rw [h22, Complex.ofReal_zero, zero_smul]) hu hw
    fun h' => h ?_
  rw [add_zero] at h'
  exact mul_left_cancel₀ A.hbar_pos.ne' h'

/-- `V₁ + iV₂` connects a state with `m` only with states with `m + 1`. -/
theorem inner_add_eq_zero (hV : IsVectorOperator A V) (hu : A.J 2 u = ((ħ * m : ℝ) : ℂ) • u)
    (hw : A.J 2 w = ((ħ * m' : ℝ) : ℂ) • w) (h : m' ≠ m + 1) :
    ⟪w, (V 0 + Complex.I • V 1) u⟫_ℂ = 0 := by
  obtain ⟨-, -, -, -, -, h20, -, h21, -⟩ := (isVectorOperator_iff A V).mp hV
  refine inner_eq_zero_of_lie_third A (a := ħ) ?_ hu hw fun h' => h
    (mul_left_cancel₀ A.hbar_pos.ne' (by rw [mul_add, mul_one]; exact h'))
  have e : ⁅A.J 2, V 0 + Complex.I • V 1⁆ = ⁅A.J 2, V 0⁆ + Complex.I • ⁅A.J 2, V 1⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [e, h20, h21, smul_neg, smul_add, smul_smul, smul_smul, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul, neg_smul, neg_neg, mul_comm (ħ : ℂ) Complex.I, add_comm]

/-- `V₁ - iV₂` connects a state with `m` only with states with `m - 1`. -/
theorem inner_sub_eq_zero (hV : IsVectorOperator A V) (hu : A.J 2 u = ((ħ * m : ℝ) : ℂ) • u)
    (hw : A.J 2 w = ((ħ * m' : ℝ) : ℂ) • w) (h : m' ≠ m - 1) :
    ⟪w, (V 0 - Complex.I • V 1) u⟫_ℂ = 0 := by
  obtain ⟨-, -, -, -, -, h20, -, h21, -⟩ := (isVectorOperator_iff A V).mp hV
  refine inner_eq_zero_of_lie_third A (a := -ħ) ?_ hu hw fun h' => h
    (mul_left_cancel₀ A.hbar_pos.ne' (by rw [mul_sub, mul_one, sub_eq_add_neg]; exact h'))
  have e : ⁅A.J 2, V 0 - Complex.I • V 1⁆ = ⁅A.J 2, V 0⁆ - Complex.I • ⁅A.J 2, V 1⁆ := by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [e, h20, h21, Complex.ofReal_neg, neg_smul, smul_neg, smul_sub, smul_smul, smul_smul,
    ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sub_neg_eq_add, neg_sub,
    mul_comm (ħ : ℂ) Complex.I, sub_eq_add_neg, add_comm]

end IsVectorOperator

/-- **The adjoint tensor operator**: `S_q = (-1)^q T_{-q}†` is a tensor operator of the same rank
as `T`. -/
theorem IsTensorOperator.adjoint {A : Triple ħ H} {K : ℕ} {T : ℤ → H →L[ℂ] H}
    (hT : IsTensorOperator A K T) :
    IsTensorOperator A K fun q => (-1 : ℂ) ^ q • star (T (-q)) := by
  have hJ : ∀ k, star (A.J k) = A.J k := fun k => (A.obs k).2.star_eq
  have hr : star A.raise = A.lower := by
    rw [Triple.raise, Triple.lower, star_add, star_smul, hJ, hJ, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hl : star A.lower = A.raise := by rw [← hr, star_star]
  have adj : ∀ (B X Y : H →L[ℂ] H) (r : ℝ), ⁅B, X⁆ = (r : ℂ) • Y →
      ⁅star B, star X⁆ = -((r : ℂ) • star Y) := by
    intro B X Y r h
    have h' := congrArg star h
    rw [Ring.lie_def, star_sub, star_mul, star_mul, star_smul, Complex.star_def,
      Complex.conj_ofReal] at h'
    rw [← h', Ring.lie_def, neg_sub]
  have lsmul : ∀ (z : ℂ) (a b : H →L[ℂ] H), ⁅a, z • b⁆ = z • ⁅a, b⁆ := fun z a b => by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  have sgn : ∀ q : ℤ, (-1 : ℂ) ^ (q + 1) = -(-1 : ℂ) ^ q := fun q => by
    rw [zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), mul_neg_one]
  have sgn' : ∀ q : ℤ, (-1 : ℂ) ^ (q - 1) = -(-1 : ℂ) ^ q := fun q => by
    rw [zpow_sub_one₀ (neg_ne_zero.mpr one_ne_zero), inv_neg_one, mul_neg_one]
  have coeff : ∀ x y : ℝ, y * (y + 1) = x * (x + 1) → ladderCoeff K x = ladderCoeff K y :=
    fun x y h => by rw [ladderCoeff, ladderCoeff, h]
  refine ⟨fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 h2 => ?_⟩
  · have h := adj _ _ _ _ (hT.third (-q) (by omega) (by omega))
    rw [hJ] at h
    rw [lsmul, h]
    push_cast
    module
  · have h := adj _ _ _ _ (hT.lower (-q) (by omega) (by omega))
    have e : ladderCoeff K (((-q : ℤ) : ℝ) - 1) = ladderCoeff K q :=
      coeff _ _ (by push_cast; ring)
    rw [hl, e, show -q - 1 = -(q + 1) by ring] at h
    rw [lsmul, h, sgn]
    module
  · have h := adj _ _ _ _ (hT.raise (-q) (by omega) (by omega))
    have e : ladderCoeff K ((-q : ℤ) : ℝ) = ladderCoeff K ((q : ℝ) - 1) :=
      coeff _ _ (by push_cast; ring)
    rw [hr, e, show -q + 1 = -(q - 1) by ring] at h
    rw [lsmul, h, sgn']
    module

end PhysicsMath.AtomicPhysics.Transitions
