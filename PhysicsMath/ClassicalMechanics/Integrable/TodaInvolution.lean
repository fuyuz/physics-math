module

public import PhysicsMath.ClassicalMechanics.Hamiltonian.PhaseSpace
public import PhysicsMath.ClassicalMechanics.Integrable.Toda

/-!
# The conserved quantities of the open Toda chain are in involution

The functions `F_n = tr Lⁿ` on the phase space of the open Toda chain satisfy `{F_m, F_n} = 0` for
the Poisson bracket: the chain has not only constants of the motion, but constants that are in
involution, as the theorem of Liouville and Arnold on integrable systems requires. Everything is
exact; no new postulate is used.

The reason is that the Hamiltonian flow of `F_n` is again of Lax form, `L' = (n/4) [Π (Lⁿ⁻¹), L]`,
where `Π` takes the part above the diagonal minus the part below it, and every such flow keeps the
traces of the powers of `L`.

## Main definitions
- `todaInvariant N n`: `tr Lⁿ` as a function on phase space

## Main results
- `differentiable_todaInvariant`
- `poissonBracket_todaInvariant`: `{F_m, F_n} = 0`

## Not covered
That `F_1, …, F_N` are independent, and the action-angle variables.

## References
- H. Flaschka, *The Toda lattice. II. Existence of integrals*, Phys. Rev. B **9**, 1924 (1974)
- J. Moser, *Finitely many mass points on the line under the influence of an exponential
  potential — an integrable system*, in: *Dynamical Systems, Theory and Applications*,
  Lecture Notes in Physics **38**, 467 (1975)
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ}

/-- The momenta `pᵢ` of a point of phase space. -/
def todaMomentum (x : Phase (Fin N → ℝ)) : Fin N → ℝ := fun i => x.2 (Pi.single i 1)

/-- The function `tr Lⁿ` on phase space. -/
noncomputable def todaInvariant (N n : ℕ) (x : Phase (Fin N → ℝ)) : ℝ :=
  (todaL x.1 (todaMomentum x) ^ n).trace

private theorem differentiable_flaschkaA (k : ℕ) :
    Differentiable ℝ fun x : Phase (Fin N → ℝ) => flaschkaA x.1 k := by
  by_cases h : 0 < k ∧ k < N
  · simp only [flaschkaA, todaBond, dite_eq_left h]
    have c : ∀ i : Fin N, Differentiable ℝ fun x : Phase (Fin N → ℝ) => x.1 i := fun i =>
      differentiable_pi.1 differentiable_fst i
    have d := (c ⟨k - 1, by omega⟩).sub (c ⟨k, h.2⟩)
    simp only [div_eq_mul_inv]
    exact (d.exp.sqrt fun x => (Real.exp_pos _).ne').mul_const _
  · simp only [flaschkaA, todaBond, dite_eq_right h]
    exact differentiable_const _

private theorem differentiable_flaschkaB (k : ℕ) :
    Differentiable ℝ fun x : Phase (Fin N → ℝ) => flaschkaB (todaMomentum x) k := by
  by_cases h : k < N
  · simp only [flaschkaB, extendZero, todaMomentum, dite_eq_left h]
    have d : Differentiable ℝ fun x : Phase (Fin N → ℝ) => x.2 (Pi.single ⟨k, h⟩ 1) :=
      differentiable_snd.clm_apply
        (differentiable_const (c := (Pi.single ⟨k, h⟩ 1 : Fin N → ℝ)))
    simp only [div_eq_mul_inv]
    exact d.neg.mul_const _
  · simp only [flaschkaB, extendZero, dite_eq_right h]
    exact differentiable_const _

private theorem differentiable_todaL_pow (n : ℕ) (i k : Fin N) :
    Differentiable ℝ fun x : Phase (Fin N → ℝ) => (todaL x.1 (todaMomentum x) ^ n) i k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero]
    exact differentiable_const _
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    refine Differentiable.fun_sum fun j _ => (ih j).mul ?_
    simp only [todaL, tridiagonal, of_apply, tridiagonalEntry]
    split_ifs
    exacts [differentiable_flaschkaB _, differentiable_flaschkaA _, differentiable_flaschkaA _,
      differentiable_const _]

theorem differentiable_todaInvariant (n : ℕ) : Differentiable ℝ (todaInvariant N n) := by
  unfold todaInvariant Matrix.trace
  exact Differentiable.fun_sum fun i _ => differentiable_todaL_pow n i i

/-- The derivative of `L` in the direction `v` of phase space. -/
private noncomputable def todaLDeriv (x v : Phase (Fin N → ℝ)) : Matrix (Fin N) (Fin N) ℝ :=
  tridiagonal N (fun k => flaschkaA x.1 k * (extendZero v.1 (k - 1) - extendZero v.1 k) / 2)
    (flaschkaB (todaMomentum v))

private theorem hasDerivAt_flaschkaA (x v : Phase (Fin N → ℝ)) (k : ℕ) :
    HasDerivAt (fun s : ℝ => flaschkaA (x + s • v).1 k)
      (flaschkaA x.1 k * (extendZero v.1 (k - 1) - extendZero v.1 k) / 2) 0 := by
  by_cases h : 0 < k ∧ k < N
  · have hk : k - 1 < N := by omega
    have line : ∀ i : Fin N, HasDerivAt (fun s : ℝ => (x + s • v).1 i) (v.1 i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.1 i)).const_add (x.1 i)
    have d := ((((line ⟨k - 1, hk⟩).sub (line ⟨k, h.2⟩)).exp).sqrt
      (Real.exp_pos _).ne').div_const 2
    have e : ∀ q : Fin N → ℝ, flaschkaA q k
        = √(Real.exp (q ⟨k - 1, hk⟩ - q ⟨k, h.2⟩)) / 2 := fun q => by
      rw [flaschkaA, todaBond, dite_eq_left h]
    simp only [e]
    refine d.congr_deriv ?_
    simp only [extendZero, dite_eq_left hk, dite_eq_left h.2, Pi.sub_apply, zero_smul, add_zero]
    have p := Real.exp_pos (x.1 ⟨k - 1, hk⟩ - x.1 ⟨k, h.2⟩)
    have s := (Real.sqrt_pos.2 p).ne'
    field_simp
    rw [Real.sq_sqrt p.le]
    ring
  · have e : ∀ q : Fin N → ℝ, flaschkaA q k = 0 := fun q => by
      rw [flaschkaA, todaBond, dite_eq_right h, Real.sqrt_zero, zero_div]
    simp only [e, zero_mul, zero_div]
    exact hasDerivAt_const _ _

private theorem hasDerivAt_flaschkaB (x v : Phase (Fin N → ℝ)) (k : ℕ) :
    HasDerivAt (fun s : ℝ => flaschkaB (todaMomentum (x + s • v)) k)
      (flaschkaB (todaMomentum v) k) 0 := by
  by_cases h : k < N
  · simp only [flaschkaB, extendZero, todaMomentum, dite_eq_left h]
    have d : HasDerivAt (fun s : ℝ => (x + s • v).2 (Pi.single ⟨k, h⟩ 1))
        (v.2 (Pi.single ⟨k, h⟩ 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2 (Pi.single ⟨k, h⟩ 1))).const_add
        (x.2 (Pi.single ⟨k, h⟩ 1))
    exact d.neg.div_const 2
  · simp only [flaschkaB, extendZero, dite_eq_right h, neg_zero, zero_div]
    exact hasDerivAt_const _ _

private theorem hasDerivAtEntries_todaL (x v : Phase (Fin N → ℝ)) :
    HasDerivAtEntries (fun s : ℝ => todaL (x + s • v).1 (todaMomentum (x + s • v)))
      (todaLDeriv x v) 0 := by
  intro i k
  simp only [todaL, todaLDeriv, tridiagonal, of_apply, tridiagonalEntry]
  split_ifs
  exacts [hasDerivAt_flaschkaB _ _ _, hasDerivAt_flaschkaA _ _ _, hasDerivAt_flaschkaA _ _ _,
    hasDerivAt_const _ _]

/-- `d (tr Lⁿ) = n tr (Lⁿ⁻¹ dL)`. -/
private theorem fderiv_todaInvariant (n : ℕ) (x v : Phase (Fin N → ℝ)) :
    fderiv ℝ (todaInvariant N n) x v
      = n * (todaL x.1 (todaMomentum x) ^ (n - 1) * todaLDeriv x v).trace := by
  have line : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 : HasDerivAt (fun s : ℝ => todaInvariant N n (x + s • v))
      (fderiv ℝ (todaInvariant N n) x v) 0 := by
    have h := (differentiable_todaInvariant n (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) line
    rwa [zero_smul, add_zero] at h
  have h2 := (hasDerivAtEntries_todaL x v).trace_pow n
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

private theorem isSymm_todaL_pow (q p : Fin N → ℝ) (n : ℕ) : (todaL q p ^ n).IsSymm := by
  have Ls : (todaL q p).IsSymm := by
    ext i k
    simp [todaL, tridiagonal, tridiagonalEntry_comm (k : ℕ)]
  exact Ls.pow _

/-- The differential of `tr Lⁿ` in terms of the entries of `Lⁿ⁻¹`. -/
private theorem fderiv_todaInvariant_sum (n : ℕ) (x v : Phase (Fin N → ℝ)) :
    fderiv ℝ (todaInvariant N n) x v = n * ∑ k ∈ range N,
      (entryExtend (todaL x.1 (todaMomentum x) ^ (n - 1)) k k
          * (-extendZero (todaMomentum v) k / 2)
        + 2 * (flaschkaA x.1 k * (extendZero v.1 (k - 1) - extendZero v.1 k) / 2
          * entryExtend (todaL x.1 (todaMomentum x) ^ (n - 1)) (k - 1) k)) := by
  set L := todaL x.1 (todaMomentum x) with hL
  set M := L ^ (n - 1) with hM
  set a := flaschkaA x.1 with ha
  have a0 : a 0 = 0 := flaschkaA_zero _
  have aN : a N = 0 := by simp [ha, flaschkaA, todaBond_length]
  have Ms : M.IsSymm := isSymm_todaL_pow _ _ _
  rw [fderiv_todaInvariant, ← hL, ← hM, todaLDeriv,
    trace_mul_tridiagonal Ms (by simp [← ha, a0]) (by simp [← ha, aN])]
  rfl

/-- The velocities of the flow of `tr Lⁿ`. -/
private theorem poissonTensor_todaInvariant_fst (n : ℕ) (x : Phase (Fin N → ℝ)) (i : Fin N) :
    (poissonTensor (fderiv ℝ (todaInvariant N n) x)).1 i
      = -(n * (todaL x.1 (todaMomentum x) ^ (n - 1)) i i) / 2 := by
  set M := todaL x.1 (todaMomentum x) ^ (n - 1) with hM
  set V := poissonTensor (fderiv ℝ (todaInvariant N n) x) with hV
  have h : V.1 i = fderiv ℝ (todaInvariant N n) x (0, ContinuousLinearMap.proj i) := by
    have := apply_evalDual_symm
      ((fderiv ℝ (todaInvariant N n) x).comp (.inr ℝ (Fin N → ℝ) (StrongDual ℝ (Fin N → ℝ))))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i)
    rw [hV, poissonTensor_apply]
    exact this
  have mom : ∀ k ∈ range N, extendZero (todaMomentum
      ((0, ContinuousLinearMap.proj i) : Phase (Fin N → ℝ))) k
        = if k = i then 1 else 0 := by
    intro k hk
    rw [mem_range] at hk
    simp only [extendZero, dite_eq_left hk, todaMomentum, ContinuousLinearMap.proj_apply,
      Pi.single_apply, Fin.ext_iff, eq_comm]
  have z : ∀ k : ℕ, extendZero (0 : Fin N → ℝ) k = 0 := fun k => by simp [extendZero]
  rw [h, fderiv_todaInvariant_sum, ← hM]
  simp only [z, sub_self, mul_zero, zero_div, zero_mul, add_zero]
  rw [sum_congr rfl fun k hk => by rw [mom k hk], sum_eq_single (i : ℕ)]
  · rw [ite_eq_left rfl, entryExtend_fin]
    ring
  · intro k _ hk
    rw [ite_eq_right hk]
    ring
  · exact fun h => absurd (mem_range.2 i.2) h

/-- The forces of the flow of `tr Lⁿ`. -/
private theorem todaMomentum_poissonTensor_todaInvariant (n : ℕ) (x : Phase (Fin N → ℝ))
    (i : Fin N) :
    todaMomentum (poissonTensor (fderiv ℝ (todaInvariant N n) x)) i
      = -(n * (flaschkaA x.1 (i + 1)
          * entryExtend (todaL x.1 (todaMomentum x) ^ (n - 1)) i (i + 1)
        - flaschkaA x.1 i * entryExtend (todaL x.1 (todaMomentum x) ^ (n - 1)) (i - 1) i)) := by
  set L := todaL x.1 (todaMomentum x) with hL
  set M := L ^ (n - 1) with hM
  set a := flaschkaA x.1 with ha
  have a0 : a 0 = 0 := flaschkaA_zero _
  have aN : a N = 0 := by simp [ha, flaschkaA, todaBond_length]
  set V := poissonTensor (fderiv ℝ (todaInvariant N n) x) with hV
  have h : todaMomentum V i = -fderiv ℝ (todaInvariant N n) x (Pi.single i 1, 0) := by
    rw [todaMomentum, hV, poissonTensor_apply]
    rfl
  have z : ∀ k : ℕ, extendZero (todaMomentum
      ((Pi.single i 1, 0) : Phase (Fin N → ℝ))) k = 0 := fun k => by
    simp [extendZero, todaMomentum]
  have pos : ∀ k : ℕ, extendZero (Pi.single i (1 : ℝ)) k = if k = i then 1 else 0 := by
    intro k
    unfold extendZero
    split_ifs with h1 h2 h2
    · simp [h2]
    · simp [Fin.ext_iff, h2]
    · exact absurd i.2 (h2 ▸ h1)
    · rfl
  -- only the two bonds of the particle `i` contribute
  have term : ∀ k, 2 * (a k * ((if k - 1 = (i : ℕ) then 1 else 0)
        - if k = (i : ℕ) then 1 else 0) / 2 * entryExtend M (k - 1) k)
      = (if k = i + 1 then a k * entryExtend M (k - 1) k else 0)
        - if k = i then a k * entryExtend M (k - 1) k else 0 := by
    intro k
    rcases k with _ | k
    · simp [a0]
    · simp only [add_tsub_cancel_right, Nat.add_right_cancel_iff]
      split_ifs <;> ring
  have high : ∑ k ∈ range N, (if k = (i : ℕ) + 1 then a k * entryExtend M (k - 1) k else 0)
      = a (i + 1) * entryExtend M i (i + 1) := by
    rw [sum_ite_eq']
    split_ifs with h1
    · rw [add_tsub_cancel_right]
    · have : (i : ℕ) + 1 = N := by
        rw [mem_range] at h1
        omega
      rw [this, aN, zero_mul]
  rw [h, fderiv_todaInvariant_sum, ← hL, ← hM, ← ha]
  simp only [z, neg_zero, zero_div, mul_zero, zero_add, pos, term]
  rw [sum_sub_distrib, high, sum_ite_eq', ite_eq_left (mem_range.2 i.2)]

/-- The flow of `tr Lⁿ` is a Lax equation: along it `L` moves by a commutator with the
antisymmetric part of `Lⁿ⁻¹`. -/
private theorem todaLDeriv_poissonTensor_todaInvariant (n : ℕ) (x : Phase (Fin N → ℝ)) :
    todaLDeriv x (poissonTensor (fderiv ℝ (todaInvariant N n) x))
      = (n / 4 : ℝ) • (upperSubLower (todaL x.1 (todaMomentum x) ^ (n - 1))
          * todaL x.1 (todaMomentum x)
        - todaL x.1 (todaMomentum x)
          * upperSubLower (todaL x.1 (todaMomentum x) ^ (n - 1))) := by
  set L := todaL x.1 (todaMomentum x) with hL
  set M := L ^ (n - 1) with hM
  set a := flaschkaA x.1 with ha
  have a0 : a 0 = 0 := flaschkaA_zero _
  have aN : a N = 0 := by simp [ha, flaschkaA, todaBond_length]
  set V := poissonTensor (fderiv ℝ (todaInvariant N n) x) with hV
  have Ms : M.IsSymm := isSymm_todaL_pow _ _ _
  have Mc : Commute M (tridiagonal N a (flaschkaB (todaMomentum x))) :=
    (Commute.refl L).pow_left _
  have V1 : ∀ i : Fin N, V.1 i = -(n * M i i) / 2 := poissonTensor_todaInvariant_fst n x
  have V2 : ∀ i : Fin N, todaMomentum V i
      = -(n * (a (i + 1) * entryExtend M i (i + 1) - a i * entryExtend M (i - 1) i)) :=
    todaMomentum_poissonTensor_todaInvariant n x
  have C := commutator_upperSubLower_tridiagonal Ms Mc a0 aN
  change _ = (n / 4 : ℝ) • (upperSubLower M * tridiagonal N a (flaschkaB (todaMomentum x))
    - tridiagonal N a (flaschkaB (todaMomentum x)) * upperSubLower M)
  rw [C, todaLDeriv, ← ha]
  have alpha : ∀ k, a k * (extendZero V.1 (k - 1) - extendZero V.1 k) / 2
      = n / 4 * (a k * (entryExtend M k k - entryExtend M (k - 1) (k - 1))) := by
    intro k
    by_cases h : 0 < k ∧ k < N
    · have hk : k - 1 < N := by omega
      have e1 := V1 ⟨k - 1, hk⟩
      have e2 := V1 ⟨k, h.2⟩
      rw [← entryExtend_fin M] at e1 e2
      simp only [extendZero, dite_eq_left hk, dite_eq_left h.2, e1, e2]
      ring
    · have : a k = 0 := by
        rw [ha, flaschkaA, todaBond, dite_eq_right h, Real.sqrt_zero, zero_div]
      simp [this]
  have beta : ∀ k < N, flaschkaB (todaMomentum V) k
      = n / 4 * (2 * (a (k + 1) * entryExtend M k (k + 1)
        - a k * entryExtend M (k - 1) k)) := by
    intro k hk
    have e := V2 ⟨k, hk⟩
    rw [flaschkaB, extendZero, dite_eq_left hk, e]
    ring
  ext i k
  simp only [Matrix.smul_apply, tridiagonal, of_apply, tridiagonalEntry, smul_eq_mul, alpha]
  split_ifs
  exacts [beta _ i.2, rfl, rfl, (mul_zero _).symm]

/-- **The conserved quantities of the open Toda chain are in involution**: `{tr Lᵐ, tr Lⁿ} = 0`. -/
theorem poissonBracket_todaInvariant (m n : ℕ) (x : Phase (Fin N → ℝ)) :
    poissonBracket (todaInvariant N m) (todaInvariant N n) x = 0 := by
  set L := todaL x.1 (todaMomentum x) with hL
  set M := L ^ (n - 1) with hM
  change fderiv ℝ (todaInvariant N m) x (poissonTensor (fderiv ℝ (todaInvariant N n) x)) = 0
  rw [fderiv_todaInvariant, todaLDeriv_poissonTensor_todaInvariant, ← hL, ← hM, Matrix.mul_smul,
    trace_smul, Matrix.mul_sub,
    trace_sub]
  have cyc : (L ^ (m - 1) * (upperSubLower M * L)).trace
      = (L ^ (m - 1) * (L * upperSubLower M)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (Commute.refl L).pow_right (m - 1) |>.eq]
  rw [cyc, sub_self, smul_zero, mul_zero]

end PhysicsMath.ClassicalMechanics.Integrable
