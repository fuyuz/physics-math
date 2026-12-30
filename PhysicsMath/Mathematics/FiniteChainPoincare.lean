module

public import Mathlib.Logic.Relation
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.ReversibleChains

/-!
# Poincaré's inequality for a finite irreducible chain

If the weights `π` are positive and the rates `r` connect every state with every other one, there is
a `γ > 0` with `γ ∑ π h² ≤ D(h)` for every `h` with `∑ π h = 0`, where `D` is the Dirichlet form.
Reversibility is not needed. Pure mathematics; no physical assumption is used.

## Main results
- `exists_poincare_of_connected`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] {r : ι → ι → ℝ} {π : ι → ℝ}

/-- **Poincaré's inequality** for positive weights and rates that connect all states. -/
theorem exists_poincare_of_connected (hπ : ∀ i, 0 < π i)
    (hr : ∀ i j, i ≠ j → 0 ≤ r i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < r a b) i j) :
    ∃ γ > 0, ∀ h : ι → ℝ, ∑ i, π i * h i = 0 →
      γ * ∑ i, π i * h i ^ 2 ≤ chainDirichletForm r π h := by
  set V : (ι → ℝ) → ℝ := fun h => ∑ i, π i * h i ^ 2 with hV
  have hV0 : ∀ h, 0 ≤ V h := fun h =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)
  have hVeq : ∀ h, V h = 0 → h = 0 := fun h hh => funext fun i => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_nonneg (hπ i).le (sq_nonneg (h i))).1 hh i (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left (hπ i).ne')
  have hVsmul : ∀ (a : ℝ) h, V (a • h) = a ^ 2 * V h := fun a h => by
    simp only [hV, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDsmul : ∀ (a : ℝ) h, chainDirichletForm r π (a • h)
      = a ^ 2 * chainDirichletForm r π h := fun a h => by
    simp only [chainDirichletForm, ← mul_div_assoc, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine congrArg (· / 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      ring)
  set K : Set (ι → ℝ) := {h | ∑ i, π i * h i = 0} ∩ {h | V h = 1} with hK
  have hKc : IsCompact K := by
    have hclosed : IsClosed K :=
      (isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine (isCompact_univ_pi
      fun i => isCompact_Icc (a := -√(π i)⁻¹) (b := √(π i)⁻¹)).of_isClosed_subset
      hclosed fun h hh i _ => ?_
    have h2 : π i * h i ^ 2 ≤ 1 := by
      rw [← hh.2]
      exact Finset.single_le_sum (f := fun i => π i * h i ^ 2)
        (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)) (Finset.mem_univ i)
    have h3 : h i ^ 2 ≤ (π i)⁻¹ := by
      rw [← one_div, le_div_iff₀ (hπ i), mul_comm]
      exact h2
    exact abs_le.1 (Real.abs_le_sqrt h3)
  have hnormalize : ∀ h : ι → ℝ, ∑ i, π i * h i = 0 → h ≠ 0 → (√(V h))⁻¹ • h ∈ K := by
    intro h hsum hh
    have hpos : 0 < V h := (hV0 h).lt_of_ne fun h0 => hh (hVeq h h0.symm)
    refine ⟨?_, ?_⟩
    · have e : ∑ i, π i * ((√(V h))⁻¹ • h) i = (√(V h))⁻¹ * ∑ i, π i * h i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul]
          ring
      change ∑ i, π i * ((√(V h))⁻¹ • h) i = 0
      rw [e, hsum, mul_zero]
    · change V ((√(V h))⁻¹ • h) = 1
      rw [hVsmul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have hDpos : ∀ u ∈ K, 0 < chainDirichletForm r π u := by
    intro u hu
    refine (chainDirichletForm_nonneg (fun i => (hπ i).le) hr u).lt_of_ne fun h0 => ?_
    have hterm : ∀ i j, 0 ≤ π i * r i j * (u j - u i) ^ 2 := fun i j => by
      by_cases h : i = j
      · simp [h]
      · exact mul_nonneg (mul_nonneg (hπ i).le (hr i j h)) (sq_nonneg _)
    have h2 : ∑ i, ∑ j, π i * r i j * (u j - u i) ^ 2 = 0 := by
      rw [chainDirichletForm] at h0
      linarith
    have hedge : ∀ a b, a ≠ b ∧ 0 < r a b → u b = u a := by
      intro a b hab
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg
        fun i _ => Finset.sum_nonneg fun j _ => hterm i j).1 h2 a (Finset.mem_univ a)
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm a j).1 h3 b
        (Finset.mem_univ b)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1
        ((mul_eq_zero.1 h4).resolve_left (mul_pos (hπ a) hab.2).ne'))
    have hconst : ∀ i j, u j = u i := fun i j => by
      induction hc i j with
      | refl => rfl
      | tail _ hbc ih => rw [hedge _ _ hbc, ih]
    have hzero : u = 0 := funext fun i => by
      have h3 : ∑ j, π j * u j = (∑ j, π j) * u i := by
        simp only [hconst i, ← Finset.sum_mul]
      have h4 : 0 < ∑ j, π j := Finset.sum_pos (fun j _ => hπ j) ⟨i, Finset.mem_univ i⟩
      exact (mul_eq_zero.1 (h3.symm.trans hu.1)).resolve_left h4.ne'
    have h5 : V u = 1 := hu.2
    simp [hzero, hV] at h5
  have hDc : Continuous (chainDirichletForm r π) := by
    unfold chainDirichletForm
    fun_prop
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · refine ⟨1, one_pos, fun h hsum => ?_⟩
    by_cases hh : h = 0
    · simp [hh, chainDirichletForm]
    · exact absurd (hnormalize h hsum hh) (by rw [hK0]; exact notMem_empty _)
  obtain ⟨u, hu, hmin⟩ := hKc.exists_isMinOn hKne hDc.continuousOn
  refine ⟨_, hDpos u hu, fun h hsum => ?_⟩
  by_cases hh : h = 0
  · simp [hh, chainDirichletForm]
  have hpos : 0 < V h := (hV0 h).lt_of_ne fun h0 => hh (hVeq h h0.symm)
  have h2 : chainDirichletForm r π u ≤ chainDirichletForm r π ((√(V h))⁻¹ • h) :=
    hmin (hnormalize h hsum hh)
  rw [hDsmul, inv_pow, Real.sq_sqrt hpos.le, le_inv_mul_iff₀ hpos, mul_comm] at h2
  exact h2

end PhysicsMath.Mathematics
