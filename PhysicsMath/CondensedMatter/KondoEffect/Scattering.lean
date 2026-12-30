module

public import PhysicsMath.CondensedMatter.KondoEffect.Amplitude
public import PhysicsMath.Mathematics.PauliMatrices

/-!
# Kondo's calculation: an impurity with a spin, compared with a potential

The exchange `V = J ∑_{pq} S · s_{pq}`, `s_{pq} = ½ ∑_{στ} c†_{pσ} σ_{στ} c_{qτ}`, of an impurity
spin `½` with the levels of `KondoEffect/Amplitude.lean` (a factor `1/N` for a band on `N` sites is
part of `J`). An electron in the level `k ∉ F` with spin down and the impurity up scatter into
spin up in the level `k' ∉ F` of the same energy `E`, with the impurity down:

* in first order the amplitude is `J/2`;
* in second order it is `(J/2)² ∑_{ε_r ≠ E} (χ_F(r) - χ_{F^c}(r)) / (E - ε_r)`: **the
  occupations of all levels enter**, because the two orders of the spin operators do not give the
  same (`Amplitude.lean`).

For a potential, which has no spin, the two contributions of each level have the same sign and add
up to `U² ∑_{ε_r ≠ E} 1 / (E - ε_r)`: the Fermi sea drops out.

The second-order amplitude is linear in the occupation numbers, so its average over independent
occupations of the levels has the mean occupations in place of `χ_F`.

## Physical assumptions
Those of `KondoEffect/Amplitude.lean`. The exchange and the potential are inputs that describe the
impurity.

## Main definitions
- `kondoVertex J`, `potentialVertex U`

## Main results
- `kondo_first_order`, `kondo_second_order`, `potential_second_order`
- `kondo_second_order_average`: partially occupied levels

## References
- J. Kondo, *Resistance Minimum in Dilute Magnetic Alloys*, Prog. Theor. Phys. 32, 37 (1964)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {n : ℕ} {ε : Fin n → ℝ} {F : Finset (Fin n)} {k k' : Fin n} {J U : ℝ}

/-- The matrix of `J S · s_{pq}` between the modes `(p, σ)` and `(q, τ)`, as an operator on the
impurity spin `S = σ/2`. It does not depend on `p` and `q`. -/
noncomputable def kondoVertex (J : ℝ) (a b : Fin n × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((J / 2 : ℝ) : ℂ) • ∑ i, pauliSigma i a.2 b.2 • (2⁻¹ : ℂ) • pauliSigma i

/-- The matrix of a potential `U` at the impurity, which does not act on the impurity spin. -/
noncomputable def potentialVertex (U : ℝ) (a b : Fin n × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a.2 = b.2 then (U : ℂ) • 1 else 0

/-- `½ ∑_i σ^i_{στ} σ^i = |τ⟩⟨σ| - ½ δ_{στ}`. -/
theorem kondoVertex_eq (J : ℝ) (a b : Fin n × Fin 2) :
    kondoVertex J a b = ((J / 2 : ℝ) : ℂ) •
      (Matrix.single b.2 a.2 1 - if a.2 = b.2 then (2⁻¹ : ℂ) • 1 else 0) := by
  obtain ⟨p, σ⟩ := a
  obtain ⟨q, τ⟩ := b
  rw [kondoVertex]
  congr 1
  ext x y
  rw [Fin.sum_univ_three]
  fin_cases σ <;> fin_cases τ <;> fin_cases x <;> fin_cases y <;>
    simp [pauliSigma] <;> ring_nf <;> simp <;> norm_num

/-- **First order**: the amplitude of the spin flip is `J / 2`. -/
theorem kondo_first_order (hk : k ∉ F) (hk' : k' ∉ F) :
    star (scatteringState F (k', 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
        scatteringState F (k, 1) 0)
      = ((J / 2 : ℝ) : ℂ) := by
  rw [first_order_amplitude hk hk' (by simp), kondoVertex_eq]
  simp

/-- **Kondo's amplitude**: in second order the spin flip depends on the occupations of all
levels. -/
theorem kondo_second_order (hk : k ∉ F) (hk' : k' ∉ F) (hE : ε k' = ε k) :
    star (scatteringState F (k', 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
        (reducedResolvent ε (levelEnergy ε (pairedSet F) + ε k) *ᵥ
          (scatteringOp (kondoVertex J) *ᵥ scatteringState F (k, 1) 0)))
      = (((J / 2) ^ 2 * ∑ r, if ε r = ε k then 0
          else (if r ∈ F then 1 else -1) / (ε k - ε r) : ℝ) : ℂ) := by
  rw [second_order_amplitude (g := (k, 1)) (g' := (k', 0)) hk hk' (by simp) hE,
    Fintype.sum_prod_type, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_two]
  by_cases h : ε r = ε k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_zero, mul_zero, Complex.ofReal_zero]
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ← mul_add]
  have key : ((if r ∈ F then kondoVertex J (r, 0) (k, 1) * kondoVertex J (k', 0) (r, 0)
          else kondoVertex J (k', 0) (r, 0) * kondoVertex J (r, 0) (k, 1)) 1 0
        + (if r ∈ F then kondoVertex J (r, 1) (k, 1) * kondoVertex J (k', 0) (r, 1)
          else kondoVertex J (k', 0) (r, 1) * kondoVertex J (r, 1) (k, 1)) 1 0)
      = (((J / 2) ^ 2 * if r ∈ F then 1 else -1 : ℝ) : ℂ) := by
    split_ifs <;>
      simp [kondoVertex_eq, Matrix.mul_apply, Matrix.single_apply] <;>
      ring
  rw [key]
  push_cast
  ring

/-- **For a potential the Fermi sea drops out**: the amplitude is the same for every set of filled
levels. -/
theorem potential_second_order (hk : k ∉ F) (hk' : k' ∉ F) (hkk : k ≠ k') (hE : ε k' = ε k)
    (s : Fin 2) :
    star (scatteringState F (k', 1) s) ⬝ᵥ (scatteringOp (potentialVertex U) *ᵥ
        (reducedResolvent ε (levelEnergy ε (pairedSet F) + ε k) *ᵥ
          (scatteringOp (potentialVertex U) *ᵥ scatteringState F (k, 1) s)))
      = ((U ^ 2 * ∑ r, if ε r = ε k then 0 else (ε k - ε r)⁻¹ : ℝ) : ℂ) := by
  rw [second_order_amplitude (g := (k, 1)) (g' := (k', 1)) hk hk' (by simp [hkk]) hE,
    Fintype.sum_prod_type, mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_two]
  by_cases h : ε r = ε k
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, add_zero, mul_zero, Complex.ofReal_zero]
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ← mul_add]
  have key : ((if r ∈ F then potentialVertex U (r, 0) (k, 1) * potentialVertex U (k', 1) (r, 0)
          else potentialVertex U (k', 1) (r, 0) * potentialVertex U (r, 0) (k, 1)) s s
        + (if r ∈ F then potentialVertex U (r, 1) (k, 1) * potentialVertex U (k', 1) (r, 1)
          else potentialVertex U (k', 1) (r, 1) * potentialVertex U (r, 1) (k, 1)) s s)
      = (U : ℂ) ^ 2 := by
    split_ifs <;> simp [potentialVertex, sq]
  rw [key]
  push_cast
  ring

/-- **Partially occupied levels**: averaged over fillings in which the level `r` is occupied with
the probability `f r`, independently of the others, Kondo's amplitude has `2 f r - 1` in place of
`χ_F - χ_{F^c}`. -/
theorem kondo_second_order_average {f : Fin n → ℝ} (hfk : f k = 0) (hfk' : f k' = 0)
    (hE : ε k' = ε k) :
    ∑ F : Finset (Fin n), (((∏ r ∈ F, f r) * ∏ r ∈ Fᶜ, (1 - f r) : ℝ) : ℂ)
        * star (scatteringState F (k', 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
          (reducedResolvent ε (levelEnergy ε (pairedSet F) + ε k) *ᵥ
            (scatteringOp (kondoVertex J) *ᵥ scatteringState F (k, 1) 0)))
      = (((J / 2) ^ 2 * ∑ r, if ε r = ε k then 0
          else (2 * f r - 1) / (ε k - ε r) : ℝ) : ℂ) := by
  set w : Finset (Fin n) → ℝ := fun F => (∏ r ∈ F, f r) * ∏ r ∈ Fᶜ, (1 - f r) with hw
  have h1 : ∑ F : Finset (Fin n), w F = 1 := by
    have h := Fintype.prod_add f fun r => 1 - f r
    rw [prod_eq_one fun r _ => add_sub_cancel (f r) 1] at h
    exact h.symm
  have h2 : ∀ r, ∑ F : Finset (Fin n), w F * (if r ∈ F then 1 else -1) = 2 * f r - 1 := by
    intro r
    have h := Fintype.prod_add f fun q => if q = r then -(1 - f q) else 1 - f q
    have hl : ∏ q, (f q + if q = r then -(1 - f q) else 1 - f q) = 2 * f r - 1 := by
      rw [prod_eq_single r]
      · rw [ite_eq_left rfl]
        ring
      · intro q _ hq
        rw [ite_eq_right hq, add_sub_cancel]
      · simp
    rw [hl] at h
    refine (sum_congr rfl fun F _ => ?_).trans h.symm
    have h3 : ∏ q ∈ Fᶜ, (if q = r then -(1 - f q) else 1 - f q)
        = (∏ q ∈ Fᶜ, (1 - f q)) * if r ∈ F then 1 else -1 := by
      have h4 : ∀ q, (if q = r then -(1 - f q) else 1 - f q)
          = (1 - f q) * if q = r then -1 else 1 := fun q => by
        split_ifs <;> ring
      rw [prod_congr rfl fun q _ => h4 q, prod_mul_distrib, prod_ite_eq']
      simp only [mem_compl, ite_not]
    rw [h3, hw, mul_assoc]
  have hterm : ∀ F : Finset (Fin n), ((w F : ℝ) : ℂ)
        * star (scatteringState F (k', 0) 1) ⬝ᵥ (scatteringOp (kondoVertex J) *ᵥ
          (reducedResolvent ε (levelEnergy ε (pairedSet F) + ε k) *ᵥ
            (scatteringOp (kondoVertex J) *ᵥ scatteringState F (k, 1) 0)))
      = ((w F * ((J / 2) ^ 2 * ∑ r, if ε r = ε k then 0
          else (if r ∈ F then 1 else -1) / (ε k - ε r)) : ℝ) : ℂ) := by
    intro F
    by_cases hF : k ∉ F ∧ k' ∉ F
    · rw [kondo_second_order hF.1 hF.2 hE, ← Complex.ofReal_mul]
    have h0 : w F = 0 := by
      rw [not_and_or, not_not, not_not] at hF
      rcases hF with h | h
      · rw [hw]
        exact mul_eq_zero_of_left (prod_eq_zero h hfk) _
      · rw [hw]
        exact mul_eq_zero_of_left (prod_eq_zero h hfk') _
    rw [h0, zero_mul, Complex.ofReal_zero, zero_mul]
  refine (sum_congr rfl fun F _ => hterm F).trans ?_
  rw [← Complex.ofReal_sum]
  congr 1
  simp only [mul_left_comm (w _), ← mul_sum (a := (J / 2) ^ 2)]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  split_ifs with h
  · simp
  rw [← h2 r, sum_div]
  exact sum_congr rfl fun F _ => (mul_div_assoc _ _ _).symm

end PhysicsMath.CondensedMatter.KondoEffect
