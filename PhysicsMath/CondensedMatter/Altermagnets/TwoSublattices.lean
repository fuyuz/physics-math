module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Mathematics.SigmaDot
public import PhysicsMath.CondensedMatter.Altermagnets.SpinSymmetry

/-!
# An altermagnet with two sublattices

The minimal model of Roig et al.: two sites per cell with opposite moments,

`H_s(k) = ε₀(k) + t_x(k) τ_x + (t_z(k) + s J) τ_z`, `s = ±1`,

where `τ` are the Pauli matrices of the sublattice, `J` is the exchange field of the order,
`t_x` the hopping between the sublattices and `t_z` the difference of the hoppings inside them.
The levels are `ε₀ ± √(t_x² + (t_z + sJ)²)`, so the spins are split exactly where
`t_z(k) J ≠ 0`: both the order and hoppings that distinguish the sublattices are needed.

## Physical assumptions
Inputs that describe the system: the Hamiltonian above, with a collinear order and no spin-orbit
coupling; `ε₀`, `t_x`, `t_z`, `J` are given.

## Main definitions
- `sublatticeBlock e a b J`, `blockFamily ε₀ tx tz J`, `sublatticeExchange`

## Main results
- `level_blockFamily`: **the levels `ε₀ ± √(t_x² + (t_z + sJ)²)`**
- `splitting_blockFamily_eq_zero_iff`: **split exactly if `t_z J ≠ 0`**
- `blockFamily_neg_eq_conj`: when a symmetry of the crystal exchanges the two spins

## References
- M. Roig, A. Kreisel, Y. Yu, B. M. Andersen, D. F. Agterberg, *Minimal models for
  altermagnetism*, Phys. Rev. B **110**, 144412 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix Polynomial Real
open PhysicsMath.Mathematics

/-- The Bloch Hamiltonian of one spin, `e + a τ_x + (b + J) τ_z`. -/
noncomputable def sublatticeBlock (e a b J : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (e : ℂ) • 1 + sigmaDot ![a, 0, b + J]

theorem isHermitian_sublatticeBlock (e a b J : ℝ) : (sublatticeBlock e a b J).IsHermitian :=
  (isHermitian_one.smul (Complex.conj_ofReal e)).add (isHermitian_sigmaDot _)

theorem sublatticeBlock_eq_of (e a b J : ℝ) :
    sublatticeBlock e a b J = !![(e : ℂ) + (b + J), (a : ℂ); (a : ℂ), (e : ℂ) - (b + J)] := by
  rw [sublatticeBlock, sigmaDot_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

theorem charpoly_sublatticeBlock (e a b J : ℝ) :
    (sublatticeBlock e a b J).charpoly
      = (X - C ((e + √(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ))
        * (X - C ((e - √(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ)) := by
  have hr : ((√(a ^ 2 + (b + J) ^ 2) : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 + (b + J) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_sqrt (by positivity)]
    push_cast
    ring
  have ht : (sublatticeBlock e a b J).trace = (e : ℂ) + e := by
    rw [sublatticeBlock_eq_of, trace_fin_two_of]
    ring
  have hd : (sublatticeBlock e a b J).det
      = (e : ℂ) ^ 2 - ((a : ℂ) ^ 2 + (b + J) ^ 2) := by
    rw [sublatticeBlock_eq_of, det_fin_two_of]
    ring
  rw [charpoly_fin_two, ht, hd, ← hr]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, map_add, map_sub, map_pow]
  ring

/-- The two levels of a block, from above. -/
theorem eigenvalues₀_sublatticeBlock (e a b J : ℝ) (i : Fin (Fintype.card (Fin 2))) :
    (isHermitian_sublatticeBlock e a b J).eigenvalues₀ i
      = e + if i.val = 0 then √(a ^ 2 + (b + J) ^ 2) else -√(a ^ 2 + (b + J) ^ 2) := by
  set r := √(a ^ 2 + (b + J) ^ 2) with hr
  have h := (isHermitian_sublatticeBlock e a b J).sort_roots_charpoly_eq_eigenvalues₀
  have hroots : (sublatticeBlock e a b J).charpoly.roots
      = {((e + r : ℝ) : ℂ), ((e - r : ℝ) : ℂ)} := by
    rw [charpoly_sublatticeBlock, ← hr,
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
      roots_X_sub_C]
    rfl
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hsort : Multiset.sort {e + r, e - r} (· ≥ ·) = [e + r, e - r] := by
    rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (fun x hx => by
      rw [Multiset.mem_singleton.1 hx]
      linarith), Multiset.sort_singleton]
  rw [hroots] at h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    RCLike.re_to_complex, Complex.ofReal_re] at h
  rw [← Multiset.insert_eq_cons, hsort] at h
  have hi : i.val < 2 := i.isLt
  have := List.getElem_of_eq h (i := i.val) (by simpa using hi)
  rw [List.getElem_ofFn] at this
  rw [← this]
  obtain ⟨n, hn⟩ := i
  match n, hn with
  | 0, _ => rfl
  | 1, _ => exact sub_eq_add_neg e r

variable {K : Type*} {ε₀ tx tz : K → ℝ} {J : ℝ}

/-- The Hamiltonian of the spin with the exchange field `J` at every momentum. The spin up has
`J`, the spin down `-J`. -/
noncomputable def blockFamily (ε₀ tx tz : K → ℝ) (J : ℝ) (k : K) : Matrix (Fin 2) (Fin 2) ℂ :=
  sublatticeBlock (ε₀ k) (tx k) (tz k) J

theorem isHermitian_blockFamily (ε₀ tx tz : K → ℝ) (J : ℝ) (k : K) :
    (blockFamily ε₀ tx tz J k).IsHermitian :=
  isHermitian_sublatticeBlock _ _ _ _

/-- **The levels** are `ε₀ ± √(t_x² + (t_z + J)²)`. -/
theorem level_blockFamily (k : K) (i : Fin (Fintype.card (Fin 2))) :
    level (isHermitian_blockFamily ε₀ tx tz J) k i
      = ε₀ k + if i.val = 0 then √(tx k ^ 2 + (tz k + J) ^ 2)
        else -√(tx k ^ 2 + (tz k + J) ^ 2) :=
  eigenvalues₀_sublatticeBlock _ _ _ _ i

/-- The splitting of the upper band is the difference of the two square roots, that of the lower
band is its negative. -/
theorem splitting_blockFamily (k : K) (i : Fin (Fintype.card (Fin 2))) :
    splitting (isHermitian_blockFamily ε₀ tx tz J) (isHermitian_blockFamily ε₀ tx tz (-J)) k i
      = (if i.val = 0 then 1 else -1)
        * (√(tx k ^ 2 + (tz k + J) ^ 2) - √(tx k ^ 2 + (tz k - J) ^ 2)) := by
  rw [splitting, level_blockFamily, level_blockFamily, ← sub_eq_add_neg (tz k)]
  split_ifs <;> ring

private theorem sqrt_sub_sqrt_eq_zero_iff (a b J : ℝ) :
    √(a ^ 2 + (b + J) ^ 2) - √(a ^ 2 + (b - J) ^ 2) = 0 ↔ b * J = 0 := by
  rw [sub_eq_zero, sqrt_inj (by positivity) (by positivity)]
  constructor <;> intro h
  · linear_combination (1 / 4 : ℝ) * h
  · linear_combination 4 * h

/-- **The levels are split exactly if `t_z J ≠ 0`.** -/
theorem splitting_blockFamily_eq_zero_iff (k : K) (i : Fin (Fintype.card (Fin 2))) :
    splitting (isHermitian_blockFamily ε₀ tx tz J) (isHermitian_blockFamily ε₀ tx tz (-J)) k i = 0
      ↔ tz k * J = 0 := by
  rw [splitting_blockFamily, mul_eq_zero, or_iff_right (by split_ifs <;> norm_num),
    sqrt_sub_sqrt_eq_zero_iff]

/-- A symmetry `g` of the crystal with `t_z(g k) = -t_z(k)`, `t_x(g k) = t_x(k)` exchanges the
two spins, with the exchange `τ_x` of the sublattices. -/
theorem blockFamily_neg_eq_conj (g : K → K) (h0 : ∀ k, ε₀ (g k) = ε₀ k)
    (hx : ∀ k, tx (g k) = tx k) (hz : ∀ k, tz (g k) = -tz k) (k : K) :
    blockFamily ε₀ tx tz (-J) k
      = pauliSigma 0 * blockFamily ε₀ tx tz J (g k) * star (pauliSigma 0) := by
  rw [blockFamily, blockFamily, h0, hx, hz, star_eq_conjTranspose, conjTranspose_pauliSigma,
    sublatticeBlock_eq_of, sublatticeBlock_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The matrix `τ_x` as a unitary. -/
noncomputable def sublatticeExchange : unitaryGroup (Fin 2) ℂ :=
  ⟨pauliSigma 0, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_pauliSigma,
      pauliSigma_mul_self]⟩

end PhysicsMath.CondensedMatter.Altermagnets
