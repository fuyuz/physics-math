module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Radiation damping in a ring (Robinson's theorem)

One turn is a chain of steps: a map of determinant one (the fields) and the loss of the relative
energy `u_i = U_i/E` by radiation, which multiplies the two momenta across by `1 - u_i` each and
the energy deviation by `1 - 2u_i`, the radiated power going like the square of the energy. The
determinant of one turn is `∏ (1-u_i)²(1-2u_i)` whatever the coupling between the directions. If
the eigenvalues are three pairs `e^{-a_j ± iμ_j}`, the sum of the damping rates `2 ∑ a_j` is
`-ln` of that product: about `4 ∑ u_i`. The sum of the damping cannot be changed, only shared
out. For the vertical oscillation alone, with the loss `u` at one place of the turn, the determinant
is `1 - u`, and the amplitude is damped by about `u/2` per turn.

The determinant of a step is `(1-u)²(1-2u)`, which is `1 - 4u` only to first order in `u`.

## Physical assumptions
- Inputs that describe the system: the mean loss of energy per step (quantum fluctuations are
  ignored), and the factors by which it shrinks momenta and energy deviation.

## Main definitions
- `lossMap u`, `turnMap l`

## Main results
- `det_turnMap`, `sum_damping_rates`, `damping_rates_bounds`, `vertical_damping`

## References
- K. W. Robinson, *Radiation effects in circular electron accelerators*, Phys. Rev. **111**, 373
  (1958), doi 10.1103/PhysRev.111.373
-/

@[expose] public section

open Matrix Polynomial Complex

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- The losses of one step on the states `(x, x', y, y', τ, δ)`. -/
def lossMap (u : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  diagonal ![1, 1 - u, 1, 1 - u, 1, 1 - 2 * u]

/-- The map of one turn: the steps `(M, u)`, each a map `M` followed by the losses. -/
def turnMap (l : List (Matrix (Fin 6) (Fin 6) ℝ × ℝ)) : Matrix (Fin 6) (Fin 6) ℝ :=
  (l.map fun s => lossMap s.2 * s.1).prod

theorem det_lossMap (u : ℝ) : (lossMap u).det = (1 - u) ^ 2 * (1 - 2 * u) := by
  rw [lossMap, det_diagonal]
  simp only [Fin.prod_univ_six, cons_val]
  ring

/-- **The determinant of one turn** does not depend on the fields. -/
theorem det_turnMap (l : List (Matrix (Fin 6) (Fin 6) ℝ × ℝ)) (h : ∀ s ∈ l, s.1.det = 1) :
    (turnMap l).det = (l.map fun s => (1 - s.2) ^ 2 * (1 - 2 * s.2)).prod := by
  rw [turnMap, ← coe_detMonoidHom, map_list_prod, List.map_map]
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  rw [Function.comp_apply, coe_detMonoidHom, det_mul, det_lossMap, h s hs, mul_one]

/-- The characteristic polynomial with the pairs of roots `e^{-a ± iμ}`. -/
noncomputable def pairsPolynomial {n : ℕ} (a μ : Fin n → ℝ) : ℂ[X] :=
  ∏ j, (X - C (exp (-a j + μ j * I))) * (X - C (exp (-a j - μ j * I)))

/-- The determinant of a map with the eigenvalues `e^{-a_j ± iμ_j}` is `e^{-2∑a_j}`. -/
theorem det_eq_exp_of_charpoly {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * n) {M : Matrix ι ι ℝ} {a μ : Fin n → ℝ}
    (h : M.charpoly.map (algebraMap ℝ ℂ) = pairsPolynomial a μ) :
    M.det = Real.exp (-(2 * ∑ j, a j)) := by
  have h0 := congrArg (eval 0) h
  rw [eval_map, eval₂_at_zero, pairsPolynomial, eval_prod] at h0
  have hdet : M.det = M.charpoly.coeff 0 := by
    rw [det_eq_sign_charpoly_coeff, hι, pow_mul, neg_one_sq, one_pow, one_mul]
  have e : ∀ j, eval 0 ((X - C (exp (-a j + μ j * I))) * (X - C (exp (-a j - μ j * I))))
      = exp ((-(2 * a j) : ℝ)) := fun j => by
    simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_mul_neg, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [Finset.prod_congr rfl fun j _ => e j, ← Complex.exp_sum, ← hdet] at h0
  refine ofReal_injective (h0.trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ofReal_exp, ofReal_sum]

/-- **Robinson's theorem**: the sum of the three damping rates is `-∑ ln((1-u)²(1-2u))`,
whatever the coupling between the directions. -/
theorem sum_damping_rates (l : List (Matrix (Fin 6) (Fin 6) ℝ × ℝ)) (h : ∀ s ∈ l, s.1.det = 1)
    (hu : ∀ s ∈ l, s.2 < 1 / 2) {a μ : Fin 3 → ℝ}
    (hc : (turnMap l).charpoly.map (algebraMap ℝ ℂ) = pairsPolynomial a μ) :
    2 * ∑ j, a j = (l.map fun s => -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2))).sum := by
  have hd := det_eq_exp_of_charpoly (n := 3) (by simp) hc
  rw [det_turnMap l h] at hd
  have e : (l.map fun s => (1 - s.2) ^ 2 * (1 - 2 * s.2)).prod
      = Real.exp (-(l.map fun s => -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2))).sum) := by
    clear hd hc h
    induction l with
    | nil => simp
    | cons s l ih =>
      have h2 := hu s List.mem_cons_self
      have h1 : 0 < 1 - s.2 := by linarith
      have h3 : 0 < 1 - 2 * s.2 := by linarith
      rw [List.map_cons, List.prod_cons, ih fun t ht => hu t (List.mem_cons_of_mem _ ht),
        List.map_cons, List.sum_cons, neg_add, neg_neg,
        Real.exp_add (2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2)), Real.exp_add,
        two_mul (Real.log (1 - s.2)), Real.exp_add, Real.exp_log h1, Real.exp_log h3, sq]
  rw [e, Real.exp_eq_exp, neg_inj] at hd
  exact hd.symm

private theorem neg_log_one_sub_bounds {u : ℝ} (hu : u < 1) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ u / (1 - u) := by
  have h : 0 < 1 - u := sub_pos.2 hu
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 := Real.one_sub_inv_le_log_of_pos h
  have e : u / (1 - u) = (1 - u)⁻¹ - 1 := by
    have := h.ne'
    field_simp
    ring
  constructor <;> linarith

/-- **Close to `4 ∑ u`**: the sum of the rates lies between `4 ∑ u` and
`∑ (2u/(1-u) + 2u/(1-2u))`. -/
theorem damping_rates_bounds (l : List (Matrix (Fin 6) (Fin 6) ℝ × ℝ))
    (hu : ∀ s ∈ l, s.2 < 1 / 2) :
    (l.map fun s => 4 * s.2).sum
        ≤ (l.map fun s => -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2))).sum ∧
      (l.map fun s => -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2))).sum
        ≤ (l.map fun s => 2 * s.2 / (1 - s.2) + 2 * s.2 / (1 - 2 * s.2)).sum := by
  have key : ∀ s ∈ l, 4 * s.2 ≤ -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2)) ∧
      -(2 * Real.log (1 - s.2) + Real.log (1 - 2 * s.2))
        ≤ 2 * s.2 / (1 - s.2) + 2 * s.2 / (1 - 2 * s.2) := fun s hs => by
    have h := hu s hs
    have a := neg_log_one_sub_bounds (u := s.2) (by linarith)
    have b := neg_log_one_sub_bounds (u := 2 * s.2) (by linarith)
    rw [mul_div_assoc]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  exact ⟨List.sum_le_sum fun s hs => (key s hs).1, List.sum_le_sum fun s hs => (key s hs).2⟩

/-- **The vertical oscillation alone**: a map of determinant `1 - u` per turn with the
eigenvalues `e^{-a ± iμ}` has the damping rate of the amplitude `a` between `u/2` and
`u/(2(1-u))`. -/
theorem vertical_damping {u : ℝ} (hu : u < 1) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det = 1) {a μ : Fin 1 → ℝ}
    (hc : (diagonal ![1, 1 - u] * M).charpoly.map (algebraMap ℝ ℂ) = pairsPolynomial a μ) :
    u / 2 ≤ a 0 ∧ a 0 ≤ u / (2 * (1 - u)) := by
  have hd := det_eq_exp_of_charpoly (n := 1) (by simp) hc
  rw [det_mul, hM, det_diagonal, Fin.prod_univ_two] at hd
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one, one_mul, mul_one,
    Fin.sum_univ_one] at hd
  have e := congrArg Real.log hd
  rw [Real.log_exp] at e
  have b := neg_log_one_sub_bounds hu
  rw [e, neg_neg] at b
  refine ⟨by linarith [b.1], ?_⟩
  rw [mul_comm, ← div_div]
  linarith [b.2]

end PhysicsMath.Electromagnetism.ParticleBeams
