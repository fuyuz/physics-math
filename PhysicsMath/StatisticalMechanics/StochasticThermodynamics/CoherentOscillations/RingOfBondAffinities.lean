module

public import PhysicsMath.Mathematics.RealRootedEstimates
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.CurrentFormula

/-!
# The ring with given probabilities, current and bond affinities

A ring can be described by its stationary distribution `p`, its stationary current `J > 0` and the
affinities `α i = log (p i a i / (p (i + 1) b i)) > 0` of its bonds instead of its rates. The fluxes
over a bond are `F = J / (1 - e^{-α})` and `G = J / (e^α - 1)`, so the rates are `a i = F i / p i`
and `b i = G i / p (i + 1)`. In these variables the equation for the exponents of the modes,
multiplied by `∏ p`, is a determinant that is a polynomial in the `p i`. So it still makes sense if
some of the probabilities vanish, and its slope at zero does not depend on `p`.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main definitions
- `SingleCycle.forwardFlux`, `SingleCycle.backwardFlux`: the fluxes over a bond
- `SingleCycle.ofBonds`: the ring with given `p`, `J` and `α`
- `SingleCycle.bondMatrix`: the matrix of the equation for the modes

## Main results
- `SingleCycle.stationary_ofBonds`, `SingleCycle.current_ofBonds`, `SingleCycle.affinity_ofBonds`:
  **the ring has the given distribution, current and affinity**
- `SingleCycle.prod_mul_discriminant_sub`: `(∏ p) (D(x) - D(0))` is the determinant of `bondMatrix`
- `SingleCycle.prod_mul_derivative_discriminant`: `(∏ p) D'(0) = (∏ F - ∏ G) / J`
-/

@[expose] public section

open Finset Polynomial

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Canonical Mathematics

variable {N : ℕ} {J : ℝ} {p α : ZMod N → ℝ}

/-- The flux `J / (1 - e^{-α})` in the direction of the current over a bond with the affinity
`α`. -/
noncomputable def forwardFlux (J α : ℝ) : ℝ := J * Real.exp α / (Real.exp α - 1)

/-- The flux `J / (e^α - 1)` against the current over a bond with the affinity `α`. -/
noncomputable def backwardFlux (J α : ℝ) : ℝ := J / (Real.exp α - 1)

private theorem exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 :=
  sub_pos.2 (Real.one_lt_exp_iff.2 hx)

theorem forwardFlux_pos (hJ : 0 < J) {x : ℝ} (hx : 0 < x) : 0 < forwardFlux J x :=
  div_pos (mul_pos hJ (Real.exp_pos x)) (exp_sub_one_pos hx)

theorem backwardFlux_pos (hJ : 0 < J) {x : ℝ} (hx : 0 < x) : 0 < backwardFlux J x :=
  div_pos hJ (exp_sub_one_pos hx)

theorem forwardFlux_sub {x : ℝ} (hx : 0 < x) : forwardFlux J x - backwardFlux J x = J := by
  have := (exp_sub_one_pos hx).ne'
  rw [forwardFlux, backwardFlux]
  field_simp

/-- `F + G = J coth (x/2)`. -/
theorem forwardFlux_add {x : ℝ} (hx : 0 < x) :
    forwardFlux J x + backwardFlux J x = J / Real.tanh (x / 2) := by
  have h1 := (exp_sub_one_pos hx).ne'
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by rw [← Real.exp_add, add_halves]
  have h3 := (Real.exp_pos (x / 2)).ne'
  have h4 : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, h2]
    field_simp
  rw [h4, forwardFlux, backwardFlux, div_div_eq_mul_div]
  field_simp

theorem forwardFlux_eq (x : ℝ) : forwardFlux J x = Real.exp x * backwardFlux J x := by
  rw [forwardFlux, backwardFlux]
  ring

/-- The ring with the stationary distribution `p`, the current `J` and the affinities `α i` of the
bonds. -/
noncomputable def ofBonds (hN : 3 ≤ N) (hJ : 0 < J) (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < α i) :
    SingleCycle N where
  a i := forwardFlux J (α i) / p i
  b i := backwardFlux J (α i) / p (i + 1)
  three_le := hN
  a_pos i := div_pos (forwardFlux_pos hJ (hα i)) (hp i)
  b_pos i := div_pos (backwardFlux_pos hJ (hα i)) (hp (i + 1))

variable (hN : 3 ≤ N) (hJ : 0 < J) (hp : ∀ i, 0 < p i) (hα : ∀ i, 0 < α i)

theorem mul_ofBonds_a (i : ZMod N) : p i * (ofBonds hN hJ hp hα).a i = forwardFlux J (α i) :=
  mul_div_cancel₀ _ (hp i).ne'

theorem mul_ofBonds_b (i : ZMod N) :
    p (i + 1) * (ofBonds hN hJ hp hα).b i = backwardFlux J (α i) :=
  mul_div_cancel₀ _ (hp (i + 1)).ne'

variable [NeZero N]

/-- **The stationary distribution is `p`.** -/
theorem stationary_ofBonds (hsum : ∑ i, p i = 1) : (ofBonds hN hJ hp hα).stationary = p := by
  refine (eq_stationaryDistribution (ofBonds hN hJ hp hα).isRateMatrix
    (ofBonds hN hJ hp hα).isIrreducible ⟨fun i => (hp i).le, hsum⟩ fun i => ?_).symm
  have h1 := mul_ofBonds_b hN hJ hp hα (i - 1)
  rw [sub_add_cancel] at h1
  rw [masterRHS_rates, mul_ofBonds_a, mul_ofBonds_a, mul_ofBonds_b, h1, forwardFlux_sub (hα _),
    forwardFlux_sub (hα _), sub_self]

/-- **The current is `J`.** -/
theorem current_ofBonds (hsum : ∑ i, p i = 1) : (ofBonds hN hJ hp hα).current = J := by
  rw [← (ofBonds hN hJ hp hα).stationary_mul_sub 0, stationary_ofBonds hN hJ hp hα hsum,
    mul_ofBonds_a, mul_ofBonds_b, forwardFlux_sub (hα _)]

/-- **The affinity is the sum of the `α i`.** -/
theorem affinity_ofBonds (hsum : ∑ i, p i = 1) :
    (ofBonds hN hJ hp hα).affinity = ∑ i, α i := by
  rw [affinity_eq_sum_log_flux, stationary_ofBonds hN hJ hp hα hsum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_ofBonds_a, mul_ofBonds_b, forwardFlux_eq,
    mul_div_cancel_right₀ _ (backwardFlux_pos hJ (hα i)).ne', Real.log_exp]

/-- The matrix `x p - M` of the ring, where `M` is the matrix of the master equation for the
variables `v i / p i`. It is defined for probabilities that vanish, too. -/
noncomputable def bondMatrix (J : ℝ) (p α : ZMod N → ℝ) (x : ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  cyclicTridiagonal
    (fun i => x * p i + forwardFlux J (α i) + backwardFlux J (α (i - 1)))
    (fun i => -(backwardFlux J (α i) : ℂ)) fun i => -(forwardFlux J (α i) : ℂ)

/-- `(∏ p) (D(x) - D(0))` is the determinant of this matrix. -/
theorem prod_mul_discriminant_sub (x : ℂ) :
    ((∏ i, p i : ℝ) : ℂ) * (aeval x (ofBonds hN hJ hp hα).discriminant
      - aeval (0 : ℂ) (ofBonds hN hJ hp hα).discriminant) = (bondMatrix J p α x).det := by
  set S := ofBonds hN hJ hp hα with hS
  have h1 := S.det_eq_discriminant (α := fun i => (S.b i : ℂ)) (β := fun i => (S.a i : ℂ))
    (fun i => mul_comm _ _) x
  have h2 : bondMatrix J p α x = cyclicTridiagonal (fun i => x + (S.a i + S.b (i - 1)))
      (fun i => -(S.b i : ℂ)) (fun i => -(S.a i : ℂ)) * Matrix.diagonal fun i => (p i : ℂ) := by
    ext i j
    rw [Matrix.mul_diagonal, bondMatrix, cyclicTridiagonal_apply, cyclicTridiagonal_apply]
    split_ifs with h3 h4 h5
    · have e1 := mul_ofBonds_b hN hJ hp hα (i - 1)
      rw [sub_add_cancel] at e1
      rw [h3, ← mul_ofBonds_a hN hJ hp hα i, ← e1]
      push_cast
      ring
    · rw [h4, ← mul_ofBonds_b hN hJ hp hα i]
      push_cast
      ring
    · rw [← mul_ofBonds_a hN hJ hp hα j]
      push_cast
      ring
    · rw [zero_mul]
  rw [h2, Matrix.det_mul, Matrix.det_diagonal, h1, aeval_zero_discriminant]
  push_cast
  ring

/-- The slope of `(∏ p) D` at zero does not depend on the probabilities. -/
theorem prod_mul_derivative_discriminant (hsum : ∑ i, p i = 1) :
    (∏ i, p i) * (ofBonds hN hJ hp hα).discriminant.derivative.eval 0
      = (∏ i, forwardFlux J (α i) - ∏ i, backwardFlux J (α i)) / J := by
  have h1 := (ofBonds hN hJ hp hα).current_mul_derivative
  rw [current_ofBonds hN hJ hp hα hsum] at h1
  have h2 : ∏ i, p (i + 1) = ∏ i, p i := Equiv.prod_comp (Equiv.addRight (1 : ZMod N)) p
  rw [eq_div_iff hJ.ne', ← prod_congr rfl fun i _ => mul_ofBonds_a hN hJ hp hα i,
    ← prod_congr rfl fun i _ => mul_ofBonds_b hN hJ hp hα i, prod_mul_distrib, prod_mul_distrib, h2]
  linear_combination (∏ i, p i) * h1

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
