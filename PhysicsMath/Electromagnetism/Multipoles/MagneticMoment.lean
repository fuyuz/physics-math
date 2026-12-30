module

public import PhysicsMath.Electromagnetism.Multipoles.Expansion
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# The magnetic moment of a stationary current

A stationary current of bounded extent has no monopole: `∫j = 0`. Its first moments are
antisymmetric, `∫ y_i j_k = ε_ikl μ_l` with the magnetic moment `μ = (1/2) ∫ y × j`. Far away the
vector potential is `A = μ × x/(4π|x|³)`, and in a uniform field the current feels no force and the
torque `μ × B`.

## Physical assumptions
- **The current is given** and stationary, `∇ · j = 0`; it is continuously differentiable with
  compact support.
- **Magnetostatics**: the vector potential in Coulomb gauge is `A_k = newtonPotential j_k`, the
  solution of `-ΔA = j` (`laplacian_newtonPotential`).
- **The Lorentz force density** `j × B` in a given external field.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `magneticMoment j`

## Main results
- `integral_current_eq_zero`, `integral_coordinate_mul_current`
- `force_uniform_magnetic`, `torque_uniform_magnetic`
- `abs_vectorPotential_sub_le`

## References
- J. D. Jackson, *Classical Electrodynamics*, §5.6, §5.7
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §44
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped Real

namespace PhysicsMath.Electromagnetism.Multipoles

variable {j : Space → Space} {s : ℝ} {x B : Space}

/-- A stationary current: continuously differentiable, of compact support and without sources. -/
structure IsStationaryCurrent (j : Space → Space) : Prop where
  contDiff : ∀ k, ContDiff ℝ 1 fun y => j y k
  compact : HasCompactSupport j
  /-- `∇ · j = 0`. -/
  divergence : ∀ y, ∑ i, partialDeriv i (fun z => j z i) y = 0

namespace IsStationaryCurrent

theorem compact_component (h : IsStationaryCurrent j) (k : Fin 3) :
    HasCompactSupport fun y => j y k :=
  h.compact.comp_left (g := fun v : Space => v k) rfl

theorem integrable_mul (h : IsStationaryCurrent j) {f : Space → ℝ} (hf : Continuous f)
    (k : Fin 3) : Integrable fun y => f y * j y k :=
  (hf.mul (h.contDiff k).continuous).integrable_of_hasCompactSupport
    (h.compact_component k).mul_left

/-- `∫ j · ∇g = 0`. -/
theorem integral_gradient_mul (h : IsStationaryCurrent j) {g : Space → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ y, ∑ i, partialDeriv i g y * j y i = 0 := by
  have hi : ∀ i, Integrable fun y => partialDeriv i g y * j y i := fun i =>
    h.integrable_mul (continuous_partialDeriv hg) i
  have hi' : ∀ i, Integrable fun y => g y * partialDeriv i (fun z => j z i) y := fun i =>
    (hg.continuous.mul (continuous_partialDeriv (h.contDiff i))).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (h.compact_component i)).mul_left
  have e : ∀ i, ∫ y, partialDeriv i g y * j y i
      = -∫ y, g y * partialDeriv i (fun z => j z i) y := fun i => by
    rw [integral_mul_partialDeriv hg (h.contDiff i) (h.compact_component i), neg_neg]
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [e, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => hi' i]
  simp only [← Finset.mul_sum, h.divergence, mul_zero, integral_zero, neg_zero]

end IsStationaryCurrent

private theorem partialDeriv_coordinate (i k : Fin 3) (y : Space) :
    partialDeriv k (fun z : Space => z i) y = if i = k then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) i y).fderiv]
  simp [Pi.single_apply]

/-- A stationary current of bounded extent has no total current. -/
theorem integral_current_eq_zero (h : IsStationaryCurrent j) (i : Fin 3) : ∫ y, j y i = 0 := by
  have := h.integral_gradient_mul (g := fun y => y i) (contDiff_pi.1 contDiff_id i)
  simpa only [partialDeriv_coordinate, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] using this

/-- The first moments of a stationary current are antisymmetric. -/
theorem integral_coordinate_mul_current_antisymm (h : IsStationaryCurrent j) (i k : Fin 3) :
    (∫ y, y i * j y k) = -∫ y, y k * j y i := by
  have hg : ContDiff ℝ 1 fun y : Space => y i * y k :=
    (contDiff_pi.1 contDiff_id i).mul (contDiff_pi.1 contDiff_id k)
  have hd : ∀ (y : Space) (m : Fin 3), partialDeriv m (fun y : Space => y i * y k) y
      = (if i = m then y k else 0) + if k = m then y i else 0 := fun y m => by
    rw [partialDeriv_mul (hasFDerivAt_apply i y).differentiableAt
      (hasFDerivAt_apply k y).differentiableAt, partialDeriv_coordinate, partialDeriv_coordinate]
    split_ifs <;> simp
  have := h.integral_gradient_mul hg
  simp only [hd, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at this
  rw [integral_add (h.integrable_mul (continuous_apply k) i)
    (h.integrable_mul (continuous_apply i) k)] at this
  exact eq_neg_of_add_eq_zero_right this

/-- The magnetic moment `μ = (1/2) ∫ y × j`. -/
noncomputable def magneticMoment (j : Space → Space) : Space :=
  fun i => (∫ y, (y ⨯₃ j y) i) / 2

/-- The first moments in terms of the magnetic moment: `∫ y_i j_k = ε_ikl μ_l`. -/
theorem integral_coordinate_mul_current (h : IsStationaryCurrent j) :
    (Matrix.of fun i k => ∫ y, y i * j y k)
      = !![0, magneticMoment j 2, -magneticMoment j 1;
           -magneticMoment j 2, 0, magneticMoment j 0;
           magneticMoment j 1, -magneticMoment j 0, 0] := by
  set M : Fin 3 → Fin 3 → ℝ := fun i k => ∫ y, y i * j y k with hM
  have anti : ∀ i k, M i k = -M k i := integral_coordinate_mul_current_antisymm h
  have diag : ∀ i, M i i = 0 := fun i => by linarith [anti i i]
  have hm : ∀ a b : Fin 3, ∫ y, (y a * j y b - y b * j y a) = 2 * M a b := fun a b => by
    rw [integral_sub (h.integrable_mul (continuous_apply a) b)
      (h.integrable_mul (continuous_apply b) a)]
    change M a b - M b a = 2 * M a b
    rw [anti b a]
    ring
  have m0 : magneticMoment j 0 = M 1 2 := by
    simp only [magneticMoment, cross_apply, Matrix.cons_val_zero, hm]
    ring
  have m1 : magneticMoment j 1 = M 2 0 := by
    simp only [magneticMoment, cross_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hm]
    ring
  have m2 : magneticMoment j 2 = M 0 1 := by
    simp only [magneticMoment, cross_apply, Matrix.cons_val, hm]
    ring
  ext a b
  rw [m0, m1, m2, of_apply]
  fin_cases a <;> fin_cases b <;> simp [diag] <;> exact anti _ _

/-- A uniform magnetic field exerts no force on a stationary current of bounded extent. -/
theorem force_uniform_magnetic (h : IsStationaryCurrent j) (B : Space) (i : Fin 3) :
    ∫ y, (j y ⨯₃ B) i = 0 := by
  have im : ∀ (k : Fin 3) (c : ℝ), Integrable fun y => c * j y k := fun k c =>
    h.integrable_mul continuous_const k
  have key : ∀ a b : Fin 3, ∫ y, (j y a * B b - j y b * B a) = 0 := by
    intro a b
    simp only [mul_comm (j _ a), mul_comm (j _ b)]
    rw [integral_sub (im _ _) (im _ _), integral_const_mul, integral_const_mul,
      integral_current_eq_zero h, integral_current_eq_zero h, mul_zero, mul_zero, sub_zero]
  fin_cases i <;>
    simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> exact key _ _

/-- **The torque on a current in a uniform field is `μ × B`.** -/
theorem torque_uniform_magnetic (h : IsStationaryCurrent j) (B : Space) (i : Fin 3) :
    ∫ y, (y ⨯₃ (j y ⨯₃ B)) i = (magneticMoment j ⨯₃ B) i := by
  have m : ∀ a b : Fin 3, ∫ y, y a * j y b
      = !![0, magneticMoment j 2, -magneticMoment j 1;
           -magneticMoment j 2, 0, magneticMoment j 0;
           magneticMoment j 1, -magneticMoment j 0, 0] a b := fun a b => by
    rw [← integral_coordinate_mul_current h, of_apply]
  have ib : ∀ (a b : Fin 3) (c : ℝ), Integrable fun y => c * (y a * j y b) := fun a b c =>
    (h.integrable_mul (continuous_apply a) b).const_mul c
  -- `(y × (j × B))_c = y_a (j_c B_a - j_a B_c) - y_b (j_b B_c - j_c B_b)`
  have t : ∀ a b c : Fin 3, ∫ y, (y a * (j y c * B a - j y a * B c)
        - y b * (j y b * B c - j y c * B b))
      = B a * (∫ y, y a * j y c) - B c * (∫ y, y a * j y a)
        - (B c * (∫ y, y b * j y b) - B b * (∫ y, y b * j y c)) := by
    intro a b c
    have e : ∀ y : Space, y a * (j y c * B a - j y a * B c) - y b * (j y b * B c - j y c * B b)
        = B a * (y a * j y c) - B c * (y a * j y a)
          - (B c * (y b * j y b) - B b * (y b * j y c)) := fun y => by ring
    simp only [e]
    rw [integral_sub (by exact (ib a c _).sub (ib a a _)) (by exact (ib b b _).sub (ib b c _)),
      integral_sub (ib _ _ _) (ib _ _ _), integral_sub (ib _ _ _) (ib _ _ _)]
    simp only [integral_const_mul]
  fin_cases i <;>
    simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, t, m, of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] <;> ring

/-- **The dipole field of a current**: outside the ball of radius `s` that contains it,
`|A_k - (μ × x)_k/(4π|x|³)| ≤ (1/4π) s²/(r²(r - s)) ∫|j_k|`. -/
theorem abs_vectorPotential_sub_le (h : IsStationaryCurrent j) (hs : ∀ y, s < radius y → j y = 0)
    (hs0 : 0 ≤ s) (hx : s < radius x) (k : Fin 3) :
    |newtonPotential (fun y => j y k) x
        - (magneticMoment j ⨯₃ x) k / (4 * π * radius x ^ 3)|
      ≤ (4 * π)⁻¹ * (s ^ 2 / (radius x ^ 2 * (radius x - s))) * ∫ y, |j y k| := by
  have hx0 : x ≠ 0 := fun h => by
    rw [h, radius_zero] at hx
    exact absurd (hs0.trans_lt hx) (lt_irrefl _)
  have hρ : Integrable fun y => j y k := by
    simpa only [one_mul] using h.integrable_mul (f := fun _ => 1) continuous_const k
  have hsk : ∀ y, s < radius y → j y k = 0 := fun y hy => by rw [hs y hy, Pi.zero_apply]
  have key := abs_newtonPotential_sub_sum_le hρ hsk hs0 hx 2
  have h0 : totalCharge (fun y => j y k) = 0 := integral_current_eq_zero h k
  have h1 : x ⬝ᵥ dipoleMoment (fun y => j y k) = (magneticMoment j ⨯₃ x) k := by
    have m : ∀ a : Fin 3, dipoleMoment (fun y => j y k) a
        = !![0, magneticMoment j 2, -magneticMoment j 1;
             -magneticMoment j 2, 0, magneticMoment j 0;
             magneticMoment j 1, -magneticMoment j 0, 0] a k := fun a => by
      rw [← integral_coordinate_mul_current h, of_apply, dipoleMoment]
    simp only [dotProduct, Fin.sum_univ_three, m]
    fin_cases k <;> simp [cross_apply] <;> ring
  rwa [Finset.sum_range_succ, Finset.sum_range_one, multipoleTerm_zero,
    multipoleTerm_one hρ hsk hx0, h0, h1, zero_div, zero_add] at key

end PhysicsMath.Electromagnetism.Multipoles
