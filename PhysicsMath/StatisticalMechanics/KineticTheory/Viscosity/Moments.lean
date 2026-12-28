module

public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.StatisticalMechanics.KineticTheory.Euler

/-!
# Moments of the correction to a Maxwell distribution

The Gaussian integrals behind `Viscosity.lean`: the density, momentum, energy, stress and heat
flux of a Maxwell distribution times the polynomial of the first order of the Chapman–Enskog
expansion.
-/

@[expose] public section

open MeasureTheory Real Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ContinuumMechanics.Thermodynamics PhysicsMath.FluidDynamics.Ideal
  PhysicsMath.FluidDynamics.Viscous
open scoped Matrix

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-! ### The correction to a Maxwell distribution -/

section Moments

variable {n θ : ℝ} (hθ : 0 < θ) (u : Velocity) (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Velocity)

/-- The quadratic part `A_ij c_i c_j` of the correction. -/
def shearPart (c : Velocity) : ℝ := ∑ i, ∑ j, A i j * (c i * c j)

/-- The odd part `(|c|²/(2θ) - 5/2) b·c` of the correction. -/
noncomputable def heatPart (θ : ℝ) (b c : Velocity) : ℝ :=
  (radiusSq c / (2 * θ) - 5 / 2) * ∑ k, b k * c k

private theorem shearPart_neg (c : Velocity) : shearPart A (-c) = shearPart A c := by
  simp [shearPart]

private theorem heatPart_neg (c : Velocity) : heatPart θ b (-c) = -heatPart θ b c := by
  have h : radiusSq (-c) = radiusSq c := by simp [radiusSq]
  simp [heatPart, h]

private theorem isPolyBounded_sum {ι : Type*} (s : Finset ι) {φ : ι → Velocity → ℝ}
    (h : ∀ i ∈ s, IsPolyBounded (φ i)) : IsPolyBounded fun v => ∑ i ∈ s, φ i v := by
  induction s using Finset.cons_induction with
  | empty => simpa using isPolyBounded_const (d := 3) 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self _ _)).add
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

include hθ

private theorem int_cc (i j : Fin 3) :
    Integrable fun v => (v i - u i) * (v j - u j) * maxwellian n u θ v :=
  integrable_mul_maxwellian hθ n u
    ((isPolyBounded_sub_apply u i).mul (isPolyBounded_sub_apply u j)) (by fun_prop)

omit hθ in
theorem continuous_radiusSq_sub : Continuous fun v : Velocity => radiusSq (v - u) := by
  unfold radiusSq; fun_prop

theorem int_shear (φ : Velocity → ℝ) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * shearPart A (v - u) * maxwellian n u θ v := by
  refine integrable_mul_maxwellian hθ n u (hφ.mul ?_) (hφc.mul ?_)
  · exact isPolyBounded_sum _ fun i _ => isPolyBounded_sum _ fun j _ =>
      (isPolyBounded_const (A i j)).mul
        ((isPolyBounded_sub_apply u i).mul (isPolyBounded_sub_apply u j))
  · unfold shearPart
    simp only [Pi.sub_apply]
    fun_prop

private theorem int_heat (φ : Velocity → ℝ) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * heatPart θ b (v - u) * maxwellian n u θ v := by
  refine integrable_mul_maxwellian hθ n u (hφ.mul ?_) (hφc.mul ?_)
  · have h : IsPolyBounded fun v : Velocity => radiusSq (v - u) / (2 * θ) - 5 / 2 := by
      have := (isPolyBounded_radiusSq_sub u).mul (isPolyBounded_const (2 * θ)⁻¹)
      exact (this.sub (isPolyBounded_const (5 / 2)))
    exact h.mul (isPolyBounded_sum _ fun k _ =>
      (isPolyBounded_const (b k)).mul (isPolyBounded_sub_apply u k))
  · have hr := continuous_radiusSq_sub u
    unfold heatPart
    simp only [Pi.sub_apply]
    fun_prop

/-- Moments of the shear part, by the fourth moments of the Maxwell distribution. -/
theorem integral_cc_shear (p q : Fin 3) :
    ∫ v, (v p - u p) * (v q - u q) * shearPart A (v - u) * maxwellian n u θ v
      = n * θ ^ 2 * ((if p = q then A.trace else 0) + A p q + A q p) := by
  have hi : ∀ i j : Fin 3, Integrable fun v => A i j
      * ((v p - u p) * (v q - u q) * (v i - u i) * (v j - u j) * maxwellian n u θ v) :=
    fun i j => (integrable_mul_maxwellian hθ n u ((((isPolyBounded_sub_apply u p).mul
      (isPolyBounded_sub_apply u q)).mul (isPolyBounded_sub_apply u i)).mul
      (isPolyBounded_sub_apply u j)) (by fun_prop)).const_mul _
  have e : (fun v => (v p - u p) * (v q - u q) * shearPart A (v - u) * maxwellian n u θ v)
      = fun v => ∑ i, ∑ j, A i j
        * ((v p - u p) * (v q - u q) * (v i - u i) * (v j - u j) * maxwellian n u θ v) := by
    funext v
    simp only [shearPart, Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul,
    integral_sub_fourth_maxwellian hθ]
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.trace, Fin.sum_univ_three] <;> ring

theorem integral_shear :
    ∫ v, shearPart A (v - u) * maxwellian n u θ v = n * θ * A.trace := by
  have hi : ∀ i j : Fin 3,
      Integrable fun v => A i j * ((v i - u i) * (v j - u j) * maxwellian n u θ v) :=
    fun i j => (int_cc hθ u i j).const_mul _
  have e : (fun v => shearPart A (v - u) * maxwellian n u θ v)
      = fun v => ∑ i, ∑ j, A i j * ((v i - u i) * (v j - u j) * maxwellian n u θ v) := by
    funext v
    simp only [shearPart, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul,
    integral_sub_mul_sub_maxwellian hθ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∫ c_p c_q |c|² M = 5 n θ² δ_pq`. -/
private theorem integral_cc_radiusSq (p q : Fin 3) :
    ∫ v, (v p - u p) * (v q - u q) * radiusSq (v - u) * maxwellian n u θ v
      = if p = q then 5 * n * θ ^ 2 else 0 := by
  have hi : ∀ a : Fin 3, Integrable fun v =>
      (v a - u a) * (v a - u a) * (v p - u p) * (v q - u q) * maxwellian n u θ v :=
    fun a => integrable_mul_maxwellian hθ n u ((((isPolyBounded_sub_apply u a).mul
      (isPolyBounded_sub_apply u a)).mul (isPolyBounded_sub_apply u p)).mul
      (isPolyBounded_sub_apply u q)) (by fun_prop)
  have e : (fun v => (v p - u p) * (v q - u q) * radiusSq (v - u) * maxwellian n u θ v)
      = fun v => ∑ a, (v a - u a) * (v a - u a) * (v p - u p) * (v q - u q)
        * maxwellian n u θ v := by
    funext v
    simp only [radiusSq, Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, integral_finsetSum _ fun a _ => hi a]
  simp only [integral_sub_fourth_maxwellian hθ]
  fin_cases p <;> fin_cases q <;> simp [Fin.sum_univ_three] <;> ring

/-- `∫ φ(|c|²) c_p (b·c) M` reduces to the diagonal. -/
theorem integral_c_heat (p : Fin 3) :
    ∫ v, (v p - u p) * heatPart θ b (v - u) * maxwellian n u θ v = 0 := by
  have h4 : ∀ k : Fin 3, Integrable fun v =>
      (v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v := fun k =>
    integrable_mul_maxwellian hθ n u (((isPolyBounded_sub_apply u p).mul
      (isPolyBounded_sub_apply u k)).mul (isPolyBounded_radiusSq_sub u))
      (by have := continuous_radiusSq_sub u; fun_prop)
  have hi : ∀ k : Fin 3, Integrable fun v => b k
      * ((2 * θ)⁻¹ * ((v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v)
        - 5 / 2 * ((v p - u p) * (v k - u k) * maxwellian n u θ v)) := fun k =>
    (((h4 k).const_mul _).sub ((int_cc hθ u p k).const_mul _)).const_mul _
  have e : (fun v => (v p - u p) * heatPart θ b (v - u) * maxwellian n u θ v)
      = fun v => ∑ k, b k
        * ((2 * θ)⁻¹ * ((v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v)
          - 5 / 2 * ((v p - u p) * (v k - u k) * maxwellian n u θ v)) := by
    funext v
    simp only [heatPart, Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_const_mul, integral_sub ((h4 k).const_mul _) ((int_cc hθ u p k).const_mul _),
    integral_const_mul, integral_const_mul, integral_cc_radiusSq hθ,
    integral_sub_mul_sub_maxwellian hθ]
  have := hθ.ne'
  split
  · field_simp; ring
  · ring

theorem integral_c_radiusSq_heat (p : Fin 3) :
    ∫ v, (v p - u p) * radiusSq (v - u) * heatPart θ b (v - u) * maxwellian n u θ v
      = 5 * n * θ ^ 2 * b p := by
  have h4 : ∀ k : Fin 3, Integrable fun v =>
      (v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v := fun k =>
    integrable_mul_maxwellian hθ n u (((isPolyBounded_sub_apply u p).mul
      (isPolyBounded_sub_apply u k)).mul (isPolyBounded_radiusSq_sub u))
      (by have := continuous_radiusSq_sub u; fun_prop)
  have h6 : ∀ k : Fin 3, Integrable fun v =>
      (v p - u p) * (v k - u k) * radiusSq (v - u) ^ 2 * maxwellian n u θ v := fun k => by
    refine integrable_mul_maxwellian hθ n u (((isPolyBounded_sub_apply u p).mul
      (isPolyBounded_sub_apply u k)).mul ?_)
      (by have := continuous_radiusSq_sub u; fun_prop)
    simpa only [sq] using (isPolyBounded_radiusSq_sub u).mul (isPolyBounded_radiusSq_sub u)
  have hi : ∀ k : Fin 3, Integrable fun v => b k
      * ((2 * θ)⁻¹ * ((v p - u p) * (v k - u k) * radiusSq (v - u) ^ 2 * maxwellian n u θ v)
        - 5 / 2 * ((v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v)) :=
    fun k => (((h6 k).const_mul _).sub ((h4 k).const_mul _)).const_mul _
  have e : (fun v => (v p - u p) * radiusSq (v - u) * heatPart θ b (v - u)
        * maxwellian n u θ v)
      = fun v => ∑ k, b k
        * ((2 * θ)⁻¹ * ((v p - u p) * (v k - u k) * radiusSq (v - u) ^ 2 * maxwellian n u θ v)
          - 5 / 2 * ((v p - u p) * (v k - u k) * radiusSq (v - u) * maxwellian n u θ v)) := by
    funext v
    simp only [heatPart, Finset.mul_sum, Finset.sum_mul, Pi.sub_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_finsetSum _ fun k _ => hi k, Finset.sum_eq_single p]
  · rw [integral_const_mul, integral_sub ((h6 p).const_mul _) ((h4 p).const_mul _),
      integral_const_mul, integral_const_mul, integral_sub_mul_sub_mul_sq_sq_maxwellian hθ,
      integral_cc_radiusSq hθ, ite_eq_left_of_eq_true _ _ (eq_self p),
      ite_eq_left_of_eq_true _ _ (eq_self p)]
    have := hθ.ne'
    field_simp
    ring
  · intro k _ hk
    rw [integral_const_mul, integral_sub ((h6 k).const_mul _) ((h4 k).const_mul _),
      integral_const_mul, integral_const_mul, integral_sub_mul_sub_mul_sq_sq_maxwellian hθ,
      integral_cc_radiusSq hθ, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hk)),
      ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hk))]
    ring
  · simp

/-! #### The moments of the whole correction -/

theorem int_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * (shearPart A (v - u) + heatPart θ b (v - u))
      * maxwellian n u θ v := by
  refine ((int_shear hθ u A φ hφ hφc (n := n)).add
    (int_heat hθ u b φ hφ hφc (n := n))).congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply]
  ring

/-- The moment with a weight that is even about the mean sees only the shear part, with an odd
weight only the heat part. -/
theorem integral_even_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ)
    (hφc : Continuous φ) (heven : ∀ c, φ (-c + u) = φ (c + u)) :
    ∫ v, φ v * (shearPart A (v - u) + heatPart θ b (v - u)) * maxwellian n u θ v
      = ∫ v, φ v * shearPart A (v - u) * maxwellian n u θ v := by
  have h0 : ∫ v, φ v * heatPart θ b (v - u) * maxwellian n u θ v = 0 :=
    integral_mul_maxwellian_of_odd n u θ (h := fun v => φ v * heatPart θ b (v - u)) fun c => by
      simp only [add_sub_cancel_right, heatPart_neg, heven, mul_neg]
  have e : (fun v => φ v * (shearPart A (v - u) + heatPart θ b (v - u)) * maxwellian n u θ v)
      = fun v => φ v * shearPart A (v - u) * maxwellian n u θ v
        + φ v * heatPart θ b (v - u) * maxwellian n u θ v := by
    funext v; ring
  rw [e, integral_add (int_shear hθ u A φ hφ hφc) (int_heat hθ u b φ hφ hφc), h0, add_zero]

theorem integral_odd_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ)
    (hφc : Continuous φ) (hodd : ∀ c, φ (-c + u) = -φ (c + u)) :
    ∫ v, φ v * (shearPart A (v - u) + heatPart θ b (v - u)) * maxwellian n u θ v
      = ∫ v, φ v * heatPart θ b (v - u) * maxwellian n u θ v := by
  have h0 : ∫ v, φ v * shearPart A (v - u) * maxwellian n u θ v = 0 :=
    integral_mul_maxwellian_of_odd n u θ (h := fun v => φ v * shearPart A (v - u)) fun c => by
      simp only [add_sub_cancel_right, shearPart_neg, hodd, neg_mul]
  have e : (fun v => φ v * (shearPart A (v - u) + heatPart θ b (v - u)) * maxwellian n u θ v)
      = fun v => φ v * shearPart A (v - u) * maxwellian n u θ v
        + φ v * heatPart θ b (v - u) * maxwellian n u θ v := by
    funext v; ring
  rw [e, integral_add (int_shear hθ u A φ hφ hφc) (int_heat hθ u b φ hφ hφc), h0, zero_add]

end Moments

end PhysicsMath.StatisticalMechanics.KineticTheory
