module

public import PhysicsMath.FluidDynamics.Viscous.NavierStokes
public import PhysicsMath.StatisticalMechanics.KineticTheory.Euler

/-!
# Viscosity and heat conduction from the relaxation-time model

The relaxation-time model reads `f = M_f - τ (∂_t + v·∇ + g·∇_v) f`. The first term of an expansion
in `τ` (Chapman–Enskog) replaces `f` on the right by a local Maxwell distribution `M` with fields
that obey Euler's equations:

`f₁ = -τ (∂_t + v·∇ + g·∇_v) M`.

Eliminating the time derivatives by Euler's equations gives, with `c = v - u`, `θ = T/m`,

`f₁ = -τ M [(c_i c_j - |c|² δ_ij/3) ∂_j u_i / θ + (|c|²/(2θ) - 5/2) c_i ∂_i θ / θ]`.

Its stress and heat flux are exactly those of a Newtonian fluid with the viscosity `μ = p τ`, no
bulk viscosity, and Fourier's law with `κ = (5/2) p τ / m`.

**These are identities for the first-order term `f₁`, not a theorem about solutions.** It is not
proved here that solutions of the relaxation-time model (or of the Boltzmann equation) are close to
`M + f₁`, that the expansion converges, or that the fields of solutions obey the Navier–Stokes
equations in a limit of small `τ`.

## Physical assumptions
- The fields `n`, `u`, `θ` of the local Maxwell distribution obey Euler's equations
  (`SolvesEulerFields`), as the fields of a solution in local equilibrium do
  (`Euler.lean`).
- The form of `f₁`, which comes from the relaxation-time model (`SolvesRelaxationTime`).

## Main results
- `firstOrderTerm_eq`
- `integral_firstOrderTerm_quadratic`: `f₁` does not change density, momentum and energy
- `stress_firstOrderTerm`, `newtonianStress_firstOrderTerm`: the viscous stress
- `heatFlux_firstOrderTerm`, `isFourierHeatFlux_firstOrderTerm`: Fourier's law

## References
- P. L. Bhatnagar, E. P. Gross, M. Krook, *A model for collision processes in gases*,
  Phys. Rev. **94** (1954) 511
- S. Chapman, T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*
- E. M. Lifshitz, L. P. Pitaevskii, *Physical Kinetics*, §6–§8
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
private def shearPart (c : Velocity) : ℝ := ∑ i, ∑ j, A i j * (c i * c j)

/-- The odd part `(|c|²/(2θ) - 5/2) b·c` of the correction. -/
private noncomputable def heatPart (θ : ℝ) (b c : Velocity) : ℝ :=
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
private theorem continuous_radiusSq_sub : Continuous fun v : Velocity => radiusSq (v - u) := by
  unfold radiusSq; fun_prop

private theorem int_shear (φ : Velocity → ℝ) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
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
private theorem integral_cc_shear (p q : Fin 3) :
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

private theorem integral_shear :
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
private theorem integral_c_heat (p : Fin 3) :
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

private theorem integral_c_radiusSq_heat (p : Fin 3) :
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

private theorem int_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ) (hφc : Continuous φ) :
    Integrable fun v => φ v * (shearPart A (v - u) + heatPart θ b (v - u))
      * maxwellian n u θ v := by
  refine ((int_shear hθ u A φ hφ hφc (n := n)).add
    (int_heat hθ u b φ hφ hφc (n := n))).congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply]
  ring

/-- The moment with a weight that is even about the mean sees only the shear part, with an odd
weight only the heat part. -/
private theorem integral_even_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ)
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

private theorem integral_odd_corr (φ : Velocity → ℝ) (hφ : IsPolyBounded φ)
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

/-! ### The first-order term -/

variable {g : VectorField} {n θ τ : ScalarField} {u : VectorField} {m : ℝ}

/-- The local Maxwell distribution with the fields `n`, `u`, `θ`. -/
noncomputable def maxwellianField (n : ScalarField) (u : VectorField) (θ : ScalarField) :
    PhaseDensity := fun y => maxwellian (n y) (u y) (θ y)

/-- The **first-order term** of the expansion of the relaxation-time model in `τ`:
`f₁ = -τ (∂_t + v·∇ + g·∇_v) M`. -/
noncomputable def firstOrderTerm (τ : ScalarField) (g : VectorField) (M : PhaseDensity) :
    PhaseDensity := fun y v => -(τ y) * transportTerm g M y v

/-- **Euler's equations of an ideal monatomic gas** for the number density `n`, the velocity `u`
and the variance `θ = T/m`: continuity, momentum with the pressure `p = m n θ` and the body force
`g`, and `Dθ/Dt = -(2/3) θ ∇·u`. -/
structure SolvesEulerFields (m : ℝ) (g : VectorField) (n : ScalarField) (u : VectorField)
    (θ : ScalarField) : Prop where
  contDiff_density : ContDiff ℝ 1 n
  contDiff_variance : ContDiff ℝ 1 θ
  density_pos : ∀ y, 0 < n y
  variance_pos : ∀ y, 0 < θ y
  continuity : SolvesContinuity (fun y => m * n y) u
  momentum : SolvesEuler (fun y => m * n y) u (fun y => m * n y * θ y) g
  variance : ∀ y, materialDeriv u θ y = -(2 / 3) * θ y * spatialDiv u y

/-- The fields of a solution of the Boltzmann equation in local equilibrium obey these
equations. -/
theorem SolvesBoltzmann.solvesEulerFields {B : Velocity → Velocity → ℝ} {f : PhaseDensity}
    (hf : SolvesBoltzmann B g f) (h : IsLocalMaxwellian f n u θ) (hd : HasGaussianDecay f)
    (hg : Continuous g) (m : ℝ) : SolvesEulerFields m g n u θ :=
  ⟨(h.contDiff hd).1, (h.contDiff hd).2.2, h.density_pos, h.variance_pos,
    hf.solvesContinuity_of_maxwellian h hd m, hf.solvesEuler_of_maxwellian h hd m hg,
    hf.variance_of_maxwellian h hd hg⟩

/-- The velocity gradient without its trace, divided by `θ`. -/
private noncomputable def shearMatrix (u : VectorField) (θ : ScalarField) (y : Event) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (θ y)⁻¹ • (gradient u y - (spatialDiv u y / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

private theorem trace_shearMatrix (u : VectorField) (θ : ScalarField) (y : Event) :
    (shearMatrix u θ y).trace = 0 := by
  rw [shearMatrix, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    trace_gradient]
  simp

/-- The logarithmic temperature gradient `∂_i θ / θ`. -/
private noncomputable def heatVector (θ : ScalarField) (y : Event) : Velocity :=
  (θ y)⁻¹ • spatialGradient θ y

/-- The derivative of a local Maxwell distribution along a direction of spacetime. -/
private theorem fderiv_maxwellianField {m : ℝ} (h : SolvesEulerFields m g n u θ) (y e : Event)
    (v : Velocity) :
    fderiv ℝ (fun z => maxwellianField n u θ z v) y e
      = maxwellianField n u θ y v * (fderiv ℝ n y e / n y
        + (radiusSq (v - u y) / (2 * θ y) - 3 / 2) * (fderiv ℝ θ y e / θ y)
        + ∑ i, (v i - u y i) * fderiv ℝ (fun z => u z i) y e / θ y) := by
  have hu := h.continuity.contDiff_velocity
  have hn0 := (h.density_pos y).ne'
  have hθ0 := (h.variance_pos y).ne'
  have hθp := h.variance_pos y
  have hform : (fun z => maxwellianField n u θ z v) =ᶠ[nhds y] fun z =>
      exp (log (n z) - 3 / 2 * log (2 * π * θ z) - (∑ i, (v i - u z i) ^ 2) * (2 * θ z)⁻¹) := by
    refine Eventually.of_forall fun z => ?_
    have h1 := h.density_pos z
    have h2 := h.variance_pos z
    have h3 : 0 < 2 * π * θ z := by positivity
    have h4 : √(2 * π * θ z) ^ 3 = exp (3 / 2 * log (2 * π * θ z)) := by
      rw [← rpow_natCast, sqrt_eq_rpow, ← rpow_mul h3.le, rpow_def_of_pos h3]
      congr 1
      push_cast
      ring
    simp only [maxwellianField, maxwellian, radiusSq, Pi.sub_apply]
    rw [exp_sub, exp_sub, exp_log h1, ← h4, div_eq_mul_inv _ (exp _), ← exp_neg]
    congr 2
    ring
  have dn := (h.contDiff_density.differentiable one_ne_zero y).hasFDerivAt
  have dθ := (h.contDiff_variance.differentiable one_ne_zero y).hasFDerivAt
  have du : ∀ i, HasFDerivAt (fun z => u z i) (fderiv ℝ (fun z => u z i) y) y := fun i =>
    ((contDiff_pi.1 hu i).differentiable one_ne_zero y).hasFDerivAt
  have d1 := dn.log hn0
  have d2 := ((dθ.const_mul (2 * π)).log
    (by positivity : 2 * π * θ y ≠ 0)).const_mul (3 / 2 : ℝ)
  have dS := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ((du i).const_sub (v i)).pow 2
  have dI := (hasDerivAt_inv (by positivity : 2 * θ y ≠ 0)).comp_hasFDerivAt
    (f := fun z => 2 * θ z) y (dθ.const_mul 2)
  have d := ((d1.sub d2).sub (dS.mul dI)).exp
  have hval : maxwellianField n u θ y v = exp (log (n y) - 3 / 2 * log (2 * π * θ y)
      - (∑ i, (v i - u y i) ^ 2) * (2 * θ y)⁻¹) := hform.self_of_nhds
  rw [hform.fderiv_eq, hval]
  refine (congrArg (fun L : Event →L[ℝ] ℝ => L e) d.fderiv).trans ?_
  have hr : radiusSq (v - u y) = ∑ i, (v i - u y i) ^ 2 := rfl
  simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply, _root_.smul_apply,
    _root_.sub_apply, _root_.add_apply, _root_.neg_apply, smul_eq_mul, hr,
    Fin.sum_univ_three, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  congr 1
  have := pi_ne_zero
  field_simp
  ring

/-- The derivative of a Maxwell distribution with respect to the velocity. -/
private theorem partialDeriv_maxwellian {n θ : ℝ} (u v : Velocity) (i : Fin 3) :
    partialDeriv i (maxwellian n u θ) v = maxwellian n u θ v * (-(v i - u i) / θ) := by
  have dS : HasFDerivAt (fun w : Velocity => radiusSq (w - u))
      (∑ k, (2 * (v k - u k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
      v := by
    unfold radiusSq
    refine HasFDerivAt.fun_sum fun k _ => ?_
    have h := (((hasFDerivAt_apply (𝕜 := ℝ) k v).sub_const (u k)).pow 2)
    simpa [Pi.pow_def] using h
  have d := ((dS.neg.mul_const (2 * θ)⁻¹).exp).const_mul (n / √(2 * π * θ) ^ 3)
  have e : maxwellian n u θ = fun w => n / √(2 * π * θ) ^ 3
      * exp (-radiusSq (w - u) * (2 * θ)⁻¹) := by
    funext w
    rw [maxwellian, div_eq_mul_inv (-radiusSq (w - u))]
  rw [partialDeriv, e]
  refine (congrArg (fun L : Velocity →L[ℝ] ℝ => L (Pi.single i 1)) d.fderiv).trans ?_
  have hsum : ∑ k, 2 * (v k - u k) * (Pi.single i 1 : Velocity) k = 2 * (v i - u i) := by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), Pi.single_eq_same,
      mul_one]
  simp only [Pi.neg_apply, _root_.smul_apply, _root_.neg_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hsum]
  ring

/-- **The first-order term**, with the time derivatives eliminated by Euler's equations:
`f₁ = -τ M [(c_i c_j - |c|² δ_ij/3) ∂_j u_i / θ + (|c|²/(2θ) - 5/2) c_i ∂_i θ / θ]`
with `c = v - u`. -/
theorem firstOrderTerm_eq (hm : 0 < m) (h : SolvesEulerFields m g n u θ) (y : Event)
    (v : Velocity) :
    firstOrderTerm τ g (maxwellianField n u θ) y v
      = -(τ y) * maxwellianField n u θ y v
        * (((∑ i, ∑ j, (v i - u y i) * (v j - u y j) * gradient u y i j)
              - radiusSq (v - u y) / 3 * spatialDiv u y) / θ y
          + (radiusSq (v - u y) / (2 * θ y) - 5 / 2)
              * (∑ i, (v i - u y i) * spatialGradient θ y i) / θ y) := by
  have hu := h.continuity.contDiff_velocity
  have hn0 := (h.density_pos y).ne'
  have hθ0 := (h.variance_pos y).ne'
  have hm0 := hm.ne'
  -- the free motion is the material derivative with the velocity of the particle
  have hdir : ∀ F : ScalarField, partialDeriv 0 F y + ∑ i, v i * partialDeriv i.succ F y
      = materialDeriv u F y + ∑ i, (v i - u y i) * partialDeriv i.succ F y := by
    intro F
    rw [materialDeriv, add_assoc, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have hfd : ∀ F : ScalarField, partialDeriv 0 F y + ∑ i, v i * partialDeriv i.succ F y
      = fderiv ℝ F y (event 1 v) := fun F =>
    materialDeriv_eq_fderiv (fun _ => v) F y
  have hT : transportTerm g (maxwellianField n u θ) y v
      = fderiv ℝ (fun z => maxwellianField n u θ z v) y (event 1 v)
        + ∑ i, g y i * partialDeriv i (maxwellianField n u θ y) v := by
    rw [transportTerm, hfd fun z => maxwellianField n u θ z v]
  have hD : ∀ F : ScalarField, fderiv ℝ F y (event 1 v)
      = materialDeriv u F y + ∑ i, (v i - u y i) * partialDeriv i.succ F y := fun F => by
    rw [← hfd, hdir]
  -- Euler's equations
  have hDn : materialDeriv u n y = -(n y) * spatialDiv u y := by
    have h1 := h.continuity.eq y
    have hρ := h.continuity.contDiff_density
    have h4 : spatialDiv (fun z j => m * n z * u z j) y
        = (∑ j, u y j * partialDeriv j.succ (fun z => m * n z) y)
          + m * n y * spatialDiv u y := by
      rw [spatialDiv, spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [partialDeriv_mul (hρ.differentiable one_ne_zero y)
        ((contDiff_pi.1 hu j).differentiable one_ne_zero y)]
      ring
    have h5 : ∀ κ : Fin 4, partialDeriv κ (fun z => m * n z) y = m * partialDeriv κ n y :=
      fun κ => partialDeriv_const_mul m (h.contDiff_density.differentiable one_ne_zero y)
    rw [h4] at h1
    simp only [h5] at h1
    have h6 : m * (materialDeriv u n y + n y * spatialDiv u y) = 0 := by
      rw [← h1, materialDeriv]
      simp only [Fin.sum_univ_three]
      ring
    have h7 := (mul_eq_zero.1 h6).resolve_left hm0
    linear_combination h7
  have hDu : ∀ i, materialDeriv u (fun z => u z i) y
      = -(θ y * partialDeriv i.succ n y + n y * partialDeriv i.succ θ y) / n y + g y i := by
    intro i
    have h1 := h.momentum.eq y i
    have h2 : partialDeriv i.succ (fun z => m * n z * θ z) y
        = m * (θ y * partialDeriv i.succ n y + n y * partialDeriv i.succ θ y) := by
      have dn := h.contDiff_density.differentiable one_ne_zero y
      have dθ := h.contDiff_variance.differentiable one_ne_zero y
      rw [partialDeriv_mul (dn.const_mul m) dθ, partialDeriv_const_mul m dn]
      ring
    rw [h2] at h1
    field_simp
    refine mul_left_cancel₀ hm0 ?_
    linear_combination h1
  have hvel : ∀ i, partialDeriv i (maxwellianField n u θ y) v
      = maxwellianField n u θ y v * (-(v i - u y i) / θ y) := fun i =>
    partialDeriv_maxwellian (u y) v i
  rw [firstOrderTerm, hT, fderiv_maxwellianField h, hD n, hD θ]
  simp only [hD fun z => u z _, hvel, hDn, h.variance y, hDu]
  have hdiv : spatialDiv u y = partialDeriv 1 (fun z => u z 0) y
      + partialDeriv 2 (fun z => u z 1) y + partialDeriv 3 (fun z => u z 2) y := by
    rw [spatialDiv, Fin.sum_univ_three]; rfl
  simp only [radiusSq, Pi.sub_apply, gradient, Matrix.of_apply, spatialGradient,
    Fin.sum_univ_three, hdiv]
  rw [show Fin.succ (0 : Fin 3) = 1 from rfl, show Fin.succ (1 : Fin 3) = 2 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl]
  field_simp
  ring

/-- `f₁` in terms of the traceless velocity gradient and the temperature gradient. -/
private theorem firstOrderTerm_eq_parts (hm : 0 < m) (h : SolvesEulerFields m g n u θ)
    (y : Event) (v : Velocity) :
    firstOrderTerm τ g (maxwellianField n u θ) y v
      = -(τ y) * ((shearPart (shearMatrix u θ y) (v - u y)
          + heatPart (θ y) (heatVector θ y) (v - u y)) * maxwellian (n y) (u y) (θ y) v) := by
  have hθ0 := (h.variance_pos y).ne'
  have hs : shearPart (shearMatrix u θ y) (v - u y)
      = ((∑ i, ∑ j, (v i - u y i) * (v j - u y j) * gradient u y i j)
        - radiusSq (v - u y) / 3 * spatialDiv u y) / θ y := by
    simp only [shearPart, shearMatrix, radiusSq, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, Pi.sub_apply, Fin.sum_univ_three, Fin.reduceEq, ite_true,
      ite_false]
    field_simp
    ring
  have hh : heatPart (θ y) (heatVector θ y) (v - u y)
      = (radiusSq (v - u y) / (2 * θ y) - 5 / 2)
        * (∑ i, (v i - u y i) * spatialGradient θ y i) / θ y := by
    simp only [heatPart, heatVector, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Fin.sum_univ_three]
    ring
  rw [firstOrderTerm_eq hm h, hs, hh, maxwellianField]
  ring

/-- **The first-order term carries no particles, momentum or energy**: `f₁` does not change the
density, the velocity and the temperature that define `M`. -/
theorem integral_firstOrderTerm_quadratic (hm : 0 < m) (h : SolvesEulerFields m g n u θ)
    (y : Event) (a : ℝ) (b : Velocity) (c : ℝ) :
    ∫ v, firstOrderTerm τ g (maxwellianField n u θ) y v
      * (a + b ⬝ᵥ v + c * radiusSq v) = 0 := by
  have hθ := h.variance_pos y
  obtain ⟨A, hA⟩ : ∃ A, A = shearMatrix u θ y := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = heatVector θ y := ⟨_, rfl⟩
  have htr : A.trace = 0 := hA ▸ trace_shearMatrix u θ y
  set w := u y with hw
  have hr := continuous_radiusSq_sub w
  set W : Velocity → ℝ := fun v =>
    (shearPart A (v - w) + heatPart (θ y) q (v - w)) * maxwellian (n y) w (θ y) v with hW
  have int : ∀ φ : Velocity → ℝ, IsPolyBounded φ → Continuous φ →
      Integrable fun v => φ v * W v := fun φ hφ hφc =>
    (int_corr (n := n y) hθ w A q φ hφ hφc).congr
      (Eventually.of_forall fun v => by simp only [hW]; ring)
  have e1 : ∫ v, 1 * W v = 0 := by
    have h1 := integral_even_corr (n := n y) hθ w A q (fun _ => 1) (isPolyBounded_const 1)
      continuous_const (fun _ => rfl)
    have h2 := integral_shear (n := n y) hθ w A
    simp only [one_mul] at h1 ⊢
    rw [hW, h1, h2, htr, mul_zero]
  have e2 : ∀ i, ∫ v, (v i - w i) * W v = 0 := by
    intro i
    have h1 := integral_odd_corr (n := n y) hθ w A q (fun v => v i - w i)
      (isPolyBounded_sub_apply w i) (by fun_prop) (fun c => by simp)
    rw [integral_c_heat hθ] at h1
    simpa only [hW, mul_assoc] using h1
  have e3 : ∫ v, radiusSq (v - w) * W v = 0 := by
    have h1 := integral_even_corr (n := n y) hθ w A q (fun v => radiusSq (v - w))
      (isPolyBounded_radiusSq_sub w) hr (fun c => by simp [radiusSq])
    have h2 : ∫ v, radiusSq (v - w) * shearPart A (v - w) * maxwellian (n y) w (θ y) v = 0 := by
      have i : ∀ p : Fin 3, Integrable fun v =>
          (v p - w p) * (v p - w p) * shearPart A (v - w) * maxwellian (n y) w (θ y) v :=
        fun p => int_shear hθ w A _
          ((isPolyBounded_sub_apply w p).mul (isPolyBounded_sub_apply w p)) (by fun_prop)
      have e : (fun v => radiusSq (v - w) * shearPart A (v - w) * maxwellian (n y) w (θ y) v)
          = fun v => ∑ p, (v p - w p) * (v p - w p) * shearPart A (v - w)
            * maxwellian (n y) w (θ y) v := by
        funext v
        simp only [radiusSq, Finset.sum_mul, Pi.sub_apply, sq]
      rw [e, integral_finsetSum _ fun p _ => i p]
      simp only [integral_cc_shear hθ, htr, ite_self, zero_add]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have ht : ∑ p, A p p = 0 := htr
      rw [ht, add_zero, mul_zero]
    simpa only [hW, mul_assoc] using h1.trans h2
  have e0 : (fun v => firstOrderTerm τ g (maxwellianField n u θ) y v
        * (a + b ⬝ᵥ v + c * radiusSq v))
      = fun v => -(τ y) * ((a + b ⬝ᵥ w + c * radiusSq w) * (1 * W v)
        + (∑ i, (b i + 2 * c * w i) * ((v i - w i) * W v))
        + c * (radiusSq (v - w) * W v)) := by
    funext v
    rw [firstOrderTerm_eq_parts hm h, ← hA, ← hq]
    simp only [hW, ← hw, radiusSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  have i1 : Integrable fun v => (a + b ⬝ᵥ w + c * radiusSq w) * (1 * W v) :=
    (int _ (isPolyBounded_const 1) continuous_const).const_mul _
  have i2 : ∀ i, Integrable fun v => (b i + 2 * c * w i) * ((v i - w i) * W v) := fun i =>
    (int _ (isPolyBounded_sub_apply w i) (by fun_prop)).const_mul _
  have i2s : Integrable fun v => ∑ i, (b i + 2 * c * w i) * ((v i - w i) * W v) :=
    integrable_finsetSum _ fun i _ => i2 i
  have i3 : Integrable fun v => c * (radiusSq (v - w) * W v) :=
    (int _ (isPolyBounded_radiusSq_sub w) hr).const_mul _
  have i12 : Integrable fun v => (a + b ⬝ᵥ w + c * radiusSq w) * (1 * W v)
      + ∑ i, (b i + 2 * c * w i) * ((v i - w i) * W v) := i1.add i2s
  rw [e0, integral_const_mul, integral_add i12 i3, integral_add i1 i2s,
    integral_finsetSum _ fun i _ => i2 i]
  have f1 : ∫ v, (a + b ⬝ᵥ w + c * radiusSq w) * (1 * W v) = 0 := by
    rw [integral_const_mul, e1, mul_zero]
  have f2 : ∀ i, ∫ v, (b i + 2 * c * w i) * ((v i - w i) * W v) = 0 := fun i => by
    rw [integral_const_mul, e2, mul_zero]
  have f3 : ∫ v, c * (radiusSq (v - w) * W v) = 0 := by
    rw [integral_const_mul, e3, mul_zero]
  simp only [f1, f2, f3, Finset.sum_const_zero, add_zero, mul_zero]

/-- **The viscous stress**: the momentum flux of `f₁` gives
`σ_ij = p τ (∂_j u_i + ∂_i u_j - (2/3) δ_ij ∇·u)`. -/
theorem stress_firstOrderTerm (hm : 0 < m) (h : SolvesEulerFields m g n u θ) (y : Event)
    (i j : Fin 3) :
    -(m * ∫ v, (v i - u y i) * (v j - u y j)
        * firstOrderTerm τ g (maxwellianField n u θ) y v)
      = isotropicStress (-(2 / 3) * (m * n y * θ y * τ y)) (m * n y * θ y * τ y)
          (gradient u y) i j := by
  have hθ := h.variance_pos y
  have hθ0 := hθ.ne'
  have h1 := integral_even_corr (n := n y) hθ (u y) (shearMatrix u θ y) (heatVector θ y)
    (fun v => (v i - u y i) * (v j - u y j))
    ((isPolyBounded_sub_apply (u y) i).mul (isPolyBounded_sub_apply (u y) j)) (by fun_prop)
    (fun c => by simp)
  have h2 := integral_cc_shear (n := n y) hθ (u y) (shearMatrix u θ y) i j
  have e : (fun v => (v i - u y i) * (v j - u y j)
        * firstOrderTerm τ g (maxwellianField n u θ) y v)
      = fun v => -(τ y) * ((v i - u y i) * (v j - u y j)
        * (shearPart (shearMatrix u θ y) (v - u y)
          + heatPart (θ y) (heatVector θ y) (v - u y)) * maxwellian (n y) (u y) (θ y) v) := by
    funext v
    rw [firstOrderTerm_eq_parts hm h]
    ring
  rw [e, integral_const_mul, h1, h2, trace_shearMatrix, ite_self, zero_add]
  simp only [shearMatrix, isotropicStress, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, trace_gradient, Matrix.one_apply,
    eq_comm (a := j) (b := i)]
  split <;> · field_simp; ring

/-- **The Newtonian stress from kinetic theory**: the pressure of the Maxwell distribution plus
the stress of `f₁` is the stress of a Newtonian fluid (`FluidDynamics/Viscous/`) with the shear
viscosity `μ = p τ` and `lam = -(2/3) μ`, so that the bulk viscosity `lam + (2/3) μ` vanishes.
The viscosities depend on the event. -/
theorem newtonianStress_firstOrderTerm (hm : 0 < m) (h : SolvesEulerFields m g n u θ)
    (y : Event) :
    kineticStress m (maxwellianField n u θ) y
        + Matrix.of (fun i j => -(m * ∫ v, (v i - u y i) * (v j - u y j)
            * firstOrderTerm τ g (maxwellianField n u θ) y v))
      = newtonianStress (-(2 / 3) * (m * n y * θ y * τ y)) (m * n y * θ y * τ y)
          (fun z => m * n z * θ z) u y := by
  have h0 : kineticStress m (maxwellianField n u θ) y
      = -(m * n y * θ y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    kineticStress_maxwellian (f := maxwellianField n u θ) (y := y) rfl (h.variance_pos y)
      (h.density_pos y).ne'
  rw [newtonianStress, h0]
  congr 1
  ext i j
  exact stress_firstOrderTerm hm h y i j

/-- **Fourier's law from kinetic theory**: the heat flux of `f₁` is `q = -κ ∇T` with the
temperature `T = m θ` and the heat conductivity `κ = (5/2) p τ / m`. -/
theorem heatFlux_firstOrderTerm (hm : 0 < m) (h : SolvesEulerFields m g n u θ) (y : Event)
    (i : Fin 3) :
    m / 2 * ∫ v, (v i - u y i) * radiusSq (v - u y)
        * firstOrderTerm τ g (maxwellianField n u θ) y v
      = -(5 / 2 * (m * n y * θ y * τ y) / m) * spatialGradient (fun z => m * θ z) y i := by
  have hθ := h.variance_pos y
  have hθ0 := hθ.ne'
  have hm0 := hm.ne'
  have hr := continuous_radiusSq_sub (u y)
  have h1 := integral_odd_corr (n := n y) hθ (u y) (shearMatrix u θ y) (heatVector θ y)
    (fun v => (v i - u y i) * radiusSq (v - u y))
    ((isPolyBounded_sub_apply (u y) i).mul (isPolyBounded_radiusSq_sub (u y)))
    ((show Continuous fun v : Velocity => v i - u y i by fun_prop).mul hr)
    (fun c => by simp [radiusSq])
  have h2 := integral_c_radiusSq_heat (n := n y) hθ (u y) (heatVector θ y) i
  have e : (fun v => (v i - u y i) * radiusSq (v - u y)
        * firstOrderTerm τ g (maxwellianField n u θ) y v)
      = fun v => -(τ y) * ((v i - u y i) * radiusSq (v - u y)
        * (shearPart (shearMatrix u θ y) (v - u y)
          + heatPart (θ y) (heatVector θ y) (v - u y)) * maxwellian (n y) (u y) (θ y) v) := by
    funext v
    rw [firstOrderTerm_eq_parts hm h]
    ring
  have hg : spatialGradient (fun z => m * θ z) y i = m * spatialGradient θ y i :=
    partialDeriv_const_mul m (h.contDiff_variance.differentiable one_ne_zero y)
  rw [e, integral_const_mul, h1, h2, hg, heatVector, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The heat flux of `f₁` obeys **Fourier's law** as `ContinuumMechanics` states it. -/
theorem isFourierHeatFlux_firstOrderTerm (hm : 0 < m) (h : SolvesEulerFields m g n u θ) :
    IsFourierHeatFlux
      (fun y => (-(5 / 2 * (m * n y * θ y * τ y) / m)) • LinearMap.id)
      (fun y => m * θ y)
      (fun y i => m / 2 * ∫ v, (v i - u y i) * radiusSq (v - u y)
        * firstOrderTerm τ g (maxwellianField n u θ) y v) where
  isotropic y R _ _ w := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Matrix.mulVec_smul]
  flux_eq y := funext fun i => heatFlux_firstOrderTerm hm h y i

end PhysicsMath.StatisticalMechanics.KineticTheory
