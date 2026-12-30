module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.DampedIntegralEquation
public import PhysicsMath.Mathematics.PathGraphModes

/-!
# The chain of Rouse and its modes

A polymer in solution as `N` beads `0, …, N-1` on a line of springs. Neighbouring beads attract
each other with the spring constant `k = 3T/b²`, every bead feels the friction `ζ` and its own
random force, and inertia is neglected:
`dx = -(k/ζ) L x dt + √(2T/ζ) dw`,
where `L` is the Laplacian of the path. The equation is linear and separates into the three
Cartesian components, so it is stated here for one component. It is stated in integrated form for
each path `w` of the random force. In the modes `cos(πp(n + ½)/N)` the beads are independent of
each other: each amplitude obeys its own linear equation with the relaxation time
`τ_p = ζ/(kλ_p)`, `λ_p = 4 sin²(πp/(2N))`. The mode `p = 0` does not relax.

## Physical assumptions
- **The model of Rouse** (an input that describes the system): beads and harmonic springs between
  neighbours, the same friction for every bead and no inertia. It neglects excluded volume, the
  flow that the beads cause in the solvent and entanglements.
- The strength `√(2T/ζ)` of the random force (`k_B = 1`) is an input here.

## Main definitions
- `RouseChain`: the data; `spring`, `relaxationRate`, `relaxationTime`, `noiseStrength`
- `IsRouseMotion C w x`: the equation of motion of the beads
- `rouseSolution`: the solution built from the modes

## Main results
- `IsRouseMotion.amplitude_eq`: **each mode amplitude obeys its own equation**
- `isRouseMotion_rouseSolution`, `IsRouseMotion.eq_rouseSolution`: existence and uniqueness
- `IsRouseMotion.amplitude_eq_exp`: without noise a mode decays as `e^{-t/τ_p}`

## Not covered
Hydrodynamic interaction (Zimm), excluded volume and entanglements.

## References
- P. E. Rouse, *A Theory of the Linear Viscoelastic Properties of Dilute Solutions of Coiling
  Polymers*, J. Chem. Phys. **21**, 1272 (1953)
- M. Doi, S. F. Edwards, *The Theory of Polymer Dynamics* (Oxford, 1986)
-/

@[expose] public section

open Real MeasureTheory Set Finset PhysicsMath.Mathematics intervalIntegral

namespace PhysicsMath.SoftMatter.PolymerDynamics

/-- A chain of Rouse: the number of beads, the temperature, the friction coefficient of a bead and
the root mean square length of a bond. -/
structure RouseChain where
  /-- The number `N` of beads. -/
  beads : ℕ
  /-- The temperature `T`, with `k_B = 1`. -/
  temperature : ℝ
  /-- The friction coefficient `ζ` of one bead. -/
  friction : ℝ
  /-- The length `b`: in equilibrium `⟨(x_{n+1} - x_n)²⟩ = b²` in three dimensions. -/
  bondLength : ℝ
  temperature_pos : 0 < temperature
  friction_pos : 0 < friction
  bondLength_pos : 0 < bondLength

namespace RouseChain

variable (C : RouseChain) {p : ℕ}

/-- The spring constant `k = 3T/b²`. -/
noncomputable def spring : ℝ :=
  3 * C.temperature / C.bondLength ^ 2

theorem spring_pos : 0 < C.spring :=
  div_pos (mul_pos three_pos C.temperature_pos) (pow_pos C.bondLength_pos 2)

/-- The rate `kλ_p/ζ` of the mode `p`. -/
noncomputable def relaxationRate (p : ℕ) : ℝ :=
  C.spring * pathEigenvalue C.beads p / C.friction

/-- The relaxation time `τ_p = ζ/(kλ_p)` of the mode `p ≠ 0`. -/
noncomputable def relaxationTime (p : ℕ) : ℝ :=
  C.friction / (C.spring * pathEigenvalue C.beads p)

@[simp]
theorem relaxationRate_zero : C.relaxationRate 0 = 0 := by simp [relaxationRate]

theorem relaxationRate_eq_inv (p : ℕ) : C.relaxationRate p = (C.relaxationTime p)⁻¹ := by
  rw [relaxationRate, relaxationTime, inv_div]

theorem relaxationRate_pos (hp : p ≠ 0) (hpN : p < C.beads) : 0 < C.relaxationRate p :=
  div_pos (mul_pos C.spring_pos (pathEigenvalue_pos hp hpN)) C.friction_pos

theorem relaxationTime_pos (hp : p ≠ 0) (hpN : p < C.beads) : 0 < C.relaxationTime p :=
  div_pos C.friction_pos (mul_pos C.spring_pos (pathEigenvalue_pos hp hpN))

/-- The strength `√(2T/ζ)` of the random force on a bead. -/
noncomputable def noiseStrength : ℝ :=
  √(2 * C.temperature / C.friction)

theorem sq_noiseStrength : C.noiseStrength ^ 2 = 2 * C.temperature / C.friction :=
  sq_sqrt (div_nonneg (mul_nonneg two_pos.le C.temperature_pos.le) C.friction_pos.le)

end RouseChain

/-- **The equation of motion of the chain of Rouse** for one Cartesian component, in integrated
form, for the paths `w n` of the random forces on the beads:
`x_n(t) = x_n(0) - (k/ζ) ∫₀ᵗ (Lx)_n + √(2T/ζ) w_n(t)`. -/
structure IsRouseMotion (C : RouseChain) (w x : ℕ → ℝ → ℝ) : Prop where
  continuousOn : ∀ n < C.beads, ContinuousOn (x n) (Ici 0)
  eq : ∀ n < C.beads, ∀ t, 0 ≤ t → x n t = x n 0
    - C.spring / C.friction * (∫ s in 0..t, pathLaplacian C.beads (fun m => x m s) n)
    + C.noiseStrength * w n t

/-- The amplitude of the mode `p` of the motion `x` as a function of time. -/
noncomputable def rouseAmplitude (C : RouseChain) (p : ℕ) (x : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  pathAmplitude C.beads p fun n => x n t

/-- The solution of the equations of motion for the initial positions `y`, built from the modes. -/
noncomputable def rouseSolution (C : RouseChain) (y : ℕ → ℝ) (w : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :
    ℝ :=
  ∑ p ∈ range C.beads, dampedSolution (C.relaxationRate p)
    (fun s => pathAmplitude C.beads p y + C.noiseStrength * rouseAmplitude C p w s) t
      * pathMode C.beads p n

variable {C : RouseChain} {w x : ℕ → ℝ → ℝ} {y : ℕ → ℝ} {p n : ℕ} {t : ℝ}

theorem continuous_rouseAmplitude (hw : ∀ n, Continuous (w n)) (p : ℕ) :
    Continuous (rouseAmplitude C p w) := by
  unfold rouseAmplitude pathAmplitude
  fun_prop

private theorem continuousOn_rouseAmplitude (h : IsRouseMotion C w x) (p : ℕ) :
    ContinuousOn (rouseAmplitude C p x) (Ici 0) :=
  continuousOn_finsetSum _ fun n hn => continuousOn_const.mul (h.continuousOn n (mem_range.1 hn))

private theorem intervalIntegrable_of_continuousOn_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t :=
  (hf.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable

private theorem continuousOn_pathLaplacian (h : IsRouseMotion C w x) (hn : n < C.beads) :
    ContinuousOn (fun s => pathLaplacian C.beads (fun m => x m s) n) (Ici 0) := by
  unfold pathLaplacian
  refine ContinuousOn.add ?_ ?_
  · split_ifs with h1
    · exact (h.continuousOn n hn).sub (h.continuousOn _ h1)
    · exact continuousOn_const
  · split_ifs
    · exact (h.continuousOn n hn).sub (h.continuousOn _ (by omega))
    · exact continuousOn_const

/-- **Each mode amplitude obeys its own linear equation**,
`a_p(t) = a_p(0) - (kλ_p/ζ) ∫₀ᵗ a_p + √(2T/ζ) W_p(t)`, driven by the component `W_p` of the random
force along the mode. -/
theorem IsRouseMotion.amplitude_eq (h : IsRouseMotion C w x) (p : ℕ) (ht : 0 ≤ t) :
    rouseAmplitude C p x t = rouseAmplitude C p x 0
      - C.relaxationRate p * (∫ s in 0..t, rouseAmplitude C p x s)
      + C.noiseStrength * rouseAmplitude C p w t := by
  have hint : ∫ s in 0..t, pathEigenvalue C.beads p * rouseAmplitude C p x s
      = ∑ n ∈ range C.beads, pathMode C.beads p n
          * ∫ s in 0..t, pathLaplacian C.beads (fun m => x m s) n := by
    have h1 : ∀ s, pathEigenvalue C.beads p * rouseAmplitude C p x s
        = ∑ n ∈ range C.beads,
          pathMode C.beads p n * pathLaplacian C.beads (fun m => x m s) n := fun s => by
      rw [rouseAmplitude, ← pathAmplitude_pathLaplacian, pathAmplitude]
    simp only [h1]
    refine (intervalIntegral.integral_finsetSum fun n hn =>
      intervalIntegrable_of_continuousOn_Ici
        (continuousOn_const.mul (continuousOn_pathLaplacian h (mem_range.1 hn))) ht).trans ?_
    exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_const_mul] at hint
  have hrate : C.relaxationRate p * (∫ s in 0..t, rouseAmplitude C p x s)
      = C.spring / C.friction
        * (pathEigenvalue C.beads p * ∫ s in 0..t, rouseAmplitude C p x s) := by
    rw [RouseChain.relaxationRate]
    ring
  rw [hrate, hint]
  simp only [rouseAmplitude, pathAmplitude, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn => by
    rw [h.eq n (mem_range.1 hn) t ht]
    ring

/-- The amplitude of a mode is the solution of its linear equation. -/
theorem IsRouseMotion.amplitude_eq_dampedSolution (h : IsRouseMotion C w x)
    (hw : ∀ n, Continuous (w n)) (p : ℕ) (ht : 0 ≤ t) :
    rouseAmplitude C p x t = dampedSolution (C.relaxationRate p)
      (fun s => rouseAmplitude C p x 0 + C.noiseStrength * rouseAmplitude C p w s) t := by
  have := continuous_rouseAmplitude (C := C) hw p
  refine eq_dampedSolution_of_isSolution (by fun_prop) (continuousOn_rouseAmplitude h p)
    (fun s hs => ?_) ht
  rw [h.amplitude_eq p hs]
  ring

/-- **Without random force** the mode `p` decays as `e^{-t/τ_p}`. -/
theorem IsRouseMotion.amplitude_eq_exp (h : IsRouseMotion C 0 x) (p : ℕ) (ht : 0 ≤ t) :
    rouseAmplitude C p x t
      = rouseAmplitude C p x 0 * exp (-(C.relaxationRate p) * t) := by
  have h0 : ∀ s, rouseAmplitude C p (0 : ℕ → ℝ → ℝ) s = 0 := fun s => by
    simp [rouseAmplitude, pathAmplitude]
  rw [h.amplitude_eq_dampedSolution (fun _ => continuous_zero) p ht]
  simp only [h0, mul_zero, add_zero]
  refine (eq_dampedSolution_of_isSolution continuous_const (v := fun s =>
    rouseAmplitude C p x 0 * exp (-(C.relaxationRate p) * s)) (by fun_prop) (fun s _ => ?_)
    ht).symm
  have hd : ∀ u, HasDerivAt
      (fun u => rouseAmplitude C p x 0 * exp (-(C.relaxationRate p) * u))
      (-(C.relaxationRate p)
        * (rouseAmplitude C p x 0 * exp (-(C.relaxationRate p) * u))) u := fun u => by
    refine ((((hasDerivAt_id' u).const_mul (-(C.relaxationRate p))).exp).const_mul
      _).congr_deriv ?_
    ring
  have hi := integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (fun u _ => hd u)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul, mul_zero, exp_zero, mul_one] at hi
  linear_combination -hi

private theorem continuous_modeSolution (hw : ∀ n, Continuous (w n)) (p : ℕ) :
    Continuous (dampedSolution (C.relaxationRate p)
      (fun s => pathAmplitude C.beads p y + C.noiseStrength * rouseAmplitude C p w s)) := by
  have := continuous_rouseAmplitude (C := C) hw p
  exact continuous_dampedSolution (by fun_prop) _

theorem continuous_rouseSolution (hw : ∀ n, Continuous (w n)) (n : ℕ) :
    Continuous (rouseSolution C y w n) :=
  continuous_finsetSum _ fun p _ => (continuous_modeSolution hw p).mul_const _

/-- The amplitudes of the solution are the solutions of the equations of the modes. -/
theorem rouseAmplitude_rouseSolution (hp : p < C.beads) (t : ℝ) :
    rouseAmplitude C p (rouseSolution C y w) t = dampedSolution (C.relaxationRate p)
      (fun s => pathAmplitude C.beads p y + C.noiseStrength * rouseAmplitude C p w s) t := by
  set a : ℕ → ℝ := fun q => dampedSolution (C.relaxationRate q)
    (fun s => pathAmplitude C.beads q y + C.noiseStrength * rouseAmplitude C q w s) t with ha
  change ∑ n ∈ range C.beads, pathMode C.beads p n
    * ∑ q ∈ range C.beads, a q * pathMode C.beads q n = a p
  calc _ = ∑ q ∈ range C.beads, a q
          * ∑ n ∈ range C.beads, pathMode C.beads p n * pathMode C.beads q n := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ q ∈ range C.beads, a q * if p = q then 1 else 0 :=
        Finset.sum_congr rfl fun q hq => by
          rw [sum_pathMode_mul_pathMode hp (mem_range.1 hq)]
    _ = a p := by simp [hp]

/-- The solution starts at the given positions, if the random force starts at zero. -/
theorem rouseSolution_zero (hw0 : ∀ n, w n 0 = 0) (hn : n < C.beads) :
    rouseSolution C y w n 0 = y n := by
  have h : ∀ p, rouseAmplitude C p w 0 = 0 := fun p => by
    simp [rouseAmplitude, pathAmplitude, hw0]
  simp only [rouseSolution, dampedSolution, expConvolution, intervalIntegral.integral_same,
    mul_zero, sub_zero, h, add_zero]
  exact sum_pathAmplitude_mul_pathMode y hn

/-- **Existence**: `rouseSolution` solves the equations of motion of the chain. -/
theorem isRouseMotion_rouseSolution (hw : ∀ n, Continuous (w n)) (hw0 : ∀ n, w n 0 = 0) :
    IsRouseMotion C w (rouseSolution C y w) := by
  refine ⟨fun n _ => (continuous_rouseSolution hw n).continuousOn, fun n hn t _ => ?_⟩
  set a : ℕ → ℝ → ℝ := fun p => dampedSolution (C.relaxationRate p)
    (fun s => pathAmplitude C.beads p y + C.noiseStrength * rouseAmplitude C p w s) with ha
  have hac : ∀ p, Continuous (a p) := continuous_modeSolution hw
  have hsol : ∀ m s, rouseSolution C y w m s
      = ∑ p ∈ range C.beads, a p s * pathMode C.beads p m := fun _ _ => rfl
  -- the Laplacian of the solution
  have hL : ∀ s, pathLaplacian C.beads (fun m => rouseSolution C y w m s) n
      = ∑ p ∈ range C.beads, a p s * (pathEigenvalue C.beads p * pathMode C.beads p n) := by
    intro s
    have h1 : pathLaplacian C.beads (fun m => rouseSolution C y w m s) n
        = ∑ p ∈ range C.beads, a p s * pathLaplacian C.beads (pathMode C.beads p) n := by
      simp only [pathLaplacian, hsol]
      split_ifs <;>
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, add_zero, zero_add,
          mul_add, mul_sub, mul_zero, Finset.sum_const_zero]
    rw [h1]
    exact Finset.sum_congr rfl fun p _ => by rw [pathLaplacian_pathMode hn]
  have heq : ∀ p, a p t = pathAmplitude C.beads p y + C.noiseStrength * rouseAmplitude C p w t
      - C.relaxationRate p * ∫ s in 0..t, a p s := fun p => by
    have := continuous_rouseAmplitude (C := C) hw p
    exact dampedSolution_isSolution (by fun_prop) _ t
  have h0 : rouseSolution C y w n 0 = y n := rouseSolution_zero hw0 hn
  have hwn : ∑ p ∈ range C.beads, rouseAmplitude C p w t * pathMode C.beads p n = w n t :=
    sum_pathAmplitude_mul_pathMode (fun m => w m t) hn
  have hy : ∑ p ∈ range C.beads, pathAmplitude C.beads p y * pathMode C.beads p n = y n :=
    sum_pathAmplitude_mul_pathMode y hn
  simp only [hL]
  rw [h0, intervalIntegral.integral_finsetSum fun p _ =>
    ((hac p).mul_const _).intervalIntegrable _ _]
  change ∑ p ∈ range C.beads, a p t * pathMode C.beads p n = _
  rw [← hy, ← hwn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [heq p, intervalIntegral.integral_mul_const, RouseChain.relaxationRate]
  ring

/-- **Uniqueness**: every motion of the chain is the solution built from the modes. -/
theorem IsRouseMotion.eq_rouseSolution (h : IsRouseMotion C w x) (hw : ∀ n, Continuous (w n))
    (hn : n < C.beads) (ht : 0 ≤ t) :
    x n t = rouseSolution C (fun m => x m 0) w n t := by
  have h1 : ∑ p ∈ range C.beads, rouseAmplitude C p x t * pathMode C.beads p n = x n t :=
    sum_pathAmplitude_mul_pathMode (fun m => x m t) hn
  rw [← h1, rouseSolution]
  exact Finset.sum_congr rfl fun p _ => by
    rw [h.amplitude_eq_dampedSolution hw p ht]
    rfl

end PhysicsMath.SoftMatter.PolymerDynamics
