module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhysicsMath.Electromagnetism.Multipoles.MagneticMoment
public import PhysicsMath.Electromagnetism.Electrostatics.Poisson
public import PhysicsMath.Mathematics.DivergenceCurlFree
public import PhysicsMath.Mathematics.NewtonPotentialGradient

/-!
# The magnetic field of a stationary current: the law of Biot and Savart

For a stationary current density `j` of class `C²` with compact support the vector potential
`A(x) = ∫ j(y)/(4π|x - y|) dy` and the field

`B = ∇ × A = ∫ j(y) × (x - y)/(4π|x - y|³) dy`

satisfy `∇ · B = 0` and `∇ × B = j`, `B` tends to zero at infinity, and no other `C¹` field does.
The static potential `A` solves Maxwell's equations.

## Physical assumptions
- **The current is given**: it describes the system. It is stationary, `∇ · j = 0`, of class `C²`
  and of compact support.
- The static field equations of Maxwell's theory (`Electrostatics/Static.lean`), in vacuum.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `SmoothCurrent j`, with the example `vortexCurrent`
- `currentPotential j`, `biotSavart j`

## Main results
- `curl_currentPotential`: the law of Biot and Savart
- `divergence_biotSavart`, `curl_biotSavart`, `tendsto_biotSavart`
- `eq_biotSavart`: uniqueness
- `solvesMaxwell_currentPotential`

Not covered: currents that are not `C²` (thin wires are treated in `ThinWire.lean`), matter.

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Maxwell
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Electromagnetism.Multipoles
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {j B : Space → Space}

/-- A stationary current that is twice continuously differentiable. -/
structure SmoothCurrent (j : Space → Space) : Prop extends IsStationaryCurrent j where
  /-- Every component of the current is twice continuously differentiable. -/
  contDiff_two : ∀ k, ContDiff ℝ 2 fun y => j y k

/-- The vector potential `A(x) = ∫ j(y)/(4π|x - y|) dy` in Coulomb gauge. -/
noncomputable def currentPotential (j : Space → Space) (x : Space) : Space :=
  fun k => newtonPotential (fun y => j y k) x

/-- The field of **Biot and Savart**, `∫ j(y) × (x - y)/(4π|x - y|³) dy`. -/
noncomputable def biotSavart (j : Space → Space) (x : Space) : Space :=
  fun i => ∫ y, (j y ⨯₃ (x - y)) i / (4 * π * radius (x - y) ^ 3)

/-- `A_k(x) = ∫ j_k(y)/(4π|x - y|) dy`. -/
theorem currentPotential_eq_integral (j : Space → Space) (x : Space) (k : Fin 3) :
    currentPotential j x k = ∫ y, j y k / (4 * π * radius (x - y)) :=
  newtonPotential_eq_coulomb _ x

/-- **The law of Biot and Savart**: `∇ × A` is the field of `biotSavart`. -/
theorem curl_currentPotential (h : IsStationaryCurrent j) : curl (currentPotential j) =
    biotSavart j := by
  funext x
  have hc : ∀ k, Continuous fun y => j y k := fun k => (h.contDiff k).continuous
  have hd : ∀ m k : Fin 3, partialDeriv m (fun z => currentPotential j z k) x
      = ∫ y, partialDeriv m newtonKernel (x - y) * j y k := fun m k =>
    partialDeriv_newtonPotential_eq_integral (h.contDiff k) (h.compact_component k) x m
  have hi : ∀ m k : Fin 3, Integrable fun y => partialDeriv m newtonKernel (x - y) * j y k :=
    fun m k => integrable_partialDeriv_newtonKernel_sub_mul (hc k) (h.compact_component k) x m
  have key : ∀ a b : Fin 3,
      partialDeriv a (fun z => currentPotential j z b) x
        - partialDeriv b (fun z => currentPotential j z a) x
      = ∫ y, (j y a * (x - y) b - j y b * (x - y) a) / (4 * π * radius (x - y) ^ 3) := by
    intro a b
    rw [hd, hd, ← integral_sub (hi a b) (hi b a)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    have h0 : x - y ≠ 0 := sub_ne_zero.2 hy.symm
    rw [(partialDeriv_newtonKernel h0 a).2, (partialDeriv_newtonKernel h0 b).2]
    ring
  funext i
  fin_cases i <;>
    simp only [curl, biotSavart, cross_apply, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, key]

/-- The Coulomb gauge `∇ · A = 0`. -/
theorem divergence_currentPotential (h : IsStationaryCurrent j) (x : Space) :
    divergence (currentPotential j) x = 0 := by
  have hd : ∀ k, partialDeriv k (fun z => currentPotential j z k) x
      = newtonPotential (partialDeriv k fun z => j z k) x := fun k =>
    congrFun (partialDeriv_newtonPotential (h.contDiff k) (h.compact_component k) k) x
  rw [divergence]
  simp only [hd, newtonPotential]
  rw [← integral_finsetSum _ fun k _ => integrable_newtonKernel_sub_mul
    (continuous_partialDeriv (h.contDiff k))
    (hasCompactSupport_partialDeriv (h.compact_component k)) x]
  simp only [← Finset.mul_sum, h.divergence, mul_zero, integral_zero]

namespace SmoothCurrent

theorem contDiff_currentPotential (h : SmoothCurrent j) : ContDiff ℝ 2 (currentPotential j) :=
  contDiff_pi.2 fun k => contDiff_coulombSolution (h.contDiff_two k) (h.compact_component k)

end SmoothCurrent

/-- `-ΔA_k = j_k`. -/
theorem neg_laplacian_currentPotential (h : SmoothCurrent j) (x : Space) (k : Fin 3) :
    -laplacian (fun z => currentPotential j z k) x = j x k :=
  neg_laplacian_coulombSolution (h.contDiff_two k) (h.compact_component k) x

/-- `∇ × (∇ × A) = j`. -/
theorem curl_curl_currentPotential (h : SmoothCurrent j) (x : Space) :
    curl (curl (currentPotential j)) x = j x := by
  funext i
  have h0 : divergence (currentPotential j) = fun _ => 0 :=
    funext (divergence_currentPotential h.toIsStationaryCurrent)
  rw [curl_curl h.contDiff_currentPotential, h0, partialDeriv_const, zero_sub,
    neg_laplacian_currentPotential h]

/-- **Gauss's law for magnetism**: `∇ · B = 0`. -/
theorem divergence_biotSavart (h : SmoothCurrent j) (x : Space) :
    divergence (biotSavart j) x = 0 := by
  rw [← curl_currentPotential h.toIsStationaryCurrent]
  have hk : ∀ k, ContDiff ℝ 2 fun z => currentPotential j z k :=
    contDiff_pi.1 h.contDiff_currentPotential
  have hd : ∀ m k : Fin 3, DifferentiableAt ℝ (partialDeriv m fun z => currentPotential j z k) x :=
    fun m k => (contDiff_partialDeriv (n := 1) (hk k)).differentiable one_ne_zero x
  simp only [divergence, curl, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [partialDeriv_sub (hd _ _) (hd _ _), partialDeriv_sub (hd _ _) (hd _ _),
    partialDeriv_sub (hd _ _) (hd _ _), partialDeriv_comm (hk 2) 0 1,
    partialDeriv_comm (hk 1) 0 2, partialDeriv_comm (hk 0) 1 2]
  ring

/-- **Ampère's law** in differential form: `∇ × B = j`. -/
theorem curl_biotSavart (h : SmoothCurrent j) (x : Space) : curl (biotSavart j) x = j x := by
  rw [← curl_currentPotential h.toIsStationaryCurrent, curl_curl_currentPotential h]

theorem contDiff_biotSavart (h : SmoothCurrent j) (i : Fin 3) :
    ContDiff ℝ 1 fun x => biotSavart j x i := by
  rw [← curl_currentPotential h.toIsStationaryCurrent]
  have hd : ∀ m k : Fin 3, ContDiff ℝ 1 (partialDeriv m fun z => currentPotential j z k) :=
    fun m k => contDiff_partialDeriv (n := 1) (contDiff_pi.1 h.contDiff_currentPotential k)
  fin_cases i <;> exact (hd _ _).sub (hd _ _)

/-- The field of a current of bounded extent vanishes at infinity. -/
theorem tendsto_biotSavart (h : IsStationaryCurrent j) (i : Fin 3) :
    Tendsto (fun x => biotSavart j x i) (cocompact Space) (𝓝 0) := by
  have hd : ∀ m k : Fin 3, Tendsto (partialDeriv m fun z => currentPotential j z k)
      (cocompact Space) (𝓝 0) := by
    intro m k
    obtain ⟨R, hR0, hR⟩ := (h.compact_component k).exists_supportedInRadius
    have h0 : Tendsto (fun x : Space => (π * radius x ^ 2)⁻¹ * ∫ y, |j y k|) (cocompact Space)
        (𝓝 0) := by
      rw [← zero_mul (∫ y, |j y k|)]
      exact ((((tendsto_pow_atTop two_ne_zero).comp tendsto_radius_cocompact).const_mul_atTop
        Real.pi_pos).inv_tendsto_atTop).mul_const _
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [tendsto_radius_cocompact.eventually_gt_atTop (2 * R)] with x hx
    exact abs_partialDeriv_newtonPotential_le (h.contDiff k) (h.compact_component k) hR hR0.le hx m
  have key : ∀ a b c e : Fin 3, Tendsto (fun x => partialDeriv a (fun z => currentPotential j z b) x
      - partialDeriv c (fun z => currentPotential j z e) x) (cocompact Space) (𝓝 0) :=
    fun a b c e => by simpa using (hd a b).sub (hd c e)
  rw [← curl_currentPotential h]
  fin_cases i <;> exact key _ _ _ _

/-- **Uniqueness**: a `C¹` field with `∇ · B = 0` and `∇ × B = j` that vanishes at infinity is the
field of Biot and Savart. -/
theorem eq_biotSavart (h : SmoothCurrent j) (hB : ∀ i, ContDiff ℝ 1 fun x => B x i)
    (hdiv : ∀ x, divergence B x = 0) (hcurl : ∀ x, curl B x = j x)
    (hlim : ∀ i, Tendsto (fun x => B x i) (cocompact Space) (𝓝 0)) : B = biotSavart j := by
  have hB' := contDiff_biotSavart h
  have hsub : ∀ (m k : Fin 3) (x : Space),
      partialDeriv m (fun z => B z k - biotSavart j z k) x
        = partialDeriv m (fun z => B z k) x - partialDeriv m (fun z => biotSavart j z k) x :=
    fun m k x => partialDeriv_sub ((hB k).differentiable one_ne_zero x)
      ((hB' k).differentiable one_ne_zero x)
  have h0 : (fun x k => B x k - biotSavart j x k) = 0 := by
    refine eq_zero_of_divergence_curl_free (fun k => (hB k).sub (hB' k)) (fun x => ?_)
      (fun x i k => ?_) (fun k => ?_)
    · have h1 := hdiv x
      have h2 := divergence_biotSavart h x
      simp only [divergence] at h1 h2
      simp only [hsub, Finset.sum_sub_distrib, h1, h2, sub_zero]
    · have h1 := (hcurl x).trans (curl_biotSavart h x).symm
      have e0 := congrFun h1 0
      have e1 := congrFun h1 1
      have e2 := congrFun h1 2
      simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
      rw [hsub, hsub]
      fin_cases i <;> fin_cases k <;> simp only [Fin.reduceFinMk] <;> linarith
    · simpa using (hlim k).sub (tendsto_biotSavart h.toIsStationaryCurrent k)
  funext x k
  exact sub_eq_zero.1 (congrFun (congrFun h0 x) k)

/-- The static vector potential `A` of the current solves **Maxwell's equations** with the current
density `j` and no charge. -/
theorem solvesMaxwell_currentPotential (h : SmoothCurrent j) :
    SolvesMaxwell (staticCurrent (fun _ => 0) j)
      (staticPotential (fun _ => 0) (currentPotential j)) := by
  refine (solvesMaxwell_static_iff contDiff_const h.contDiff_currentPotential).2
    ⟨fun y => ?_, curl_curl_currentPotential h⟩
  rw [laplacian_const, neg_zero]

/-! ### An example: a vortex of current -/

/-- The current `∇ × (0, 0, χ)` for a function `χ`. -/
noncomputable def vortexCurrent (χ : Space → ℝ) : Space → Space :=
  curl fun y => ![0, 0, χ y]

theorem vortexCurrent_apply (χ : Space → ℝ) (y : Space) :
    vortexCurrent χ y = ![partialDeriv 1 χ y, -partialDeriv 0 χ y, 0] := by
  funext i
  fin_cases i <;> simp [vortexCurrent, curl]

/-- For `χ ∈ C³` with compact support the vortex is a smooth stationary current. -/
theorem smoothCurrent_vortexCurrent {χ : Space → ℝ} (hχ : ContDiff ℝ 3 χ)
    (hs : HasCompactSupport χ) : SmoothCurrent (vortexCurrent χ) := by
  have hd : ∀ m, ContDiff ℝ 2 (partialDeriv m χ) := fun m => contDiff_partialDeriv (n := 2) hχ
  have h2 : ∀ k, ContDiff ℝ 2 fun y => vortexCurrent χ y k := by
    intro k
    simp only [vortexCurrent_apply]
    fin_cases k
    · exact hd 1
    · exact (hd 0).neg
    · exact contDiff_const
  refine ⟨⟨fun k => (h2 k).of_le one_le_two, ?_, fun y => ?_⟩, h2⟩
  · refine HasCompactSupport.intro hs fun y hy => ?_
    have h0 : fderiv ℝ χ y = 0 := fderiv_of_notMem_tsupport ℝ hy
    funext k
    fin_cases k <;> simp [vortexCurrent_apply, partialDeriv, h0]
  · simp only [vortexCurrent_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, partialDeriv_neg, partialDeriv_const, add_zero]
    rw [partialDeriv_comm (hχ.of_le (by norm_num)) 0 1, add_neg_cancel]

/-- There are smooth stationary currents that do not vanish. -/
theorem exists_smoothCurrent_ne_zero : ∃ j : Space → Space, SmoothCurrent j ∧ j ≠ 0 := by
  set χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨vortexCurrent χ, smoothCurrent_vortexCurrent χ.contDiff χ.hasCompactSupport,
    fun h => ?_⟩
  have h0 : ∀ y, partialDeriv 0 χ y = 0 := fun y => by
    have := congrFun (congrFun h y) 1
    simpa [vortexCurrent_apply] using this
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => χ (0 + s • Pi.single 0 1)) 0 t := fun t => by
    have := hasDerivAt_line_partialDeriv (f := χ) (x := (0 : Space)) (i := 0) (t := t)
      ((χ.contDiff (n := 1)).differentiable one_ne_zero _)
    rwa [h0] at this
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 3
  have h1 : χ (0 + (0 : ℝ) • Pi.single 0 1) = 1 := by
    rw [zero_smul, add_zero]
    exact χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h3 : χ (0 + (3 : ℝ) • Pi.single 0 1) = 0 := by
    refine χ.zero_of_le_dist ?_
    rw [zero_add, dist_zero_right, norm_smul, Pi.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [χ]
  rw [h1, h3] at hconst
  exact one_ne_zero hconst

end PhysicsMath.Electromagnetism.Magnetostatics
