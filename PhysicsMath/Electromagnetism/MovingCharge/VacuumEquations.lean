module

public import PhysicsMath.Electromagnetism.MovingCharge.Source
public import PhysicsMath.Electromagnetism.Radiation.Lorenz
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.LocalExtension

/-!
# Away from the path the fields of a moving charge solve Maxwell's equations without sources

For a `C³` path the potential of Liénard and Wiechert is `C²` away from the path, where it
satisfies `□ A^μ = 0` and `∂_μ A^μ = 0`, hence `∂_μ F^μν = 0`, and the fields satisfy the four
equations of Maxwell without charges and currents. The first two statements follow from the weak
form of `Source.lean` with test functions that vanish near the path.

## Physical assumptions
- None beyond the Maxwell theory. The path `r` and the charge `q` describe the system; the path is
  `C³` and slower than light by a fixed margin.

## Main results
- `dalembertian_movingPotential`, `lorenzDivergence_movingPotential`
- `maxwell_movingPotential`: `∂_μ F^μν = 0`
- `gauss_movingPotential`, `ampere_movingPotential`, `gauss_magnetism_movingPotential`,
  `faraday_movingPotential`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
-/

@[expose] public section

open MeasureTheory Set Filter Matrix Metric PhysicsMath.Mathematics
open PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Radiation
open scoped Topology ContDiff Real

namespace PhysicsMath.Electromagnetism.MovingCharge

variable {r : ℝ → Space} {β q : ℝ} {x : FourVector}

/-- Near an event away from the path there is a potential that is `C²` everywhere, agrees with the
Liénard–Wiechert potential on a ball, and the ball does not meet the path. -/
private theorem exists_local_potential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    ∃ ε > 0, (∀ y ∈ ball x ε, spatial y ≠ r (y 0)) ∧
      ∃ A : Potential, ContDiff ℝ 2 A ∧ EqOn A (movingPotential q r) (ball x ε) := by
  have h3 : ContDiff ℝ ((2 : ℕ∞) + 1) r := by
    exact_mod_cast hr
  have hon : ContDiffOn ℝ (2 : ℕ∞) (movingPotential q r)
      {y : FourVector | spatial y ≠ r (y 0)} := fun y hy =>
    (contDiffAt_movingPotential h h3 hy q).contDiffWithinAt
  obtain ⟨ε, hε, hsub, A, hA, he⟩ := exists_contDiff_eqOn_ball h.isOpen_ne_path hx hon
  exact ⟨ε, hε, fun y hy => hsub hy, A, by exact_mod_cast hA, he⟩

/-- A test function that vanishes near the path does not see the charge. -/
private theorem integral_test_path_eq_zero {ψ : FourVector → ℝ} {S : Set FourVector}
    (hS : ∀ y ∈ S, spatial y ≠ r (y 0)) (hψ : tsupport ψ ⊆ S) (μ : Fin 4) :
    ∫ t, (Fin.cons 1 (deriv r t) : FourVector) μ * ψ (Fin.cons t (r t)) = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
  have : ψ (Fin.cons t (r t)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm => hS _ (hψ hm) ?_
    rw [spatial_cons, Fin.cons_zero]
  simp only [this, mul_zero, Pi.zero_apply]

/-- A function that vanishes against all test functions on a ball vanishes at its centre. -/
private theorem eq_zero_of_integral_test_eq_zero {g : FourVector → ℝ} (hg : Continuous g)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ ψ : FourVector → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x ε →
      ∫ y, ψ y * g y = 0) : g x = 0 := by
  have hae : ∀ᵐ y, y ∈ ball x ε → g y = 0 :=
    isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hg.locallyIntegrable.locallyIntegrableOn _) h
  have h2 : EqOn g (fun _ => 0) (ball x ε) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_ball).2 hae) isOpen_ball
      hg.continuousOn continuousOn_const
  exact h2 (mem_ball_self hε)

/-- **The wave equation** `□ A^μ = 0` away from the path. -/
theorem dalembertian_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) (μ : Fin 4) :
    dalembertian (fun y => movingPotential q r y μ) x = 0 := by
  obtain ⟨ε, hε, hoff, A, hA, he⟩ := exists_local_potential h hr hx q
  have hf : ContDiff ℝ 2 fun y => A y μ := contDiff_pi.1 hA μ
  have hbox : dalembertian (fun y => movingPotential q r y μ) x
      = dalembertian (fun y => A y μ) x := by
    have e : (fun y => movingPotential q r y μ) =ᶠ[𝓝 x] fun y => A y μ :=
      (eventually_of_mem (ball_mem_nhds x hε) fun y hy => (congrFun (he hy) μ).symm)
    refine Finset.sum_congr rfl fun κ _ => ?_
    have e1 : partialDeriv κ (fun y => movingPotential q r y μ)
        =ᶠ[𝓝 x] partialDeriv κ (fun y => A y μ) :=
      e.eventuallyEq_nhds.mono fun y hy => by rw [partialDeriv, partialDeriv, hy.fderiv_eq]
    rw [partialDeriv, partialDeriv, e1.fderiv_eq]
  have hcont : Continuous (dalembertian fun y => A y μ) := continuous_finsetSum _ fun κ _ =>
    continuous_const.mul (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hf))
  rw [hbox]
  refine eq_zero_of_integral_test_eq_zero hcont hε fun ψ hψ hψs hψt => ?_
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hdd : ∀ κ : Fin 4, Continuous (partialDeriv κ (partialDeriv κ ψ)) := fun κ =>
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hψ2)
  have hdds : ∀ κ : Fin 4, HasCompactSupport (partialDeriv κ (partialDeriv κ ψ)) := fun κ =>
    hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hψs)
  have hsym : ∀ κ : Fin 4, ∫ y, ψ y * partialDeriv κ (partialDeriv κ fun y => A y μ) y
      = ∫ y, A y μ * partialDeriv κ (partialDeriv κ ψ) y := by
    intro κ
    have h1 := integral_mul_partialDeriv (hf.of_le one_le_two)
      (contDiff_partialDeriv (i := κ) (n := 1) hψ2) (hasCompactSupport_partialDeriv hψs) κ
    have h2 := integral_mul_partialDeriv (contDiff_partialDeriv (i := κ) (n := 1) hf)
      (hψ2.of_le one_le_two) hψs κ
    rw [h1, h2, neg_neg]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have i1 : ∀ κ : Fin 4, Integrable fun y =>
      ψ y * partialDeriv κ (partialDeriv κ fun y => A y μ) y := fun κ =>
    (integrable_mul_of_hasCompactSupport
      (continuous_partialDeriv (contDiff_partialDeriv (n := 1) hf)) hψ.continuous hψs).congr
      (ae_of_all _ fun y => mul_comm _ _)
  have i2 : ∀ κ : Fin 4, Integrable fun y => A y μ * partialDeriv κ (partialDeriv κ ψ) y :=
    fun κ => integrable_mul_of_hasCompactSupport hf.continuous (hdd κ) (hdds κ)
  have hmain : ∫ y, ψ y * dalembertian (fun y => A y μ) y
      = ∫ y, A y μ * dalembertian ψ y := by
    simp only [dalembertian, Finset.mul_sum, mul_left_comm (_ : ℝ) (metricSign _)]
    rw [integral_finsetSum _ fun κ _ => (i1 κ).const_mul _,
      integral_finsetSum _ fun κ _ => (i2 κ).const_mul _]
    exact Finset.sum_congr rfl fun κ _ => by
      rw [integral_const_mul, integral_const_mul, hsym]
  have hweak : ∫ y, A y μ * dalembertian ψ y = 0 := by
    have h0 := h.integral_movingPotential_mul_dalembertian q hψ2 hψs μ
    rw [integral_test_path_eq_zero hoff hψt, mul_zero] at h0
    have e : ∀ y, A y μ * dalembertian ψ y
        = metricSign μ * (metricSign μ * movingPotential q r y μ * dalembertian ψ y) := by
      intro y
      by_cases hy : y ∈ tsupport ψ
      · rw [congrFun (he (hψt hy)) μ, ← mul_assoc, ← mul_assoc, metricSign_mul_self, one_mul]
      · have h1 : dalembertian ψ y = 0 := by
          refine Finset.sum_eq_zero fun κ _ => ?_
          have h2 : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
          have h3 : partialDeriv κ ψ =ᶠ[𝓝 y] fun _ => 0 :=
            h2.eventuallyEq_nhds.mono fun z hz => by
              rw [partialDeriv, hz.fderiv_eq]
              simp
          rw [partialDeriv, h3.fderiv_eq]
          simp
        simp only [h1, mul_zero]
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, h0, mul_zero]
  rw [hmain, hweak]

/-- **The Lorenz gauge condition** `∂_μ A^μ = 0` away from the path. -/
theorem lorenzDivergence_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) : lorenzDivergence (movingPotential q r) x = 0 := by
  obtain ⟨ε, hε, hoff, A, hA, he⟩ := exists_local_potential h hr hx q
  have hf : ∀ μ, ContDiff ℝ 2 fun y => A y μ := contDiff_pi.1 hA
  have hdiv : lorenzDivergence (movingPotential q r) x = lorenzDivergence A x := by
    refine Finset.sum_congr rfl fun κ _ => ?_
    have e : (fun y => movingPotential q r y κ) =ᶠ[𝓝 x] fun y => A y κ :=
      (eventually_of_mem (ball_mem_nhds x hε) fun y hy => (congrFun (he hy) κ).symm)
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  have hcont : Continuous (lorenzDivergence A) := continuous_finsetSum _ fun κ _ =>
    continuous_const.mul (continuous_partialDeriv ((hf κ).of_le one_le_two))
  rw [hdiv]
  refine eq_zero_of_integral_test_eq_zero hcont hε fun ψ hψ hψs hψt => ?_
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have i1 : ∀ κ : Fin 4, Integrable fun y => ψ y * partialDeriv κ (fun y => A y κ) y :=
    fun κ => (integrable_mul_of_hasCompactSupport
      (continuous_partialDeriv ((hf κ).of_le one_le_two)) hψ.continuous hψs).congr
      (ae_of_all _ fun y => mul_comm _ _)
  have i2 : ∀ κ : Fin 4, Integrable fun y => A y κ * partialDeriv κ ψ y := fun κ =>
    integrable_mul_of_hasCompactSupport (hf κ).continuous (continuous_partialDeriv hψ1)
      (hasCompactSupport_partialDeriv hψs)
  have hmain : ∫ y, ψ y * lorenzDivergence A y
      = -∫ y, ∑ κ, metricSign κ * A y κ * partialDeriv κ ψ y := by
    simp only [lorenzDivergence, Finset.mul_sum, mul_left_comm (_ : ℝ) (metricSign _), mul_assoc]
    rw [integral_finsetSum _ fun κ _ => (i1 κ).const_mul _,
      integral_finsetSum _ fun κ _ => (i2 κ).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_const_mul, integral_const_mul,
      integral_mul_partialDeriv ((hf κ).of_le one_le_two) hψ1 hψs, mul_neg, neg_neg]
    exact congrArg _ (integral_congr_ae (ae_of_all _ fun y => mul_comm _ _))
  have hweak : ∫ y, ∑ κ, metricSign κ * A y κ * partialDeriv κ ψ y = 0 := by
    rw [← h.integral_movingPotential_lorenz q hψ1 hψs]
    refine integral_congr_ae (ae_of_all _ fun y => Finset.sum_congr rfl fun κ _ => ?_)
    by_cases hy : y ∈ tsupport ψ
    · rw [congrFun (he (hψt hy)) κ]
    · have h1 : partialDeriv κ ψ y = 0 := by
        rw [partialDeriv, (notMem_tsupport_iff_eventuallyEq.1 hy).fderiv_eq]
        simp
      simp only [h1, mul_zero]
  rw [hmain, hweak, neg_zero]

/-- **The potential of a moving charge solves Maxwell's equations without sources** away from the
path. -/
theorem maxwell_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) (ν : Fin 4) :
    ∑ μ, partialDeriv μ (fun y => fieldStrengthUp (movingPotential q r) y μ ν) x = 0 := by
  have h3 : ContDiff ℝ (2 + 1) r := by exact_mod_cast hr
  rw [sum_partialDeriv_fieldStrengthUp_of_lorenz (contDiffAt_movingPotential h h3 hx q)
    ((h.isOpen_ne_path.eventually_mem hx).mono fun y hy =>
      lorenzDivergence_movingPotential h hr hy q), dalembertian_movingPotential h hr hx, mul_zero]

/-- Near an event away from the path the fields are those of a solution of Maxwell's equations on
all of spacetime, with a current that vanishes at the event. -/
private theorem exists_solvesMaxwell (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    ∃ A : Potential, ∃ J : Current, SolvesMaxwell J A ∧ J x = 0 ∧
      electricField A =ᶠ[𝓝 x] electricField (movingPotential q r) ∧
      magneticField A =ᶠ[𝓝 x] magneticField (movingPotential q r) := by
  obtain ⟨ε, hε, -, A, hA, he⟩ := exists_local_potential h hr hx q
  have hF : ∀ᶠ y in 𝓝 x, ∀ μ ν : Fin 4,
      fieldStrength A y μ ν = fieldStrength (movingPotential q r) y μ ν := by
    filter_upwards [isOpen_ball.eventually_mem (mem_ball_self hε)] with y hy μ ν
    have e : ∀ κ : Fin 4, (fun z => A z κ) =ᶠ[𝓝 y] fun z => movingPotential q r z κ :=
      fun κ => eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => congrFun (he hz) κ
    simp only [fieldStrength, partialDeriv, (e _).fderiv_eq]
  refine ⟨A, fun y ν => ∑ μ, partialDeriv μ (fun z => fieldStrengthUp A z μ ν) y,
    ⟨hA, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · funext ν
    rw [Pi.zero_apply, ← maxwell_movingPotential h hr hx q ν]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have e : (fun z => fieldStrengthUp A z μ ν)
        =ᶠ[𝓝 x] fun z => fieldStrengthUp (movingPotential q r) z μ ν :=
      hF.mono fun z hz => by simp only [fieldStrengthUp, hz]
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  · filter_upwards [hF] with y hy
    funext i
    exact hy _ _
  · filter_upwards [hF] with y hy
    funext i
    fin_cases i <;> exact hy _ _

/-- **Gauss's law** `∇ · E = 0` away from the path. -/
theorem gauss_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    spatialDiv (electricField (movingPotential q r)) x = 0 := by
  obtain ⟨A, J, hA, hJ, hE, -⟩ := exists_solvesMaxwell h hr hx q
  have h1 := hA.gauss x
  rw [chargeDensity, hJ, Pi.zero_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun y => electricField (movingPotential q r) y i)
      =ᶠ[𝓝 x] fun y => electricField A y i := hE.mono fun y hy => (congrFun hy i).symm
  rw [partialDeriv, partialDeriv, e.fderiv_eq]

/-- **Ampère–Maxwell law** `∇ × B - ∂_t E = 0` away from the path. -/
theorem ampere_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) (i : Fin 3) :
    spatialCurl (magneticField (movingPotential q r)) x i
      - partialDeriv 0 (fun y => electricField (movingPotential q r) y i) x = 0 := by
  obtain ⟨A, J, hA, hJ, hE, hB⟩ := exists_solvesMaxwell h hr hx q
  have h1 := hA.ampere x i
  rw [currentDensity, hJ, Pi.zero_apply] at h1
  have eE : ∀ j, partialDeriv 0 (fun y => electricField (movingPotential q r) y j) x
      = partialDeriv 0 (fun y => electricField A y j) x := fun j => by
    have e : (fun y => electricField (movingPotential q r) y j)
        =ᶠ[𝓝 x] fun y => electricField A y j := hE.mono fun y hy => (congrFun hy j).symm
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  have eB : ∀ (μ : Fin 4) (j : Fin 3),
      partialDeriv μ (fun y => magneticField (movingPotential q r) y j) x
        = partialDeriv μ (fun y => magneticField A y j) x := fun μ j => by
    have e : (fun y => magneticField (movingPotential q r) y j)
        =ᶠ[𝓝 x] fun y => magneticField A y j := hB.mono fun y hy => (congrFun hy j).symm
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  rw [← h1, eE]
  simp only [spatialCurl, eB]

/-- **No magnetic charges**: `∇ · B = 0` away from the path. -/
theorem gauss_magnetism_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) :
    spatialDiv (magneticField (movingPotential q r)) x = 0 := by
  obtain ⟨A, J, hA, -, -, hB⟩ := exists_solvesMaxwell h hr hx q
  rw [← gauss_magnetism hA.contDiff x]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun y => magneticField (movingPotential q r) y i)
      =ᶠ[𝓝 x] fun y => magneticField A y i := hB.mono fun y hy => (congrFun hy i).symm
  rw [partialDeriv, partialDeriv, e.fderiv_eq]

/-- **Faraday's law** `∇ × E + ∂_t B = 0` away from the path. -/
theorem faraday_movingPotential (h : SlowerThanLight r β) (hr : ContDiff ℝ 3 r)
    (hx : spatial x ≠ r (x 0)) (q : ℝ) (i : Fin 3) :
    spatialCurl (electricField (movingPotential q r)) x i
      + partialDeriv 0 (fun y => magneticField (movingPotential q r) y i) x = 0 := by
  obtain ⟨A, J, hA, -, hE, hB⟩ := exists_solvesMaxwell h hr hx q
  have eE : ∀ (μ : Fin 4) (j : Fin 3),
      partialDeriv μ (fun y => electricField (movingPotential q r) y j) x
        = partialDeriv μ (fun y => electricField A y j) x := fun μ j => by
    have e : (fun y => electricField (movingPotential q r) y j)
        =ᶠ[𝓝 x] fun y => electricField A y j := hE.mono fun y hy => (congrFun hy j).symm
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  have eB : partialDeriv 0 (fun y => magneticField (movingPotential q r) y i) x
      = partialDeriv 0 (fun y => magneticField A y i) x := by
    have e : (fun y => magneticField (movingPotential q r) y i)
        =ᶠ[𝓝 x] fun y => magneticField A y i := hB.mono fun y hy => (congrFun hy i).symm
    rw [partialDeriv, partialDeriv, e.fderiv_eq]
  rw [← faraday hA.contDiff x i, eB]
  simp only [spatialCurl, eE]

end PhysicsMath.Electromagnetism.MovingCharge
