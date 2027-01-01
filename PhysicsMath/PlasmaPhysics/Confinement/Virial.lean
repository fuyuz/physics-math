module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.PlasmaPhysics.Confinement.Equilibrium

/-!
# The virial theorem: no plasma holds itself together

For a static equilibrium the stress `σ_ij = -(p + B²/2) δ_ij + B_i B_j` has no divergence, so that
`∂_j (x_i σ_ij) = σ_ii = -(3p + B²/2)`. Integrated over the cube `[-R, R]³` this says that
`∫ (3p + B²/2)` is a surface term. If the pressure is nonnegative and the stress falls off faster
than `1/|x|³`, the surface term vanishes in the limit and there is neither plasma pressure nor
field: an equilibrium needs something outside, such as coils, walls or gravity.

## Physical assumptions
Those of `IsStaticEquilibrium` (`Equilibrium.lean`): ideal magnetohydrodynamics without gravity.
The equilibrium fills all of space, so that no external currents or walls exist.

## Main definitions
- `equilibriumStress p B`

## Main results
- `IsStaticEquilibrium.sum_partialDeriv_stress`: `∂_j σ_ij = 0`
- `IsStaticEquilibrium.virial_identity`: `∫ (3p + B²/2)` over a cube is a surface integral
- `IsStaticEquilibrium.virial_bound`: it is at most `72 R³ M` if `|σ_ij| ≤ M` on the surface
- `IsStaticEquilibrium.eq_zero_of_stress_decay`: **no plasma holds itself together**

## Not covered
- Equilibria held by gravity (stars), equilibria with flow, and the time dependent virial theorem.

## References
- S. Chandrasekhar, E. Fermi, *Problems of gravitational stability in the presence of a magnetic
  field*, Astrophys. J. **118**, 116 (1953)
-/

@[expose] public section

open Matrix MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff Topology

namespace PhysicsMath.PlasmaPhysics

/-- The stress `mhdStress` of a pressure and a field that depend on the position only. -/
noncomputable def equilibriumStress (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mhdStress (fun e => p (Fin.tail e)) (fun e => B (Fin.tail e)) (event 0 x)

variable {p : (Fin 3 → ℝ) → ℝ} {B : (Fin 3 → ℝ) → Fin 3 → ℝ}

theorem equilibriumStress_apply (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) :
    equilibriumStress p B x i j
      = -(if i = j then p x + B x ⬝ᵥ B x / 2 else 0) + B x i * B x j :=
  rfl

/-- The trace of the stress is `-(3p + B²/2)`. -/
theorem trace_equilibriumStress (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : (equilibriumStress p B x).trace = -(3 * p x + B x ⬝ᵥ B x / 2) := by
  simp only [Matrix.trace, Matrix.diag, equilibriumStress_apply, dotProduct, Fin.sum_univ_three,
    ite_true]
  ring

theorem contDiff_equilibriumStress (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B) (i j : Fin 3) :
    ContDiff ℝ 1 fun x => equilibriumStress p B x i j := by
  have hB' := contDiff_pi.1 hB
  simp only [equilibriumStress_apply]
  refine ContDiff.add ?_ ((hB' i).mul (hB' j))
  split
  · exact (hp.add ((ContDiff.dotProduct_three hB hB).div_const _)).neg
  · exact contDiff_const

/-- **The stress of an equilibrium has no divergence.** -/
theorem IsStaticEquilibrium.sum_partialDeriv_stress (h : IsStaticEquilibrium p B)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, partialDeriv j (fun y => equilibriumStress p B y i j) x = 0 := by
  have htail : ContDiff ℝ 1 fun e : Event => Fin.tail e :=
    contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id (Fin.succ i)
  have hp : ContDiff ℝ 1 fun e : Event => p (Fin.tail e) := h.contDiff_pressure.comp htail
  have hB : ContDiff ℝ 1 fun e : Event => B (Fin.tail e) := h.contDiff_field.comp htail
  have hdiv : spatialDiv (fun e => B (Fin.tail e)) (event 0 x) = 0 := by
    rw [spatialDiv_comp_tail]
    exact h.div_free x
  have key := tensorDivergence_mhdStress (x := event 0 x) (hp.differentiable one_ne_zero _)
    (hB.differentiable one_ne_zero _) hdiv i
  rw [magneticForce, spatialCurl_comp_tail, partialDeriv_succ_comp_tail p i (event 0 x)] at key
  have hf : partialDeriv i p x = (vecCurl B x ⨯₃ B x) i := congrFun (h.force_balance x) i
  have e : tensorDivergence (mhdStress (fun e => p (Fin.tail e)) (fun e => B (Fin.tail e)))
      (event 0 x) i = ∑ j, partialDeriv j (fun y => equilibriumStress p B y i j) x := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc := contDiff_mhdStress hp hB i j
    have := partialDeriv_comp_cons (t := 0) (z := x) (hc.differentiable one_ne_zero _) j
    exact this.symm
  rw [e] at key
  rw [key]
  exact neg_add_eq_zero.2 hf

/-- The field `-x_i σ_ij` whose divergence is `3p + B²/2`. -/
private noncomputable def virialField (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -∑ i, x i * equilibriumStress p B x i j

private theorem contDiff_virialField (h : IsStaticEquilibrium p B) (j : Fin 3) :
    ContDiff ℝ 1 (virialField p B j) :=
  (ContDiff.sum fun i _ => (contDiff_pi.1 contDiff_id i).mul
    (contDiff_equilibriumStress h.contDiff_pressure h.contDiff_field i j)).neg

private theorem sum_partialDeriv_virialField (h : IsStaticEquilibrium p B) (x : Fin 3 → ℝ) :
    ∑ j, partialDeriv j (virialField p B j) x = 3 * p x + B x ⬝ᵥ B x / 2 := by
  have hs : ∀ i j, DifferentiableAt ℝ (fun y => equilibriumStress p B y i j) x := fun i j =>
    (contDiff_equilibriumStress h.contDiff_pressure h.contDiff_field i j).differentiable
      one_ne_zero x
  have hx : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i) x :=
    fun i => differentiableAt_apply i x
  have hd : ∀ i j : Fin 3, partialDeriv j (fun y => y i * equilibriumStress p B y i j) x
      = (if j = i then equilibriumStress p B x i j else 0)
        + x i * partialDeriv j (fun y => equilibriumStress p B y i j) x := by
    intro i j
    rw [partialDeriv_mul (f := fun y : Fin 3 → ℝ => y i) (hx i) (hs i j), partialDeriv,
      (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [Pi.single_apply, eq_comm]
  have hj : ∀ j, partialDeriv j (virialField p B j) x
      = -∑ i, ((if j = i then equilibriumStress p B x i j else 0)
        + x i * partialDeriv j (fun y => equilibriumStress p B y i j) x) := by
    intro j
    unfold virialField
    rw [partialDeriv_neg, partialDeriv_sum (f := fun i y => y i * equilibriumStress p B y i j)
      fun i _ => (hx i).mul (hs i j)]
    simp only [hd]
  have h0 : ∑ j, ∑ i, x i * partialDeriv j (fun y => equilibriumStress p B y i j) x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, h.sum_partialDeriv_stress, mul_zero]
  have htr : ∑ j, ∑ i, (if j = i then equilibriumStress p B x i j else 0)
      = (equilibriumStress p B x).trace := by
    simp [Matrix.trace]
  simp only [hj, Finset.sum_neg_distrib, Finset.sum_add_distrib, h0, add_zero, htr,
    trace_equilibriumStress, neg_neg]

/-- **The virial theorem** in the cube `[-R, R]³`: the integral of `3p + B²/2` equals the integral
of `-x_i σ_ij n_j` over the surface. -/
theorem IsStaticEquilibrium.virial_identity (h : IsStaticEquilibrium p B) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in Icc (fun _ : Fin 3 => -R) (fun _ => R), (3 * p x + B x ⬝ᵥ B x / 2)
      = ∑ j : Fin 3,
        ((∫ y in Icc (fun _ : Fin 2 => -R) (fun _ => R),
            -∑ i, j.insertNth (α := fun _ => ℝ) R y i
              * equilibriumStress p B (j.insertNth R y) i j)
          - ∫ y in Icc (fun _ : Fin 2 => -R) (fun _ => R),
            -∑ i, j.insertNth (α := fun _ => ℝ) (-R) y i
              * equilibriumStress p B (j.insertNth (-R) y) i j) := by
  have hF := contDiff_virialField h
  have hc : Continuous fun x => 3 * p x + B x ⬝ᵥ B x / 2 :=
    (continuous_const.mul h.contDiff_pressure.continuous).add
      ((ContDiff.dotProduct_three h.contDiff_field h.contDiff_field).continuous.div_const _)
  have e : ∀ x, ∑ j, fderiv ℝ (virialField p B j) x (Pi.single j 1)
      = 3 * p x + B x ⬝ᵥ B x / 2 := sum_partialDeriv_virialField h
  have key := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (fun _ => -R) (fun _ => R) (fun _ => by linarith) (virialField p B)
    (fun j x => fderiv ℝ (virialField p B j) x) ∅ countable_empty
    (fun j => (hF j).continuous.continuousOn)
    (fun x _ j => ((hF j).differentiable one_ne_zero x).hasFDerivAt)
    (by
      simp only [e]
      exact hc.continuousOn.integrableOn_Icc)
  simp only [e] at key
  exact key

/-- **The confined energy is bounded by the stress at the surface**: if `|σ_ij| ≤ M` on the surface
of the cube `[-R, R]³`, then `∫ (3p + B²/2) ≤ 72 R³ M`. -/
theorem IsStaticEquilibrium.virial_bound (h : IsStaticEquilibrium p B) {R M : ℝ} (hR : 0 ≤ R)
    (hM : ∀ x : Fin 3 → ℝ, ‖x‖ = R → ∀ i j, |equilibriumStress p B x i j| ≤ M) :
    ∫ x in Icc (fun _ : Fin 3 => -R) (fun _ => R), (3 * p x + B x ⬝ᵥ B x / 2)
      ≤ 72 * R ^ 3 * M := by
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (fun _ => R) (by rw [pi_norm_const, Real.norm_of_nonneg hR]) 0 0)
  have hvol : volume.real (Icc (fun _ : Fin 2 => -R) (fun _ => R)) = (2 * R) ^ 2 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => by linarith : _ ≤ _),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have face : ∀ (j : Fin 3) (c : ℝ), |c| = R →
      ‖∫ y in Icc (fun _ : Fin 2 => -R) (fun _ => R),
        -∑ i, j.insertNth (α := fun _ => ℝ) c y i * equilibriumStress p B (j.insertNth c y) i j‖
        ≤ 3 * (R * M) * (2 * R) ^ 2 := by
    intro j c hc
    rw [← hvol]
    refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top fun y hy => ?_
    set x : Fin 3 → ℝ := j.insertNth c y with hx
    have hcoord : ∀ i, |x i| ≤ R := by
      intro i
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
      · rw [hx, Fin.insertNth_apply_same, hc]
      · rw [hx, Fin.insertNth_apply_succAbove]
        exact abs_le.2 ⟨hy.1 k, hy.2 k⟩
    have hnorm : ‖x‖ = R := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg hR).2 hcoord) ?_
      refine le_trans ?_ (norm_le_pi_norm x j)
      rw [hx, Fin.insertNth_apply_same, Real.norm_eq_abs, hc]
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (R * M) fun i _ => ?_).trans_eq
      (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hcoord i) (hM x hnorm i j) (abs_nonneg _) hR
  rw [h.virial_identity hR]
  refine (Finset.sum_le_card_nsmul _ _ (2 * (3 * (R * M) * (2 * R) ^ 2)) fun j _ => ?_).trans_eq ?_
  · refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    rw [two_mul]
    exact add_le_add (face j R (abs_of_nonneg hR))
      (face j (-R) (by rw [abs_neg, abs_of_nonneg hR]))
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **No plasma holds itself together**: a static equilibrium in all of space with `p ≥ 0` whose
stress falls off faster than `1/|x|³` has neither pressure nor field. -/
theorem IsStaticEquilibrium.eq_zero_of_stress_decay (h : IsStaticEquilibrium p B)
    (hp : ∀ x, 0 ≤ p x)
    (hdecay : ∀ i j, Tendsto (fun x => ‖x‖ ^ 3 * equilibriumStress p B x i j)
      (cocompact (Fin 3 → ℝ)) (𝓝 0)) :
    p = 0 ∧ B = 0 := by
  set e : (Fin 3 → ℝ) → ℝ := fun x => 3 * p x + B x ⬝ᵥ B x / 2 with he
  have hBB : ∀ x, 0 ≤ B x ⬝ᵥ B x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (B x i)
  have he0 : ∀ x, 0 ≤ e x := fun x =>
    add_nonneg (mul_nonneg (by norm_num) (hp x)) (div_nonneg (hBB x) (by norm_num))
  have hc : Continuous e :=
    (continuous_const.mul h.contDiff_pressure.continuous).add
      ((ContDiff.dotProduct_three h.contDiff_field h.contDiff_field).continuous.div_const _)
  -- the integral over every cube vanishes
  have hzero : ∀ R₀ : ℝ, 0 ≤ R₀ →
      ∫ x in Icc (fun _ : Fin 3 => -R₀) (fun _ => R₀), e x ≤ 0 := by
    intro R₀ hR₀
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    -- far away the stress is small
    have hfar : ∀ᶠ x in cocompact (Fin 3 → ℝ), ∀ i j,
        |‖x‖ ^ 3 * equilibriumStress p B x i j| ≤ ε / 72 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (hdecay i j).abs
      rw [abs_zero] at this
      exact this.eventually_le_const (by positivity)
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap,
      eventually_atTop] at hfar
    obtain ⟨R₁, hR₁⟩ := hfar
    set R := max (max R₀ R₁) 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    have hRpos : 0 < R := one_pos.trans_le hR1
    have hR0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hM : ∀ x : Fin 3 → ℝ, ‖x‖ = R → ∀ i j,
        |equilibriumStress p B x i j| ≤ ε / 72 / R ^ 3 := by
      intro x hx i j
      have := hR₁ R ((le_max_right _ _).trans (le_max_left _ _)) x hx i j
      rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) 3), hx] at this
      rw [le_div_iff₀' (pow_pos hRpos 3)]
      exact this
    have hb := h.virial_bound hRpos.le hM
    refine (setIntegral_mono_set hc.continuousOn.integrableOn_Icc
      (ae_of_all _ he0) (ae_of_all _ fun x hx => ?_)).trans (hb.trans_eq ?_)
    · exact ⟨fun i => (neg_le_neg hR0).trans (hx.1 i), fun i => (hx.2 i).trans hR0⟩
    · have := (pow_pos hRpos 3).ne'
      field_simp
  -- so the integrand vanishes
  have key : ∀ x, e x = 0 := by
    intro x
    set R := ‖x‖ + 1 with hR
    have hRpos : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg x) one_pos
    have hint : ∫ y in Icc (fun _ : Fin 3 => -R) (fun _ => R), e y = 0 :=
      le_antisymm (hzero R hRpos.le) (integral_nonneg he0)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ he0)
      hc.continuousOn.integrableOn_Icc).1 hint
    have hopen : IsOpen (Metric.ball (0 : Fin 3 → ℝ) R) := Metric.isOpen_ball
    have hsub : Metric.ball (0 : Fin 3 → ℝ) R ⊆ Icc (fun _ => -R) fun _ => R := by
      intro y hy
      rw [mem_ball_zero_iff] at hy
      have hyi : ∀ i, |y i| ≤ R := fun i => (norm_le_pi_norm y i).trans hy.le
      exact ⟨fun i => (abs_le.1 (hyi i)).1, fun i => (abs_le.1 (hyi i)).2⟩
    have heq : EqOn e 0 (Metric.ball (0 : Fin 3 → ℝ) R) :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae) hopen
        hc.continuousOn continuousOn_const
    exact heq (mem_ball_zero_iff.2 (lt_add_one _))
  have hsplit : ∀ x, p x = 0 ∧ B x ⬝ᵥ B x = 0 := by
    intro x
    have hk := key x
    simp only [he] at hk
    have h1 := hp x
    have h2 := hBB x
    constructor <;> linarith
  exact ⟨funext fun x => (hsplit x).1,
    funext fun x => dotProduct_self_eq_zero.1 (hsplit x).2⟩

end PhysicsMath.PlasmaPhysics
