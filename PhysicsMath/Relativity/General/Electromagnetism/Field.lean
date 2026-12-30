module

public import PhysicsMath.Relativity.General.Action.StationaryAction

/-!
# The electromagnetic field in curved spacetime

For an antisymmetric field `F_ab` on a chart, the action of the electromagnetic field is
`S_m = ∫ √|det g| (-¼ g^ac g^bd F_ab F_cd) dⁿx`. Its variation in the metric at fixed `F_ab` gives
the stress-energy tensor `T_ab = -F_ac F_b^c + ¼ g_ab F_cd F^cd`. Hence the metric makes gravity
with this field stationary exactly if it solves Einstein's equation with this tensor. In four
dimensions `T` has the trace zero.

Heaviside–Lorentz units, as in `Electromagnetism/Maxwell/`.

## Physical assumptions
- The principle of stationary action, `IsStationaryAction` (from `General/Action/Postulates.lean`).

## Inputs
The action of the electromagnetic field. Maxwell's equations without charges, `SolvesVacuumMaxwell`,
are stated here; `Electromagnetism/StationaryAction.lean` derives them, for a field with a
potential, from stationary action in the potential.

## Main definitions
- `electromagneticLagrangian`, `electromagneticStressEnergy`, `electromagneticActionChange`
- `SolvesVacuumMaxwell`

## Main results
- `electromagneticStressEnergy_apply`: the tensor in components
- `isStressEnergy_electromagneticField`
- `isStationaryAction_electromagneticField_iff`
- `trace_electromagneticStressEnergy`, `SatisfiesEinsteinEquation.ricci_eq_of_electromagneticField`

## Not covered
Charges and currents.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §90, §94
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} (g : ChartMetric n) {F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

/-- The Lagrangian density `-¼ F_ab F^ab = ¼ tr(g⁻¹ F g⁻¹ F)` of an antisymmetric field. -/
noncomputable def electromagneticLagrangian (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  (g.inverse y * F y * g.inverse y * F y).trace / 4

/-- The **stress-energy tensor of the electromagnetic field**,
`T_ab = -F_ac F_b^c + ¼ g_ab F_cd F^cd` (`electromagneticStressEnergy_apply`). -/
noncomputable def electromagneticStressEnergy (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  F y * g.inverse y * F y - electromagneticLagrangian g F y • g.toFun y

/-- The change `S_m[g + ε h] - S_m[g]` of the **action of the electromagnetic field**
`S_m = -¼ ∫ √|det g| g^ac g^bd F_ab F_cd` at fixed `F_ab`. -/
noncomputable def electromagneticActionChange (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    MatterActionChange g :=
  fun h ε => ∫ x, ((g.perturb h ε).volumeDensity x * electromagneticLagrangian (g.perturb h ε) F x
    - g.volumeDensity x * electromagneticLagrangian g F x)

/-- **Maxwell's equations without charges** in curved spacetime, for a smooth antisymmetric field:
`∂_a F_bc + ∂_b F_ca + ∂_c F_ab = 0` (the field has locally a potential) and
`∂_a (√|det g| F^ab) = 0` with `F^ab = g^ac g^bd F_cd`. -/
structure SolvesVacuumMaxwell (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  antisymm : ∀ y ∈ g.domain, (F y)ᵀ = -F y
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain
  /-- The homogeneous equations. -/
  closed : ∀ y ∈ g.domain, ∀ a b c, partialDeriv a (fun z => F z b c) y
    + partialDeriv b (fun z => F z c a) y + partialDeriv c (fun z => F z a b) y = 0
  /-- The equations with the sources, here without charges. -/
  divergence : ∀ y ∈ g.domain, ∀ b,
    ∑ a, partialDeriv a (fun z => g.volumeDensity z * (g.inverse z * F z * g.inverse z) a b) y = 0

variable {g}

/-- The stress-energy tensor in components: `T_ab = -F_ac F_b^c + ¼ g_ab F_cd F^cd`, where
`F_b^c = F_bd g^dc` and `F^cd = g^ce g^df F_ef`. -/
theorem electromagneticStressEnergy_apply {y : Fin n → ℝ} (hy : y ∈ g.domain)
    (hF : (F y)ᵀ = -F y) (a b : Fin n) :
    electromagneticStressEnergy g F y a b
      = -(∑ c, F y a c * ∑ d, F y b d * g.inverse y d c)
        + g.toFun y a b * (∑ c, ∑ d, F y c d * (g.inverse y * F y * g.inverse y) c d) / 4 := by
  have hanti : ∀ i j, F y j i = -F y i j := fun i j => by
    have h := congrFun (congrFun hF i) j
    rwa [Matrix.transpose_apply] at h
  have h1 : (F y * g.inverse y * F y) a b = -∑ c, F y a c * ∑ d, F y b d * g.inverse y d c := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_apply, ← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
    rw [hanti b d, g.inverse_comm hy d c]
    ring
  have h2 : ∀ (M : Matrix (Fin n) (Fin n) ℝ), ∑ c, ∑ d, F y c d * M c d = -(M * F y).trace := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hanti c d]
    ring
  rw [electromagneticStressEnergy, Matrix.sub_apply, Matrix.smul_apply, h1, h2,
    electromagneticLagrangian, smul_eq_mul]
  ring

private theorem smooth_field (hF : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain)
    (a b : Fin n) {x : Fin n → ℝ} (hx : x ∈ g.domain) : ContDiffAt ℝ ∞ (fun y => F y a b) x :=
  (hF a b).contDiffAt (g.isOpen_domain.mem_nhds hx)

/-- The Lagrangian density in components. -/
private theorem electromagneticLagrangian_eq_sum (g : ChartMetric n)
    (F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    electromagneticLagrangian g F x
      = (∑ a, ∑ b, (∑ c, g.inverse x a c * F x c b) * ∑ d, g.inverse x b d * F x d a) / 4 := by
  rw [electromagneticLagrangian, Matrix.mul_assoc (g.inverse x * F x)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem smooth_electromagneticLagrangian
    (hF : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain) {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (electromagneticLagrangian g F) x := by
  have hM : ∀ a b, ContDiffAt ℝ ∞ (fun y => ∑ c, g.inverse y a c * F y c b) x := fun a b =>
    ContDiffAt.sum fun c _ => (g.smooth_inverse hx a c).mul (smooth_field hF c b hx)
  rw [funext (electromagneticLagrangian_eq_sum g F)]
  exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hM a b).mul (hM b a)).div_const 4

/-- The variation of the Lagrangian density: `-½ tr(g⁻¹ h g⁻¹ F g⁻¹ F)`. -/
private theorem hasDerivAt_electromagneticLagrangian (h : g.Variation) {x : Fin n → ℝ}
    (hx : x ∈ g.domain) :
    HasDerivAt (fun ε => electromagneticLagrangian (g.perturb h ε) F x)
      (-(g.inverse x * h.toFun x * g.inverse x * F x * g.inverse x * F x).trace / 2) 0 := by
  have hM : HasEntryDerivAt (fun ε => (g.perturb h ε).toFun x) (h.toFun x) 0 :=
    g.hasEntryDerivAt_toFun h x
  have h0 : (g.perturb h 0).toFun x = g.toFun x := congrFun (g.perturb_zero_toFun h) x
  have hdet : ((g.perturb h 0).toFun x).det ≠ 0 := by
    rw [h0]
    exact g.det_ne_zero x hx
  have hinv : ∀ a b, DifferentiableAt ℝ (fun ε => ((g.perturb h ε).toFun x)⁻¹ a b) 0 := by
    intro a b
    have hs : ∀ a b, ContDiffAt ℝ 1 (fun ε : ℝ => (g.toFun x + ε • h.toFun x) a b) 0 := by
      intro a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
    have h1 := contDiffAt_inv_of_entries (M := fun ε : ℝ => g.toFun x + ε • h.toFun x) hs
      (by simpa using g.det_ne_zero x hx) a b
    refine (h1.differentiableAt one_ne_zero).congr_of_eventuallyEq ?_
    filter_upwards [g.eventually_perturb_toFun h] with ε hε
    rw [hε]
  have hI := hM.inv hdet hinv
  rw [h0] at hI
  set D : Matrix (Fin n) (Fin n) ℝ := -((g.toFun x)⁻¹ * h.toFun x * (g.toFun x)⁻¹) with hD
  have hP : ∀ a b, HasDerivAt (fun ε => ∑ c, ((g.perturb h ε).toFun x)⁻¹ a c * F x c b)
      ((D * F x) a b) 0 := fun a b => by
    rw [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hI a c).mul_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hP a b).mul (hP b a)
  simp only [electromagneticLagrangian_eq_sum]
  refine (hsum.div_const 4).congr_deriv ?_
  have h00 : ∀ a b, (∑ c, ((g.perturb h 0).toFun x)⁻¹ a c * F x c b)
      = (g.inverse x * F x) a b := fun a b => by
    rw [h0, Matrix.mul_apply]
    rfl
  have htr : ∀ P Q : Matrix (Fin n) (Fin n) ℝ, ∑ a, ∑ b, P a b * Q b a = (P * Q).trace :=
    fun P Q => by simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [h00, Finset.sum_add_distrib, htr]
  rw [Matrix.trace_mul_comm (g.inverse x * F x) (D * F x), hD]
  simp only [Matrix.neg_mul, Matrix.trace_neg, ChartMetric.inverse, ← Matrix.mul_assoc]
  ring

/-- The product of the volume and the Lagrangian density is smooth in `(ε, x)`. -/
private theorem contDiffAt_electromagnetic_density
    (hF : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain) (h : g.Variation) {x : Fin n → ℝ}
    (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb h p.1).volumeDensity p.2
      * electromagneticLagrangian (g.perturb h p.1) F p.2) (0, x) := by
  refine (g.contDiffAt_perturb_density h hx).1.mul ?_
  have hM : ∀ a b, ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (g.toFun p.2 + p.1 • h.toFun p.2) a b) (0, x) := fun a b => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((g.smooth x hx a b).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd).add
      (contDiffAt_fst.mul ((h.smooth a b).contDiffAt.comp (f := Prod.snd) ((0 : ℝ), x)
        contDiffAt_snd))
  have hinv : ∀ a b, ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (g.toFun p.2 + p.1 • h.toFun p.2)⁻¹ a b) (0, x) := fun a b =>
    contDiffAt_inv_of_entries (M := fun p : ℝ × (Fin n → ℝ) => g.toFun p.2 + p.1 • h.toFun p.2)
      hM (by simpa using g.det_ne_zero x hx) a b
  have hP : ∀ a b, ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      ∑ c, (g.toFun p.2 + p.1 • h.toFun p.2)⁻¹ a c * F p.2 c b) (0, x) := fun a b =>
    ContDiffAt.sum fun c _ => (hinv a c).mul
      ((smooth_field hF c b hx).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd)
  have hL : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (∑ a, ∑ b, (∑ c, (g.toFun p.2 + p.1 • h.toFun p.2)⁻¹ a c * F p.2 c b)
        * ∑ d, (g.toFun p.2 + p.1 • h.toFun p.2)⁻¹ b d * F p.2 d a) / 4) (0, x) :=
    (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hP a b).mul (hP b a)).div_const 4
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (g.eventually_perturb_toFun h)]
    with p hp
  rw [electromagneticLagrangian_eq_sum]
  simp only [ChartMetric.inverse, hp]

/-- The stress-energy tensor in the form of the trace that the variation produces. -/
private theorem trace_stressEnergy_mul (h : g.Variation) {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    (g.inverse x * electromagneticStressEnergy g F x * g.inverse x * h.toFun x).trace
      = (g.inverse x * h.toFun x * g.inverse x * F x * g.inverse x * F x).trace
        - electromagneticLagrangian g F x * (g.inverse x * h.toFun x).trace := by
  have h1 : (g.inverse x * (F x * g.inverse x * F x) * g.inverse x * h.toFun x).trace
      = (g.inverse x * h.toFun x * g.inverse x * F x * g.inverse x * F x).trace := by
    have h := Matrix.trace_mul_comm (g.inverse x * F x * g.inverse x * F x)
      (g.inverse x * h.toFun x)
    simp only [← Matrix.mul_assoc] at h ⊢
    exact h
  have h2 : g.inverse x * g.toFun x * g.inverse x = g.inverse x := by
    rw [g.inverse_mul hx, Matrix.one_mul]
  rw [electromagneticStressEnergy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.trace_sub, h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, h2,
    smul_eq_mul]

/-- **The stress-energy tensor of the electromagnetic field**: the variation of its action in the
metric is `-½ ∫ √|det g| T^ab h_ab` with `T_ab = -F_ac F_b^c + ¼ g_ab F_cd F^cd`. -/
theorem isStressEnergy_electromagneticField (hanti : ∀ y ∈ g.domain, (F y)ᵀ = -F y)
    (hF : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain) :
    IsStressEnergy g (electromagneticActionChange g F) (electromagneticStressEnergy g F) where
  isSymm x hx := by
    refine Matrix.IsSymm.sub ?_ ((g.isSymm x hx).smul _)
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hanti x hx,
      g.inverse_transpose hx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  continuousOn a b x hx := by
    have h1 : ContinuousAt (fun y => (F y * g.inverse y * F y) a b) x := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun c _ => (tendsto_finsetSum _ fun d _ =>
        ((smooth_field hF a d hx).continuousAt.mul (g.smooth_inverse hx d c).continuousAt)).mul
          (smooth_field hF c b hx).continuousAt
    exact (h1.sub ((smooth_electromagneticLagrangian hF hx).continuousAt.mul
      (g.smooth x hx a b).continuousAt)).continuousWithinAt
  variation h := by
    set K := tsupport h.toFun with hKdef
    have hK : IsCompact K := h.hasCompactSupport.isCompact
    set Φ : ℝ × (Fin n → ℝ) → ℝ := fun p =>
      (g.perturb h p.1).volumeDensity p.2 * electromagneticLagrangian (g.perturb h p.1) F p.2
        - g.volumeDensity p.2 * electromagneticLagrangian g F p.2 with hΦ
    have hΦ0 : ∀ ε, ∀ x ∉ K, Φ (ε, x) = 0 := fun ε x hx => by
      have he := g.perturb_toFun_eventuallyEq h ε hx
      have hL : electromagneticLagrangian (g.perturb h ε) F x
          = electromagneticLagrangian g F x := by
        simp only [electromagneticLagrangian, ChartMetric.inverse, he.self_of_nhds]
      simp only [hΦ, ChartMetric.volumeDensity_congr he, hL, sub_self]
    have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ (0, x) := fun x hx => by
      have hxU := h.tsupport_subset hx
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
          g.volumeDensity p.2 * electromagneticLagrangian g F p.2) (0, x) := by
        have hb : ContDiffAt ℝ ∞
            (fun y => g.volumeDensity y * electromagneticLagrangian g F y) x :=
          (g.smooth_volumeDensity hxU).mul (smooth_electromagneticLagrangian hF hxU)
        exact hb.comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd
      exact (contDiffAt_electromagnetic_density hF h hxU).sub h2
    have hmain := (ChartMetric.hasDerivAt_integral_of_compact_variation hK hs hΦ0).2
    refine hmain.congr_deriv ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ g.domain
    · have h0 : (g.perturb h 0).volumeDensity x = g.volumeDensity x :=
        ChartMetric.volumeDensity_congr
          (Eventually.of_forall fun y => congrFun (g.perturb_zero_toFun h) y)
      have h1 : electromagneticLagrangian (g.perturb h 0) F x
          = electromagneticLagrangian g F x := by
        simp only [electromagneticLagrangian, ChartMetric.inverse,
          congrFun (g.perturb_zero_toFun h) x]
      have hd := ((g.hasDerivAt_volumeDensity h hx).fun_mul
        (hasDerivAt_electromagneticLagrangian (F := F) h hx)).sub_const
          (g.volumeDensity x * electromagneticLagrangian g F x)
      rw [h0, h1] at hd
      refine hd.deriv.trans ?_
      rw [trace_stressEnergy_mul h hx]
      ring
    · have hxK : x ∉ K := fun hh => hx (h.tsupport_subset hh)
      have h0 : (fun ε => Φ (ε, x)) = fun _ => 0 := funext fun ε => hΦ0 ε x hxK
      simp only [h0, deriv_const, image_eq_zero_of_notMem_tsupport hxK,
        Matrix.trace_zero, mul_zero]

/-- **The action of gravity and the electromagnetic field is stationary in the metric exactly if
Einstein's equation holds** with the stress-energy tensor of the field. -/
theorem isStationaryAction_electromagneticField_iff {Λ κ : ℝ}
    (hanti : ∀ y ∈ g.domain, (F y)ᵀ = -F y)
    (hF : ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) g.domain) (hκ : κ ≠ 0) :
    IsStationaryAction g Λ κ (electromagneticActionChange g F)
      ↔ SatisfiesEinsteinEquation g Λ κ (electromagneticStressEnergy g F) :=
  isStationaryAction_iff_satisfiesEinsteinEquation
    (isStressEnergy_electromagneticField hanti hF) hκ

/-- **In four dimensions the stress-energy tensor of the electromagnetic field has the trace
zero.** -/
theorem trace_electromagneticStressEnergy {g : ChartMetric 4}
    (F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) {x : Fin 4 → ℝ} (hx : x ∈ g.domain) :
    (g.inverse x * electromagneticStressEnergy g F x).trace = 0 := by
  rw [electromagneticStressEnergy, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, g.inverse_mul hx, Matrix.trace_one, electromagneticLagrangian]
  simp only [← Matrix.mul_assoc, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- Because the trace vanishes, Einstein's equation with the electromagnetic field says
`R_ab = κ T_ab - Λ g_ab`. -/
theorem SatisfiesEinsteinEquation.ricci_eq_of_electromagneticField {g : ChartMetric 4}
    {F : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {Λ κ : ℝ}
    (h : SatisfiesEinsteinEquation g Λ κ (electromagneticStressEnergy g F)) {x : Fin 4 → ℝ}
    (hx : x ∈ g.domain) :
    g.ricci x = κ • electromagneticStressEnergy g F x - Λ • g.toFun x := by
  have h1 := h x hx
  have htr := congrArg (fun M => (g.inverse x * M).trace) h1
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    trace_inverse_mul_einstein hx, trace_electromagneticStressEnergy F hx, g.inverse_mul hx,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_zero] at htr
  have hR : g.scalarCurvature x = -(4 * Λ) := by
    push_cast at htr
    linear_combination -htr
  rw [ChartMetric.einstein, hR] at h1
  rw [← h1]
  module

end PhysicsMath.Relativity.General
