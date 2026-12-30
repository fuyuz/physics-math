module

public import PhysicsMath.Relativity.Cosmology.Inflation.PowerLaw
public import PhysicsMath.Relativity.General.Action.StationaryAction

/-!
# The stress-energy tensor of a scalar field from its action

For the matter action `S_m = ∫ √|det g| (½ g^ab ∂_a φ ∂_b φ - V(φ)) dⁿx` the variation in the
metric gives the stress-energy tensor `T_ab = ∂_a φ ∂_b φ - g_ab (½ g^cd ∂_c φ ∂_d φ - V)`,
`scalarStressEnergy`. Hence the metric makes gravity with this matter stationary exactly if it
solves Einstein's equation with this tensor.

## Physical assumptions
- The principle of stationary action, `IsStationaryAction` (from `General/Action/Postulates.lean`).

## Inputs
The matter action of the scalar field. The field equation of `φ`, that is, stationarity in `φ`, is
not assumed here; for a homogeneous field it follows from Einstein's equation
(`Inflation/ScalarField.lean`).

## Main definitions
- `scalarActionChange`

## Main results
- `isStressEnergy_scalarField`
- `isStationaryAction_scalarField_iff`
- `isStationaryAction_powerLawInflation`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §94
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable {n : ℕ} (g : ChartMetric n) {V : ℝ → ℝ} {φ : (Fin n → ℝ) → ℝ}

/-- The change `S_m[g + ε h] - S_m[g]` of the **action of a scalar field**
`S_m = ∫ √|det g| (½ g^ab ∂_a φ ∂_b φ - V(φ))` at fixed field. -/
noncomputable def scalarActionChange (V : ℝ → ℝ) (φ : (Fin n → ℝ) → ℝ) : MatterActionChange g :=
  fun h ε => ∫ x, ((g.perturb h ε).volumeDensity x * scalarLagrangian (g.perturb h ε) V φ x
    - g.volumeDensity x * scalarLagrangian g V φ x)

variable {g}

private theorem smooth_gradient (hφ : ContDiffOn ℝ ∞ φ g.domain) (a : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ g.domain) : ContDiffAt ℝ ∞ (partialDeriv a φ) x :=
  ((hφ.contDiffAt (g.isOpen_domain.mem_nhds hx)).fderiv_right (m := ∞) le_rfl).clm_apply
    contDiffAt_const

/-- The Lagrangian density in components. -/
private theorem scalarLagrangian_eq_sum (g : ChartMetric n) (V : ℝ → ℝ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : scalarLagrangian g V φ x
      = (∑ a, partialDeriv a φ x * ∑ b, g.inverse x a b * partialDeriv b φ x) / 2 - V (φ x) :=
  rfl

private theorem smooth_scalarLagrangian (hφ : ContDiffOn ℝ ∞ φ g.domain) (hV : ContDiff ℝ ∞ V)
    {x : Fin n → ℝ} (hx : x ∈ g.domain) : ContDiffAt ℝ ∞ (scalarLagrangian g V φ) x := by
  have hgrad := fun a => smooth_gradient hφ a hx
  rw [show scalarLagrangian g V φ = fun y => (∑ a, partialDeriv a φ y
      * ∑ b, g.inverse y a b * partialDeriv b φ y) / 2 - V (φ y) from
    funext (scalarLagrangian_eq_sum g V φ)]
  exact ((ContDiffAt.sum fun a _ => (hgrad a).mul (ContDiffAt.sum fun b _ =>
    (g.smooth_inverse hx a b).mul (hgrad b))).div_const 2).sub
    (hV.contDiffAt.comp x (hφ.contDiffAt (g.isOpen_domain.mem_nhds hx)))

/-- The variation of the Lagrangian density:
`-½ (g⁻¹ h g⁻¹)^ab ∂_a φ ∂_b φ`. -/
private theorem hasDerivAt_scalarLagrangian (h : g.Variation) {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    HasDerivAt (fun ε => scalarLagrangian (g.perturb h ε) V φ x)
      (-((fun a => partialDeriv a φ x) ⬝ᵥ
        ((g.inverse x * h.toFun x * g.inverse x) *ᵥ fun b => partialDeriv b φ x)) / 2) 0 := by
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
  have hsum : HasDerivAt (fun ε => ∑ a, partialDeriv a φ x
        * ∑ b, ((g.perturb h ε).toFun x)⁻¹ a b * partialDeriv b φ x)
      (∑ a, partialDeriv a φ x
        * ∑ b, (-((g.toFun x)⁻¹ * h.toFun x * (g.toFun x)⁻¹)) a b * partialDeriv b φ x) 0 :=
    HasDerivAt.fun_sum fun a _ =>
      (HasDerivAt.fun_sum fun b _ => (hI a b).mul_const _).const_mul _
  refine ((hsum.div_const 2).sub_const (V (φ x))).congr_deriv ?_
  simp only [dotProduct, Matrix.mulVec, ChartMetric.inverse, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib, mul_neg]

/-- The product of the volume and the Lagrangian density is smooth in `(ε, x)`. -/
private theorem contDiffAt_scalar_density (hφ : ContDiffOn ℝ ∞ φ g.domain) (hV : ContDiff ℝ ∞ V)
    (h : g.Variation) {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (g.perturb h p.1).volumeDensity p.2 * scalarLagrangian (g.perturb h p.1) V φ p.2) (0, x) := by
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
  have hgrad : ∀ a, ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => partialDeriv a φ p.2) (0, x) :=
    fun a => (smooth_gradient hφ a hx).comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd
  have hpot : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => V (φ p.2)) (0, x) :=
    hV.contDiffAt.comp ((0 : ℝ), x)
      ((hφ.contDiffAt (g.isOpen_domain.mem_nhds hx)).comp (f := Prod.snd) ((0 : ℝ), x)
        contDiffAt_snd)
  have hL : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
      (∑ a, partialDeriv a φ p.2
        * ∑ b, (g.toFun p.2 + p.1 • h.toFun p.2)⁻¹ a b * partialDeriv b φ p.2) / 2
        - V (φ p.2)) (0, x) :=
    ((ContDiffAt.sum fun a _ => (hgrad a).mul
      (ContDiffAt.sum fun b _ => (hinv a b).mul (hgrad b))).div_const 2).sub hpot
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (g.eventually_perturb_toFun h)]
    with p hp
  rw [scalarLagrangian_eq_sum]
  simp only [ChartMetric.inverse, hp]

/-- The stress-energy tensor in the form of the trace that the variation produces. -/
private theorem trace_scalarStressEnergy (h : g.Variation) {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    (g.inverse x * scalarStressEnergy g V φ x * g.inverse x * h.toFun x).trace
      = (fun a => partialDeriv a φ x) ⬝ᵥ
          ((g.inverse x * h.toFun x * g.inverse x) *ᵥ fun b => partialDeriv b φ x)
        - scalarLagrangian g V φ x * (g.inverse x * h.toFun x).trace := by
  set d : Fin n → ℝ := fun a => partialDeriv a φ x with hd
  have h1 : (g.inverse x * Matrix.vecMulVec d d * g.inverse x * h.toFun x).trace
      = d ⬝ᵥ ((g.inverse x * h.toFun x * g.inverse x) *ᵥ d) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
      dotProduct_comm]
  have h2 : g.inverse x * g.toFun x * g.inverse x = g.inverse x := by
    rw [g.inverse_mul hx, Matrix.one_mul]
  rw [scalarStressEnergy, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, h1,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, h2, smul_eq_mul]

/-- **The stress-energy tensor of a scalar field**: the variation of its action in the metric is
`-½ ∫ √|det g| T^ab h_ab` with `T_ab = ∂_a φ ∂_b φ - g_ab (½ g^cd ∂_c φ ∂_d φ - V)`. -/
theorem isStressEnergy_scalarField (hφ : ContDiffOn ℝ ∞ φ g.domain) (hV : ContDiff ℝ ∞ V) :
    IsStressEnergy g (scalarActionChange g V φ) (scalarStressEnergy g V φ) where
  isSymm x hx := by
    refine Matrix.IsSymm.sub (Matrix.ext fun a b => ?_) ((g.isSymm x hx).smul _)
    exact mul_comm _ _
  continuousOn a b x hx := by
    have hgrad := fun a => smooth_gradient hφ a hx
    have hL := (smooth_scalarLagrangian hφ hV hx).continuousAt
    exact (((hgrad a).continuousAt.mul (hgrad b).continuousAt).sub
      (hL.mul (g.smooth x hx a b).continuousAt)).continuousWithinAt
  variation h := by
    set K := tsupport h.toFun with hKdef
    have hK : IsCompact K := h.hasCompactSupport.isCompact
    set Φ : ℝ × (Fin n → ℝ) → ℝ := fun p =>
      (g.perturb h p.1).volumeDensity p.2 * scalarLagrangian (g.perturb h p.1) V φ p.2
        - g.volumeDensity p.2 * scalarLagrangian g V φ p.2 with hΦ
    have hΦ0 : ∀ ε, ∀ x ∉ K, Φ (ε, x) = 0 := fun ε x hx => by
      have he := g.perturb_toFun_eventuallyEq h ε hx
      have hL : scalarLagrangian (g.perturb h ε) V φ x = scalarLagrangian g V φ x := by
        simp only [scalarLagrangian, ChartMetric.inverse, he.self_of_nhds]
      simp only [hΦ, ChartMetric.volumeDensity_congr he, hL, sub_self]
    have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ (0, x) := fun x hx => by
      have hxU := h.tsupport_subset hx
      have h0 := (contDiffAt_scalar_density hφ hV h hxU)
      have h1 := contDiffAt_scalar_density (g := g) hφ hV
        (h := { toFun := 0
                smooth := fun _ _ => contDiff_const
                isSymm := fun _ => Matrix.isSymm_zero
                hasCompactSupport := HasCompactSupport.zero
                tsupport_subset := by rw [tsupport_zero]; exact Set.empty_subset _ }) hxU
      have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) =>
          g.volumeDensity p.2 * scalarLagrangian g V φ p.2) (0, x) := by
        have hb : ContDiffAt ℝ ∞ (fun y => g.volumeDensity y * scalarLagrangian g V φ y) x :=
          (g.smooth_volumeDensity hxU).mul (smooth_scalarLagrangian hφ hV hxU)
        exact hb.comp (f := Prod.snd) ((0 : ℝ), x) contDiffAt_snd
      exact h0.sub h2
    have hmain := (ChartMetric.hasDerivAt_integral_of_compact_variation hK hs hΦ0).2
    refine hmain.congr_deriv ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    by_cases hx : x ∈ g.domain
    · have h0 : (g.perturb h 0).volumeDensity x = g.volumeDensity x :=
        ChartMetric.volumeDensity_congr
          (Eventually.of_forall fun y => congrFun (g.perturb_zero_toFun h) y)
      have h1 : scalarLagrangian (g.perturb h 0) V φ x = scalarLagrangian g V φ x := by
        simp only [scalarLagrangian, ChartMetric.inverse, congrFun (g.perturb_zero_toFun h) x]
      have hd := ((g.hasDerivAt_volumeDensity h hx).fun_mul
        (hasDerivAt_scalarLagrangian (V := V) (φ := φ) h hx)).sub_const
          (g.volumeDensity x * scalarLagrangian g V φ x)
      rw [h0, h1] at hd
      refine hd.deriv.trans ?_
      rw [trace_scalarStressEnergy h hx]
      ring
    · have hxK : x ∉ K := fun hh => hx (h.tsupport_subset hh)
      have h0 : (fun ε => Φ (ε, x)) = fun _ => 0 := funext fun ε => hΦ0 ε x hxK
      simp only [h0, deriv_const, image_eq_zero_of_notMem_tsupport hxK,
        Matrix.trace_zero, mul_zero]

/-- **The action of gravity and a scalar field is stationary in the metric exactly if Einstein's
equation holds** with the stress-energy tensor of the field. -/
theorem isStationaryAction_scalarField_iff {Λ κ : ℝ} (hφ : ContDiffOn ℝ ∞ φ g.domain)
    (hV : ContDiff ℝ ∞ V) (hκ : κ ≠ 0) :
    IsStationaryAction g Λ κ (scalarActionChange g V φ)
      ↔ SatisfiesEinsteinEquation g Λ κ (scalarStressEnergy g V φ) :=
  isStationaryAction_iff_satisfiesEinsteinEquation (isStressEnergy_scalarField hφ hV) hκ

/-- **Power-law inflation makes the action of gravity and the scalar field stationary** in the
metric. -/
theorem isStationaryAction_powerLawInflation {κ lam : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) :
    let p := 2 / lam ^ 2
    let V := exponentialPotential (p * (3 * p - 1) / κ) lam κ
    IsStationaryAction (flrwMetric (powerScaleFactor p) 0) 0 κ
      (scalarActionChange (flrwMetric (powerScaleFactor p) 0) V
        fun y => powerLawField p κ (y 0)) := by
  intro p V
  refine (isStationaryAction_scalarField_iff (fun y hy => ?_) ?_ hκ.ne').2
    (satisfiesEinsteinEquation_powerLawInflation hlam hκ)
  have hy0 : y 0 ≠ 0 := ne_of_gt hy.1
  exact (contDiffAt_const.mul
    (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt (x := y)).log hy0)).contDiffWithinAt
  unfold V exponentialPotential
  exact contDiff_const.mul (contDiff_const.mul contDiff_id).neg.exp

end PhysicsMath.Relativity.Cosmology
