module

public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Relativity.General.ElectromagneticField

/-!
# Maxwell's equations in curved spacetime from stationary action

For a potential `A_a` the field is `F_ab = ∂_a A_b - ∂_b A_a`, and the action of the field in a
fixed metric is `S[A] = ∫ √|det g| (-¼ F_ab F^ab) dⁿx`. The potential makes it stationary exactly
if `∂_a (√|det g| F^ab) = 0`. The other equations of `SolvesVacuumMaxwell` hold for every
potential. So for a field with a potential, stationary action and Maxwell's equations without
charges are equivalent.

As the integral over the whole chart need not converge, the principle is stated through the change
`∫ √|det g| (ℒ(A + ε a) - ℒ(A)) dⁿx` of the action, whose integrand vanishes outside the support of
the variation `a`.

## Physical assumptions
- The principle of stationary action, here for the potential: `IsStationaryPotential`. It is an
  instance of the principle that `IsStationaryAction` states for the metric, applied to the other
  field of the same action.

## Inputs
The Lagrangian density `-¼ F_ab F^ab` of the electromagnetic field, `electromagneticLagrangian`.

## Main definitions
- `potentialField`: `F = dA`
- `IsStationaryPotential`

## Main results
- `hasDerivAt_potentialAction`: the first variation
- `isStationaryPotential_iff_solvesVacuumMaxwell`
- `SolvesVacuumMaxwell.isStationaryPotential`: a solution with a potential makes the action
  stationary

## Not covered
Charges and currents, and the existence of a potential for a closed field.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §30, §90
-/

@[expose] public section

open scoped Matrix ContDiff Topology
open Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} {g : ChartMetric n} {A a : (Fin n → ℝ) → Fin n → ℝ}
  {F : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

/-- The field `F_ab = ∂_a A_b - ∂_b A_a` of the potential `A`. -/
noncomputable def potentialField (A : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => partialDeriv a (fun z => A z b) y - partialDeriv b (fun z => A z a) y

/-- **Principle of stationary action** for the electromagnetic potential in the metric `g`: for
every smooth variation `a` with compact support inside the chart, the derivative of
`ε ↦ ∫ √|det g| (ℒ(A + ε a) - ℒ(A))` at `ε = 0` is zero. The potential is smooth on the chart,
which also makes the integrals meaningful. -/
structure IsStationaryPotential (g : ChartMetric n) (A : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ A g.domain
  stationary : ∀ a : (Fin n → ℝ) → Fin n → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
    tsupport a ⊆ g.domain →
    HasDerivAt (fun ε : ℝ => ∫ x, g.volumeDensity x
      * (electromagneticLagrangian g (potentialField (fun y => A y + ε • a y)) x
        - electromagneticLagrangian g (potentialField A) x)) 0 0

/-- The field of a potential is antisymmetric. -/
theorem potentialField_transpose (A : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    (potentialField A y)ᵀ = -potentialField A y := by
  ext a b
  simp [potentialField]

private theorem smooth_component (hA : ContDiffOn ℝ ∞ A g.domain) (hx : x ∈ g.domain)
    (b : Fin n) : ContDiffAt ℝ ∞ (fun y => A y b) x :=
  contDiffAt_pi.1 (hA.contDiffAt (g.isOpen_domain.mem_nhds hx)) b

private theorem smooth_potentialField (hA : ContDiffOn ℝ ∞ A g.domain) (hx : x ∈ g.domain)
    (a b : Fin n) : ContDiffAt ℝ ∞ (fun y => potentialField A y a b) x :=
  (contDiffAt_partialDeriv (smooth_component hA hx b)).sub
    (contDiffAt_partialDeriv (smooth_component hA hx a))

private theorem smooth_density (hA : ContDiffOn ℝ ∞ A g.domain) (hx : x ∈ g.domain)
    (c b : Fin n) : ContDiffAt ℝ ∞ (fun z => g.volumeDensity z
      * (g.inverse z * potentialField A z * g.inverse z) c b) x := by
  refine (g.smooth_volumeDensity hx).mul ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
    (g.smooth_inverse hx c l).mul (smooth_potentialField hA hx l k)).mul (g.smooth_inverse hx k b)

/-- **The homogeneous equations hold for every potential.** -/
private theorem closed_potentialField (hA : ContDiffOn ℝ ∞ A g.domain) (hx : x ∈ g.domain)
    (a b c : Fin n) :
    partialDeriv a (fun z => potentialField A z b c) x
      + partialDeriv b (fun z => potentialField A z c a) x
      + partialDeriv c (fun z => potentialField A z a b) x = 0 := by
  have h2 : ∀ d, ContDiffAt ℝ 2 (fun y => A y d) x := fun d =>
    (smooth_component hA hx d).of_le (WithTop.coe_le_coe.2 le_top)
  have hsub : ∀ i j k : Fin n, partialDeriv i (fun z => potentialField A z j k) x
      = partialDeriv i (partialDeriv j fun z => A z k) x
        - partialDeriv i (partialDeriv k fun z => A z j) x := fun i j k =>
    partialDeriv_sub (differentiableAt_partialDeriv_of_contDiffAt (h2 k) j)
      (differentiableAt_partialDeriv_of_contDiffAt (h2 j) k)
  rw [hsub a b c, hsub b c a, hsub c a b, partialDeriv_comm_of_contDiffAt (h2 c) a b,
    partialDeriv_comm_of_contDiffAt (h2 b) c a, partialDeriv_comm_of_contDiffAt (h2 a) b c]
  ring

/-- A function that is continuous on the chart and vanishes outside the support of the variation is
integrable. -/
private theorem integrable_of_support (has : HasCompactSupport a) (hsub : tsupport a ⊆ g.domain)
    {φ : (Fin n → ℝ) → ℝ} (hc : ∀ x ∈ g.domain, ContinuousAt φ x)
    (h0 : ∀ x ∉ tsupport a, φ x = 0) : Integrable φ := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro has.isCompact h0)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport a
  · exact hc x (hsub hx)
  · have h : φ =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem ((isClosed_tsupport a).isOpen_compl.mem_nhds hx) h0
    exact continuousAt_const.congr h.symm

private theorem partialDeriv_variation_eq_zero (hx : x ∉ tsupport a) (i b : Fin n) :
    partialDeriv i (fun z => a z b) x = 0 := by
  have h : (fun z => a z b) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    rw [hz, Pi.zero_apply, Pi.zero_apply]
  rw [partialDeriv_congr h, partialDeriv_const]

private theorem potentialField_variation_eq_zero (hx : x ∉ tsupport a) :
    potentialField a x = 0 := by
  ext i j
  simp [potentialField, partialDeriv_variation_eq_zero hx]

/-- The field is linear in the potential. -/
private theorem potentialField_add (hA : ContDiffOn ℝ ∞ A g.domain) (ha : ContDiff ℝ ∞ a)
    (hsub : tsupport a ⊆ g.domain) (ε : ℝ) (x : Fin n → ℝ) :
    potentialField (fun y => A y + ε • a y) x = potentialField A x + ε • potentialField a x := by
  by_cases h : x ∈ tsupport a
  swap
  · have he : ∀ b, (fun z => (A z + ε • a z) b) =ᶠ[𝓝 x] fun z => A z b := fun b => by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with z hz
      rw [hz, Pi.zero_apply, smul_zero, add_zero]
    rw [potentialField_variation_eq_zero h, smul_zero, add_zero]
    ext i j
    simp only [potentialField, Matrix.of_apply, partialDeriv_congr (he _)]
  have hxU : x ∈ g.domain := hsub h
  have hd : ∀ i b : Fin n, partialDeriv i (fun z => (A z + ε • a z) b) x
      = partialDeriv i (fun z => A z b) x + ε * partialDeriv i (fun z => a z b) x := fun i b => by
    have h1 := differentiableAt_of_smooth (smooth_component hA hxU b)
    have h2 : DifferentiableAt ℝ (fun z => a z b) x :=
      differentiableAt_of_smooth (contDiff_pi.1 ha b).contDiffAt
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_add h1 (h2.const_mul ε), partialDeriv_const_mul ε h2]
  ext i j
  simp only [potentialField, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hd]
  ring

/-- The Lagrangian density is quadratic in the field. -/
private theorem lagrangian_expand (ε : ℝ) {f f' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (h : f' x = F x + ε • f x) :
    electromagneticLagrangian g f' x = electromagneticLagrangian g F x
      + ε * ((g.inverse x * F x * g.inverse x * f x).trace / 2)
      + ε ^ 2 * electromagneticLagrangian g f x := by
  have hc : (g.inverse x * f x * g.inverse x * F x).trace
      = (g.inverse x * F x * g.inverse x * f x).trace := by
    have h := Matrix.trace_mul_comm (g.inverse x * f x) (g.inverse x * F x)
    simp only [← Matrix.mul_assoc] at h
    exact h
  simp only [electromagneticLagrangian, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hc]
  ring

/-- `tr(M f) = -2 ∑ M^ab ∂_a a_b` for an antisymmetric `M`. -/
private theorem trace_mul_potentialField {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) :
    (M * potentialField a x).trace
      = -2 * ∑ i, ∑ j, M i j * partialDeriv i (fun z => a z j) x := by
  have hM' : ∀ i j, M j i = -M i j := fun i j => by
    have h := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply] at h
  have hswap : ∑ i, ∑ j, M i j * partialDeriv j (fun z => a z i) x
      = -∑ i, ∑ j, M i j * partialDeriv i (fun z => a z j) x := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hM', neg_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, potentialField, Matrix.of_apply, mul_sub,
    Finset.sum_sub_distrib]
  rw [hswap]
  ring

/-- **The first variation of the action in the potential**:
`δS = ∫ ∂_a (√|det g| F^ab) a_b dⁿx`. -/
theorem hasDerivAt_potentialAction (hA : ContDiffOn ℝ ∞ A g.domain) (ha : ContDiff ℝ ∞ a)
    (has : HasCompactSupport a) (hsub : tsupport a ⊆ g.domain) :
    HasDerivAt (fun ε : ℝ => ∫ x, g.volumeDensity x
        * (electromagneticLagrangian g (potentialField (fun y => A y + ε • a y)) x
          - electromagneticLagrangian g (potentialField A) x))
      (∑ b, ∫ x, (∑ c, partialDeriv c (fun z => g.volumeDensity z
          * (g.inverse z * potentialField A z * g.inverse z) c b) x) * a x b) 0 := by
  set F := potentialField A with hF
  set f := potentialField a with hf
  set D : Fin n → Fin n → (Fin n → ℝ) → ℝ := fun c b z =>
    g.volumeDensity z * (g.inverse z * F z * g.inverse z) c b with hD
  have hDs : ∀ c b, ∀ x ∈ g.domain, ContDiffAt ℝ ∞ (D c b) x := fun c b _ hx =>
    smooth_density hA hx c b
  have hab : ∀ b, ContDiff ℝ ∞ fun z => a z b := fun b => contDiff_pi.1 ha b
  have haf : ContDiffOn ℝ ∞ a g.domain := ha.contDiffOn
  have hcont : ∀ c b, ∀ x ∈ g.domain, ContinuousAt (fun z => f z c b) x := fun c b x hx =>
    (smooth_potentialField haf hx c b).continuousAt
  have hzero : ∀ x ∉ tsupport a, f x = 0 := fun x hx => potentialField_variation_eq_zero hx
  -- the two terms of the change of the action
  set L₁ : (Fin n → ℝ) → ℝ := fun x =>
    g.volumeDensity x * ((g.inverse x * F x * g.inverse x * f x).trace / 2) with hL₁
  set L₂ : (Fin n → ℝ) → ℝ := fun x =>
    g.volumeDensity x * electromagneticLagrangian g f x with hL₂
  have hL₁i : Integrable L₁ := by
    refine integrable_of_support has hsub (fun x hx => ?_) fun x hx => by
      simp [hL₁, hzero x hx]
    have htr : (fun z => (g.inverse z * F z * g.inverse z * f z).trace)
        = fun z => ∑ i, ∑ j, (∑ k, (∑ l, g.inverse z i l * F z l k) * g.inverse z k j)
          * f z j i := by
      funext z
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have h : ContinuousAt (fun z => (g.inverse z * F z * g.inverse z * f z).trace) x := by
      rw [htr]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun l _ =>
          (g.smooth_inverse hx i l).continuousAt.mul
            (smooth_potentialField hA hx l k).continuousAt).mul
              (g.smooth_inverse hx k j).continuousAt).mul (hcont j i x hx)
    exact (g.smooth_volumeDensity hx).continuousAt.mul (h.div_const 2)
  have hL₂i : Integrable L₂ := by
    refine integrable_of_support has hsub (fun x hx => ?_) fun x hx => by
      simp [hL₂, electromagneticLagrangian, hzero x hx]
    have htr : electromagneticLagrangian g f
        = fun z => (∑ i, ∑ j, (∑ k, (∑ l, g.inverse z i l * f z l k) * g.inverse z k j)
          * f z j i) / 4 := by
      funext z
      simp only [electromagneticLagrangian, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have h : ContinuousAt (electromagneticLagrangian g f) x := by
      rw [htr]
      exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun l _ =>
          (g.smooth_inverse hx i l).continuousAt.mul (hcont l k x hx)).mul
            (g.smooth_inverse hx k j).continuousAt).mul (hcont j i x hx)).div_const 4
    exact (g.smooth_volumeDensity hx).continuousAt.mul h
  have hchange : ∀ ε : ℝ, (∫ x, g.volumeDensity x
        * (electromagneticLagrangian g (potentialField (fun y => A y + ε • a y)) x
          - electromagneticLagrangian g F x))
      = ε * (∫ x, L₁ x) + ε ^ 2 * ∫ x, L₂ x := fun ε => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hL₁i.const_mul ε) (hL₂i.const_mul (ε ^ 2))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [lagrangian_expand (F := F) (f := f) ε (potentialField_add hA ha hsub ε x), hL₁, hL₂]
    ring
  -- integration by parts
  have hL₁D : ∀ x, L₁ x = -∑ b, ∑ c, D c b x * partialDeriv c (fun z => a z b) x := fun x => by
    by_cases h : x ∈ tsupport a
    · have hx := hsub h
      have hM : (g.inverse x * F x * g.inverse x)ᵀ = -(g.inverse x * F x * g.inverse x) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, g.inverse_transpose hx, hF,
          potentialField_transpose]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      rw [Finset.sum_comm]
      simp only [hL₁, hf, hD]
      rw [trace_mul_potentialField hM]
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    · simp [hL₁, hzero x h, partialDeriv_variation_eq_zero h]
  have hDa : ∀ c b, Integrable fun x => D c b x * partialDeriv c (fun z => a z b) x := fun c b => by
    refine integrable_of_support has hsub (fun x hx => ?_) fun x hx => by
      simp [partialDeriv_variation_eq_zero hx]
    exact (hDs c b x hx).continuousAt.mul
      (contDiffAt_partialDeriv (hab b).contDiffAt).continuousAt
  have hdDa : ∀ c b, Integrable fun x => partialDeriv c (D c b) x * a x b := fun c b => by
    refine integrable_of_support has hsub (fun x hx => ?_) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
    exact (contDiffAt_partialDeriv (hDs c b x hx)).continuousAt.mul (hab b).continuous.continuousAt
  have hparts : ∀ c b, (∫ x, D c b x * partialDeriv c (fun z => a z b) x)
      = -∫ x, partialDeriv c (D c b) x * a x b := fun c b => by
    set φ : (Fin n → ℝ) → ℝ := fun x => D c b x * a x b with hφ
    have hφ0 : ∀ x ∉ tsupport a, φ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
      simp [hφ, hz]
    have hφsub : tsupport φ ⊆ tsupport a := fun x hx => by
      by_contra h
      exact (notMem_tsupport_iff_eventuallyEq.2 (hφ0 x h)) hx
    have hφ1 : ContDiff ℝ 1 φ := contDiff_iff_contDiffAt.2 fun x => by
      by_cases h : x ∈ tsupport a
      · exact ((hDs c b x (hsub h)).mul (hab b).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
      · exact contDiffAt_const.congr_of_eventuallyEq (hφ0 x h)
    have hφs : HasCompactSupport φ :=
      has.isCompact.of_isClosed_subset (isClosed_tsupport φ) hφsub
    have hprod : ∀ x, partialDeriv c φ x = partialDeriv c (D c b) x * a x b
        + D c b x * partialDeriv c (fun z => a z b) x := fun x => by
      by_cases h : x ∈ tsupport a
      · have h1 := differentiableAt_of_smooth (hDs c b x (hsub h))
        have h2 : DifferentiableAt ℝ (fun z => a z b) x :=
          differentiableAt_of_smooth (hab b).contDiffAt
        rw [hφ, partialDeriv, fderiv_fun_mul h1 h2]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
        ring
      · rw [partialDeriv_congr (hφ0 x h), partialDeriv_const, partialDeriv_variation_eq_zero h,
          image_eq_zero_of_notMem_tsupport h, Pi.zero_apply, mul_zero, mul_zero, add_zero]
    have h := integral_partialDeriv_eq_zero hφ1 hφs c
    simp only [hprod] at h
    rw [integral_add (hdDa c b) (hDa c b)] at h
    linear_combination h
  have hfirst : (∫ x, L₁ x)
      = ∑ b, ∫ x, (∑ c, partialDeriv c (D c b) x) * a x b := by
    simp only [hL₁D, Finset.sum_mul]
    rw [integral_neg, integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hDa c b,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => hDa c b, integral_finsetSum _ fun c _ => hdDa c b,
      ← Finset.sum_neg_distrib]
    simp only [hparts, neg_neg]
  simp only [hchange]
  rw [← hfirst]
  refine (((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, L₁ x)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, L₂ x))).congr_deriv ?_
  simp

/-- **A solution of Maxwell's equations with a potential makes the action stationary.** -/
theorem SolvesVacuumMaxwell.isStationaryPotential (h : SolvesVacuumMaxwell g F)
    (hA : ContDiffOn ℝ ∞ A g.domain) (hAF : ∀ y ∈ g.domain, potentialField A y = F y) :
    IsStationaryPotential g A := by
  refine ⟨hA, fun a ha has hsub => ?_⟩
  refine (hasDerivAt_potentialAction hA ha has hsub).congr_deriv ?_
  refine Finset.sum_eq_zero fun b _ => integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ g.domain
  · have he : ∀ c, (fun z => g.volumeDensity z
          * (g.inverse z * potentialField A z * g.inverse z) c b)
        =ᶠ[𝓝 x] fun z => g.volumeDensity z * (g.inverse z * F z * g.inverse z) c b := fun c => by
      filter_upwards [g.isOpen_domain.mem_nhds hx] with z hz
      rw [hAF z hz]
    simp only [Pi.zero_apply, partialDeriv_congr (he _), h.divergence x hx b, zero_mul]
  · simp [image_eq_zero_of_notMem_tsupport fun hh => hx (hsub hh)]

/-- **Maxwell's equations from stationary action**: the potential makes the action stationary if and
only if its field solves Maxwell's equations without charges. -/
theorem isStationaryPotential_iff_solvesVacuumMaxwell (hA : ContDiffOn ℝ ∞ A g.domain) :
    IsStationaryPotential g A ↔ SolvesVacuumMaxwell g (potentialField A) := by
  refine ⟨fun h => ?_, fun h => h.isStationaryPotential hA fun _ _ => rfl⟩
  refine ⟨fun y _ => potentialField_transpose A y,
    fun a b y hy => (smooth_potentialField hA hy a b).contDiffWithinAt,
    fun y hy => closed_potentialField hA hy, fun y hy b => ?_⟩
  set E : (Fin n → ℝ) → ℝ := fun x => ∑ c, partialDeriv c (fun z => g.volumeDensity z
    * (g.inverse z * potentialField A z * g.inverse z) c b) x with hE
  have hEc : ContinuousOn E g.domain := fun x hx => by
    have h : ContDiffAt ℝ ∞ E x := ContDiffAt.sum fun c _ =>
      contDiffAt_partialDeriv (smooth_density hA hx c b)
    exact h.continuousAt.continuousWithinAt
  have hae : ∀ᵐ x ∂volume, x ∈ g.domain → E x = 0 := by
    refine g.isOpen_domain.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hEc.locallyIntegrableOn g.isOpen_domain.measurableSet) fun φ hφ hφs hφU => ?_
    -- vary only the component `a_b`
    set a : (Fin n → ℝ) → Fin n → ℝ := fun z => Pi.single b (φ z) with ha_def
    have ha : ContDiff ℝ ∞ a := by
      refine contDiff_pi.2 fun d => ?_
      rcases eq_or_ne d b with rfl | hd
      · simpa [ha_def] using hφ
      · simpa [ha_def, hd] using contDiff_const
    have hsupp : tsupport a ⊆ tsupport φ :=
      closure_mono (Function.support_comp_subset
        (g := fun t : ℝ => (Pi.single b t : Fin n → ℝ)) (Pi.single_zero b) φ)
    have has : HasCompactSupport a :=
      hφs.comp_left (g := fun t : ℝ => (Pi.single b t : Fin n → ℝ)) (Pi.single_zero b)
    have h0 := (h.stationary a ha has (hsupp.trans hφU)).unique
      (hasDerivAt_potentialAction hA ha has (hsupp.trans hφU))
    rw [Finset.sum_eq_single b] at h0
    · rw [h0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ha_def, Pi.single_eq_same, smul_eq_mul, hE, mul_comm]
    · intro d _ hd
      simp [ha_def, hd]
    · simp
  have heq : Set.EqOn E (fun _ => 0) g.domain :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' g.isOpen_domain.measurableSet).2 hae)
      g.isOpen_domain hEc continuousOn_const
  exact heq hy

end PhysicsMath.Relativity.General
