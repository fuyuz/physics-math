module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import PhysicsMath.Mathematics.GaussianDecay
public import PhysicsMath.Mathematics.SphereMeasure
public import PhysicsMath.StatisticalMechanics.KineticTheory.Collision

/-!
# Boltzmann's collision operator

`Q(f,f)(v) = ∫ dw ∫_{S²} dn B(v - w, n) (f(v') f(w') - f(v) f(w))`

with the velocities `v'`, `w'` after the collision (`Collision.lean`). Definitions only; that a gas
obeys the Boltzmann equation is assumed in `Postulates.lean`.

The collision kernel `B ≥ 0` describes the interaction of the particles and is an input. It must
have the symmetries of elastic collisions (`IsCollisionKernel`): it does not change under the
collision, which replaces `g = v - w` by `g - 2 (g·n) n`, nor under the exchange of the particles,
which replaces `g` by `-g`.

For **hard spheres** of diameter `d` the integral over the whole sphere uses
`B = (d²/2) |g·n|` (`hardSphereKernel`). The often written `d² (g·n)₊`, which only counts the half
sphere `g·n > 0`, has neither symmetry, but gives the same operator
(`collisionOperator_hardSphereKernel`).

## Main definitions
- `collisionMeasure`: `dv dw dn`
- `IsCollisionKernel`, `HasModerateGrowth`, `hardSphereKernel`
- `collisionRate`, `collisionOperator`, `IsCollisionIntegrable`

## Main results
- `measurePreserving_collisionMap`, `measurePreserving_exchangeMap`
- `isCollisionIntegrable_of_gaussianBounded`: a sufficient condition for absolute convergence
- `integral_collisionOperator_mul`: `∫ Q φ dv` as one integral over `dv dw dn`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapters "Informal Derivation of the Boltzmann Equation" and "Elementary Properties of the
  Solutions"
-/

@[expose] public section

open MeasureTheory Real Function PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The velocities of two particles and the unit vector of their collision. -/
abbrev CollisionSpace := (Velocity × Velocity) × Velocity

/-- The measure `dv dw dn`, with the surface measure `dn` of the unit sphere. -/
noncomputable def collisionMeasure : Measure CollisionSpace :=
  ((volume : Measure Velocity).prod (volume : Measure Velocity)).prod (sphereMeasure 3)

/-- The collision as a map of `(v, w, n)`, which keeps `n`. -/
def collisionMap (p : CollisionSpace) : CollisionSpace :=
  (collide p.2 p.1.1 p.1.2, p.2)

/-- The exchange of the two particles. -/
def exchangeMap (p : CollisionSpace) : CollisionSpace :=
  (p.1.swap, p.2)

theorem continuous_collide :
    Continuous fun p : CollisionSpace => collide p.2 p.1.1 p.1.2 := by
  unfold collide dotProduct
  fun_prop

theorem measurable_collisionMap : Measurable collisionMap :=
  (continuous_collide.prodMk continuous_snd).measurable

theorem ae_unit_collisionMeasure : ∀ᵐ p ∂collisionMeasure, p.2 ⬝ᵥ p.2 = 1 :=
  Measure.quasiMeasurePreserving_snd.ae ae_dotProduct_self_eq_one

theorem measurePreserving_collisionMap :
    MeasurePreserving collisionMap collisionMeasure collisionMeasure := by
  set vv := (volume : Measure Velocity).prod (volume : Measure Velocity) with hvv
  have hskew : MeasurePreserving
      (fun q : Velocity × (Velocity × Velocity) => (q.1, collide q.1 q.2.1 q.2.2))
      ((sphereMeasure 3).prod vv) ((sphereMeasure 3).prod vv) := by
    refine (MeasurePreserving.id (sphereMeasure 3)).skew_product
      (g := fun (n : Velocity) (p : Velocity × Velocity) => collide n p.1 p.2) ?_ ?_
    · exact (continuous_collide.comp (continuous_swap)).measurable
    · filter_upwards [ae_dotProduct_self_eq_one] with n hn
      have h := (measurePreserving_collide hn).map_eq
      rwa [Measure.volume_eq_prod] at h
  exact (Measure.measurePreserving_swap.comp hskew).comp
    (Measure.measurePreserving_swap (μ := vv) (ν := sphereMeasure 3))

theorem measurePreserving_exchangeMap :
    MeasurePreserving exchangeMap collisionMeasure collisionMeasure :=
  (Measure.measurePreserving_swap (μ := (volume : Measure Velocity))
    (ν := (volume : Measure Velocity))).prod (MeasurePreserving.id (sphereMeasure 3))

/-! ### Collision kernels -/

/-- A **collision kernel** `B (v - w) n` with the symmetries of elastic collisions. -/
structure IsCollisionKernel (B : Velocity → Velocity → ℝ) : Prop where
  measurable : Measurable (uncurry B)
  /-- Collision rates are not negative. -/
  nonneg : ∀ g n, 0 ≤ B g n
  /-- A collision and the reverse collision have the same rate. -/
  reflect : ∀ g n, n ⬝ᵥ n = 1 → B (g - (2 * (g ⬝ᵥ n)) • n) n = B g n
  /-- The rate does not depend on the labelling of the two particles. -/
  neg : ∀ g n, B (-g) n = B g n

/-- The kernel grows at most quadratically in the relative velocity. -/
def HasModerateGrowth (B : Velocity → Velocity → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ g n, n ⬝ᵥ n = 1 → B g n ≤ K * (1 + radiusSq g)

/-- The kernel of **hard spheres** of diameter `d`, for the integral over the whole sphere:
`(d²/2) |g·n|`. -/
noncomputable def hardSphereKernel (d : ℝ) (g n : Velocity) : ℝ :=
  d ^ 2 / 2 * |g ⬝ᵥ n|

theorem isCollisionKernel_hardSphereKernel (d : ℝ) :
    IsCollisionKernel (hardSphereKernel d) where
  measurable := by
    refine Continuous.measurable ?_
    unfold hardSphereKernel uncurry dotProduct
    fun_prop
  nonneg _ _ := mul_nonneg (by positivity) (abs_nonneg _)
  reflect g n hn := by
    have h : (g - (2 * (g ⬝ᵥ n)) • n) ⬝ᵥ n = -(g ⬝ᵥ n) := by
      rw [sub_dotProduct, smul_dotProduct, hn, smul_eq_mul]; ring
    rw [hardSphereKernel, hardSphereKernel, h, abs_neg]
  neg g n := by rw [hardSphereKernel, hardSphereKernel, neg_dotProduct, abs_neg]

theorem hasModerateGrowth_hardSphereKernel (d : ℝ) :
    HasModerateGrowth (hardSphereKernel d) := by
  refine ⟨d ^ 2 / 2, by positivity, fun g n hn => ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : (g ⬝ᵥ n) ^ 2 ≤ radiusSq g := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g n
    have h1 : ∑ i, n i ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
    rwa [h1, mul_one] at h
  nlinarith [sq_nonneg (|g ⬝ᵥ n| - 1), sq_abs (g ⬝ᵥ n), abs_nonneg (g ⬝ᵥ n)]

/-! ### The collision operator -/

variable {B : Velocity → Velocity → ℝ} {f φ : Velocity → ℝ}

/-- The integrand of the collision operator:
`B(v - w, n) (f(v') f(w') - f(v) f(w))`. -/
def collisionRate (B : Velocity → Velocity → ℝ) (f : Velocity → ℝ) (p : CollisionSpace) : ℝ :=
  B (p.1.1 - p.1.2) p.2
    * (f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2 - f p.1.1 * f p.1.2)

/-- **Boltzmann's collision operator** `Q(f,f)(v)`: the rate at which collisions change the
density of particles with the velocity `v`. -/
noncomputable def collisionOperator (B : Velocity → Velocity → ℝ) (f : Velocity → ℝ)
    (v : Velocity) : ℝ :=
  ∫ w, ∫ n, collisionRate B f ((v, w), n) ∂sphereMeasure 3

/-- The integral `∫ Q(f,f) φ dv` converges absolutely as an integral over `dv dw dn`. -/
def IsCollisionIntegrable (B : Velocity → Velocity → ℝ) (f φ : Velocity → ℝ) : Prop :=
  Integrable (fun p => collisionRate B f p * φ p.1.1) collisionMeasure

/-- `∫ Q(f,f) φ dv` as one integral over the velocities and the unit vector. -/
theorem integral_collisionOperator_mul (h : IsCollisionIntegrable B f φ) :
    ∫ v, collisionOperator B f v * φ v
      = ∫ p, collisionRate B f p * φ p.1.1 ∂collisionMeasure := by
  have h1 := Integrable.integral_prod_left h
  unfold collisionMeasure
  rw [integral_prod _ h, integral_prod _ h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [collisionOperator, integral_mul_const]

/-- **A sufficient condition for convergence**: the density has Gaussian decay, the test function
grows polynomially and the kernel moderately. -/
theorem isCollisionIntegrable_of_gaussianBounded (hB : IsCollisionKernel B)
    (hBg : HasModerateGrowth B) (hf : IsGaussianBounded f) (hfm : Measurable f)
    (hφ : IsPolyBounded φ) (hφm : Measurable φ) : IsCollisionIntegrable B f φ := by
  obtain ⟨K, hK0, hK⟩ := hBg
  obtain ⟨C, a, ha, hC⟩ := hf
  obtain ⟨L, k, hL0, hL⟩ := hφ.exists_nonneg
  have hg : IsGaussianBounded fun v : Velocity => exp (-a * radiusSq v) :=
    ⟨1, a, ha, fun v => by rw [abs_of_pos (exp_pos _), one_mul]⟩
  have hpoly : ∀ m : ℕ, IsPolyBounded fun v : Velocity => (1 + radiusSq v) ^ m := fun m =>
    ⟨1, m, fun v => by rw [abs_of_nonneg (pow_nonneg (one_add_radiusSq_pos v).le _), one_mul]⟩
  have hint : ∀ m : ℕ, Integrable fun v : Velocity =>
      exp (-a * radiusSq v) * (1 + radiusSq v) ^ m := fun m =>
    hg.integrable_mul (by fun_prop) (hpoly m) (by fun_prop)
  have hdom := (Integrable.mul_prod (hint (k + 1)) (hint 1)).comp_fst (sphereMeasure 3)
  refine (hdom.const_mul (2 * K * L * (2 * max C 0 ^ 2))).mono' ?_ ?_
  · have hBm := hB.measurable
    have hcm : Measurable fun p : CollisionSpace => collide p.2 p.1.1 p.1.2 :=
      continuous_collide.measurable
    have h1 : Measurable fun p : CollisionSpace => B (p.1.1 - p.1.2) p.2 :=
      hBm.comp (show Measurable fun p : CollisionSpace => (p.1.1 - p.1.2, p.2) by fun_prop)
    exact ((h1.mul (((hfm.comp hcm.fst).mul (hfm.comp hcm.snd)).sub
      ((hfm.comp measurable_fst.fst).mul (hfm.comp measurable_fst.snd)))).mul
      (hφm.comp measurable_fst.fst)).aestronglyMeasurable
  · filter_upwards [ae_unit_collisionMeasure] with p hp
    obtain ⟨⟨v, w⟩, n⟩ := p
    simp only at hp ⊢
    have hfb : ∀ u, |f u| ≤ max C 0 * exp (-a * radiusSq u) := fun u =>
      (hC u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
    have hpair : ∀ u z : Velocity, radiusSq u + radiusSq z = radiusSq v + radiusSq w →
        |f u * f z| ≤ max C 0 ^ 2 * (exp (-a * radiusSq v) * exp (-a * radiusSq w)) := by
      intro u z huz
      rw [abs_mul]
      refine (mul_le_mul (hfb u) (hfb z) (abs_nonneg _)
        (mul_nonneg (le_max_right _ _) (exp_pos _).le)).trans_eq ?_
      rw [mul_mul_mul_comm, ← sq, ← exp_add, ← exp_add]
      congr 2
      linear_combination -a * huz
    have hdiff : |f (collide n v w).1 * f (collide n v w).2 - f v * f w|
        ≤ 2 * max C 0 ^ 2 * (exp (-a * radiusSq v) * exp (-a * radiusSq w)) := by
      refine (abs_sub _ _).trans ?_
      have h1 := hpair _ _ (radiusSq_collide hp v w)
      have h2 := hpair v w rfl
      linarith
    have hrel : radiusSq (v - w) ≤ 2 * radiusSq v + 2 * radiusSq w := by
      simp only [radiusSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply]
      nlinarith [sq_nonneg (v i + w i)]
    have hBb : B (v - w) n ≤ 2 * K * ((1 + radiusSq v) * (1 + radiusSq w)) := by
      refine (hK _ _ hp).trans ?_
      have h1 : 1 + radiusSq (v - w) ≤ 2 * ((1 + radiusSq v) * (1 + radiusSq w)) := by
        nlinarith [radiusSq_nonneg v, radiusSq_nonneg w,
          mul_nonneg (radiusSq_nonneg v) (radiusSq_nonneg w)]
      exact (mul_le_mul_of_nonneg_left h1 hK0).trans_eq (by ring)
    have hBv := hB.nonneg (v - w) n
    have hv := (one_add_radiusSq_pos v).le
    have hw := (one_add_radiusSq_pos w).le
    rw [Real.norm_eq_abs, collisionRate, abs_mul, abs_mul, abs_of_nonneg hBv]
    refine (mul_le_mul (mul_le_mul hBb hdiff (abs_nonneg _) (by positivity)) (hL v)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ, pow_one]
    ring

/-! ### Hard spheres on the half sphere -/

/-- On the unit sphere, the integral of `(d²/2) |g·n| F(n)` with an even `F` is the integral of
`d² (g·n)₊ F(n)`. -/
theorem integral_hardSphereKernel_mul_even (d : ℝ) (g : Velocity) {F : Velocity → ℝ}
    (hF : ∀ n, F (-n) = F n)
    (hi : Integrable (fun n => max (g ⬝ᵥ n) 0 * F n) (sphereMeasure 3)) :
    ∫ n, hardSphereKernel d g n * F n ∂sphereMeasure 3
      = ∫ n, d ^ 2 * max (g ⬝ᵥ n) 0 * F n ∂sphereMeasure 3 := by
  have hneg := measurePreserving_neg_sphereMeasure (d := 3)
  have hemb : MeasurableEmbedding fun n : Velocity => -n :=
    (MeasurableEquiv.neg Velocity).measurableEmbedding
  have hi' : Integrable (fun n => max (-(g ⬝ᵥ n)) 0 * F n) (sphereMeasure 3) := by
    refine (hneg.integrable_comp_of_integrable hi).congr
      (Filter.Eventually.of_forall fun n => ?_)
    simp only [comp_apply, dotProduct_neg, hF]
  have hswap : ∫ n, max (-(g ⬝ᵥ n)) 0 * F n ∂sphereMeasure 3
      = ∫ n, max (g ⬝ᵥ n) 0 * F n ∂sphereMeasure 3 := by
    rw [← hneg.integral_comp hemb fun n => max (g ⬝ᵥ n) 0 * F n]
    simp only [dotProduct_neg, hF]
  have hsplit : (fun n => hardSphereKernel d g n * F n)
      = fun n => d ^ 2 / 2 * (max (g ⬝ᵥ n) 0 * F n + max (-(g ⬝ᵥ n)) 0 * F n) := by
    funext n
    rw [hardSphereKernel, ← add_mul, max_zero_add_max_neg_zero_eq_abs_self, mul_assoc]
  rw [hsplit, integral_const_mul, integral_add hi hi', hswap]
  simp only [mul_assoc, integral_const_mul]
  ring

/-- **The collision operator of hard spheres** in its usual form on the half sphere:
`Q(f,f)(v) = d² ∫ dw ∫ dn ((v - w)·n)₊ (f' f'_* - f f_*)`. -/
theorem collisionOperator_hardSphereKernel (d : ℝ) (hf : Continuous f) (v : Velocity) :
    collisionOperator (hardSphereKernel d) f v
      = ∫ w, ∫ n, d ^ 2 * max ((v - w) ⬝ᵥ n) 0
          * (f (collide n v w).1 * f (collide n v w).2 - f v * f w) ∂sphereMeasure 3 := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  refine integral_hardSphereKernel_mul_even d (v - w)
    (F := fun n => f (collide n v w).1 * f (collide n v w).2 - f v * f w) (fun n => ?_) ?_
  · have h : collide (-n) v w = collide n v w := by
      simp only [collide, dotProduct_neg, neg_smul_neg]
    simp only [h]
  · have hc : Continuous fun n : Velocity => collide n v w :=
      continuous_collide.comp (Continuous.prodMk_right (v, w))
    have hG : Continuous fun n : Velocity => max ((v - w) ⬝ᵥ n) 0
        * (f (collide n v w).1 * f (collide n v w).2 - f v * f w) := by
      refine Continuous.mul ?_ (((hf.comp hc.fst).mul (hf.comp hc.snd)).sub continuous_const)
      unfold dotProduct
      fun_prop
    have hK : IsCompact {n : Velocity | n ⬝ᵥ n = 1} := by
      refine Metric.isCompact_of_isClosed_isBounded
        (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) ?_
      refine (Metric.isBounded_closedBall (x := (0 : Velocity)) (r := 1)).subset fun n hn => ?_
      rw [mem_closedBall_zero_iff]
      refine (norm_le_radius n).trans_eq ?_
      rw [radius, radiusSq_eq_dotProduct, show n ⬝ᵥ n = 1 from hn, sqrt_one]
    have h := hG.continuousOn.integrableOn_compact (μ := sphereMeasure 3) hK
    have hr : (sphereMeasure 3).restrict {n : Velocity | n ⬝ᵥ n = 1} = sphereMeasure 3 :=
      Measure.restrict_eq_self_of_ae_mem ae_dotProduct_self_eq_one
    rwa [IntegrableOn, hr] at h

end PhysicsMath.StatisticalMechanics.KineticTheory
