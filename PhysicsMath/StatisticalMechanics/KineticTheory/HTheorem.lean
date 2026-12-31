module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PhysicsMath.ContinuumMechanics.Foundations.BalanceLaw
public import PhysicsMath.Mathematics.GibbsInequality
public import PhysicsMath.StatisticalMechanics.KineticTheory.CollisionInvariants
public import PhysicsMath.StatisticalMechanics.KineticTheory.Transport

/-!
# Boltzmann's H-theorem

`∫ Q(f,f) log f dv ≤ 0`, with equality exactly for a Maxwell distribution (for a continuous,
positive, integrable `f` and a kernel that is positive for almost all collisions). Hence, for a
solution of the Boltzmann equation with Gaussian bounds from above and below,
`∂_t ∫ f log f + ∇·∫ v f log f ≤ 0`, and for a gas that is uniform in space
`H(t) = ∫ f log f dv` does not increase. Up to a constant, `-H` is the entropy per volume.

## Physical assumptions
The first part uses no postulate: it is a property of the operator `Q`. The second part uses the
Boltzmann equation (`SolvesBoltzmann`, `Postulates.lean`). The direction of time comes from the
assumption of molecular chaos built into it.

## Main definitions
- `HasGaussianLowerBound`: `f` is bounded from below by a Gaussian, locally uniformly. With
  `HasGaussianDecay` it makes `log f` grow at most quadratically.
- `entropyDensityH f = ∫ f log f dv`, `entropyFluxH f = ∫ v f log f dv`

## Main results
- `integral_collisionOperator_mul_log_nonpos`
- `integral_collisionOperator_mul_log_eq_zero_iff`: equality iff `f` is a Maxwell distribution
- `hardSphereKernel_pos_ae`: hard spheres satisfy the positivity that this needs
- `entropy_balance_nonpos`: the local H-theorem
- `antitone_H_of_homogeneous`

## References
- L. Boltzmann, *Weitere Studien über das Wärmegleichgewicht unter Gasmolekülen*, Wiener Berichte
  **66** (1872) 275
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
-/

@[expose] public section

open MeasureTheory Real Function Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.KineticTheory

variable {B : Velocity → Velocity → ℝ} {f : Velocity → ℝ}

/-! ### The collision operator -/

/-- The integrand of the entropy production in the weak form. -/
private theorem rate_mul_log_eq (hf0 : ∀ v, 0 < f v) (p : CollisionSpace) :
    collisionRate B f p * (log (f p.1.1) + log (f p.1.2)
        - log (f (collide p.2 p.1.1 p.1.2).1) - log (f (collide p.2 p.1.1 p.1.2).2))
      = B (p.1.1 - p.1.2) p.2
        * ((f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2 - f p.1.1 * f p.1.2)
          * (log (f p.1.1 * f p.1.2)
            - log (f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2))) := by
  rw [collisionRate, log_mul (hf0 _).ne' (hf0 _).ne', log_mul (hf0 _).ne' (hf0 _).ne']
  ring

private theorem rate_mul_log_nonpos (hB : IsCollisionKernel B) (hf0 : ∀ v, 0 < f v)
    (p : CollisionSpace) :
    collisionRate B f p * (log (f p.1.1) + log (f p.1.2)
        - log (f (collide p.2 p.1.1 p.1.2).1) - log (f (collide p.2 p.1.1 p.1.2).2)) ≤ 0 := by
  rw [rate_mul_log_eq hf0]
  refine mul_nonpos_of_nonneg_of_nonpos (hB.nonneg _ _) ?_
  linear_combination
    sub_mul_log_sub_log_nonneg (mul_pos (hf0 p.1.1) (hf0 p.1.2))
      (mul_pos (hf0 (collide p.2 p.1.1 p.1.2).1) (hf0 (collide p.2 p.1.1 p.1.2).2))

/-- **The H-theorem** for the collision operator: `∫ Q(f,f) log f dv ≤ 0`. -/
theorem integral_collisionOperator_mul_log_nonpos (hB : IsCollisionKernel B)
    (hf0 : ∀ v, 0 < f v) (h : IsCollisionIntegrable B f fun v => log (f v)) :
    ∫ v, collisionOperator B f v * log (f v) ≤ 0 := by
  rw [integral_collisionOperator_mul_eq_weak hB h]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (integral_nonpos fun p => rate_mul_log_nonpos hB hf0 p)

/-! ### Equality -/

/-- A Maxwell distribution is in **detailed balance**: `f(v') f(w') = f(v) f(w)`. -/
theorem maxwellian_collide (ρ : ℝ) (u : Velocity) (θ : ℝ) {n : Velocity} (hn : n ⬝ᵥ n = 1)
    (v w : Velocity) :
    maxwellian ρ u θ (collide n v w).1 * maxwellian ρ u θ (collide n v w).2
      = maxwellian ρ u θ v * maxwellian ρ u θ w := by
  have h1 : (collide n v w).1 - u = (collide n (v - u) (w - u)).1 := by
    simp only [collide, sub_sub_sub_cancel_right]; abel
  have h2 : (collide n v w).2 - u = (collide n (v - u) (w - u)).2 := by
    simp only [collide, sub_sub_sub_cancel_right]; abel
  have h := radiusSq_collide hn (v - u) (w - u)
  rw [← h1, ← h2] at h
  simp only [maxwellian]
  rw [mul_mul_mul_comm, ← exp_add, mul_mul_mul_comm (ρ / _) (exp _), ← exp_add]
  congr 2
  rw [← add_div, ← add_div]
  congr 1
  linear_combination -h

/-- A Maxwell distribution does not change by collisions: `Q(M,M) = 0`. -/
theorem collisionOperator_maxwellian (B : Velocity → Velocity → ℝ) (ρ : ℝ) (u : Velocity)
    (θ : ℝ) (v : Velocity) : collisionOperator B (maxwellian ρ u θ) v = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
  refine integral_eq_zero_of_ae (ae_dotProduct_self_eq_one.mono fun n hn => ?_)
  simp only [collisionRate, maxwellian_collide ρ u θ hn, sub_self, mul_zero, Pi.zero_apply]

/-- An integrable function of the form `exp (a + b·v + c |v|²)` is a Maxwell distribution. -/
private theorem exists_maxwellian_of_log_eq (hf0 : ∀ v, 0 < f v) (hfi : Integrable f) {a c : ℝ}
    {b : Velocity} (h : ∀ v, log (f v) = a + b ⬝ᵥ v + c * radiusSq v) :
    ∃ (ρ : ℝ) (u : Velocity) (θ : ℝ), 0 < ρ ∧ 0 < θ ∧ f = maxwellian ρ u θ := by
  have hf : ∀ v, f v = exp (a + b ⬝ᵥ v + c * radiusSq v) := fun v => by
    rw [← h v, exp_log (hf0 v)]
  have hc : c < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have hbound : ∀ v, 2 * exp a ≤ f v + f (-v) := by
      intro v
      have h1 : ∀ z : Velocity, exp a * exp (b ⬝ᵥ z) ≤ exp (a + b ⬝ᵥ z + c * radiusSq z) := by
        intro z
        rw [← exp_add]
        exact exp_le_exp.2 (le_add_of_nonneg_right (mul_nonneg hc (radiusSq_nonneg z)))
      have hneg : radiusSq (-v) = radiusSq v := by simp [radiusSq]
      have h2 := h1 v
      have h3 := h1 (-v)
      rw [← hf] at h2 h3
      have h4 : 2 ≤ exp (b ⬝ᵥ v) + exp (b ⬝ᵥ (-v)) := by
        rw [dotProduct_neg]
        linarith [add_one_le_exp (b ⬝ᵥ v), add_one_le_exp (-(b ⬝ᵥ v))]
      have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos a).le
      linarith
    have hsum : Integrable fun v => f v + f (-v) := hfi.add hfi.comp_neg
    have hconst : Integrable fun _ : Velocity => 2 * exp a := by
      refine hsum.mono' aestronglyMeasurable_const (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hbound v
    rcases integrable_const_iff.1 hconst with h0 | h0
    · exact (exp_pos a).ne' (by linarith)
    · have htop : volume (Set.univ : Set Velocity) = ⊤ := by
        rw [← Set.pi_univ Set.univ, volume_pi_pi]
        simp
      exact (measure_lt_top volume (Set.univ : Set Velocity)).ne htop
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = -(2 * c)⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ, neg_pos, inv_lt_zero]; linarith
  have hcθ : c = -(2 * θ)⁻¹ := by
    have := hc.ne
    rw [hθ]; field_simp
  obtain ⟨u, hu⟩ : ∃ u : Velocity, u = θ • b := ⟨_, rfl⟩
  have hb : b = θ⁻¹ • u := by rw [hu, inv_smul_smul₀ hθ0.ne']
  have hs : 0 < √(2 * π * θ) ^ 3 := pow_pos (sqrt_pos.2 (by positivity)) 3
  refine ⟨√(2 * π * θ) ^ 3 * exp (a + radiusSq u / (2 * θ)), u, θ, mul_pos hs (exp_pos _), hθ0,
    funext fun v => ?_⟩
  rw [hf, maxwellian, mul_div_cancel_left₀ _ hs.ne', ← exp_add]
  congr 1
  have hexp : radiusSq (v - u) = radiusSq v - 2 * (u ⬝ᵥ v) + radiusSq u := by
    simp only [radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
    ring
  have := hθ0.ne'
  rw [hexp, hb, smul_dotProduct, smul_eq_mul, hcθ]
  field_simp
  ring

/-- If `f' f'_* = f f_*` for almost all collisions, then by continuity this holds for all of them:
`log f` is a collision invariant. -/
private theorem isCollisionInvariant_log_of_ae (hfc : Continuous f) (hf0 : ∀ v, 0 < f v)
    (h2 : ∀ᵐ p ∂collisionMeasure,
      f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2 = f p.1.1 * f p.1.2) :
    IsCollisionInvariant fun v => log (f v) := by
  have hc : Continuous fun p : CollisionSpace =>
      f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2 :=
    (hfc.comp continuous_collide.fst).mul (hfc.comp continuous_collide.snd)
  have hc' : Continuous fun p : CollisionSpace => f p.1.1 * f p.1.2 :=
    (hfc.comp continuous_fst.fst).mul (hfc.comp continuous_fst.snd)
  have h3 : ∀ n : Velocity, n ⬝ᵥ n = 1 → ∀ v w : Velocity,
      f (collide n v w).1 * f (collide n v w).2 = f v * f w := by
    intro n hn v w
    set S : Set Velocity := {n | ∀ q : Velocity × Velocity,
      f (collide n q.1 q.2).1 * f (collide n q.1 q.2).2 = f q.1 * f q.2} with hS
    have hSc : IsClosed S := by
      rw [hS, Set.ofPred_forall]
      exact isClosed_iInter fun q => isClosed_eq (hc.comp (Continuous.prodMk_right q))
        (hc'.comp (Continuous.prodMk_right q))
    have hae : ∀ᵐ n ∂sphereMeasure 3, n ∈ S := by
      have hsw := (Measure.measurePreserving_swap
        (μ := sphereMeasure 3)
        (ν := (volume : Measure Velocity).prod (volume : Measure
          Velocity))).quasiMeasurePreserving.ae
        h2
      refine (Measure.ae_ae_of_ae_prod hsw).mono fun m hm q => ?_
      have hcq : Continuous fun q : Velocity × Velocity => ((q, m) : CollisionSpace) :=
        Continuous.prodMk_left m
      have heq := Measure.eq_of_ae_eq
        (μ := (volume : Measure Velocity).prod (volume : Measure Velocity)) hm
        (hc.comp hcq) (hc'.comp hcq)
      exact congrFun heq q
    exact mem_of_ae_sphereMeasure hSc hae hn (v, w)
  intro v w n hn
  simp only
  rw [← log_mul (hf0 _).ne' (hf0 _).ne', ← log_mul (hf0 _).ne' (hf0 _).ne', h3 n hn v w]

/-- **The equality case of the H-theorem**: if the kernel is positive for almost all collisions,
then `∫ Q(f,f) log f dv = 0` exactly if the continuous, positive, integrable density `f` is a
Maxwell distribution. -/
theorem integral_collisionOperator_mul_log_eq_zero_iff (hB : IsCollisionKernel B)
    (hBpos : ∀ᵐ p ∂collisionMeasure, 0 < B (p.1.1 - p.1.2) p.2) (hfc : Continuous f)
    (hf0 : ∀ v, 0 < f v) (hfi : Integrable f)
    (h : IsCollisionIntegrable B f fun v => log (f v)) :
    ∫ v, collisionOperator B f v * log (f v) = 0
      ↔ ∃ (ρ : ℝ) (u : Velocity) (θ : ℝ), 0 < ρ ∧ 0 < θ ∧ f = maxwellian ρ u θ := by
  constructor
  swap
  · rintro ⟨ρ, u, θ, _, _, rfl⟩
    simp [collisionOperator_maxwellian]
  intro h0
  have hlog : Continuous fun v => log (f v) := hfc.log fun v => (hf0 v).ne'
  -- the integrand of the weak form is integrable and vanishes almost everywhere
  have hint : Integrable (fun p => collisionRate B f p * (log (f p.1.1) + log (f p.1.2)
      - log (f (collide p.2 p.1.1 p.1.2).1) - log (f (collide p.2 p.1.1 p.1.2).2)))
      collisionMeasure := by
    have i1 : Integrable (fun p => collisionRate B f p * log (f p.1.1)) collisionMeasure := h
    have i2 : Integrable (fun p => collisionRate B f p * log (f p.1.2)) collisionMeasure := by
      refine (measurePreserving_exchangeMap.integrable_comp_of_integrable i1).congr
        (Eventually.of_forall fun p => ?_)
      simp only [comp_apply, collisionRate_exchangeMap hB]
      rfl
    have hΦ : ∀ φ : CollisionSpace → ℝ,
        Integrable (fun p => collisionRate B f p * φ p) collisionMeasure →
          Integrable (fun p => collisionRate B f p * φ (collisionMap p)) collisionMeasure := by
      intro φ hφ
      refine ((measurePreserving_collisionMap.integrable_comp_of_integrable hφ).neg).congr
        (ae_unit_collisionMeasure.mono fun p hp => ?_)
      simp only [Pi.neg_apply, comp_apply, collisionRate_collisionMap hB hp, neg_mul, neg_neg]
    have i3 := hΦ _ i1
    have i4 := hΦ _ i2
    refine (((i1.add i2).sub i3).sub i4).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, collisionMap]
    ring
  rw [integral_collisionOperator_mul_eq_weak hB h, mul_eq_zero] at h0
  have h1 := (integral_eq_zero_iff_of_nonneg
    (fun p => neg_nonneg.2 (rate_mul_log_nonpos hB hf0 p)) hint.neg).1
    (by
      change ∫ p, -(collisionRate B f p * (log (f p.1.1) + log (f p.1.2)
        - log (f (collide p.2 p.1.1 p.1.2).1) - log (f (collide p.2 p.1.1 p.1.2).2)))
          ∂collisionMeasure = 0
      rw [integral_neg, h0.resolve_left (by norm_num), neg_zero])
  -- so `f' f'_* = f f_*` for almost all collisions
  have h2 : ∀ᵐ p ∂collisionMeasure,
      f (collide p.2 p.1.1 p.1.2).1 * f (collide p.2 p.1.1 p.1.2).2 = f p.1.1 * f p.1.2 := by
    filter_upwards [h1, hBpos] with p hp hpos
    simp only [Pi.zero_apply, neg_eq_zero] at hp
    rw [rate_mul_log_eq hf0, mul_eq_zero] at hp
    exact (eq_of_sub_mul_log_sub_log_eq_zero (mul_pos (hf0 _) (hf0 _))
      (mul_pos (hf0 _) (hf0 _)) (by linear_combination -(hp.resolve_left hpos.ne'))).symm
  obtain ⟨a, b, c, habc⟩ := (isCollisionInvariant_iff hlog).1
    (isCollisionInvariant_log_of_ae hfc hf0 h2)
  exact exists_maxwellian_of_log_eq hf0 hfi habc

/-- For hard spheres almost all pairs of particles collide: `(v - w)·n ≠ 0`. -/
theorem hardSphereKernel_pos_ae {d : ℝ} (hd : d ≠ 0) :
    ∀ᵐ p ∂collisionMeasure, 0 < hardSphereKernel d (p.1.1 - p.1.2) p.2 := by
  have hne : ∀ᵐ p ∂collisionMeasure, (p.1.1 - p.1.2) ⬝ᵥ p.2 ≠ 0 := by
    have hm : MeasurableSet {p : CollisionSpace | (p.1.1 - p.1.2) ⬝ᵥ p.2 ≠ 0} := by
      refine (isOpen_ne_fun ?_ continuous_const).measurableSet
      unfold dotProduct
      fun_prop
    rw [ae_iff]
    unfold collisionMeasure
    rw [Measure.prod_apply_symm (s := {p : CollisionSpace | ¬(p.1.1 - p.1.2) ⬝ᵥ p.2 ≠ 0})
      hm.compl]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_dotProduct_self_eq_one.mono fun n hn => ?_)
    set L : Velocity × Velocity →ₗ[ℝ] ℝ :=
      { toFun := fun q => (q.1 - q.2) ⬝ᵥ n
        map_add' := fun q r => by
          rw [← add_dotProduct]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; abel
        map_smul' := fun c q => by
          simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_dotProduct,
            RingHom.id_apply] } with hL
    have hker : LinearMap.ker L ≠ ⊤ := by
      intro h
      have h1 : (n, 0) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at h1
      simp [hL, hn] at h1
    have : ((volume : Measure Velocity).prod (volume : Measure Velocity)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h0 := Measure.addHaar_submodule
      ((volume : Measure Velocity).prod (volume : Measure Velocity)) _ hker
    have hset : (fun q : Velocity × Velocity => ((q, n) : CollisionSpace)) ⁻¹'
        {p | ¬(p.1.1 - p.1.2) ⬝ᵥ p.2 ≠ 0} = (LinearMap.ker L : Set (Velocity × Velocity)) := by
      ext q
      simp [hL]
    change ((volume : Measure Velocity).prod volume)
      ((fun q : Velocity × Velocity => ((q, n) : CollisionSpace)) ⁻¹'
        {p | ¬(p.1.1 - p.1.2) ⬝ᵥ p.2 ≠ 0}) = 0
    rw [hset, h0]
  refine hne.mono fun p hp => ?_
  exact mul_pos (by positivity) (abs_pos.2 hp)

/-! ### Solutions of the Boltzmann equation -/

/-- `f` is bounded from below by a Gaussian, locally uniformly in space and time. -/
def HasGaussianLowerBound (f : PhaseDensity) : Prop :=
  ∀ y₀, ∃ c a : ℝ, 0 < c ∧ 0 ≤ a ∧ ∀ᶠ y in 𝓝 y₀, ∀ v, c * exp (-a * radiusSq v) ≤ f y v

variable {g : VectorField} {F C : PhaseDensity}

theorem HasGaussianLowerBound.pos (h : HasGaussianLowerBound F) (y : Event) (v : Velocity) :
    0 < F y v := by
  obtain ⟨c, a, hc, _, hb⟩ := h y
  exact (mul_pos hc (exp_pos _)).trans_le (hb.self_of_nhds v)

/-- With Gaussian bounds on both sides, `log f` grows at most quadratically, locally uniformly. -/
theorem HasGaussianLowerBound.abs_log_le (hl : HasGaussianLowerBound F)
    (hd : HasGaussianDecay F) (y₀ : Event) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 y₀, ∀ v, |log (F y v)| ≤ K * (1 + radiusSq v) := by
  obtain ⟨c, a, hc, ha, hb⟩ := hl y₀
  obtain ⟨C₁, a₁, ha₁, hu⟩ := hd.bound y₀
  refine ⟨|log c| + a + |log (max C₁ 1)|, by positivity, ?_⟩
  filter_upwards [hb, hu] with y h1 h2 v
  have hpos := hl.pos y v
  have hr := radiusSq_nonneg v
  have hlow : log c - a * radiusSq v ≤ log (F y v) := by
    have h := log_le_log (mul_pos hc (exp_pos _)) (h1 v)
    rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h
    linarith
  have hup : log (F y v) ≤ log (max C₁ 1) := by
    refine log_le_log hpos ((le_abs_self _).trans ((h2 v).1.trans ?_))
    have h3 : exp (-a₁ * radiusSq v) ≤ 1 := by
      rw [exp_le_one_iff]; nlinarith
    calc C₁ * exp (-a₁ * radiusSq v) ≤ max C₁ 1 * exp (-a₁ * radiusSq v) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
      _ ≤ max C₁ 1 * 1 :=
          mul_le_mul_of_nonneg_left h3 (zero_le_one.trans (le_max_right _ _))
      _ = max C₁ 1 := mul_one _
  have h4 := neg_abs_le (log c)
  have h5 := le_abs_self (log (max C₁ 1))
  have h6 := abs_nonneg (log c)
  have h7 := abs_nonneg (log (max C₁ 1))
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h6 hr, mul_nonneg h7 hr, mul_nonneg ha hr]

theorem HasGaussianLowerBound.isPolyBounded_log (hl : HasGaussianLowerBound F)
    (hd : HasGaussianDecay F) (y : Event) : IsPolyBounded fun v => log (F y v) := by
  obtain ⟨K, _, h⟩ := hl.abs_log_le hd y
  exact ⟨K, 1, fun v => by simpa only [pow_one] using h.self_of_nhds v⟩

/-- `f log f` has Gaussian decay if `f` has Gaussian bounds on both sides. -/
theorem HasGaussianLowerBound.hasGaussianDecay_mul_log (hl : HasGaussianLowerBound F)
    (hd : HasGaussianDecay F) : HasGaussianDecay fun y v => F y v * log (F y v) := by
  have hpos : ∀ p : Event × Velocity, uncurry F p ≠ 0 := fun p => (hl.pos p.1 p.2).ne'
  refine ⟨hd.contDiff.mul (hd.contDiff.log hpos), fun y₀ => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hl.abs_log_le hd y₀
  obtain ⟨C₁, a, ha, hu⟩ := hd.bound y₀
  obtain ⟨D, hD0, hD⟩ := one_add_pow_mul_exp_neg_le 1 ha
  refine ⟨max C₁ 0 * (K + 1) * D, a / 2, half_pos ha, ?_⟩
  filter_upwards [hK, hu] with y h1 h2 v
  have hr := radiusSq_nonneg v
  have hlog : |log (F y v)| + 1 ≤ (K + 1) * (1 + radiusSq v) := by
    have := h1 v
    nlinarith
  have key : ∀ x z : ℝ, x ≤ max C₁ 0 * exp (-a * radiusSq v) → 0 ≤ z →
      z ≤ (K + 1) * (1 + radiusSq v) → 0 ≤ x →
      x * z ≤ max C₁ 0 * (K + 1) * D * exp (-(a / 2) * radiusSq v) := by
    intro x z hx hz0 hz _
    refine (mul_le_mul hx hz hz0 (mul_nonneg (le_max_right _ _) (exp_pos _).le)).trans ?_
    have h := mul_le_mul_of_nonneg_left (hD _ hr)
      (mul_nonneg (le_max_right C₁ 0) (show 0 ≤ K + 1 by linarith))
    rw [pow_one] at h
    exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
  have hC : C₁ * exp (-a * radiusSq v) ≤ max C₁ 0 * exp (-a * radiusSq v) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le
  constructor
  · rw [abs_mul]
    exact key _ _ ((h2 v).1.trans hC) (abs_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
      hlog) (abs_nonneg _)
  · have hder : HasFDerivAt (uncurry fun y v => F y v * log (F y v))
        ((log (F y v) + 1) • fderiv ℝ (uncurry F) (y, v)) (y, v) := by
      have h0 : HasFDerivAt (uncurry F) (fderiv ℝ (uncurry F) (y, v)) (y, v) :=
        (hd.contDiff.differentiable one_ne_zero (y, v)).hasFDerivAt
      have h3 := (hasDerivAt_mul_log (hpos (y, v))).comp_hasFDerivAt (y, v) h0
      exact h3
    rw [hder.fderiv, norm_smul, mul_comm]
    refine key _ _ ((h2 v).2.trans hC) (norm_nonneg _) ?_ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rwa [norm_one, Real.norm_eq_abs]

/-- The chain rule for `f log f` in each variable. -/
private theorem transportTerm_mul_log (hl : HasGaussianLowerBound F) (hd : HasGaussianDecay F)
    (y : Event) (v : Velocity) :
    transportTerm g (fun y v => F y v * log (F y v)) y v
      = (log (F y v) + 1) * transportTerm g F y v := by
  have hy : ∀ κ : Fin 4, partialDeriv κ (fun z => F z v * log (F z v)) y
      = (log (F y v) + 1) * partialDeriv κ (fun z => F z v) y := by
    intro κ
    have h := (hasDerivAt_mul_log (hl.pos y v).ne').comp_hasFDerivAt (f := fun z => F z v) y
      (hd.hasFDerivAt_param y v)
    have h' : HasFDerivAt (fun z => F z v * log (F z v))
        ((log (F y v) + 1) • HasGaussianDecay.paramDeriv F y v) y := h
    rw [partialDeriv, partialDeriv, h'.fderiv, (hd.hasFDerivAt_param y v).fderiv,
      _root_.smul_apply, smul_eq_mul]
  have hv : ∀ i : Fin 3, partialDeriv i (fun w => F y w * log (F y w)) v
      = (log (F y v) + 1) * partialDeriv i (F y) v := by
    intro i
    have h0 := (hd.differentiable_right y v).hasFDerivAt
    have h := (hasDerivAt_mul_log (hl.pos y v).ne').comp_hasFDerivAt (f := F y) v h0
    have h' : HasFDerivAt (fun w => F y w * log (F y w))
        ((log (F y v) + 1) • fderiv ℝ (F y) v) v := h
    rw [partialDeriv, partialDeriv, h'.fderiv, _root_.smul_apply, smul_eq_mul]
  simp only [transportTerm, hy, hv, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- `H`, the density of `f log f` per volume of space. -/
noncomputable def entropyDensityH (F : PhaseDensity) : ScalarField :=
  fun y => ∫ v, F y v * log (F y v)

/-- The flux of `H`. -/
noncomputable def entropyFluxH (F : PhaseDensity) : VectorField :=
  fun y j => ∫ v, v j * (F y v * log (F y v))

/-- The balance of `H` for any right side `C` of the kinetic equation:
`∂_t ∫ f log f + ∇·∫ v f log f = ∫ (log f + 1) C`. -/
theorem entropy_balance_eq (hT : SatisfiesTransport g F C) (hd : HasGaussianDecay F)
    (hl : HasGaussianLowerBound F) (y : Event) :
    Integrable (fun v => (log (F y v) + 1) * C y v) ∧
      partialDeriv 0 (entropyDensityH F) y + spatialDiv (entropyFluxH F) y
        = ∫ v, (log (F y v) + 1) * C y v := by
  have hT' : SatisfiesTransport g (fun y v => F y v * log (F y v))
      (fun y v => (log (F y v) + 1) * C y v) := fun y v => by
    rw [transportTerm_mul_log hl hd, hT y v]
  obtain ⟨hi, h⟩ := moment_equation (hl.hasGaussianDecay_mul_log hd) hT'
    (isPolyTest_const 1) y
  simp only [mul_one] at hi h
  refine ⟨hi, ?_⟩
  have h0 : ∀ i : Fin 3, partialDeriv i (fun _ : Velocity => (1 : ℝ)) = fun _ => 0 :=
    fun i => funext fun x => partialDeriv_const i 1 x
  have h1 : (moment (fun y v => F y v * log (F y v)) fun _ => 1) = entropyDensityH F := by
    funext z; simp only [moment, entropyDensityH, mul_one]
  have h2 : ∀ j : Fin 3, (moment (fun y v => F y v * log (F y v)) fun v => v j)
      = fun z => entropyFluxH F z j := by
    intro j
    funext z
    exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
  have h3 : ∀ i : Fin 3,
      moment (fun y v => F y v * log (F y v)) (partialDeriv i fun _ => (1 : ℝ)) y = 0 := by
    intro i
    simp [moment]
  simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, zero_add] at h
  exact h

/-- **The local H-theorem**: for a solution of the Boltzmann equation with Gaussian bounds,
`∂_t ∫ f log f + ∇·∫ v f log f ≤ 0`. -/
theorem entropy_balance_nonpos (hB : IsCollisionKernel B) (hBg : HasModerateGrowth B)
    (hF : SolvesBoltzmann B g F) (hd : HasGaussianDecay F) (hl : HasGaussianLowerBound F)
    (y : Event) :
    partialDeriv 0 (entropyDensityH F) y + spatialDiv (entropyFluxH F) y ≤ 0 := by
  obtain ⟨_, h⟩ := entropy_balance_eq hF.eq hd hl y
  have hm := (hd.continuous_right y).measurable
  have hlog := hl.isPolyBounded_log hd y
  have hint := isCollisionIntegrable_of_gaussianBounded hB hBg (hd.isGaussianBounded y) hm hlog
    hm.log
  have hint1 := isCollisionIntegrable_of_gaussianBounded hB hBg (hd.isGaussianBounded y) hm
    (isPolyBounded_const 1) measurable_const
  have hmass : ∫ v, collisionOperator B (F y) v = 0 := by
    have h := integral_collisionOperator_mul_eq_zero hB (φ := fun _ => 1)
      (fun _ _ _ _ => rfl) hint1
    simpa only [mul_one] using h
  have hi : Integrable fun v => collisionOperator B (F y) v * log (F y v) := by
    have h1 := Integrable.integral_prod_left (show Integrable
      (fun p => collisionRate B (F y) p * log (F y p.1.1))
      (((volume : Measure Velocity).prod volume).prod (sphereMeasure 3)) from hint)
    refine (Integrable.integral_prod_left h1).congr (Eventually.of_forall fun v => ?_)
    simp only [collisionOperator, integral_mul_const]
  have hi1 : Integrable fun v => collisionOperator B (F y) v := by
    have h1 := Integrable.integral_prod_left (show Integrable
      (fun p => collisionRate B (F y) p * 1)
      (((volume : Measure Velocity).prod volume).prod (sphereMeasure 3)) from hint1)
    refine (Integrable.integral_prod_left h1).congr (Eventually.of_forall fun v => ?_)
    simp only [collisionOperator, mul_one]
  have hsplit : ∫ v, (log (F y v) + 1) * collisionOperator B (F y) v
      = (∫ v, collisionOperator B (F y) v * log (F y v)) + ∫ v, collisionOperator B (F y) v := by
    rw [← integral_add hi hi1]
    exact integral_congr_ae (Eventually.of_forall fun v => by ring)
  rw [h, hsplit, hmass, add_zero]
  exact integral_collisionOperator_mul_log_nonpos hB (fun v => hl.pos y v) hint

/-- For a density that does not depend on the position, a local inequality
`∂_t H + ∇·J ≤ 0` means that `H(t)` does not increase. -/
theorem antitone_of_entropy_balance_nonpos (hd : HasGaussianDecay F)
    (hl : HasGaussianLowerBound F) (hhom : ∀ y z : Event, y 0 = z 0 → F y = F z)
    (h : ∀ y, partialDeriv 0 (entropyDensityH F) y + spatialDiv (entropyFluxH F) y ≤ 0) :
    Antitone fun t => entropyDensityH F (event t 0) := by
  have hc : ContDiff ℝ 1 (entropyDensityH F) := by
    have h := contDiff_moment (hl.hasGaussianDecay_mul_log hd) (isPolyTest_const (d := 3) 1)
    have e : (moment (fun y v => F y v * log (F y v)) fun _ => 1) = entropyDensityH F := by
      funext z; simp only [moment, entropyDensityH, mul_one]
    rwa [e] at h
  have hH : ∀ t : ℝ, HasDerivAt (fun t => entropyDensityH F (event t 0))
      (partialDeriv 0 (entropyDensityH F) (event t 0)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => event s 0) (Pi.single 0 1) t := by
      refine hasDerivAt_pi.2 fun κ => ?_
      refine Fin.cases ?_ (fun i => ?_) κ
      · simpa [event] using hasDerivAt_id' t
      · simpa [event] using hasDerivAt_const t (0 : ℝ)
    exact ((hc.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hline
  refine antitone_of_hasDerivAt_nonpos hH fun t => ?_
  have hflux : spatialDiv (entropyFluxH F) (event t 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hconst : ∀ s : ℝ, entropyFluxH F (event t 0 + s • Pi.single j.succ 1) j
        = entropyFluxH F (event t 0) j := by
      intro s
      have e : F (event t 0 + s • Pi.single j.succ 1) = F (event t 0) :=
        hhom _ _ (by simp [(Fin.succ_ne_zero j).symm])
      simp only [entropyFluxH, e]
    have hcj : ContDiff ℝ 1 fun z => entropyFluxH F z j := by
      have h := contDiff_moment (hl.hasGaussianDecay_mul_log hd) (isPolyTest_apply j)
      have e : (moment (fun y v => F y v * log (F y v)) fun v => v j)
          = fun z => entropyFluxH F z j := by
        funext z
        exact integral_congr_ae (Eventually.of_forall fun v => mul_comm _ _)
      rwa [e] at h
    have h0 : event t 0 + (0 : ℝ) • Pi.single j.succ (1 : ℝ) = event t 0 := by simp
    have h1 := hasDerivAt_line_partialDeriv (f := fun z => entropyFluxH F z j) (x := event t 0)
      (i := j.succ) (t := 0) (hcj.differentiable one_ne_zero _)
    simp only [hconst, h0] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  have := h (event t 0)
  rwa [hflux, add_zero] at this

/-- **The H-theorem**: for a solution of the Boltzmann equation that does not depend on the
position, `H(t) = ∫ f log f dv` does not increase. -/
theorem antitone_H_of_homogeneous (hB : IsCollisionKernel B) (hBg : HasModerateGrowth B)
    (hF : SolvesBoltzmann B g F) (hd : HasGaussianDecay F) (hl : HasGaussianLowerBound F)
    (hhom : ∀ y z : Event, y 0 = z 0 → F y = F z) :
    Antitone fun t => ∫ v, F (event t 0) v * log (F (event t 0) v) :=
  antitone_of_entropy_balance_nonpos hd hl hhom fun y => entropy_balance_nonpos hB hBg hF hd hl y

end PhysicsMath.StatisticalMechanics.KineticTheory
