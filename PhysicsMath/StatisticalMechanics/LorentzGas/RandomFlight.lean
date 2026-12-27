module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import PhysicsMath.Mathematics.SweptSphere
public import PhysicsMath.StatisticalMechanics.LorentzGas.Path

/-!
# The random flight

The random process that the particle follows in the limit of small spheres: it flies freely, and
at the rate `λ π |w|` it changes its velocity `w` to the reflected velocity `w - 2 (w·m) m`, where
the normal `m` has the density `λ (w·m)₋ dm` on the unit sphere. Here `λ` is the intensity of the
spheres (`λ ε⁻²` centres per volume). The process is a definition; that the motion among random
spheres converges to it is `Convergence.lean`.

## Physical assumptions
None. The random flight is defined here.

## Main definitions
- `flightIntegral λ n f t y w`: the expectation of `f` on the event of `n` collisions up to the
  time `t`, as an iterated integral
- `flightLaw λ t y w`: the law of the position and velocity at the time `t`

## Main results
- `lintegral_flightWeight`: the same as an integral over collision sequences
- `flightIntegral_one`: the number of collisions is Poisson distributed with the mean `λπ|w|t`,
  and `isProbabilityMeasure_flightLaw`
- `lintegral_flightIntegral_invariant`: the random flight preserves the phase space volume

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Real PhysicsMath.Mathematics
open scoped ENNReal Nat

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam t : ℝ} {y w : Space3} {n : ℕ}

/-- The rate `λ π |w|` of the collisions of a particle with the velocity `w`. -/
noncomputable def collisionRate (lam : ℝ) (w : Space3) : ℝ :=
  lam * π * radius w

theorem collisionRate_nonneg (hlam : 0 ≤ lam) (w : Space3) : 0 ≤ collisionRate lam w :=
  mul_nonneg (mul_nonneg hlam pi_pos.le) (radius_nonneg w)

theorem continuous_radius_space3 : Continuous fun w : Space3 => radius w := by
  unfold radius radiusSq
  fun_prop

theorem continuous_collisionRate (lam : ℝ) : Continuous (collisionRate lam) :=
  continuous_const.mul continuous_radius_space3

theorem collisionRate_reflect {m : Space3} (hm : m ⬝ᵥ m = 1) (lam : ℝ) (w : Space3) :
    collisionRate lam (reflect m w) = collisionRate lam w := by
  rw [collisionRate, collisionRate, radius_reflect hm]

/-- The part of the expectation of `f` from `n` collisions up to the time `t`, for a particle that
starts at `y` with the velocity `w`. -/
noncomputable def flightIntegral (lam : ℝ) :
    ℕ → (Space3 × Space3 → ℝ≥0∞) → ℝ → Space3 → Space3 → ℝ≥0∞
  | 0, f, t, y, w => ENNReal.ofReal (exp (-(collisionRate lam w * t))) * f (y + t • w, w)
  | n + 1, f, t, y, w => ∫⁻ s in Ioo 0 t, ∫⁻ m,
      ENNReal.ofReal (lam * -(w ⬝ᵥ m)) * ENNReal.ofReal (exp (-(collisionRate lam w * s)))
        * flightIntegral lam n f (t - s) (y + s • w) (reflect m w) ∂sphereMeasure 3

theorem measurable_dotProduct_space3 {α : Type*} [MeasurableSpace α] {f g : α → Space3}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a ⬝ᵥ g a := by
  unfold dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

theorem measurable_reflect_comp {α : Type*} [MeasurableSpace α] {f g : α → Space3}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => reflect (f a) (g a) :=
  measurable_reflect.comp (hf.prodMk hg)

/-- The integrand of one collision is measurable. -/
private theorem measurable_flightStep {f : Space3 × Space3 → ℝ≥0∞} (lam : ℝ) {n : ℕ}
    (ih : Measurable fun q : ℝ × Space3 × Space3 => flightIntegral lam n f q.1 q.2.1 q.2.2) :
    Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 =>
      ENNReal.ofReal (lam * -(p.1.2.2 ⬝ᵥ p.2.2))
        * ENNReal.ofReal (exp (-(collisionRate lam p.1.2.2 * p.2.1)))
        * flightIntegral lam n f (p.1.1 - p.2.1) (p.1.2.1 + p.2.1 • p.1.2.2)
          (reflect p.2.2 p.1.2.2) := by
  have hw : Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 => p.1.2.2 := by fun_prop
  have hm : Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 => p.2.2 := by fun_prop
  refine Measurable.fun_mul (Measurable.fun_mul ?_ ?_) ?_
  · exact ((measurable_dotProduct_space3 hw hm).neg.const_mul lam).ennreal_ofReal
  · exact ((((continuous_collisionRate lam).measurable.comp hw).mul
      (by fun_prop : Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 => p.2.1)).neg.exp
      ).ennreal_ofReal
  · exact ih.comp ((by fun_prop : Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 =>
      p.1.1 - p.2.1).prodMk ((by fun_prop : Measurable fun p : (ℝ × Space3 × Space3) × ℝ × Space3 =>
      p.1.2.1 + p.2.1 • p.1.2.2).prodMk (measurable_reflect_comp hm hw)))

theorem measurable_flightIntegral (lam : ℝ) (n : ℕ) {f : Space3 × Space3 → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun q : ℝ × Space3 × Space3 => flightIntegral lam n f q.1 q.2.1 q.2.2 := by
  induction n with
  | zero =>
    simp only [flightIntegral]
    refine Measurable.mul ?_ (hf.comp (by fun_prop))
    exact ((((continuous_collisionRate lam).measurable.comp (by fun_prop :
      Measurable fun q : ℝ × Space3 × Space3 => q.2.2)).mul measurable_fst).neg.exp).ennreal_ofReal
  | succ n ih =>
    simp only [flightIntegral]
    have h := measurable_flightStep lam ih
    have hS : MeasurableSet {p : (ℝ × Space3 × Space3) × ℝ × Space3 | p.2.1 ∈ Ioo 0 p.1.1} :=
      (measurableSet_lt measurable_const (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    have h2 := (h.indicator hS).lintegral_prod_right'
      (ν := (volume : Measure ℝ).prod (sphereMeasure 3))
    refine (congrArg Measurable (funext fun q => ?_)).mp h2
    have hq : AEMeasurable (fun y => {p : (ℝ × Space3 × Space3) × ℝ × Space3 |
        p.2.1 ∈ Ioo 0 p.1.1}.indicator (fun p => ENNReal.ofReal (lam * -(p.1.2.2 ⬝ᵥ p.2.2))
          * ENNReal.ofReal (exp (-(collisionRate lam p.1.2.2 * p.2.1)))
          * flightIntegral lam n f (p.1.1 - p.2.1) (p.1.2.1 + p.2.1 • p.1.2.2)
            (reflect p.2.2 p.1.2.2)) (q, y)) ((volume : Measure ℝ).prod (sphereMeasure 3)) :=
      ((h.indicator hS).comp measurable_prodMk_left).aemeasurable
    refine (lintegral_prod _ hq).trans ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 q.1
    · rw [indicator_of_mem hs]
      exact lintegral_congr fun m => indicator_of_mem (show (q, s, m) ∈
        {p : (ℝ × Space3 × Space3) × ℝ × Space3 | p.2.1 ∈ Ioo 0 p.1.1} from hs) _
    · rw [indicator_of_notMem hs, ← lintegral_zero (μ := sphereMeasure 3)]
      exact lintegral_congr fun m => indicator_of_notMem (show (q, s, m) ∉
        {p : (ℝ × Space3 × Space3) × ℝ × Space3 | p.2.1 ∈ Ioo 0 p.1.1} from hs) _

theorem measurable_flightIntegral_comp {α : Type*} [MeasurableSpace α] (lam : ℝ) (n : ℕ)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) {a : α → ℝ} {b c : α → Space3}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x => flightIntegral lam n f (a x) (b x) (c x) :=
  (measurable_flightIntegral lam n hf).comp (ha.prodMk (hb.prodMk hc))

/-! ## The number of collisions -/

theorem lintegral_collisionNormals (hlam : 0 ≤ lam) (w : Space3) :
    ∫⁻ m, ENNReal.ofReal (lam * -(w ⬝ᵥ m)) ∂sphereMeasure 3
      = ENNReal.ofReal (collisionRate lam w) := by
  simp_rw [ENNReal.ofReal_mul hlam]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sphereMeasure_neg_dotProduct,
    ← ENNReal.ofReal_mul hlam, collisionRate, mul_assoc]

/-- The probability of `n` collisions with the rate `a` up to the time `t`. -/
noncomputable def poissonWeight (a t : ℝ) (n : ℕ) : ℝ :=
  exp (-(a * t)) * ((a * t) ^ n / n !)

theorem poissonWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ poissonWeight a t n :=
  mul_nonneg (exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg ha ht) _) (Nat.cast_nonneg _))

theorem hasSum_poissonWeight (a t : ℝ) : HasSum (poissonWeight a t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a * t)).mul_left (exp (-(a * t)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h

/-- The renewal integral of the Poisson weights. -/
theorem integral_renewal (a t : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..t, a * exp (-(a * s)) * poissonWeight a (t - s) n
      = poissonWeight a t (n + 1) := by
  have h : ∀ s, a * exp (-(a * s)) * poissonWeight a (t - s) n
      = (exp (-(a * t)) * a ^ (n + 1) / n !) * (t - s) ^ n := by
    intro s
    have : exp (-(a * s)) * exp (-(a * (t - s))) = exp (-(a * t)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [poissonWeight, mul_pow, pow_succ, ← this]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s => s ^ n), sub_self, sub_zero, integral_pow,
    poissonWeight, mul_pow, Nat.factorial_succ, zero_pow n.succ_ne_zero, sub_zero]
  have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  push_cast
  field_simp

theorem lintegral_renewal {a : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (n : ℕ) :
    ∫⁻ s in Ioo 0 t, ENNReal.ofReal (a * exp (-(a * s)) * poissonWeight a (t - s) n)
      = ENNReal.ofReal (poissonWeight a t (n + 1)) := by
  have hc : Continuous fun s => a * exp (-(a * s)) * poissonWeight a (t - s) n := by
    unfold poissonWeight
    fun_prop
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (α := ℝ) (μ := volume)),
    ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le ht, integral_renewal]
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
    mul_nonneg (mul_nonneg ha (exp_nonneg _))
      (poissonWeight_nonneg ha (sub_nonneg.2 hs.2) n)

/-- One step of the random flight, applied to a function of the time left and of quantities that
are the same after every collision. -/
theorem lintegral_step_const (hlam : 0 ≤ lam) (w : Space3) (s : ℝ) (c : ℝ≥0∞)
    {F : Space3 → ℝ≥0∞} (hF : ∀ m : Space3, m ⬝ᵥ m = 1 → F (reflect m w) = c) :
    ∫⁻ m, ENNReal.ofReal (lam * -(w ⬝ᵥ m)) * ENNReal.ofReal (exp (-(collisionRate lam w * s)))
        * F (reflect m w) ∂sphereMeasure 3
      = ENNReal.ofReal (collisionRate lam w * exp (-(collisionRate lam w * s))) * c := by
  have h : ∫⁻ m, ENNReal.ofReal (lam * -(w ⬝ᵥ m))
        * ENNReal.ofReal (exp (-(collisionRate lam w * s))) * F (reflect m w) ∂sphereMeasure 3
      = ∫⁻ m, ENNReal.ofReal (lam * -(w ⬝ᵥ m))
        * (ENNReal.ofReal (exp (-(collisionRate lam w * s))) * c) ∂sphereMeasure 3 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    rw [hF m hm, mul_assoc]
  have hm : Measurable fun m : Space3 => ENNReal.ofReal (lam * -(w ⬝ᵥ m)) :=
    ((measurable_dotProduct_space3 measurable_const measurable_id).neg.const_mul lam).ennreal_ofReal
  rw [h, lintegral_mul_const _ hm, lintegral_collisionNormals hlam,
    ENNReal.ofReal_mul (collisionRate_nonneg hlam w), mul_assoc]

/-- **The number of collisions is Poisson distributed** with the mean `λ π |w| t`. -/
theorem flightIntegral_one (hlam : 0 ≤ lam) (ht : 0 ≤ t) (n : ℕ) (y w : Space3) :
    flightIntegral lam n 1 t y w
      = ENNReal.ofReal (poissonWeight (collisionRate lam w) t n) := by
  induction n generalizing t y w with
  | zero => simp [flightIntegral, poissonWeight]
  | succ n ih =>
    rw [flightIntegral, ← lintegral_renewal (collisionRate_nonneg hlam w) ht n]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h := lintegral_step_const hlam w s
      (ENNReal.ofReal (poissonWeight (collisionRate lam w) (t - s) n))
      (F := fun w' => flightIntegral lam n 1 (t - s) (y + s • w) w') fun m hm => by
        rw [ih (sub_nonneg.2 hs.2.le), collisionRate_reflect hm]
    rw [h, ← ENNReal.ofReal_mul (mul_nonneg (collisionRate_nonneg hlam w) (exp_nonneg _))]

theorem tsum_flightIntegral_one (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3) :
    ∑' n, flightIntegral lam n 1 t y w = 1 := by
  have h := hasSum_poissonWeight (collisionRate lam w) t
  simp_rw [flightIntegral_one hlam ht]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (poissonWeight_nonneg (collisionRate_nonneg hlam w) ht) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

/-! ## The law of the position and velocity -/

/-- The measure `ds dm` of the durations and normals of `n` collisions. -/
noncomputable def collisionMeasure (n : ℕ) : Measure (Collisions n) :=
  Measure.pi fun _ => (volume : Measure ℝ).prod (sphereMeasure 3)

/-- The density of the collision sequences of the random flight up to the time `t`. -/
noncomputable def flightWeight (lam : ℝ) : (n : ℕ) → Collisions n → Space3 → ℝ → ℝ≥0∞
  | 0, _, w, t => ENNReal.ofReal (exp (-(collisionRate lam w * t)))
  | n + 1, p, w, t => (Ioo 0 t).indicator (fun s =>
      ENNReal.ofReal (lam * -(w ⬝ᵥ (p 0).2)) * ENNReal.ofReal (exp (-(collisionRate lam w * s)))
        * flightWeight lam n (Fin.tail p) (reflect (p 0).2 w) (t - s)) (p 0).1

theorem measurable_fin_tail {n : ℕ} : Measurable fun p : Collisions (n + 1) => Fin.tail p :=
  measurable_pi_iff.2 fun i => measurable_pi_apply i.succ

theorem measurable_pathState (n : ℕ) :
    Measurable fun q : Collisions n × Space3 × Space3 × ℝ =>
      pathState n q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  induction n with
  | zero =>
    simp only [pathState]
    fun_prop
  | succ n ih =>
    simp only [pathState]
    have h0 : Measurable fun q : Collisions (n + 1) × Space3 × Space3 × ℝ => q.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have hy : Measurable fun q : Collisions (n + 1) × Space3 × Space3 × ℝ => q.2.1 := by fun_prop
    have hw : Measurable fun q : Collisions (n + 1) × Space3 × Space3 × ℝ => q.2.2.1 := by fun_prop
    have ht : Measurable fun q : Collisions (n + 1) × Space3 × Space3 × ℝ => q.2.2.2 := by fun_prop
    refine Measurable.ite (measurableSet_lt ht h0.fst) ((hy.add (ht.smul hw)).prodMk hw) ?_
    exact ih.comp ((measurable_fin_tail.comp measurable_fst).prodMk
      ((hy.add (h0.fst.smul hw)).prodMk
        ((measurable_reflect_comp h0.snd hw).prodMk (ht.sub h0.fst))))

theorem measurable_pathState_comp {α : Type*} [MeasurableSpace α] (n : ℕ)
    {a : α → Collisions n} {b c : α → Space3} {d : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hc : Measurable c) (hd : Measurable d) :
    Measurable fun x => pathState n (a x) (b x) (c x) (d x) :=
  (measurable_pathState n).comp (ha.prodMk (hb.prodMk (hc.prodMk hd)))

theorem measurable_flightWeight (lam : ℝ) (n : ℕ) :
    Measurable fun q : Collisions n × Space3 × ℝ => flightWeight lam n q.1 q.2.1 q.2.2 := by
  induction n with
  | zero =>
    simp only [flightWeight]
    exact ((((continuous_collisionRate lam).measurable.comp (by fun_prop :
      Measurable fun q : Collisions 0 × Space3 × ℝ => q.2.1)).mul
      (by fun_prop)).neg.exp).ennreal_ofReal
  | succ n ih =>
    simp only [flightWeight, indicator_apply]
    have h0 : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have hw : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.2.1 := by fun_prop
    have ht : Measurable fun q : Collisions (n + 1) × Space3 × ℝ => q.2.2 := by fun_prop
    refine Measurable.ite ((measurableSet_lt measurable_const h0.fst).inter
      (measurableSet_lt h0.fst ht)) ?_ measurable_const
    refine Measurable.fun_mul (Measurable.fun_mul ?_ ?_) ?_
    · exact ((measurable_dotProduct_space3 hw h0.snd).neg.const_mul lam).ennreal_ofReal
    · exact ((((continuous_collisionRate lam).measurable.comp hw).mul h0.fst).neg.exp
        ).ennreal_ofReal
    · exact ih.comp ((measurable_fin_tail.comp measurable_fst).prodMk
        ((measurable_reflect_comp h0.snd hw).prodMk (ht.sub h0.fst)))

/-- Splitting off the first collision. -/
theorem lintegral_collisionMeasure_succ {n : ℕ} {F : Collisions (n + 1) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂collisionMeasure (n + 1)
      = ∫⁻ s, ∫⁻ m, ∫⁻ q, F (Fin.cons (s, m) q) ∂collisionMeasure n ∂sphereMeasure 3 := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℝ).prod (sphereMeasure 3)) 0).symm
  have hF' : Measurable fun z : (ℝ × Space3) × Collisions n =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × Space3) 0).symm z) :=
    hF.comp (MeasurableEquiv.measurable _)
  have hcons : ∀ z : (ℝ × Space3) × Collisions n,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × Space3) 0).symm z
        = Fin.cons z.1 z.2 := by
    intro z
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero']
  unfold collisionMeasure
  rw [← h.lintegral_comp hF, lintegral_prod _ hF'.aemeasurable,
    lintegral_prod _ hF'.lintegral_prod_right'.aemeasurable]
  simp only [hcons]

theorem lintegral_flightWeight (lam : ℝ) (n : ℕ) {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f)
    (t : ℝ) (y w : Space3) :
    ∫⁻ p, flightWeight lam n p w t * f (pathState n p y w t) ∂collisionMeasure n
      = flightIntegral lam n f t y w := by
  induction n generalizing t y w with
  | zero =>
    simp only [flightWeight, flightIntegral, pathState, collisionMeasure]
    rw [lintegral_const, Measure.pi_univ]
    simp
  | succ n ih =>
    have hm : Measurable fun p : Collisions (n + 1) =>
        flightWeight lam (n + 1) p w t * f (pathState (n + 1) p y w t) :=
      ((measurable_flightWeight lam (n + 1)).comp (by fun_prop : Measurable
        fun p : Collisions (n + 1) => (p, w, t))).mul (hf.comp (measurable_pathState_comp _
          measurable_id measurable_const measurable_const measurable_const))
    rw [lintegral_collisionMeasure_succ hm, flightIntegral,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs]
      refine lintegral_congr fun m => ?_
      rw [← ih (t - s) (y + s • w) (reflect m w), ← lintegral_const_mul]
      · refine lintegral_congr fun q => ?_
        simp only [flightWeight, pathState, Fin.cons_zero, Fin.tail_cons, indicator_of_mem hs,
          ite_eq_right (not_lt.2 hs.2.le), mul_assoc]
      · exact ((measurable_flightWeight lam n).comp (by fun_prop : Measurable
          fun q : Collisions n => (q, reflect m w, t - s))).mul (hf.comp
            (measurable_pathState_comp _ measurable_id measurable_const measurable_const
              measurable_const))
    · rw [indicator_of_notMem hs, ← lintegral_zero (μ := sphereMeasure 3)]
      refine lintegral_congr fun m => ?_
      rw [← lintegral_zero (μ := collisionMeasure n)]
      refine lintegral_congr fun q => ?_
      simp only [flightWeight, Fin.cons_zero, indicator_of_notMem hs, zero_mul]

/-- **The law of the random flight**: the distribution of the position and velocity at the time `t`
of the particle that starts at `y` with the velocity `w`. -/
noncomputable def flightLaw (lam t : ℝ) (y w : Space3) : Measure (Space3 × Space3) :=
  Measure.sum fun n => ((collisionMeasure n).withDensity fun p => flightWeight lam n p w t).map
    fun p => pathState n p y w t

theorem lintegral_flightLaw (lam t : ℝ) (y w : Space3) {f : Space3 × Space3 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂flightLaw lam t y w = ∑' n, flightIntegral lam n f t y w := by
  rw [flightLaw, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  have hp : Measurable fun p : Collisions n => pathState n p y w t :=
    measurable_pathState_comp _ measurable_id measurable_const measurable_const measurable_const
  have hw : Measurable fun p : Collisions n => flightWeight lam n p w t :=
    (measurable_flightWeight lam n).comp (by fun_prop : Measurable
      fun p : Collisions n => (p, w, t))
  rw [lintegral_map hf hp, lintegral_withDensity_eq_lintegral_mul _ hw
      (show Measurable fun p => f (pathState n p y w t) from hf.comp hp),
    ← lintegral_flightWeight lam n hf]
  rfl

theorem isProbabilityMeasure_flightLaw (hlam : 0 ≤ lam) (ht : 0 ≤ t) (y w : Space3) :
    IsProbabilityMeasure (flightLaw lam t y w) := by
  refine ⟨?_⟩
  rw [← lintegral_one, show (fun _ => 1 : Space3 × Space3 → ℝ≥0∞) = 1 from rfl,
    lintegral_flightLaw lam t y w measurable_one, tsum_flightIntegral_one hlam ht]

/-! ## The invariant measure -/

theorem lintegral_reflect_average {r : ℝ} (hr : 0 ≤ r) {h : Space3 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ m, ∫⁻ m', ENNReal.ofReal (-((r • m) ⬝ᵥ m')) * h (reflect m' (r • m))
        ∂sphereMeasure 3 ∂sphereMeasure 3
      = ENNReal.ofReal (π * r) * ∫⁻ m, h (r • m) ∂sphereMeasure 3 := by
  have h1 : ∀ᵐ m ∂sphereMeasure 3, ∫⁻ m', ENNReal.ofReal (-((r • m) ⬝ᵥ m'))
        * h (reflect m' (r • m)) ∂sphereMeasure 3
      = ENNReal.ofReal (r / 4) * ∫⁻ m, h (r • m) ∂sphereMeasure 3 := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    have hrad : radius (r • m) = r := by
      rw [radius_smul, abs_of_nonneg hr, radius, radiusSq_eq_dotProduct_self, hm, sqrt_one,
        mul_one]
    rw [lintegral_sphereMeasure_reflect _ hh, hrad]
  rw [lintegral_congr_ae h1, lintegral_const, sphereMeasure_three_univ, mul_right_comm,
    ← ENNReal.ofReal_mul (div_nonneg hr (by norm_num))]
  congr 2
  ring

/-- **The random flight preserves the phase space volume** `dy dm` of each speed `r`: the
expectation, averaged over all initial positions and directions, is the average of `f` times the
probability of `n` collisions. -/
theorem lintegral_flightIntegral_invariant (hlam : 0 ≤ lam) {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    {f : Space3 × Space3 → ℝ≥0∞} (hf : Measurable f) (ht : 0 ≤ t) :
    ∫⁻ y, ∫⁻ m, flightIntegral lam n f t y (r • m) ∂sphereMeasure 3
      = ENNReal.ofReal (poissonWeight (lam * π * r) t n)
        * ∫⁻ y, ∫⁻ m, f (y, r • m) ∂sphereMeasure 3 := by
  set a := lam * π * r with ha
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hlam pi_pos.le) hr
  set I := ∫⁻ y, ∫⁻ m, f (y, r • m) ∂sphereMeasure 3 with hI
  have hrate : ∀ᵐ m ∂sphereMeasure 3, collisionRate lam (r • m) = a := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    rw [collisionRate, radius_smul, abs_of_nonneg hr, radius, radiusSq_eq_dotProduct_self, hm,
      sqrt_one, mul_one]
  have hf' : Measurable fun q : Space3 × Space3 => f (q.1, r • q.2) :=
    hf.comp (by fun_prop)
  induction n generalizing t with
  | zero =>
    have h1 : ∀ y, ∫⁻ m, flightIntegral lam 0 f t y (r • m) ∂sphereMeasure 3
        = ENNReal.ofReal (poissonWeight a t 0)
          * ∫⁻ m, f (y + (t * r) • m, r • m) ∂sphereMeasure 3 := by
      intro y
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [hrate] with m hm
      simp [flightIntegral, poissonWeight, hm, smul_smul]
    have hm1 : Measurable fun q : Space3 × Space3 => f (q.1 + (t * r) • q.2, r • q.2) :=
      hf.comp (by fun_prop)
    have hI' : I = ∫⁻ m, ∫⁻ y, f (y, r • m) ∂volume ∂sphereMeasure 3 :=
      lintegral_lintegral_swap hf'.aemeasurable
    rw [lintegral_congr h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap hm1.aemeasurable, hI']
    congr 1
    exact lintegral_congr fun m => lintegral_add_right_eq_self (fun y => f (y, r • m)) _
  | succ n ih =>
    obtain ⟨F, hF⟩ : ∃ F : ℝ → Space3 → Space3 → ℝ≥0∞,
        F = fun s y w => flightIntegral lam n f (t - s) y w := ⟨_, rfl⟩
    have hFm : ∀ {α : Type} [MeasurableSpace α] (a : α → ℝ) (b c : α → Space3), Measurable a →
        Measurable b → Measurable c → Measurable fun x => F (a x) (b x) (c x) := by
      intro α _ a b c ha hb hc
      simp only [hF]
      exact measurable_flightIntegral_comp lam n hf (measurable_const.sub ha) hb hc
    -- the integrand as a function of all variables
    obtain ⟨G, hG⟩ : ∃ G : ℝ × Space3 × Space3 → ℝ≥0∞, G = fun q =>
        ∫⁻ m', ENNReal.ofReal (-((r • q.2.2) ⬝ᵥ m'))
          * F q.1 (q.2.1 + q.1 • r • q.2.2) (reflect m' (r • q.2.2)) ∂sphereMeasure 3 := ⟨_, rfl⟩
    have hjoint : Measurable fun z : (ℝ × Space3 × Space3) × Space3 =>
        ENNReal.ofReal (-((r • z.1.2.2) ⬝ᵥ z.2))
          * F z.1.1 (z.1.2.1 + z.1.1 • r • z.1.2.2) (reflect z.2 (r • z.1.2.2)) := by
      have hw : Measurable fun z : (ℝ × Space3 × Space3) × Space3 => r • z.1.2.2 := by fun_prop
      refine ((measurable_dotProduct_space3 hw measurable_snd).neg.ennreal_ofReal).mul ?_
      exact hFm _ _ _ (by fun_prop) (by fun_prop) (measurable_reflect_comp measurable_snd hw)
    have hGm : Measurable G := by
      rw [hG]
      exact hjoint.lintegral_prod_right'
    have h1 : ∀ y, ∫⁻ m, flightIntegral lam (n + 1) f t y (r • m) ∂sphereMeasure 3
        = ∫⁻ s in Ioo 0 t, ENNReal.ofReal lam * ENNReal.ofReal (exp (-(a * s)))
          * ∫⁻ m, G (s, y, m) ∂sphereMeasure 3 := by
      intro y
      have h2 : ∫⁻ m, flightIntegral lam (n + 1) f t y (r • m) ∂sphereMeasure 3
          = ∫⁻ m, ∫⁻ s in Ioo 0 t, ENNReal.ofReal lam * ENNReal.ofReal (exp (-(a * s)))
            * G (s, y, m) ∂volume ∂sphereMeasure 3 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrate] with m hm
        rw [flightIntegral]
        refine lintegral_congr fun s => ?_
        simp only [hm, hG]
        rw [← lintegral_const_mul]
        · refine lintegral_congr fun m' => ?_
          simp only [hF, ENNReal.ofReal_mul hlam]
          ring
        · exact ((measurable_dotProduct_space3 measurable_const
            measurable_id).neg.ennreal_ofReal).fun_mul (hFm _ _ _ measurable_const
              measurable_const (measurable_reflect_comp measurable_id measurable_const))
      have hsm : Measurable fun q : Space3 × ℝ => ENNReal.ofReal lam
          * ENNReal.ofReal (exp (-(a * q.2))) * G (q.2, y, q.1) :=
        (by fun_prop : Measurable fun q : Space3 × ℝ => ENNReal.ofReal lam
          * ENNReal.ofReal (exp (-(a * q.2)))).mul (hGm.comp (by fun_prop))
      rw [h2, lintegral_lintegral_swap hsm.aemeasurable]
      refine lintegral_congr fun s => ?_
      rw [lintegral_const_mul]
      exact hGm.comp (by fun_prop : Measurable fun m : Space3 => (s, y, m))
    have h3 : ∀ s ∈ Ioo 0 t, ∫⁻ y, ∫⁻ m, G (s, y, m) ∂sphereMeasure 3
        = ENNReal.ofReal (π * r) * (ENNReal.ofReal (poissonWeight a (t - s) n) * I) := by
      intro s hs
      have hshift : ∫⁻ y, ∫⁻ m, G (s, y, m) ∂sphereMeasure 3
          = ∫⁻ m, ∫⁻ y, ∫⁻ m', ENNReal.ofReal (-((r • m) ⬝ᵥ m'))
            * F s y (reflect m' (r • m)) ∂sphereMeasure 3 ∂volume ∂sphereMeasure 3 := by
        have hsm : Measurable fun q : Space3 × Space3 => G (s, q.1, q.2) :=
          hGm.comp (by fun_prop)
        rw [lintegral_lintegral_swap hsm.aemeasurable]
        refine lintegral_congr fun m => ?_
        simp only [hG]
        exact lintegral_add_right_eq_self (fun y => ∫⁻ m', ENNReal.ofReal (-((r • m) ⬝ᵥ m'))
          * F s y (reflect m' (r • m)) ∂sphereMeasure 3) (s • r • m)
      have hj : Measurable fun z : (Space3 × Space3) × Space3 =>
          ENNReal.ofReal (-((r • z.1.1) ⬝ᵥ z.2)) * F s z.1.2 (reflect z.2 (r • z.1.1)) := by
        have hw : Measurable fun z : (Space3 × Space3) × Space3 => r • z.1.1 := by fun_prop
        refine ((measurable_dotProduct_space3 hw measurable_snd).neg.ennreal_ofReal).mul ?_
        exact hFm _ _ _ measurable_const (by fun_prop) (measurable_reflect_comp measurable_snd hw)
      have hj1 : Measurable fun q : Space3 × Space3 => ∫⁻ m', ENNReal.ofReal (-((r • q.1) ⬝ᵥ m'))
          * F s q.2 (reflect m' (r • q.1)) ∂sphereMeasure 3 := hj.lintegral_prod_right'
      rw [hshift, lintegral_lintegral_swap hj1.aemeasurable]
      have h4 : ∀ y, ∫⁻ m, ∫⁻ m', ENNReal.ofReal (-((r • m) ⬝ᵥ m'))
            * F s y (reflect m' (r • m)) ∂sphereMeasure 3 ∂sphereMeasure 3
          = ENNReal.ofReal (π * r) * ∫⁻ m, F s y (r • m) ∂sphereMeasure 3 := fun y =>
        lintegral_reflect_average hr (h := F s y)
          (hFm _ _ _ measurable_const measurable_const measurable_id)
      rw [lintegral_congr h4, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [hF]
      rw [ih (sub_nonneg.2 hs.2.le)]
    have h5 : Measurable fun q : Space3 × ℝ => ENNReal.ofReal lam
        * ENNReal.ofReal (exp (-(a * q.2))) * ∫⁻ m, G (q.2, q.1, m) ∂sphereMeasure 3 := by
      refine (by fun_prop : Measurable fun q : Space3 × ℝ => ENNReal.ofReal lam
        * ENNReal.ofReal (exp (-(a * q.2)))).mul ?_
      exact (hGm.comp (by fun_prop : Measurable fun z : (Space3 × ℝ) × Space3 =>
        (z.1.2, z.1.1, z.2))).lintegral_prod_right'
    rw [lintegral_congr h1, lintegral_lintegral_swap h5.aemeasurable,
      ← lintegral_renewal ha0 ht n, ← lintegral_mul_const]
    swap
    · unfold poissonWeight
      fun_prop
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have h6 : Measurable fun y => ∫⁻ m, G (s, y, m) ∂sphereMeasure 3 :=
      (hGm.comp (by fun_prop : Measurable fun z : Space3 × Space3 =>
        (s, z.1, z.2))).lintegral_prod_right'
    have h7 : ENNReal.ofReal (a * exp (-(a * s)) * poissonWeight a (t - s) n)
        = ENNReal.ofReal lam * ENNReal.ofReal (exp (-(a * s))) * ENNReal.ofReal (π * r)
          * ENNReal.ofReal (poissonWeight a (t - s) n) := by
      rw [← ENNReal.ofReal_mul hlam, ← ENNReal.ofReal_mul (mul_nonneg hlam (exp_nonneg _)),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hlam (exp_nonneg _))
          (mul_nonneg pi_pos.le hr)), ha]
      congr 1
      ring
    rw [lintegral_const_mul _ h6, h3 s hs, h7]
    ring

end PhysicsMath.StatisticalMechanics.LorentzGas
