module

public import Mathlib.MeasureTheory.Constructions.Pi
public import PhysicsMath.Mathematics.SphereBilliardMeasure
public import PhysicsMath.StatisticalMechanics.HardSpheres.Trajectory

/-!
# The measure of the configurations in contact

The configurations in which the spheres `i` and `j` touch are parametrized by the unit vector
`ω` with `x_i = x_j + εω`, the velocity `v_i`, and the states of the other spheres. The measure

`ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k`

is the flux of free flight into contact: integrating over the initial states from which the two
spheres would meet within the time `δ` in free flight gives exactly `δ` times the integral over
this measure.

## Physical assumptions
None are used here: this is geometry of free flight. `CollisionRate.lean` shows that the measure
gives the rate of collisions of the motion.

## Main definitions
- `contactMeasure ε i j`: the measure above, on the configurations without overlap

## Main results
- `lintegral_contactMeasureAll`: the measure as an integral over the parameters
- `lintegral_freeHit`: the flux of free flight

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε δ : ℝ} {i j k : Fin N} {z : State N}

/-! ## Splitting off one sphere -/

/-- The states of all spheres but `i`. -/
abbrev Others (i : Fin N) := {k : Fin N // k ≠ i} → Particle

/-- The state in which the sphere `i` has the state `a` and the others the states `q`. -/
def joinState (i : Fin N) (a : Particle) (q : Others i) : State N :=
  fun k => if h : k = i then a else q ⟨k, h⟩

@[simp]
theorem joinState_self (i : Fin N) (a : Particle) (q : Others i) : joinState i a q i = a :=
  dite_eq_left_of_eq_true (eq_true rfl)

theorem joinState_of_ne (a : Particle) (q : Others i) (h : k ≠ i) :
    joinState i a q k = q ⟨k, h⟩ :=
  dite_eq_right_of_eq_false (eq_false h)

theorem joinState_eta (i : Fin N) (z : State N) : joinState i (z i) (fun k => z k) = z := by
  funext k
  by_cases h : k = i
  · subst h
    simp
  · rw [joinState_of_ne _ _ h]

theorem measurable_joinState (i : Fin N) :
    Measurable fun p : Particle × Others i => joinState i p.1 p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : k = i
  · subst h
    simp only [joinState_self]
    exact measurable_fst
  · simp only [joinState_of_ne _ _ h]
    exact (measurable_pi_apply (X := fun _ : {k : Fin N // k ≠ i} => Particle) ⟨k, h⟩).comp
      measurable_snd

/-- Splitting off the sphere `i` preserves the phase space volume. -/
theorem measurePreserving_joinState (i : Fin N) :
    MeasurePreserving (fun p : Particle × Others i => joinState i p.1 p.2) volume volume := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => Particle) (fun k => k = i)
  have h2 := volume_preserving_funUnique {k : Fin N // k = i} Particle
  have h3 : MeasurePreserving
      (Prod.map (MeasurableEquiv.funUnique {k : Fin N // k = i} Particle) id)
      (volume : Measure (({k : Fin N // k = i} → Particle) × Others i))
      (volume : Measure (Particle × Others i)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact h2.prod (MeasurePreserving.id _)
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Particle) (fun k => k = i)
    with he
  set f := MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {k : Fin N // k = i} Particle)
    (MeasurableEquiv.refl (Others i)) with hf
  have h1' : MeasurePreserving e volume
      (volume : Measure (({k : Fin N // k = i} → Particle) × Others i)) := by
    convert h1 using 6
  have h4 : MeasurePreserving (e.trans f) volume volume := h3.comp h1'
  have h5 := h4.symm (e.trans f)
  have e5 : (fun p : Particle × Others i => joinState i p.1 p.2) = (e.trans f).symm := by
    funext p
    refine ((e.trans f).symm_apply_eq.2 ?_).symm
    refine Prod.ext ?_ (funext fun k => ?_)
    · change p.1 = joinState i p.1 p.2 ((default : {k : Fin N // k = i}) : Fin N)
      rw [(default : {k : Fin N // k = i}).2, joinState_self]
    · change p.2 k = joinState i p.1 p.2 k
      rw [joinState_of_ne _ _ k.2]
  rw [e5]
  exact h5

/-! ## Configurations in contact -/

/-- The configuration in which the sphere `i` has the velocity `u` and touches the sphere `j` at
`x_i = x_j + ε n`. -/
def contactState (ε : ℝ) (i j : Fin N) (hij : j ≠ i) (q : Others i) (u n : Space3) : State N :=
  joinState i ((q ⟨j, hij⟩).1 + ε • n, u) q

/-- The parameters of the configurations in contact: the other spheres, the velocity of the
sphere `i` and the unit vector. -/
abbrev ContactParam (i : Fin N) := (Others i × Space3) × Space3

/-- The measure `∏_{k ≠ i} dx_k dv_k dv_i dω`. -/
noncomputable def paramMeasure (i : Fin N) : Measure (ContactParam i) :=
  ((volume : Measure (Others i)).prod (volume : Measure Space3)).prod (sphereMeasure 3)

/-- The rate `ε² ((v_i - v_j)·ω)₋` at which the two spheres meet. -/
noncomputable def contactWeight (ε : ℝ) (i j : Fin N) (hij : j ≠ i) (p : ContactParam i) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ 2 * -((p.1.2 - (p.1.1 ⟨j, hij⟩).2) ⬝ᵥ p.2))

theorem measurable_contactState (ε : ℝ) (i j : Fin N) (hij : j ≠ i) :
    Measurable fun p : ContactParam i => contactState ε i j hij p.1.1 p.1.2 p.2 := by
  have hq : Measurable fun p : ContactParam i => p.1.1 ⟨j, hij⟩ :=
    (measurable_pi_apply (X := fun _ : {k : Fin N // k ≠ i} => Particle) ⟨j, hij⟩).comp
      (measurable_fst.comp measurable_fst)
  refine (measurable_joinState i).comp (Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_)
  · exact (measurable_fst.comp hq).add (measurable_snd.const_smul ε)
  · exact measurable_snd.comp measurable_fst
  · exact measurable_fst.comp measurable_fst

theorem measurable_contactWeight (ε : ℝ) (i j : Fin N) (hij : j ≠ i) :
    Measurable (contactWeight ε i j hij) := by
  have hq : Measurable fun p : ContactParam i => p.1.1 ⟨j, hij⟩ :=
    (measurable_pi_apply (X := fun _ : {k : Fin N // k ≠ i} => Particle) ⟨j, hij⟩).comp
      (measurable_fst.comp measurable_fst)
  have hdot : Continuous fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  have h : Measurable fun p : ContactParam i =>
      (p.1.2 - (p.1.1 ⟨j, hij⟩).2) ⬝ᵥ p.2 :=
    hdot.measurable.comp (((measurable_snd.comp measurable_fst).sub
      (measurable_snd.comp hq)).prodMk measurable_snd)
  exact (h.neg.const_mul _).ennreal_ofReal

open Classical in
/-- The flux into contact, on all configurations in which `i` and `j` touch. -/
noncomputable def contactMeasureAll (ε : ℝ) (i j : Fin N) : Measure (State N) :=
  if hij : j ≠ i then
    ((paramMeasure i).withDensity (contactWeight ε i j hij)).map
      fun p => contactState ε i j hij p.1.1 p.1.2 p.2
  else 0

/-- **The measure of the configurations in contact**:
`ε² ((v_i - v_j)·ω)₋ dω dv_i dv_j dx_j ∏_{k ≠ i, j} dx_k dv_k` with `x_i = x_j + εω`, over the
configurations without overlap. -/
noncomputable def contactMeasure (ε : ℝ) (i j : Fin N) : Measure (State N) :=
  (contactMeasureAll ε i j).restrict (phaseSpace ε N)

instance (ε : ℝ) (i j : Fin N) : SFinite (contactMeasureAll ε i j) := by
  have h1 : SFinite ((volume : Measure (Others i)).prod (volume : Measure Space3)) := by
    apply Measure.prod.instSFinite
  have h2 : SFinite (paramMeasure i) := by
    unfold paramMeasure
    apply Measure.prod.instSFinite
  unfold contactMeasureAll
  split
  · infer_instance
  · infer_instance

instance (ε : ℝ) (i j : Fin N) : SFinite (contactMeasure ε i j) := by
  unfold contactMeasure
  infer_instance

/-- The integral against the flux as an integral over the parameters. -/
theorem lintegral_contactMeasureAll (hij : j ≠ i) {g : State N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂contactMeasureAll ε i j
      = ∫⁻ p, contactWeight ε i j hij p * g (contactState ε i j hij p.1.1 p.1.2 p.2)
          ∂paramMeasure i := by
  rw [contactMeasureAll, dite_eq_left_of_eq_true (eq_true hij),
    lintegral_map hg (measurable_contactState ε i j hij),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_contactWeight ε i j hij)
      (g := fun p => g (contactState ε i j hij p.1.1 p.1.2 p.2))
      (hg.comp (measurable_contactState ε i j hij))]
  rfl

/-! ## The flux of free flight -/

/-- The free flight from `z` brings the spheres `i` and `j` into contact, without grazing. -/
def MeetsFreely (ε δ : ℝ) (i j : Fin N) (z : State N) : Prop :=
  (z i).1 - (z j).1 ∈ shadow ε ((z i).2 - (z j).2)
    ∧ hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) ≤ δ

open Classical in
/-- The value of `g` at the configuration in which the free flight from `z` brings `i` and `j`
into contact, if that happens within the time `δ`. -/
noncomputable def freeHit (ε δ : ℝ) (i j : Fin N) (g : State N → ℝ≥0∞) (z : State N) : ℝ≥0∞ :=
  if MeetsFreely ε δ i j z then
    g (freeFlight (hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) z) else 0

/-- The time at which the free flight from `z` brings `i` and `j` into contact. -/
private theorem measurable_hitTime_pair (ε : ℝ) (i j : Fin N) :
    Measurable fun z : State N => hitTime ε ((z i).1 - (z j).1) ((z i).2 - (z j).2) := by
  have h : ∀ k : Fin N, Measurable fun z : State N => z k := fun k => measurable_pi_apply k
  exact (measurable_hitTime ε).comp (Measurable.prodMk
    ((measurable_fst.comp (h i)).sub (measurable_fst.comp (h j)))
    ((measurable_snd.comp (h i)).sub (measurable_snd.comp (h j))))

theorem measurableSet_meetsFreely (ε δ : ℝ) (i j : Fin N) :
    MeasurableSet {z : State N | MeetsFreely ε δ i j z} := by
  have h : ∀ k : Fin N, Measurable fun z : State N => z k := fun k => measurable_pi_apply k
  have hr : Measurable fun z : State N => (z i).1 - (z j).1 :=
    (measurable_fst.comp (h i)).sub (measurable_fst.comp (h j))
  have hu : Measurable fun z : State N => (z i).2 - (z j).2 :=
    (measurable_snd.comp (h i)).sub (measurable_snd.comp (h j))
  have hdot : Continuous fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2 := by
    unfold dotProduct
    fun_prop
  have hS : MeasurableSet {p : Space3 × Space3 | p.1 ∈ shadow ε p.2} := by
    have h1 : Measurable fun p : Space3 × Space3 => p.1 ⬝ᵥ p.1 :=
      hdot.measurable.comp (measurable_fst.prodMk measurable_fst)
    have h2 : Measurable fun p : Space3 × Space3 => p.2 ⬝ᵥ p.2 :=
      hdot.measurable.comp (measurable_snd.prodMk measurable_snd)
    have h3 : Measurable fun p : Space3 × Space3 => p.1 ⬝ᵥ p.2 := hdot.measurable
    exact (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h3
      measurable_const).inter (measurableSet_lt (h2.mul (h1.sub_const _)) (h3.pow_const 2)))
  exact ((hr.prodMk hu) hS).inter
    (measurableSet_le (measurable_hitTime_pair ε i j) measurable_const)

theorem measurable_freeHit (ε δ : ℝ) (i j : Fin N) {g : State N → ℝ≥0∞} (hg : Measurable g) :
    Measurable (freeHit ε δ i j g) := by
  classical
  refine Measurable.ite (measurableSet_meetsFreely ε δ i j) ?_ measurable_const
  exact hg.comp (measurable_freeFlight.comp
    ((measurable_hitTime_pair ε i j).prodMk measurable_id))

/-- The ray from `ε n - s u` with the velocity `u`, `u·n < 0`, reaches the sphere at the time
`s`. -/
theorem hitTime_smul_sub_smul {n u : Space3} {s : ℝ} (hn : n ⬝ᵥ n = 1) (hu : u ⬝ᵥ n < 0)
    (hε : 0 < ε) : hitTime ε (ε • n - s • u) u = s := by
  have ha : 0 < u ⬝ᵥ u := by
    refine (dotProduct_self_nonneg_three u).lt_of_ne fun h => ?_
    rw [dotProduct_self_eq_zero_three.1 h.symm, zero_dotProduct] at hu
    exact lt_irrefl _ hu
  have h1 : (ε • n - s • u) ⬝ᵥ u = ε * (u ⬝ᵥ n) - s * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm n u]
  have h2 : (ε • n - s • u) ⬝ᵥ (ε • n - s • u)
      = ε ^ 2 - 2 * s * ε * (u ⬝ᵥ n) + s ^ 2 * (u ⬝ᵥ u) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hn,
      dotProduct_comm n u]
    ring
  have h3 : (ε * (u ⬝ᵥ n) - s * (u ⬝ᵥ u)) ^ 2
        - (u ⬝ᵥ u) * (ε ^ 2 - 2 * s * ε * (u ⬝ᵥ n) + s ^ 2 * (u ⬝ᵥ u) - ε ^ 2)
      = (-(ε * (u ⬝ᵥ n))) ^ 2 := by ring
  have h4 : 0 ≤ -(ε * (u ⬝ᵥ n)) := neg_nonneg.2 (mul_neg_of_pos_of_neg hε hu).le
  rw [hitTime, h1, h2, h3, Real.sqrt_sq h4]
  rw [div_eq_iff ha.ne']
  ring

/-- **The flux of free flight**: the initial configurations from which `i` and `j` meet within the
time `δ` fill `δ` times the measure of the configurations in contact. -/
theorem lintegral_freeHit (hε : 0 < ε) (hij : j ≠ i) {g : State N → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, freeHit ε δ i j g z = ENNReal.ofReal δ * ∫⁻ y, g y ∂contactMeasureAll ε i j := by
  classical
  have hmeas := measurable_freeHit ε δ i j hg
  -- the weighted integrand
  obtain ⟨W, hW⟩ : ∃ W : Others i → Space3 → Space3 → ℝ≥0∞, W = fun q u n =>
      contactWeight ε i j hij ((q, u), n) * g (contactState ε i j hij q u n) := ⟨_, rfl⟩
  have hWm : Measurable fun p : ContactParam i => W p.1.1 p.1.2 p.2 := by
    rw [hW]
    exact (measurable_contactWeight ε i j hij).mul (hg.comp (measurable_contactState ε i j hij))
  set Φ : Others i → ℝ≥0∞ := fun q => ∫⁻ u, ∫⁻ n, W q u n ∂sphereMeasure 3 with hΦ
  have hWn : Measurable fun p : Others i × Space3 => ∫⁻ n, W p.1 p.2 n ∂sphereMeasure 3 :=
    hWm.lintegral_prod_right'
  have hΦm : Measurable Φ := hWn.lintegral_prod_right'
  have hRHS : ∫⁻ y, g y ∂contactMeasureAll ε i j = ∫⁻ q, Φ q := by
    rw [lintegral_contactMeasureAll hij hg, paramMeasure,
      lintegral_prod _ (hW ▸ hWm).aemeasurable, lintegral_prod _ (hW ▸ hWn).aemeasurable]
    simp only [hΦ, hW]
  -- free flight of the other spheres
  have hdrift : ∀ s : ℝ, MeasurePreserving (fun q : Others i => fun k => drift s (q k))
      volume volume := fun s => by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ => (volume : Measure Particle))
      (fun _ => (volume : Measure Particle)) fun _ => measurePreserving_drift s
  have hdm : Measurable fun p : ℝ × Others i => fun k => drift p.1 (p.2 k) := by
    refine Continuous.measurable ?_
    unfold drift
    fun_prop
  -- for fixed other spheres and a fixed velocity: the change of variables of one collision
  have hinner : ∀ (q : Others i) (u : Space3),
      ∫⁻ x, freeHit ε δ i j g (joinState i (x, u) q)
        = ∫⁻ s in Ioc (0 : ℝ) δ, ∫⁻ n, W (fun k => drift s (q k)) u n ∂sphereMeasure 3 := by
    intro q u
    set c : Space3 := (q ⟨j, hij⟩).1 with hc
    set w : Space3 := u - (q ⟨j, hij⟩).2 with hw
    set F : Space3 → ℝ≥0∞ := fun r => freeHit ε δ i j g (joinState i (c + r, u) q) with hF
    have hFm : Measurable F := by
      have h : Measurable fun r : Space3 => ((c + r, u), q) :=
        ((measurable_const_add c).prodMk measurable_const).prodMk measurable_const
      exact Measurable.comp (g := freeHit ε δ i j g) (f := fun r => joinState i (c + r, u) q)
        hmeas (Measurable.comp (g := fun p : Particle × Others i => joinState i p.1 p.2)
          (f := fun r : Space3 => ((c + r, u), q)) (measurable_joinState i) h)
    have hrel : ∀ r : Space3, (joinState i (c + r, u) q i).1 - (joinState i (c + r, u) q j).1 = r
        ∧ (joinState i (c + r, u) q i).2 - (joinState i (c + r, u) q j).2 = w := by
      intro r
      rw [joinState_self, joinState_of_ne _ _ hij, ← hc, ← hw]
      exact ⟨add_sub_cancel_left c r, rfl⟩
    have hF0 : ∫⁻ r, F r = ∫⁻ r in shadow ε w, F r := by
      refine (setLIntegral_eq_of_support_subset fun r hr => ?_).symm
      by_contra h
      refine hr (ite_eq_right fun hm => h ?_)
      have := hm.1
      rwa [(hrel r).1, (hrel r).2] at this
    have htr : ∫⁻ x, freeHit ε δ i j g (joinState i (x, u) q) = ∫⁻ r, F r :=
      (lintegral_add_left_eq_self (fun x => freeHit ε δ i j g (joinState i (x, u) q)) c).symm
    rw [htr, hF0, lintegral_shadow hε w hFm, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ)
    swap
    · rw [indicator_of_notMem hs, indicator_of_notMem (show s ∉ Ioc (0 : ℝ) δ from fun h => hs h.1)]
    rw [indicator_of_mem hs]
    have hs0 : 0 < s := hs
    have hterm : ∀ᵐ n ∂sphereMeasure 3,
        ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n)) * F (ε • n - s • w)
          = if s ≤ δ then W (fun k => drift s (q k)) u n else 0 := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      have hweight : contactWeight ε i j hij ((fun k => drift s (q k), u), n)
          = ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n)) := rfl
      by_cases h : w ⬝ᵥ n < 0
      swap
      · have h0 : ENNReal.ofReal (ε ^ 2 * -(w ⬝ᵥ n)) = 0 := ENNReal.ofReal_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (neg_nonpos.2 (not_lt.1 h)))
        simp only [hW, hweight, h0, zero_mul, ite_self]
      have hmem := smul_sub_mem_shadow hε hn h hs0
      have hτ := hitTime_smul_sub_smul (s := s) hn h hε
      have hhit : MeetsFreely ε δ i j (joinState i (c + (ε • n - s • w), u) q) ↔ s ≤ δ := by
        unfold MeetsFreely
        rw [(hrel _).1, (hrel _).2, hτ]
        exact and_iff_right hmem
      have hstate : freeFlight s (joinState i (c + (ε • n - s • w), u) q)
          = contactState ε i j hij (fun k => drift s (q k)) u n := by
        funext k
        by_cases hk : k = i
        · subst hk
          rw [freeFlight, contactState, joinState_self, joinState_self]
          refine Prod.ext ?_ rfl
          change c + (ε • n - s • w) + s • u = (c + s • (q ⟨j, hij⟩).2) + ε • n
          rw [hw]
          module
        · rw [freeFlight, contactState, joinState_of_ne _ _ hk, joinState_of_ne _ _ hk]
      split
      · rename_i hsd
        simp only [hF, freeHit, ite_eq_left (hhit.2 hsd), (hrel _).1, (hrel _).2, hτ, hstate, hW,
          hweight]
      · rename_i hsd
        simp only [hF, freeHit, ite_eq_right (mt hhit.1 hsd), mul_zero]
    rw [lintegral_congr_ae hterm]
    by_cases hsd : s ≤ δ
    · rw [indicator_of_mem (show s ∈ Ioc 0 δ from ⟨hs0, hsd⟩)]
      simp only [ite_eq_left hsd]
    · rw [indicator_of_notMem (show s ∉ Ioc (0 : ℝ) δ from fun h => hsd h.2)]
      simp only [ite_eq_right hsd, lintegral_zero]
  -- joint measurability in the time, the other spheres and the velocity
  have hH : Measurable fun p : (ℝ × Others i) × Space3 =>
      ∫⁻ n, W (fun k => drift p.1.1 (p.1.2 k)) p.2 n ∂sphereMeasure 3 := by
    have : Measurable fun p : ((ℝ × Others i) × Space3) × Space3 =>
        W (fun k => drift p.1.1.1 (p.1.1.2 k)) p.1.2 p.2 :=
      Measurable.comp (g := fun p : ContactParam i => W p.1.1 p.1.2 p.2)
        (f := fun p : ((ℝ × Others i) × Space3) × Space3 =>
          (((fun k => drift p.1.1.1 (p.1.1.2 k)), p.1.2), p.2)) hWm
        (((Measurable.comp (g := fun p : ℝ × Others i => fun k => drift p.1 (p.2 k)) hdm
          (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    exact this.lintegral_prod_right'
  have houter : ∀ q : Others i, ∫⁻ a, freeHit ε δ i j g (joinState i a q)
      = ∫⁻ s in Ioc (0 : ℝ) δ, Φ (fun k => drift s (q k)) := by
    intro q
    have hm : Measurable fun a : Particle => freeHit ε δ i j g (joinState i a q) :=
      hmeas.comp ((measurable_joinState i).comp (measurable_id.prodMk measurable_const))
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable,
      lintegral_congr fun u => hinner q u]
    have hsw : Measurable fun p : Space3 × ℝ =>
        ∫⁻ n, W (fun k => drift p.2 (q k)) p.1 n ∂sphereMeasure 3 :=
      hH.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
    exact lintegral_lintegral_swap hsw.aemeasurable
  have hjm : Measurable fun p : Particle × Others i =>
      freeHit ε δ i j g (joinState i p.1 p.2) := hmeas.comp (measurable_joinState i)
  have hsplit : ∫⁻ z, freeHit ε δ i j g z = ∫⁻ q, ∫⁻ a, freeHit ε δ i j g (joinState i a q) := by
    rw [← (measurePreserving_joinState i).lintegral_comp hmeas, Measure.volume_eq_prod,
      lintegral_prod_symm _ hjm.aemeasurable]
  have hΦd : Measurable fun p : Others i × ℝ => Φ (fun k => drift p.2 (p.1 k)) :=
    hΦm.comp (hdm.comp (measurable_snd.prodMk measurable_fst))
  rw [hsplit, lintegral_congr houter, lintegral_lintegral_swap hΦd.aemeasurable, hRHS]
  have hconst : ∀ s : ℝ, ∫⁻ q : Others i, Φ (fun k => drift s (q k)) = ∫⁻ q, Φ q := fun s =>
    (hdrift s).lintegral_comp hΦm
  rw [lintegral_congr hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

end PhysicsMath.StatisticalMechanics.HardSpheres
