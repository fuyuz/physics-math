module

public import PhysicsMath.Mathematics.SphereBilliardMeasure
public import PhysicsMath.StatisticalMechanics.HardSpheres.Motion

/-!
# Two spheres

The centre of mass of two equal spheres moves freely, and the relative position `x₁ - x₂` moves
like a point outside a fixed ball of radius `ε` (`Mathematics/SphereBilliard.lean`). This gives an
explicit motion `pairState` of the pair, which preserves `dx₁ dv₁ dx₂ dv₂`.

## Physical assumptions
None are used here: the formulas define a motion, and `MatchedFlow.lean` shows that it satisfies
the postulates of `Postulates.lean`.

## Main definitions
- `Particle`: position and velocity of one sphere
- `drift t p`: free flight
- `pairState ε t p q`: the state at the time `t` of the sphere that starts in the state `p` and
  meets the sphere that starts in the state `q`

## Main results
- `pairState_jump`: the velocities change only in contact, by opposite amounts along the line of
  the centres
- `measurePreserving_pair`: the motion of the pair preserves the phase space volume

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

/-- The state of one sphere: its position and its velocity. -/
abbrev Particle := Space3 × Space3

variable {ε t : ℝ} {p q : Particle}

/-- **Free flight** during the time `t`. -/
def drift (t : ℝ) (p : Particle) : Particle :=
  (p.1 + t • p.2, p.2)

/-- The state at the time `t` of the sphere that starts in the state `p`, if the only other sphere
starts in the state `q`: half the sum is the free flight of the centre of mass, half the
difference the billiard of the relative position. -/
noncomputable def pairState (ε t : ℝ) (p q : Particle) : Particle :=
  (1 / 2 : ℝ) • (drift t (p + q) + billiard ε t (p - q))

/-- The velocity with which that sphere arrives at the time `t`. -/
noncomputable def pairIn (ε t : ℝ) (p q : Particle) : Space3 :=
  (1 / 2 : ℝ) • (p.2 + q.2 + billiardIn ε t (p - q))

theorem pairState_swap (ε t : ℝ) (p q : Particle) :
    pairState ε t q p = (1 / 2 : ℝ) • (drift t (p + q) - billiard ε t (p - q)) := by
  rw [pairState, add_comm q p, ← neg_sub p q, billiard_neg, ← sub_eq_add_neg]

theorem pairIn_swap (ε t : ℝ) (p q : Particle) :
    pairIn ε t q p = (1 / 2 : ℝ) • (p.2 + q.2 - billiardIn ε t (p - q)) := by
  rw [pairIn, add_comm q.2, ← neg_sub p q, billiardIn_neg, ← sub_eq_add_neg]

theorem pairState_sub (ε t : ℝ) (p q : Particle) :
    pairState ε t p q - pairState ε t q p = billiard ε t (p - q) := by
  rw [pairState_swap ε t p q, pairState]
  module

theorem pairState_fst_sub (ε t : ℝ) (p q : Particle) :
    (pairState ε t p q).1 - (pairState ε t q p).1 = (billiard ε t (p - q)).1 :=
  congrArg Prod.fst (pairState_sub ε t p q)

theorem pairState_snd_sub (ε t : ℝ) (p q : Particle) :
    (pairState ε t p q).2 - (pairState ε t q p).2 = (billiard ε t (p - q)).2 :=
  congrArg Prod.snd (pairState_sub ε t p q)

theorem pairState_snd_add (ε t : ℝ) (p q : Particle) :
    (pairState ε t p q).2 + (pairState ε t q p).2 = p.2 + q.2 := by
  rw [pairState_swap ε t p q, pairState]
  simp only [drift, Prod.smul_snd, Prod.snd_add, Prod.snd_sub]
  module

theorem pairIn_add (ε t : ℝ) (p q : Particle) : pairIn ε t p q + pairIn ε t q p = p.2 + q.2 := by
  rw [pairIn_swap ε t p q, pairIn]
  module

theorem pairState_zero (hA : Admissible ε (p - q)) : pairState ε 0 p q = p := by
  rw [pairState, billiard_zero hA]
  have : drift 0 (p + q) = p + q := Prod.ext (by simp [drift]) rfl
  rw [this]
  module

theorem continuous_pairState_fst (ε : ℝ) (p q : Particle) :
    Continuous fun t => (pairState ε t p q).1 := by
  have h := continuous_billiard_fst ε (p - q)
  simp only [pairState, drift, Prod.smul_fst, Prod.fst_add]
  fun_prop

theorem pairState_after (ε t : ℝ) (p q : Particle) :
    ∀ᶠ s in 𝓝[≥] t, (pairState ε s p q).2 = (pairState ε t p q).2
      ∧ (pairState ε s p q).1 = (pairState ε t p q).1 + (s - t) • (pairState ε t p q).2 := by
  refine (billiard_after ε t (p - q)).mono fun s hs => ?_
  simp only [pairState, drift, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, hs.1,
    hs.2, true_and]
  module

theorem pairState_before (ε t : ℝ) (p q : Particle) :
    ∀ᶠ s in 𝓝[<] t, (pairState ε s p q).2 = pairIn ε t p q
      ∧ (pairState ε s p q).1 = (pairState ε t p q).1 + (s - t) • pairIn ε t p q := by
  refine (billiard_before ε t (p - q)).mono fun s hs => ?_
  simp only [pairState, pairIn, drift, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    hs.1, hs.2, true_and]
  module

private theorem radiusSq_half_add_half_sub (a b : Space3) :
    radiusSq ((1 / 2 : ℝ) • (a + b)) + radiusSq ((1 / 2 : ℝ) • (a - b))
      = (radiusSq a + radiusSq b) / 2 := by
  simp only [radiusSq_eq_dotProduct_self, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul, dotProduct_comm b a]
  ring

/-- **Conservation of the kinetic energy of the pair.** -/
theorem pairState_energy (hε : ε ≠ 0) (t : ℝ) (p q : Particle) :
    radiusSq (pairState ε t p q).2 + radiusSq (pairState ε t q p).2
      = radiusSq p.2 + radiusSq q.2 := by
  have h : radiusSq (billiard ε t (p - q)).2 = radiusSq (p.2 - q.2) := by
    simp only [radiusSq_eq_dotProduct_self]
    exact billiard_speed hε t (p - q)
  have h' := radiusSq_half_add_half_sub (p.2 + q.2) (p.2 - q.2)
  have e1 : (pairState ε t p q).2 = (1 / 2 : ℝ) • (p.2 + q.2 + (billiard ε t (p - q)).2) := rfl
  have e2 : (pairState ε t q p).2 = (1 / 2 : ℝ) • (p.2 + q.2 - (billiard ε t (p - q)).2) := by
    rw [pairState_swap ε t p q]
    rfl
  rw [e1, e2, radiusSq_half_add_half_sub, h, ← radiusSq_half_add_half_sub,
    show (1 / 2 : ℝ) • (p.2 + q.2 + (p.2 - q.2)) = p.2 by module,
    show (1 / 2 : ℝ) • (p.2 + q.2 - (p.2 - q.2)) = q.2 by module]

theorem pairIn_energy (hε : ε ≠ 0) (t : ℝ) (p q : Particle) :
    radiusSq (pairIn ε t p q) + radiusSq (pairIn ε t q p) = radiusSq p.2 + radiusSq q.2 := by
  have h : radiusSq (billiardIn ε t (p - q)) = radiusSq (p.2 - q.2) := by
    simp only [radiusSq_eq_dotProduct_self]
    exact billiardIn_speed hε t (p - q)
  rw [pairIn_swap ε t p q, pairIn, radiusSq_half_add_half_sub, h, ← radiusSq_half_add_half_sub,
    show (1 / 2 : ℝ) • (p.2 + q.2 + (p.2 - q.2)) = p.2 by module,
    show (1 / 2 : ℝ) • (p.2 + q.2 - (p.2 - q.2)) = q.2 by module]

/-- **The velocities change only in contact**, by opposite amounts along the line of the
centres. -/
theorem pairState_jump (hε : ε ≠ 0) (t : ℝ) (p q : Particle) :
    ∃ κ : ℝ,
      (pairState ε t p q).2 - pairIn ε t p q
        = κ • ((pairState ε t p q).1 - (pairState ε t q p).1) ∧
      (pairState ε t q p).2 - pairIn ε t q p
        = -(κ • ((pairState ε t p q).1 - (pairState ε t q p).1)) ∧
      (κ ≠ 0 → radiusSq ((pairState ε t p q).1 - (pairState ε t q p).1) = ε ^ 2) := by
  have e1 : (pairState ε t p q).2 - pairIn ε t p q
      = (1 / 2 : ℝ) • ((billiard ε t (p - q)).2 - billiardIn ε t (p - q)) := by
    have : (pairState ε t p q).2 = (1 / 2 : ℝ) • (p.2 + q.2 + (billiard ε t (p - q)).2) := rfl
    rw [this, pairIn]
    module
  have e2 : (pairState ε t q p).2 - pairIn ε t q p
      = -((1 / 2 : ℝ) • ((billiard ε t (p - q)).2 - billiardIn ε t (p - q))) := by
    have : (pairState ε t q p).2 = (1 / 2 : ℝ) • (p.2 + q.2 - (billiard ε t (p - q)).2) := by
      rw [pairState_swap ε t p q]
      rfl
    rw [this, pairIn_swap ε t p q]
    module
  rw [e1, e2, pairState_fst_sub]
  rcases billiard_jump hε t (p - q) with h | ⟨hc, κ, h⟩
  · exact ⟨0, by simp [h], by simp [h], fun h' => absurd rfl h'⟩
  · refine ⟨(1 / 2) * κ, ?_, ?_, fun _ => ?_⟩
    · rw [h, smul_smul]
    · rw [h, smul_smul]
    · rw [radiusSq_eq_dotProduct_self]
      exact hc

theorem measurable_pairState (ε t : ℝ) :
    Measurable fun r : Particle × Particle => pairState ε t r.1 r.2 := by
  have h : Measurable fun r : Particle × Particle => billiard ε t (r.1 - r.2) :=
    (measurable_billiard ε t).comp (measurable_fst.sub measurable_snd)
  have hd : Measurable (drift t) := by
    unfold drift
    fun_prop
  exact ((hd.comp (measurable_fst.add measurable_snd)).add h).const_smul (1 / 2 : ℝ)

/-! ## The phase space volume -/

theorem measurePreserving_drift (t : ℝ) : MeasurePreserving (drift t) volume volume :=
  measurePreserving_shear t

/-- The coordinates of the pair: difference and mean of the states. -/
noncomputable def pairCoords : Particle × Particle ≃ᵐ Particle × Particle where
  toFun r := (r.1 - r.2, (1 / 2 : ℝ) • (r.1 + r.2))
  invFun s := (s.2 + (1 / 2 : ℝ) • s.1, s.2 - (1 / 2 : ℝ) • s.1)
  left_inv r := Prod.ext (by module) (by module)
  right_inv s := Prod.ext (by module) (by module)
  measurable_toFun := by
    exact (measurable_fst.sub measurable_snd).prodMk
      ((measurable_fst.add measurable_snd).const_smul (1 / 2 : ℝ))
  measurable_invFun := by
    exact (measurable_snd.add (measurable_fst.const_smul (1 / 2 : ℝ))).prodMk
      (measurable_snd.sub (measurable_fst.const_smul (1 / 2 : ℝ)))

theorem measurePreserving_pairCoords : MeasurePreserving pairCoords volume volume := by
  have : (volume : Measure Particle).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- `(a, b) ↦ (a - b, b)`, then `(r, b) ↦ (r, b + r/2)`
  have h1 : MeasurePreserving (fun r : Particle × Particle => (r.1 - r.2, r.2))
      (volume.prod volume) (volume.prod volume) := by
    have h : MeasurePreserving (fun r : Particle × Particle => (r.1, -r.1 + r.2))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun x y => -x + y) (by fun_prop)
        (Eventually.of_forall fun x => (measurePreserving_add_left volume (-x)).map_eq)
    have h' := (Measure.measurePreserving_swap.comp h).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure Particle))
        (ν := (volume : Measure Particle)))
    convert h' using 1
    funext r
    simp [Function.comp_def, sub_eq_neg_add]
  have h2 : MeasurePreserving (fun r : Particle × Particle => (r.1, (1 / 2 : ℝ) • r.1 + r.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun x y => (1 / 2 : ℝ) • x + y)
      (by fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_left volume ((1 / 2 : ℝ) • x)).map_eq)
  rw [Measure.volume_eq_prod]
  convert h2.comp h1 using 1
  funext r
  refine Prod.ext rfl ?_
  show (1 / 2 : ℝ) • (r.1 + r.2) = (1 / 2 : ℝ) • (r.1 - r.2) + r.2
  module

/-- **The motion of a pair preserves the phase space volume** `dx₁ dv₁ dx₂ dv₂`, on the states
in which the spheres do not touch. -/
theorem measurePreserving_pair (hε : 0 < ε) (ht : 0 ≤ t) :
    MeasurePreserving
      (fun r : Particle × Particle => (pairState ε t r.1 r.2, pairState ε t r.2 r.1))
      (volume.restrict {r | ε ^ 2 < radiusSq (r.1.1 - r.2.1)})
      (volume.restrict {r | ε ^ 2 < radiusSq (r.1.1 - r.2.1)}) := by
  set D : Set Particle := {s | ε ^ 2 < s.1 ⬝ᵥ s.1} with hD
  have hDm : MeasurableSet D := by
    have : Continuous fun s : Particle => s.1 ⬝ᵥ s.1 := by unfold dotProduct; fun_prop
    exact measurableSet_lt measurable_const this.measurable
  have hmid : MeasurePreserving (Prod.map (billiard ε t) (drift t))
      (volume.restrict (D ×ˢ univ)) (volume.restrict (D ×ˢ univ)) := by
    have h := (measurePreserving_billiard hε ht).prod (measurePreserving_drift t)
    rwa [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod] at h
  have hE : {r : Particle × Particle | ε ^ 2 < radiusSq (r.1.1 - r.2.1)}
      = pairCoords ⁻¹' (D ×ˢ univ) := by
    ext r
    simp [pairCoords, hD, radiusSq_eq_dotProduct_self]
  have h1 := measurePreserving_pairCoords.restrict_preimage (hDm.prod MeasurableSet.univ)
  have h2 := (measurePreserving_pairCoords.symm pairCoords).restrict_preimage
    (s := pairCoords ⁻¹' (D ×ˢ univ)) (pairCoords.measurable (hDm.prod MeasurableSet.univ))
  rw [pairCoords.symm_preimage_preimage] at h2
  rw [hE]
  convert (h2.comp hmid).comp h1 using 1
  funext r
  have e : ∀ a b : Particle, pairCoords.symm (a, b)
      = (b + (1 / 2 : ℝ) • a, b - (1 / 2 : ℝ) • a) := fun _ _ => rfl
  have e' : pairCoords r = (r.1 - r.2, (1 / 2 : ℝ) • (r.1 + r.2)) := rfl
  have ed : drift t ((1 / 2 : ℝ) • (r.1 + r.2)) = (1 / 2 : ℝ) • drift t (r.1 + r.2) := by
    refine Prod.ext ?_ rfl
    simp only [drift, Prod.smul_fst, Prod.smul_snd]
    module
  simp only [Function.comp_apply, e', Prod.map_apply, e, ed, pairState_swap ε t r.1 r.2]
  rw [pairState]
  refine Prod.ext ?_ ?_
  · show _ = _
    module
  · show _ = _
    module

end PhysicsMath.StatisticalMechanics.HardSpheres
