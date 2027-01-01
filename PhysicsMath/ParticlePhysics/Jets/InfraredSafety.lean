module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Convex
public import PhysicsMath.ParticlePhysics.Jets.Thrust

/-!
# Infrared safety

An observable of the momenta of an event is infrared safe if it does not change when a momentum
is split into two parallel ones, and when a momentum zero is added (Sterman and Weinberg). The
distribution of three partons diverges exactly where a gluon is parallel to a quark or soft, so
that only for such observables the two configurations, which cannot be told apart by them, can be
added. Thrust is safe; the number of particles and the tensor `∑ pᵢ pᵢᵀ / ∑ |pᵢ|²` of the
sphericity, quadratic in the momenta, are not.

## Physical assumptions
None beyond the definitions.

## Main definitions
- `IsInfraredSafe`
- `sphericityTensor`

## Main results
- `isInfraredSafe_thrust`
- `not_isInfraredSafe_card`, `not_isInfraredSafe_sphericityTensor`
- `IsInfraredSafe.two_parton_limit`: **for a safe and continuous observable the value for three
  partons tends to the value for two at the edge of the triangle**

## Not covered
The theorem of Kinoshita and of Lee and Nauenberg, that such observables are finite in every
order, is not proved. Collinear singularities of the initial state.

## References
- G. Sterman, S. Weinberg, *Jets from quantum chromodynamics*, Phys. Rev. Lett. **39**, 1436
  (1977)
- T. Kinoshita, *Mass singularities of Feynman amplitudes*, J. Math. Phys. **3**, 650 (1962)
- T. D. Lee, M. Nauenberg, *Degenerate systems and mass singularities*, Phys. Rev. **133**, B1549
  (1964)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open Set Metric Matrix PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped RealInnerProductSpace

/-- An observable `O` of the momenta of an event is **infrared safe** if it is unchanged by a
collinear splitting and by an added momentum zero. -/
structure IsInfraredSafe {α : Type*} (O : Multiset Momentum → α) : Prop where
  /-- A momentum `p` may be replaced by `a p` and `(1-a) p`, `0 ≤ a ≤ 1`. -/
  collinear : ∀ (s : Multiset Momentum) (p : Momentum), ∀ a ∈ Icc (0 : ℝ) 1,
    O ((a • p) ::ₘ ((1 - a) • p) ::ₘ s) = O (p ::ₘ s)
  /-- A particle of momentum zero is not seen. -/
  soft : ∀ s : Multiset Momentum, O (0 ::ₘ s) = O s

/-- **Thrust is infrared safe.** -/
theorem isInfraredSafe_thrust : IsInfraredSafe thrust := by
  have key : ∀ s t : Multiset Momentum, (∀ n, projectedSum s n = projectedSum t n) →
      momentumSum s = momentumSum t → thrust s = thrust t := fun s t h1 h2 => by
    rw [thrust, thrust, funext h1, h2]
  constructor
  · intro s p a ha
    have h1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
    refine key _ _ (fun n => ?_) ?_
    · simp only [projectedSum, Multiset.map_cons, Multiset.sum_cons, real_inner_smul_left,
        abs_mul, abs_of_nonneg ha.1, abs_of_nonneg h1]
      ring
    · simp only [momentumSum, Multiset.map_cons, Multiset.sum_cons, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ha.1, abs_of_nonneg h1]
      ring
  · intro s
    refine key _ _ (fun n => ?_) ?_
    · simp [projectedSum]
    · simp [momentumSum]

/-- The number of particles is not safe. -/
theorem not_isInfraredSafe_card : ¬IsInfraredSafe (Multiset.card : Multiset Momentum → ℕ) := by
  intro h
  have := h.soft 0
  simp at this

/-- The tensor `∑ pᵢ pᵢᵀ / ∑ |pᵢ|²` whose eigenvalues give the sphericity. -/
noncomputable def sphericityTensor (s : Multiset Momentum) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((s.map fun p => ‖p‖ ^ 2).sum)⁻¹ • (s.map fun p => vecMulVec (WithLp.ofLp p) (WithLp.ofLp p)).sum

/-- **The sphericity is not safe**: splitting one of two momenta at right angles changes the
tensor. -/
theorem not_isInfraredSafe_sphericityTensor : ¬IsInfraredSafe sphericityTensor := by
  intro h
  have := h.collinear {EuclideanSpace.single 1 1} (EuclideanSpace.single 0 1) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have h00 := congrFun (congrFun this 0) 0
  simp only [sphericityTensor, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, norm_smul, PiLp.norm_single, Matrix.smul_apply, Matrix.add_apply,
    vecMulVec_apply, PiLp.smul_apply, PiLp.single_apply] at h00
  norm_num at h00

/-! ### The edge of the triangle -/

variable {O : Multiset Momentum → ℝ}

/-- Three momenta with total momentum zero and `|p₃| = (∑|pᵢ|)/2` look like two. -/
private theorem IsInfraredSafe.eq_two (hO : IsInfraredSafe O) {p q r : Momentum}
    (h : p + q + r = 0) (hr : ‖p‖ + ‖q‖ = ‖r‖) :
    O {p, q, r} = O {r, -r} := by
  have hpq : p + q = -r := eq_neg_of_add_eq_zero_left h
  have hray : SameRay ℝ p q := by
    rw [sameRay_iff_norm_add, hpq, norm_neg, hr]
  obtain ⟨a, b, ha, hb, hab, e1, e2⟩ := hray.exists_eq_smul_add
  have hb' : b = 1 - a := by linarith
  have := hO.collinear {r} (-r) a ⟨ha, by linarith⟩
  rw [hpq] at e1 e2
  rw [hb'] at e2
  rw [← e1, ← e2] at this
  change O (p ::ₘ q ::ₘ {r}) = _
  rw [this]
  exact congrArg O (Multiset.pair_comm _ _)

/-- **For a safe and continuous observable the three-parton value tends to the two-parton value**:
on the momenta with total momentum zero and total energy `E`, `O{p₁, p₂, p₃} - O{p₃, -p₃}` is
small if `p₃` has almost the energy `E/2`, that is `x₃ → 1`, where the distribution diverges.
Continuity is needed only away from the configuration in which all momenta vanish. -/
theorem IsInfraredSafe.two_parton_limit (hO : IsInfraredSafe O)
    (hc : ContinuousOn (fun p : Momentum × Momentum × Momentum => O {p.1, p.2.1, p.2.2}) {0}ᶜ)
    {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q r : Momentum, p + q + r = 0 → ‖p‖ + ‖q‖ + ‖r‖ = E → E / 2 - ‖r‖ < δ →
      |O {p, q, r} - O {r, -r}| < ε := by
  set K : Set (Momentum × Momentum × Momentum) :=
    {x | x.1 + x.2.1 + x.2.2 = 0 ∧ ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖ = E ∧ E / 4 ≤ ‖x.2.2‖} with hK
  obtain ⟨g, hg⟩ : ∃ g : Momentum × Momentum × Momentum → ℝ, ∀ x,
      g x = O {x.1, x.2.1, x.2.2} - O {x.2.2, -x.2.2} := ⟨_, fun _ => rfl⟩
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : Momentum × Momentum × Momentum) E).of_isClosed_subset ?_ ?_
    · simp only [hK, ofPred_and]
      exact (isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_le continuous_const (by fun_prop)))
    · rintro x ⟨-, h, -⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      have h1 := norm_nonneg x.1
      have h2 := norm_nonneg x.2.1
      have h3 := norm_nonneg x.2.2
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hr0 : ∀ x ∈ K, x.2.2 ≠ 0 := fun x hx h => by
    have := hx.2.2
    rw [h, norm_zero] at this
    linarith
  have htwo : ContinuousOn (fun x : Momentum × Momentum × Momentum => O {x.2.2, -x.2.2}) K := by
    have e : ∀ x : Momentum × Momentum × Momentum,
        O {x.2.2, -x.2.2} = O {x.2.2, -x.2.2, 0} := fun x => by
      rw [← hO.soft {x.2.2, -x.2.2}]
      refine congrArg O ?_
      simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    simp only [e]
    refine hc.comp (t := {0}ᶜ) (f := fun x : Momentum × Momentum × Momentum =>
      (x.2.2, -x.2.2, (0 : Momentum))) (by fun_prop) fun x hx h => hr0 x hx ?_
    exact congrArg Prod.fst (mem_singleton_iff.1 h)
  have hthree : ContinuousOn
      (fun x : Momentum × Momentum × Momentum => O {x.1, x.2.1, x.2.2}) K :=
    hc.mono fun x hx h => hr0 x hx (by rw [mem_singleton_iff.1 h]; rfl)
  have hgc : ContinuousOn g K := (hthree.sub htwo).congr fun x _ => hg x
  obtain ⟨S, hS⟩ : ∃ S : Set (Momentum × Momentum × Momentum),
      S = K ∩ (fun x => |g x|) ⁻¹' Ici ε := ⟨_, rfl⟩
  have hSK : S ⊆ K := hS ▸ inter_subset_left
  have hSc : IsCompact S := hKc.of_isClosed_subset
    (hS ▸ hgc.abs.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici) hSK
  -- in `S` the third momentum stays away from `E/2`
  have hlt : ∀ x ∈ S, ‖x.2.2‖ < E / 2 := by
    intro x hx
    have hxK : x ∈ K := hSK hx
    obtain ⟨h1, h2, -⟩ := id hxK
    have h3 : ‖x.2.2‖ ≤ ‖x.1‖ + ‖x.2.1‖ := by
      rw [eq_neg_of_add_eq_zero_right h1, norm_neg]
      exact norm_add_le _ _
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    have h4 : g x = 0 := (hg x).trans (sub_eq_zero.2 (hO.eq_two h1 (by linarith)))
    have h5 : ε ≤ |g x| := (hS.le hx).2
    rw [h4, abs_zero] at h5
    exact hε.not_ge h5
  have : ∃ δ > 0, δ ≤ E / 4 ∧ ∀ x ∈ S, δ ≤ E / 2 - ‖x.2.2‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨E / 4, by linarith, le_rfl, by simp [h]⟩
    obtain ⟨y, hy, hmax⟩ := hSc.exists_isMaxOn h
      (f := fun x : Momentum × Momentum × Momentum => ‖x.2.2‖) (by fun_prop)
    have h1 := hlt y hy
    refine ⟨min (E / 4) (E / 2 - ‖y.2.2‖), lt_min (by linarith) (by linarith),
      min_le_left _ _, fun x hx => (min_le_right _ _).trans ?_⟩
    have := hmax hx
    dsimp only [mem_ofPred_eq] at this
    linarith
  obtain ⟨δ, hδ, hδE, h⟩ := this
  refine ⟨δ, hδ, fun p q r h0 hsum hclose => not_le.1 fun hge => ?_⟩
  have hr4 : E / 4 ≤ ‖r‖ := by linarith
  have hmemK : (p, q, r) ∈ K := ⟨h0, hsum, hr4⟩
  have hge' : ε ≤ |g (p, q, r)| := by rwa [hg]
  have hmem : (p, q, r) ∈ S := hS ▸ mem_inter hmemK hge'
  have hfar : δ ≤ E / 2 - ‖r‖ := h (p, q, r) hmem
  linarith

/-- Thrust of three momenta is continuous where they do not all vanish. -/
theorem continuousOn_thrust_three :
    ContinuousOn (fun p : Momentum × Momentum × Momentum => thrust {p.1, p.2.1, p.2.2}) {0}ᶜ := by
  have hM : ∀ p : Momentum × Momentum × Momentum, p ∈ ({0}ᶜ : Set _) →
      ‖p.1‖ + ‖p.2.1‖ + ‖p.2.2‖ ≠ 0 := by
    intro p hp h
    have h1 := norm_nonneg p.1
    have h2 := norm_nonneg p.2.1
    have h3 := norm_nonneg p.2.2
    refine hp (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> exact norm_eq_zero.1 (by
      first
        | exact le_antisymm (by linarith) (norm_nonneg _))
  rw [continuousOn_iff_continuous_domRestrict]
  set f : ({0}ᶜ : Set (Momentum × Momentum × Momentum)) → Momentum → ℝ := fun p n =>
    (|⟪p.1.1, n⟫| + |⟪p.1.2.1, n⟫| + |⟪p.1.2.2, n⟫|) / (‖p.1.1‖ + ‖p.1.2.1‖ + ‖p.1.2.2‖) with hf
  have hcont : Continuous (Function.uncurry f) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => hM x.1.1 x.1.2
  have h := (isCompact_sphere (0 : Momentum) 1).continuous_sSup (f := f) hcont
  refine h.congr fun p => ?_
  simp only [hf, Set.domRestrict_apply, thrust, projectedSum_three, momentumSum_three]

end PhysicsMath.ParticlePhysics.Jets
