module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Connected.Clopen
public import PhysicsMath.ClassicalMechanics.RigidBodies.HeavyTop.Conservation
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The motions of the heavy top exist for all times

For a symmetric positive definite tensor of inertia the equations of Euler and Poisson have, for
every `Ω(0)` and `Γ(0)`, a solution for all times: the energy and `‖Γ‖` are conserved, so `Ω` stays
bounded. In particular the equations can be satisfied.

## Physical assumptions
- The equations `IsHeavyTop`, derived from Newton's laws in `HeavyTop/Equations.lean`.

## Main results
- `exists_isHeavyTop`

## References
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 2nd ed. 1989, §30
-/

@[expose] public section

open ContinuousLinearMap Set Filter Metric
open scoped InnerProductSpace Topology NNReal

namespace PhysicsMath.ClassicalMechanics.RigidBodies

open Mathematics

open Kepler

/-- A positive definite operator of `ℝ³` is bounded from below. -/
private theorem exists_coercive {I : Space →L[ℝ] Space} (hpos : ∀ a ≠ 0, 0 < ⟪a, I a⟫_ℝ) :
    ∃ c > 0, ∀ a : Space, c * ‖a‖ ^ 2 ≤ ⟪a, I a⟫_ℝ := by
  have hcont : Continuous fun a : Space => ⟪a, I a⟫_ℝ := continuous_id.inner I.continuous
  have hne : (sphere (0 : Space) 1).Nonempty := ⟨unitVec 0, by simp⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Space) 1).exists_isMinOn hne hcont.continuousOn
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨_, hpos u hu0, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  have h := hmin (a := ‖a‖⁻¹ • a) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm ha))
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  change ⟪u, I u⟫_ℝ ≤ ⟪‖a‖⁻¹ • a, I (‖a‖⁻¹ • a)⟫_ℝ at h
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg ‖a‖)
  have e : ‖a‖⁻¹ * (‖a‖⁻¹ * ⟪a, I a⟫_ℝ) * ‖a‖ ^ 2 = ⟪a, I a⟫_ℝ := by field_simp
  rwa [e] at h'

/-- The components of `a` cut off at `±r`. -/
private noncomputable def clamp (r : ℝ) (a : Space) : Space :=
  WithLp.toLp 2 fun i => max (-r) (min r (a i))

private theorem clamp_eq {r : ℝ} {a : Space} (ha : ‖a‖ ≤ r) : clamp r a = a := by
  ext i
  have h := abs_le.1 (((Real.norm_eq_abs _) ▸ PiLp.norm_apply_le a i).trans ha)
  change max (-r) (min r (a i)) = a i
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem abs_clamp_le {r : ℝ} (hr : 0 ≤ r) (a : Space) (i : Fin 3) : |clamp r a i| ≤ r :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem lipschitzWith_clamp (r : ℝ) : LipschitzWith 1 (clamp r) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_
  change |max (-r) (min r (a i)) - max (-r) (min r (b i))| ≤ |a i - b i|
  rw [max_comm (-r), max_comm (-r)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- **The motions of the heavy top exist for all times** and for every initial state. -/
theorem exists_isHeavyTop {I : Space →L[ℝ] Space} (hI : (I : Space →ₗ[ℝ] Space).IsSymmetric)
    (hpos : ∀ a ≠ 0, 0 < ⟪a, I a⟫_ℝ) (d Ω₀ Γ₀ : Space) :
    ∃ Ω Γ : ℝ → Space, IsHeavyTop I d univ Ω Γ ∧ Ω 0 = Ω₀ ∧ Γ 0 = Γ₀ := by
  have hinj : Function.Injective (I : Space →ₗ[ℝ] Space) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h
    have := hpos a h
    change I a = 0 at ha
    rw [ha, inner_zero_right] at this
    exact lt_irrefl 0 this
  set e := (LinearEquiv.ofInjectiveEndo (I : Space →ₗ[ℝ] Space) hinj).toContinuousLinearEquiv with
    he
  have hIe : ∀ a, I (e.symm a) = a := fun a => by
    have h : e (e.symm a) = a := e.apply_symm_apply a
    exact h
  obtain ⟨c, hc, hco⟩ := exists_coercive hpos
  set E₀ := topEnergy I d Ω₀ Γ₀ with hE₀
  set bound := max (max ‖Γ₀‖ ‖Ω₀‖) (√(2 * (E₀ + ‖d‖ * ‖Γ₀‖) / c)) with hbound
  have hbound0 : 0 ≤ bound := (norm_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  set r := bound + 1 with hr
  have hr0 : 0 ≤ r := by linarith
  set F : Space × Space → Space × Space := fun p =>
    (e.symm (crossL p.2 d - crossL p.1 (I p.1)), crossL p.2 p.1) with hF
  have hFsm : ContDiff ℝ 1 F := by
    have h1 : ContDiff ℝ 1 fun p : Space × Space => crossL p.2 d :=
      (crossL.contDiff.comp contDiff_snd).clm_apply contDiff_const
    have h2 : ContDiff ℝ 1 fun p : Space × Space => crossL p.1 (I p.1) :=
      (crossL.contDiff.comp contDiff_fst).clm_apply (I.contDiff.comp contDiff_fst)
    have h3 : ContDiff ℝ 1 fun p : Space × Space => crossL p.2 p.1 :=
      (crossL.contDiff.comp contDiff_snd).clm_apply contDiff_fst
    exact (e.symm.contDiff.comp (h1.sub h2)).prodMk h3
  -- the box in which the field is cut off
  set Q : Set Space := {a | ∀ i, |a i| ≤ r} with hQ
  have hQconv : Convex ℝ Q := by
    intro a ha b hb u v hu hv huv i
    change |u * a i + v * b i| ≤ r
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    calc u * |a i| + v * |b i| ≤ u * r + v * r :=
          add_le_add (mul_le_mul_of_nonneg_left (ha i) hu) (mul_le_mul_of_nonneg_left (hb i) hv)
      _ = r := by rw [← add_mul, huv, one_mul]
  have hQcpt : IsCompact Q := by
    have hclosed : IsClosed Q := by
      have : Q = ⋂ i, {a : Space | |a i| ≤ r} := by
        ext a
        simp [hQ]
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const
    refine (isCompact_closedBall (0 : Space) (3 * r)).of_isClosed_subset hclosed fun a ha => ?_
    rw [mem_closedBall_zero_iff]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h : ∀ i, a i ^ 2 ≤ r ^ 2 := fun i => sq_le_sq.2 ((ha i).trans (le_abs_self r))
    nlinarith [h 0, h 1, h 2]
  obtain ⟨K, hK⟩ := hFsm.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (hQconv.prod hQconv) (hQcpt.prod hQcpt)
  set cut : Space × Space → Space × Space := fun p => (clamp r p.1, clamp r p.2) with hcut
  have hcutL : LipschitzWith 1 cut := by
    have h1 := (lipschitzWith_clamp r).comp (LipschitzWith.prod_fst (α := Space) (β := Space))
    have h2 := (lipschitzWith_clamp r).comp (LipschitzWith.prod_snd (α := Space) (β := Space))
    simpa using h1.prodMk h2
  have hcutQ : ∀ p, cut p ∈ Q ×ˢ Q := fun p =>
    ⟨abs_clamp_le hr0 _, abs_clamp_le hr0 _⟩
  have hG : LipschitzWith (K * 1) (F ∘ cut) := by
    rw [← lipschitzOnWith_univ]
    exact hK.comp hcutL.lipschitzOnWith fun p _ => hcutQ p
  obtain ⟨Z, -, hZ0, hZ⟩ := PhysicsMath.Mathematics.exists_isTame_flow (P := Space × Space)
    (b := fun _ => F ∘ cut) (hG.continuous.comp continuous_snd) (fun _ => hG)
  set z : ℝ → Space × Space := fun t => Z t (Ω₀, Γ₀) with hz
  have hzd : ∀ t, HasDerivAt z (F (cut (z t))) t := fun t => hZ (Ω₀, Γ₀) t
  have hz0 : z 0 = (Ω₀, Γ₀) := hZ0 _
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hzd t).continuousAt
  -- where the solution is inside the box it solves the equations of the top
  have hsol : ∀ u : Set ℝ, (∀ t ∈ u, ‖(z t).1‖ ≤ r ∧ ‖(z t).2‖ ≤ r) →
      IsHeavyTop I d u (fun t => (z t).1) fun t => (z t).2 := by
    intro u hu t ht
    have hcz : cut (z t) = z t := by
      rw [hcut]
      exact Prod.ext (clamp_eq (hu t ht).1) (clamp_eq (hu t ht).2)
    have h := hzd t
    rw [hcz] at h
    refine ⟨_, h.fst, ?_, h.snd⟩
    change I (e.symm (cross (z t).2 d - cross (z t).1 (I (z t).1))) + _ = _
    rw [hIe, sub_add_cancel]
  -- the conserved quantities keep it away from the boundary
  have hest : ∀ u : Set ℝ, IsOpen u → IsPreconnected u → (0 : ℝ) ∈ u →
      (∀ t ∈ u, ‖(z t).1‖ ≤ r ∧ ‖(z t).2‖ ≤ r) → ∀ t ∈ u, ‖(z t).1‖ ≤ bound
        ∧ ‖(z t).2‖ ≤ bound := by
    intro u huo hup h0 hu t ht
    have h := hsol u hu
    have hΓ : ‖(z t).2‖ = ‖Γ₀‖ := by
      have := h.norm_vertical_eq huo hup ht h0
      rw [hz0] at this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have hE := h.energy_eq hI huo hup ht h0
    rw [hz0, ← hE₀, topEnergy] at hE
    refine ⟨?_, hΓ ▸ (le_max_left _ _).trans (le_max_left _ _)⟩
    refine le_trans ?_ (le_max_right _ _)
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hc, mul_comm]
    have h1 := hco (z t).1
    have h2 := (neg_le_abs _).trans (abs_real_inner_le_norm d (z t).2)
    rw [hΓ] at h2
    linarith
  -- hence it stays inside for all times
  set T : Set ℝ := {t | ∀ s ∈ uIcc 0 t, ‖(z s).1‖ ≤ bound ∧ ‖(z s).2‖ ≤ bound} with hT
  have hT0 : (0 : ℝ) ∈ T := by
    intro s hs
    rw [uIcc_self, mem_singleton_iff] at hs
    rw [hs, hz0]
    exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  set good : Set ℝ := {s | ‖(z s).1‖ ≤ bound ∧ ‖(z s).2‖ ≤ bound} with hgood
  have hgoodc : IsClosed good :=
    (isClosed_le hzc.fst.norm continuous_const).inter (isClosed_le hzc.snd.norm continuous_const)
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun t ht s hs => ?_
    have h : ∀ x ∈ T, ∀ lam ∈ Icc (0 : ℝ) 1, lam * x ∈ good := by
      intro x hx lam hlam
      refine hx _ ?_
      rw [← segment_eq_uIcc, segment_eq_image]
      exact ⟨lam, hlam, by simp⟩
    rw [← segment_eq_uIcc, segment_eq_image] at hs
    obtain ⟨lam, hlam, rfl⟩ := hs
    have h' : closure T ⊆ (fun x => lam * x) ⁻¹' good :=
      closure_minimal (fun x hx => h x hx lam hlam) (hgoodc.preimage (continuous_const_mul lam))
    simp only [smul_eq_mul, mul_zero, zero_add]
    have h'' := h' ht
    rw [mem_preimage, hgood, mem_ofPred_eq] at h''
    exact h''
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    -- an open interval around `[0, t]` on which the solution stays inside the box
    set box : Set ℝ := {s | ‖(z s).1‖ < r ∧ ‖(z s).2‖ < r} with hbox
    have hboxo : IsOpen box :=
      (isOpen_lt hzc.fst.norm continuous_const).inter (isOpen_lt hzc.snd.norm continuous_const)
    have hsub : uIcc 0 t ⊆ box := fun s hs =>
      ⟨(ht s hs).1.trans_lt (lt_add_one _), (ht s hs).2.trans_lt (lt_add_one _)⟩
    obtain ⟨δ, hδ, hth⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := t)).exists_thickening_subset_open
      hboxo hsub
    set u : Set ℝ := Ioo (min 0 t - δ) (max 0 t + δ) with hu
    have hubox : u ⊆ box := by
      intro s hs
      refine hth (mem_thickening_iff.2 ?_)
      refine ⟨max (min 0 t) (min (max 0 t) s), ⟨le_max_left _ _,
        max_le min_le_max (min_le_left _ _)⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 := hs.1
      have h2 := hs.2
      have hmm : min (0 : ℝ) t ≤ max 0 t := min_le_max
      rcases le_total s (min 0 t) with h | h
      · rw [min_eq_right (h.trans hmm), max_eq_left h]
        constructor <;> linarith
      · rcases le_total s (max 0 t) with h' | h'
        · rw [min_eq_right h', max_eq_right h]
          constructor <;> linarith
        · rw [min_eq_left h', max_eq_right hmm]
          constructor <;> linarith
    have h0u : (0 : ℝ) ∈ u :=
      ⟨by linarith [min_le_left (0 : ℝ) t], by linarith [le_max_left (0 : ℝ) t]⟩
    have htu : t ∈ u :=
      ⟨by linarith [min_le_right (0 : ℝ) t], by linarith [le_max_right (0 : ℝ) t]⟩
    have hgu := hest u isOpen_Ioo isPreconnected_Ioo h0u
      fun s hs => ⟨(hubox hs).1.le, (hubox hs).2.le⟩
    filter_upwards [isOpen_Ioo.mem_nhds htu] with x hx s hs
    exact hgu s (ordConnected_Ioo.uIcc_subset h0u hx hs)
  have hTu : T = univ := IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨0, hT0⟩
  have hall : ∀ t, ‖(z t).1‖ ≤ r ∧ ‖(z t).2‖ ≤ r := by
    intro t
    have ht : t ∈ T := hTu ▸ mem_univ t
    have h := ht t right_mem_uIcc
    exact ⟨h.1.trans (le_add_of_nonneg_right zero_le_one),
      h.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  refine ⟨_, _, hsol univ fun t _ => hall t, ?_, ?_⟩
  · simp [hz0]
  · simp [hz0]

end PhysicsMath.ClassicalMechanics.RigidBodies
