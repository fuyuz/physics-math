module

public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Mathematics.RadiusBounds
public import PhysicsMath.StatisticalMechanics.HardSpheres.CollisionRate

/-!
# The density on the boundary

The collision term of the hierarchy contains the density of the initial state at `backState ε s y`,
the initial state of the motion through the configuration `y` in contact at the time `s`. Here:

* this is well defined: for almost every `(s, y)` the motion from `backState ε s y` does arrive in
  `y` at the time `s`, and changing `f₀` on a null set changes `f₀ (backState ε s y)` only on a null
  set;
* the integrability that the hierarchy assumes holds if `f₀` has Gaussian decay in the positions
  and velocities.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main results
- `ae_incomingState_backState`: `backState` inverts `incomingState`
- `ae_eq_comp_backState`: the values on the boundary do not depend on the version of `f₀`
- `integrable_comp_backState_of_gaussian`: Gaussian decay suffices

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N : ℕ} {ε t : ℝ} {i j : Fin N} {z : State N}

/-- **The motion through a configuration in contact**: for almost every time and configuration,
the motion from `backState` can be followed and arrives there. -/
theorem ae_incomingState_backState (hε : 0 < ε) (hij : i ≠ j) :
    ∀ᵐ p ∂(volume.restrict (Ioi 0)).prod (contactMeasure (N := N) ε i j),
      backState ε p.1 p.2 ∈ regularSet ε N
        ∧ incomingState ε p.1 (backState ε p.1 p.2) = p.2 := by
  set G : Set (ℝ × State N) := {p | backState ε p.1 p.2 ∈ regularSet ε N
    ∧ incomingState ε p.1 (backState ε p.1 p.2) = p.2} with hG
  have hGm : MeasurableSet G := by
    have hb := measurable_backState (N := N) ε
    refine (hb (measurableSet_regularSet ε N)).inter (measurableSet_eq_fun ?_ measurable_snd)
    exact Measurable.comp (g := fun q : ℝ × State N => incomingState ε q.1 q.2)
      (f := fun p : ℝ × State N => (p.1, backState ε p.1 p.2)) (measurable_incomingState ε)
      (measurable_fst.prodMk hb)
  rw [← collisionEvents_eq_prod hε hij]
  change collisionEvents ε i j Gᶜ = 0
  rw [← lintegral_indicator_one hGm.compl,
    lintegral_collisionEvents ε i j (measurable_one.indicator hGm.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun z => ?_)
  refine tsum_eq_zero_iff.2 fun s => indicator_of_notMem (notMem_compl_iff.2 ?_) _
  have hz : z ∈ regularSet ε N := s.2.1.1
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [backState_incomingState hz]
    exact hz
  · dsimp only
    rw [backState_incomingState hz]

/-- **The values on the boundary are well defined**: initial densities that agree almost
everywhere give the same values at almost every time and configuration in contact. -/
theorem ae_eq_comp_backState {α : Type*} (hε : 0 < ε) (hij : i ≠ j) {f g : State N → α}
    (h : f =ᵐ[volume.restrict (phaseSpace ε N)] g) :
    ∀ᵐ p ∂(volume.restrict (Ioi 0)).prod (contactMeasure (N := N) ε i j),
      f (backState ε p.1 p.2) = g (backState ε p.1 p.2) := by
  set E := toMeasurable (volume.restrict (phaseSpace ε N)) {z | f z ≠ g z} with hE
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE0 : volume.restrict (phaseSpace ε N) E = 0 := by
    rw [hE, measure_toMeasurable]
    exact ae_iff.1 h
  set B : Set (ℝ × State N) := (fun p => backState ε p.1 p.2) ⁻¹' E with hB
  have hBm : MeasurableSet B := measurable_backState ε hEm
  have hB0 : (volume.restrict (Ioi 0)).prod (contactMeasure ε i j) B = 0 := by
    rw [← collisionEvents_eq_prod hε hij, ← lintegral_indicator_one hBm,
      lintegral_collisionEvents ε i j (measurable_one.indicator hBm)]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    refine (measure_eq_zero_iff_ae_notMem.1 hE0).mono fun z hz => ?_
    refine tsum_eq_zero_iff.2 fun s => indicator_of_notMem (fun hs => hz ?_) _
    have hreg : z ∈ regularSet ε N := s.2.1.1
    have h' : backState ε s (incomingState ε s z) ∈ E := hs
    rwa [backState_incomingState hreg] at h'
  refine (measure_eq_zero_iff_ae_notMem.1 hB0).mono fun p hp => ?_
  by_contra hne
  exact hp (subset_toMeasurable _ _ hne)

/-! ## Gaussian decay -/

/-- `∑ |x_i|² + |v_i|²`. -/
def sumSq (z : State N) : ℝ := ∑ k, (radiusSq (z k).1 + radiusSq (z k).2)

private theorem measurable_sumSq : Measurable (sumSq (N := N)) :=
  Finset.measurable_sum _ fun k _ =>
    (continuous_radiusSq.measurable.comp (measurable_fst.comp (measurable_pi_apply k))).add
      (continuous_radiusSq.measurable.comp (measurable_snd.comp (measurable_pi_apply k)))

/-- Along the motion `∑ |x_i|² + |v_i|²` is bounded in terms of its initial value. -/
private theorem sumSq_incomingState_le (hz : z ∈ regularSet ε N) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    sumSq (incomingState ε s z) ≤ (2 * N * t ^ 2 + 2) * sumSq z := by
  obtain ⟨-, x, v, hf⟩ := exists_follows_of_mem hz
  obtain ⟨u, hu⟩ := hf.motion.exists_incoming s
  have hz0 : ∀ k, z k = (x 0 k, v 0 k) := fun k => (congrFun hf.init k).symm
  set E := ∑ k, radiusSq (v 0 k) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => radiusSq_nonneg _
  have hEu : ∑ k, radiusSq (u k) = E := by
    obtain ⟨q, hq⟩ := hu.exists
    rw [hE, ← hf.motion.sum_radiusSq_velocity q, hq.1]
  have hmove : ∀ k, radiusSq (x s k - x 0 k) ≤ E * t ^ 2 := by
    intro k
    have h := (hf.motion.isGlobalMotion s).radius_sub_le (i := k) (s := 0) (t := s)
      (R := √E) (Real.sqrt_nonneg _) (fun q _ => by
        refine (Finset.single_le_sum (f := fun k => radiusSq (v q k))
          (fun _ _ => radiusSq_nonneg _) (Finset.mem_univ k)).trans ?_
        rw [Real.sq_sqrt hE0, hE]
        exact (hf.motion.sum_radiusSq_velocity q).le) le_rfl hs le_rfl
    rw [sub_zero] at h
    have h' := pow_le_pow_left₀ (radius_nonneg _) h 2
    rw [radius_sq, mul_pow, Real.sq_sqrt hE0] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) hE0)
  have hpos : ∀ k, radiusSq (x s k) ≤ 2 * radiusSq (x 0 k) + 2 * (E * t ^ 2) := by
    intro k
    have h : radiusSq (x s k) ≤ 2 * radiusSq (x 0 k) + 2 * radiusSq (x s k - x 0 k) := by
      simp only [radiusSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Pi.sub_apply]
      nlinarith [sq_nonneg (x s k l - 2 * x 0 k l)]
    linarith [hmove k]
  have hz' : sumSq z = (∑ k, radiusSq (x 0 k)) + E := by
    simp only [sumSq, hz0, Finset.sum_add_distrib, hE]
  have hy : sumSq (incomingState ε s z) = (∑ k, radiusSq (x s k)) + E := by
    rw [incomingState_eq hz hf hu, sumSq, Finset.sum_add_distrib, ← hEu]
    rfl
  have hX : 0 ≤ ∑ k, radiusSq (x 0 k) := Finset.sum_nonneg fun _ _ => radiusSq_nonneg _
  have hsum : ∑ k, radiusSq (x s k)
      ≤ 2 * (∑ k, radiusSq (x 0 k)) + 2 * N * t ^ 2 * E := by
    refine (Finset.sum_le_sum fun k _ => hpos k).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hy, hz']
  have h1 : 0 ≤ (2 * N * t ^ 2) * (∑ k, radiusSq (x 0 k)) := mul_nonneg (by positivity) hX
  nlinarith [h1, hE0, hX]

/-- A Gaussian in the positions and velocities of all spheres but one, and one more velocity, is
integrable. -/
private theorem integrable_exp_param {b : ℝ} (hb : 0 < b) (i : Fin N) :
    Integrable (fun p : Others i × Space3 =>
      rexp (-b * ∑ k, (radiusSq (p.1 k).1 + radiusSq (p.1 k).2))
        * rexp (-b * radiusSq p.2)) (volume.prod volume) := by
  have h1 : Integrable fun a : Particle => rexp (-b * radiusSq a.1) * rexp (-b * radiusSq a.2) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_radiusSq hb).mul_prod (integrable_exp_neg_radiusSq hb)
  have h3 : Integrable fun q : Others i =>
      rexp (-b * ∑ k, (radiusSq (q k).1 + radiusSq (q k).2)) := by
    have h2 := Integrable.fintype_prod (ι := {k : Fin N // k ≠ i})
      (μ := fun _ => (volume : Measure Particle)) fun _ => h1
    rw [volume_pi]
    convert h2 using 2 with q
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr (by ext; simp) fun k _ => ?_
    rw [← Real.exp_add, mul_add]
  have : SFinite (volume : Measure (Others i)) := by infer_instance
  exact h3.mul_prod (integrable_exp_neg_radiusSq hb)

/-- The flux integrates Gaussians. -/
private theorem lintegral_contactMeasure_exp_lt_top (hij : i ≠ j) {b : ℝ}
    (hb : 0 < b) :
    ∫⁻ y, ENNReal.ofReal (rexp (-b * sumSq y)) ∂contactMeasure ε i j < ⊤ := by
  have hji : j ≠ i := hij.symm
  have hgm : Measurable fun y : State N => ENNReal.ofReal (rexp (-b * sumSq y)) :=
    ((measurable_sumSq.const_mul _).exp).ennreal_ofReal
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
  rw [lintegral_contactMeasureAll hji hgm, paramMeasure]
  have hsf : SFinite ((volume : Measure (Others i)).prod (volume : Measure Space3)) := by
    apply Measure.prod.instSFinite
  -- the integrand is bounded by a Gaussian with half the rate
  set c : ℝ := ε ^ 2 * (2 + 2 / b) with hc
  obtain ⟨G, hG⟩ : ∃ G : Others i × Space3 → ℝ, G = fun p : Others i × Space3 =>
      c * (rexp (-(b / 2) * ∑ k, (radiusSq (p.1 k).1 + radiusSq (p.1 k).2))
        * rexp (-(b / 2) * radiusSq p.2)) := ⟨_, rfl⟩
  have hGint : Integrable G (volume.prod volume) := by
    rw [hG]
    exact (integrable_exp_param (half_pos hb) i).const_mul c
  have hG0 : ∀ p, 0 ≤ G p := fun p => by
    have : 0 ≤ c := mul_nonneg (sq_nonneg ε) (by positivity)
    rw [hG]
    exact mul_nonneg this (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have hfin : ∫⁻ p : ContactParam i, ENNReal.ofReal (G p.1)
      ∂((volume : Measure (Others i)).prod (volume : Measure Space3)).prod (sphereMeasure 3)
      < ⊤ := by
    have h := hGint.comp_fst (sphereMeasure 3)
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p : ContactParam i => hG0 p.1)).1
      h.hasFiniteIntegral
  refine (lintegral_mono_ae ?_).trans_lt hfin
  refine (Measure.quasiMeasurePreserving_snd.ae ae_dotProduct_self_eq_one).mono fun p hp => ?_
  obtain ⟨⟨q, u⟩, n⟩ := p
  replace hp : n ⬝ᵥ n = 1 := hp
  dsimp only
  rw [contactWeight, ← ENNReal.ofReal_mul' (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only
  set T : ℝ := (∑ k, (radiusSq (q k).1 + radiusSq (q k).2)) + radiusSq u with hT
  have hT0 : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun _ _ =>
    add_nonneg (radiusSq_nonneg _) (radiusSq_nonneg _)) (radiusSq_nonneg _)
  have hjT : radiusSq u + radiusSq (q ⟨j, hji⟩).2 ≤ T := by
    have h := Finset.single_le_sum (f := fun k => radiusSq (q k).1 + radiusSq (q k).2)
      (fun _ _ => add_nonneg (radiusSq_nonneg _) (radiusSq_nonneg _))
      (Finset.mem_univ (⟨j, hji⟩ : {k : Fin N // k ≠ i}))
    have h0 := radiusSq_nonneg (q ⟨j, hji⟩).1
    rw [hT]
    linarith
  have hw : -((u - (q ⟨j, hji⟩).2) ⬝ᵥ n) ≤ 2 + T := by
    have h1 := abs_dotProduct_sub_le (v := u) (w := (q ⟨j, hji⟩).2) hp
    have h3 := neg_le_abs ((u - (q ⟨j, hji⟩).2) ⬝ᵥ n)
    linarith [radius_le_one_add_radiusSq u, radius_le_one_add_radiusSq (q ⟨j, hji⟩).2]
  have hsum : T ≤ sumSq (contactState ε i j hji q u n) := by
    have h := Fintype.sum_eq_add_sum_subtype_ne
      (fun k => radiusSq (contactState ε i j hji q u n k).1
        + radiusSq (contactState ε i j hji q u n k).2) i
    have h1 : radiusSq u ≤ radiusSq (contactState ε i j hji q u n i).1
        + radiusSq (contactState ε i j hji q u n i).2 := by
      rw [contactState, joinState_self]
      exact le_add_of_nonneg_left (radiusSq_nonneg _)
    have h2 : ∀ k : {k : Fin N // k ≠ i}, contactState ε i j hji q u n k = q k := fun k => by
      rw [contactState, joinState_of_ne _ _ k.2]
    simp only [h2] at h
    rw [sumSq, h, hT, add_comm]
    exact add_le_add h1 le_rfl
  have hexp : rexp (-b * sumSq (contactState ε i j hji q u n)) ≤ rexp (-b * T) :=
    exp_le_exp.2 (mul_le_mul_of_nonpos_left hsum (neg_nonpos.2 hb.le))
  have hbound : (2 + T) * rexp (-b * T) ≤ (2 + 2 / b) * rexp (-(b / 2) * T) := by
    have e : rexp (-b * T) = rexp (-(b / 2) * T) * rexp (-(b / 2) * T) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : rexp (-(b / 2) * T) ≤ 1 := exp_le_one_iff.2 (by
      have := mul_nonneg (half_pos hb).le hT0
      linarith)
    have h2 : T * rexp (-(b / 2) * T) ≤ 2 / b := by
      have h := mul_exp_neg_le_exp_neg_one (b / 2 * T)
      rw [← neg_mul] at h
      have h' : b / 2 * T * rexp (-(b / 2) * T) ≤ 1 :=
        h.trans (exp_le_one_iff.2 (by norm_num))
      rw [le_div_iff₀ hb]
      linarith
    have h3 : (2 + T) * rexp (-(b / 2) * T) ≤ 2 + 2 / b := by
      rw [add_mul]
      exact add_le_add (mul_le_of_le_one_right zero_le_two h1) h2
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le
  have hfinal : rexp (-(b / 2) * T)
      = rexp (-(b / 2) * ∑ k, (radiusSq (q k).1 + radiusSq (q k).2))
        * rexp (-(b / 2) * radiusSq u) := by
    rw [← Real.exp_add, hT, mul_add]
  calc ε ^ 2 * -((u - (q ⟨j, hji⟩).2) ⬝ᵥ n) * rexp (-b * sumSq (contactState ε i j hji q u n))
      ≤ ε ^ 2 * (2 + T) * rexp (-b * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg ε)) hexp (exp_pos _).le
          (mul_nonneg (sq_nonneg ε) (by linarith))
    _ = ε ^ 2 * ((2 + T) * rexp (-b * T)) := by ring
    _ ≤ ε ^ 2 * ((2 + 2 / b) * rexp (-(b / 2) * T)) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg ε)
    _ = G (q, u) := by
        simp only [hG, hc, hfinal]
        ring

/-- **Gaussian decay suffices** for the integrability on the boundary that the hierarchy assumes. -/
theorem integrable_comp_backState_of_gaussian (hε : 0 < ε) (hij : i ≠ j) {f₀ : State N → ℝ}
    (hf : Measurable f₀) {C β : ℝ} (hβ : 0 < β) (hC : ∀ z, |f₀ z| ≤ C * rexp (-β * sumSq z))
    (t : ℝ) :
    Integrable (fun p : ℝ × State N => f₀ (backState ε p.1 p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j)) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (exp_pos _)
  set K : ℝ := 2 * N * t ^ 2 + 2 with hK
  have hK0 : 0 < K := by positivity
  have hfm : Measurable fun p : ℝ × State N => f₀ (backState ε p.1 p.2) :=
    hf.comp (measurable_backState ε)
  have hae : ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j),
      ‖f₀ (backState ε p.1 p.2)‖ ≤ C * rexp (-(β / K) * sumSq p.2) := by
    have h1 := ae_mono (Measure.prod_mono
      (Measure.restrict_mono (μ := (volume : Measure ℝ)) (Ioc_subset_Ioi_self :
        Ioc (0 : ℝ) t ⊆ Ioi 0)
        le_rfl) (le_refl (contactMeasure (N := N) ε i j))) (ae_incomingState_backState hε hij)
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioc 0 t)).prod (contactMeasure (N := N) ε i j),
        p.1 ∈ Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1, h2] with p hp hpt
    have hle := sumSq_incomingState_le hp.1 hpt.1.le hpt.2
    rw [hp.2, ← hK] at hle
    rw [Real.norm_eq_abs]
    refine (hC _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC0)
    have h3 : β / K * sumSq p.2 ≤ β * sumSq (backState ε p.1 p.2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hK0, mul_assoc, mul_comm (sumSq _) K]
      exact mul_le_mul_of_nonneg_left hle hβ.le
    rw [neg_mul, neg_mul]
    exact neg_le_neg h3
  have hg : Integrable (fun p : ℝ × State N => C * rexp (-(β / K) * sumSq p.2))
      ((volume.restrict (Ioc 0 t)).prod (contactMeasure ε i j)) := by
    have h1 : Integrable (fun y : State N => rexp (-(β / K) * sumSq y)) (contactMeasure ε i j) :=
      ⟨((measurable_sumSq.const_mul _).exp).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (exp_pos _).le)).2
          (lintegral_contactMeasure_exp_lt_top hij (div_pos hβ hK0))⟩
    exact (h1.comp_snd (volume.restrict (Ioc (0 : ℝ) t))).const_mul C
  exact hg.mono' hfm.aestronglyMeasurable hae

end PhysicsMath.StatisticalMechanics.HardSpheres
