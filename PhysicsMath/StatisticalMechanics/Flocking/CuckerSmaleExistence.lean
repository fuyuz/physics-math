module

public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.RadialRetraction
public import PhysicsMath.StatisticalMechanics.Flocking.CuckerSmale

/-!
# The model of Cucker and Smale: existence of solutions

For a Lipschitz continuous bounded weight `ψ ≥ 0` the equations of `CuckerSmale.lean` have a
solution for all times from all initial data.

## Physical assumptions
Those of `CuckerSmale.lean`.

## Main results
- `exists_isCuckerSmale`
- `exists_isCuckerSmale_communicationWeight`

## References
- F. Cucker, S. Smale, *Emergent Behavior in Flocks*, IEEE Trans. Autom. Control **52**, 852 (2007)
-/

@[expose] public section

open Finset Set Filter Real MeasureTheory PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

namespace PhysicsMath.StatisticalMechanics.Flocking

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : ℝ} {ψ : ℝ → ℝ} {x v : ℝ → ι → E}

/-- The radial retraction is a monotone map. -/
private theorem inner_sub_radialRetraction_nonneg {R : ℝ} (hR : 0 < R) (a b : E) :
    0 ≤ ⟪a - b, radialRetraction R a - radialRetraction R b⟫ := by
  set f : ℝ → ℝ := fun s => R / max R s with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => div_nonneg hR.le (le_max_of_le_left hR.le)
  have hsf : ∀ s, f s * s = min s R * (R / R) := fun s => by
    rw [div_self hR.ne', mul_one, hf]
    rcases le_total s R with h | h
    · simp only [max_eq_left h, min_eq_left h, div_self hR.ne', one_mul]
    · have : s ≠ 0 := (hR.trans_le h).ne'
      simp only [max_eq_right h, min_eq_right h, div_mul_cancel₀ _ this]
  have mono : 0 ≤ (‖a‖ - ‖b‖) * (f ‖a‖ * ‖a‖ - f ‖b‖ * ‖b‖) := by
    rw [hsf, hsf, div_self hR.ne', mul_one, mul_one]
    rcases le_total ‖a‖ ‖b‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (min_le_min_right R h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (min_le_min_right R h))
  have cs := mul_le_mul_of_nonneg_left (real_inner_le_norm a b) (add_nonneg (hf0 ‖a‖) (hf0 ‖b‖))
  have e : ⟪a - b, radialRetraction R a - radialRetraction R b⟫
      = f ‖a‖ * ‖a‖ ^ 2 + f ‖b‖ * ‖b‖ ^ 2 - (f ‖a‖ + f ‖b‖) * ⟪a, b⟫ := by
    simp only [radialRetraction, inner_sub_left, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm a b, hf]
    ring
  rw [e]
  nlinarith

/-- A product of two bounded Lipschitz functions is Lipschitz. -/
private theorem lipschitzWith_smul_of_bounded {α F : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : α → ℝ} {g : α → F} {Lf Lg Cf Cg : NNReal}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g) (hfb : ∀ a, ‖f a‖ ≤ Cf)
    (hgb : ∀ a, ‖g a‖ ≤ Cg) : LipschitzWith (Cf * Lg + Lf * Cg) fun a => f a • g a := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have e : f a • g a - f b • g b = f a • (g a - g b) + (f a - f b) • g b := by
    rw [smul_sub, sub_smul]
    abel
  have h1 := hf.dist_le_mul a b
  have h2 := hg.dist_le_mul a b
  rw [dist_eq_norm] at h1 h2
  rw [dist_eq_norm, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul (hfb a) h2 (norm_nonneg _) Cf.coe_nonneg)
    (mul_le_mul h1 (hgb b) (norm_nonneg _) (mul_nonneg Lf.coe_nonneg dist_nonneg))).trans_eq ?_
  push_cast
  ring

/-- The equations with the velocities cut off at the radius `R` have a globally Lipschitz
right-hand side. -/
private theorem exists_lipschitzWith_cutoffField (K : ℝ) {L C : NNReal} (hψ : LipschitzWith L ψ)
    (hψ0 : ∀ r, 0 ≤ ψ r) (hψC : ∀ r, ψ r ≤ C) {R : ℝ} (hR0 : 0 < R) :
    ∃ M, LipschitzWith M fun z : (ι → E) × (ι → E) =>
      (fun i => radialRetraction R (z.2 i),
        fun i => alignment K ψ z.1 (fun j => radialRetraction R (z.2 j)) i) := by
  set ret : E → E := radialRetraction R with hret
  set G : (ι → E) × (ι → E) → (ι → E) × (ι → E) := fun z =>
    (fun i => ret (z.2 i), fun i => alignment K ψ z.1 (fun j => ret (z.2 j)) i) with hG
  change ∃ M, LipschitzWith M G
  have hsnd : ∀ i, LipschitzWith 1 fun z : (ι → E) × (ι → E) => z.2 i := fun i => by
    simpa [Function.comp_def] using (LipschitzWith.eval i).comp (LipschitzWith.prod_snd
      (α := ι → E) (β := ι → E))
  have hfst : ∀ i, LipschitzWith 1 fun z : (ι → E) × (ι → E) => z.1 i := fun i => by
    simpa [Function.comp_def] using (LipschitzWith.eval i).comp (LipschitzWith.prod_fst
      (α := ι → E) (β := ι → E))
  have hretv : ∀ i, LipschitzWith 2 fun z : (ι → E) × (ι → E) => ret (z.2 i) := fun i => by
    simpa [Function.comp_def, hret] using (lipschitzWith_radialRetraction hR0).comp (hsnd i)
  have h1 : LipschitzWith 2 fun z : (ι → E) × (ι → E) => fun i => ret (z.2 i) :=
    LipschitzWith.of_dist_le_mul fun a b =>
      (dist_pi_le_iff (by positivity)).2 fun i => (hretv i).dist_le_mul a b
  have h2 : ∀ i j : ι, ∃ M, LipschitzWith M fun z : (ι → E) × (ι → E) =>
      ψ ‖z.1 j - z.1 i‖ • (ret (z.2 j) - ret (z.2 i)) := fun i j => by
    refine ⟨_, lipschitzWith_smul_of_bounded (Cf := C) (Cg := 2 * R.toNNReal)
      (hψ.comp ((hfst j).sub (hfst i)).norm) ((hretv j).sub (hretv i))
      (fun z => ?_) fun z => ?_⟩
    · rw [Real.norm_of_nonneg (hψ0 _)]
      exact hψC _
    · push_cast
      rw [Real.coe_toNNReal _ hR0.le, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_radialRetraction_le hR0 _)
        (norm_radialRetraction_le hR0 _))
  choose Mij hMij using h2
  have h3 : ∀ i, LipschitzWith (‖K / Fintype.card ι‖₊ * ∑ j, Mij i j)
      fun z : (ι → E) × (ι → E) => alignment K ψ z.1 (fun j => ret (z.2 j)) i := fun i => by
    have hs : LipschitzWith (∑ j, Mij i j) fun z : (ι → E) × (ι → E) =>
        ∑ j, ψ ‖z.1 j - z.1 i‖ • (ret (z.2 j) - ret (z.2 i)) := by
      classical
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [sum_insert ha]
        exact (hMij i a).add ih
    exact (lipschitzWith_smul (K / Fintype.card ι : ℝ)).comp hs
  refine ⟨max 2 (univ.sup fun i => ‖K / Fintype.card ι‖₊ * ∑ j, Mij i j),
    h1.prodMk (LipschitzWith.of_dist_le_mul fun a b => ?_)⟩
  refine (dist_pi_le_iff (by positivity)).2 fun i => ((h3 i).dist_le_mul a b).trans
    (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact_mod_cast le_sup (f := fun i => ‖K / Fintype.card ι‖₊ * ∑ j, Mij i j) (mem_univ i)

/-- **The solution exists for all times** `t ≥ 0`, from any initial positions and velocities, if
the weight is Lipschitz, nonnegative and bounded. -/
theorem exists_isCuckerSmale [CompleteSpace E] (hK : 0 ≤ K) {L C : NNReal}
    (hψ : LipschitzWith L ψ) (hψ0 : ∀ r, 0 ≤ ψ r) (hψC : ∀ r, ψ r ≤ C) (x₀ v₀ : ι → E) :
    ∃ x v : ℝ → ι → E, x 0 = x₀ ∧ v 0 = v₀ ∧ IsCuckerSmale K ψ x v := by
  set R := √(∑ i, ‖v₀ i‖ ^ 2) + 1 with hR
  have hR0 : 0 < R := add_pos_of_nonneg_of_pos (sqrt_nonneg _) one_pos
  set ret : E → E := radialRetraction R with hret
  -- the field with the velocities cut off at `R` is globally Lipschitz
  set G : (ι → E) × (ι → E) → (ι → E) × (ι → E) := fun z =>
    (fun i => ret (z.2 i), fun i => alignment K ψ z.1 (fun j => ret (z.2 j)) i) with hG
  obtain ⟨M, hM⟩ : ∃ M, LipschitzWith M G :=
    exists_lipschitzWith_cutoffField K hψ hψ0 hψC hR0
  obtain ⟨Z, -, hZ0, hZ⟩ := exists_isTame_flow (P := (ι → E) × (ι → E)) (b := fun _ => G)
    (hM.continuous.comp continuous_snd) fun _ => hM
  set z : ℝ → (ι → E) × (ι → E) := fun t => Z t (x₀, v₀) with hz
  have hzd : ∀ t, HasDerivAt z (G (z t)) t := fun t => hZ (x₀, v₀) t
  have hz0 : z 0 = (x₀, v₀) := hZ0 _
  have hx : ∀ t i, HasDerivAt (fun s => (z s).1 i) (ret ((z t).2 i)) t := fun t i =>
    hasDerivAt_pi.1 (hzd t).fst i
  have hv : ∀ t i, HasDerivAt (fun s => (z s).2 i)
      (alignment K ψ (z t).1 (fun j => ret ((z t).2 j)) i) t := fun t i =>
    hasDerivAt_pi.1 (hzd t).snd i
  -- the sum of the squared velocities does not increase, so the cut-off never acts
  have hen : ∀ t, HasDerivAt (fun s => ∑ i, ‖(z s).2 i‖ ^ 2)
      (∑ i, 2 * ⟪(z t).2 i, alignment K ψ (z t).1 (fun j => ret ((z t).2 j)) i⟫) t := fun t =>
    HasDerivAt.fun_sum fun i _ => (hv t i).norm_sq
  have hneg : ∀ (X V : ι → E),
      ∑ i, 2 * ⟪V i, alignment K ψ X (fun j => ret (V j)) i⟫ ≤ 0 := by
    intro X V
    set c := K / Fintype.card ι with hc
    have hc0 : 0 ≤ c := div_nonneg hK (Nat.cast_nonneg _)
    have h1 : ∑ i, ⟪V i, alignment K ψ X (fun j => ret (V j)) i⟫
        = c * ∑ i, ∑ j, ψ ‖X j - X i‖ * ⟪V i, ret (V j) - ret (V i)⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [alignment, inner_smul_right, inner_sum, hc]
    have h2 : ∑ i, ∑ j, (ψ ‖X j - X i‖ * ⟪V i, ret (V j) - ret (V i)⟫
        + ψ ‖X j - X i‖ * ⟪V j - V i, ret (V j) - ret (V i)⟫ / 2) = 0 := by
      refine sum_sum_antisymm (M := ℝ) _ fun i j => ?_
      rw [norm_sub_rev (X i)]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have h3 : 0 ≤ ∑ i, ∑ j, ψ ‖X j - X i‖ * ⟪V j - V i, ret (V j) - ret (V i)⟫ / 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => div_nonneg
        (mul_nonneg (hψ0 _) (inner_sub_radialRetraction_nonneg hR0 _ _)) zero_le_two
    simp only [sum_add_distrib] at h2
    rw [← mul_sum, h1]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith))
  have hbound : ∀ t, 0 ≤ t → ∀ i, ret ((z t).2 i) = (z t).2 i := by
    intro t ht i
    have anti := antitone_of_hasDerivAt_nonpos hen fun s => hneg _ _
    have h1 := anti ht
    simp only [hz0] at h1
    have h2 : ‖(z t).2 i‖ ^ 2 ≤ ∑ i, ‖v₀ i‖ ^ 2 :=
      (single_le_sum (f := fun i => ‖(z t).2 i‖ ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ i)).trans h1
    exact radialRetraction_of_norm_le hR0
      ((le_sqrt_of_sq_le h2).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨fun t => (z t).1, fun t => (z t).2, by simp [hz0], by simp [hz0],
    fun t ht i => ?_, fun t ht i => ?_⟩
  · exact hbound t ht i ▸ (hx t i).hasDerivWithinAt
  · have h := (hv t i).hasDerivWithinAt (s := Ici 0)
    simp only [hbound t ht] at h
    exact h

/-- With the weight of Cucker and Smale the solution exists for all times. -/
theorem exists_isCuckerSmale_communicationWeight [CompleteSpace E] (hK : 0 ≤ K) {β : ℝ}
    (hβ : 0 ≤ β) (x₀ v₀ : ι → E) :
    ∃ x v : ℝ → ι → E, x 0 = x₀ ∧ v 0 = v₀ ∧ IsCuckerSmale K (communicationWeight β) x v := by
  refine exists_isCuckerSmale hK (C := 1) (lipschitzWith_communicationWeight hβ)
    (fun r => (communicationWeight_pos _ _).le) (fun r => ?_) x₀ v₀
  exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _)) (neg_nonpos.2 hβ)

end PhysicsMath.StatisticalMechanics.Flocking
