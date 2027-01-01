module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The number of points of the cubic lattice in a large ball

The number of `n ∈ ℤ³` with `|n| ≤ r L`, divided by `L³`, tends to the volume `4πr³/3` of the ball
of radius `r` as `L → ∞`. Pure mathematics; no physical assumption is used.

## Main results
- `tendsto_card_lattice_ball_div_pow`
-/

@[expose] public section

open Real Filter MeasureTheory Set Module Submodule
open scoped Topology Pointwise

namespace PhysicsMath.Mathematics

/-- **The lattice points in a large ball**: `#{n ∈ ℤ³ : |n|/L ≤ r} / L³ → 4πr³/3`. -/
theorem tendsto_card_lattice_ball_div_pow {r : ℝ} (hr0 : 0 ≤ r) :
    Tendsto (fun L => (Nat.card {n : Fin 3 → ℤ // √(∑ i, (n i : ℝ) ^ 2) / L ≤ r} : ℝ) / L ^ 3)
      atTop (𝓝 (π * 4 / 3 * r ^ 3)) := by
  -- the ball of radius `r`
  set s : Set (Fin 3 → ℝ) := WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r
    with hs
  have hnorm : ∀ x : Fin 3 → ℝ, x ∈ s ↔ √(∑ i, x i ^ 2) ≤ r := fun x => by
    rw [hs, mem_preimage, mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simp
  have hconv : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hb : Bornology.IsBounded s := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := r)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr0]
    intro i
    refine le_trans ?_ ((hnorm x).1 hx)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  have hm : MeasurableSet s :=
    (PiLp.volume_preserving_toLp (Fin 3)).measurable Metric.isClosed_closedBall.measurableSet
  have hmono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨v, hv, rfl⟩
    have hy : 0 < y := hx.trans_le hxy
    have h0 : (0 : Fin 3 → ℝ) ∈ s := (hnorm 0).2 (by simpa using hr0)
    have h := hconv.smul_mem_of_zero_mem h0 hv
      (t := x / y) ⟨(div_pos hx hy).le, (div_le_one hy).2 hxy⟩
    refine ⟨(x / y) • v, h, ?_⟩
    change y • (x / y) • v = x • v
    rw [smul_smul, mul_div_cancel₀ _ hy.ne']
  have h := tendsto_card_div_pow_atTop_volume' s hb hm (hconv.addHaar_frontier volume) hmono
  have hvol : volume.real s = π * 4 / 3 * r ^ 3 := by
    rw [measureReal_def, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr0,
      ← ENNReal.ofReal_mul (pow_nonneg hr0 _), ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hvol] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  -- the lattice points of the ball
  set f : (Fin 3 → ℤ) → Fin 3 → ℝ := fun n => L⁻¹ • fun i => (n i : ℝ) with hf
  have hfi : Function.Injective f := fun a b hab => by
    funext i
    have := congrFun hab i
    simp only [hf, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast mul_left_cancel₀ (inv_ne_zero hL.ne') this
  have himage : s ∩ L⁻¹ • (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Set (Fin 3 → ℝ))
      = f '' {n | √(∑ i, (n i : ℝ) ^ 2) / L ≤ r} := by
    have hfreq : ∀ n : Fin 3 → ℤ, √(∑ i, (n i : ℝ) ^ 2) / L ≤ r ↔ f n ∈ s := fun n => by
      have e : √(∑ i, (f n i) ^ 2) = √(∑ i, (n i : ℝ) ^ 2) / L := by
        simp only [hf, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hL.le), inv_mul_eq_div]
      rw [hnorm, e]
    have hspan : ∀ x : Fin 3 → ℝ,
        x ∈ L⁻¹ • (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Set (Fin 3 → ℝ))
          ↔ ∃ n, f n = x := by
      intro x
      rw [mem_inv_smul_set_iff₀ hL.ne', SetLike.mem_coe,
        (Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ]
      constructor
      · intro h
        have h' : ∀ i, ∃ z : ℤ, (z : ℝ) = L * x i := fun i => by simpa using h i
        choose n hn using h'
        refine ⟨n, funext fun i => ?_⟩
        rw [hf]
        simp only [Pi.smul_apply, smul_eq_mul, hn i]
        rw [inv_mul_cancel_left₀ hL.ne']
      · rintro ⟨n, rfl⟩ i
        refine ⟨n i, ?_⟩
        simp [hf, mul_inv_cancel_left₀ hL.ne']
    ext x
    rw [mem_inter_iff, hspan]
    constructor
    · rintro ⟨hx, n, rfl⟩
      exact ⟨n, (hfreq n).2 hx, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨(hfreq n).1 hn, n, rfl⟩
  rw [himage, Nat.card_image_of_injective hfi, Fintype.card_fin]
  rfl

end PhysicsMath.Mathematics
