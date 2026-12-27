module

public import PhysicsMath.StatisticalMechanics.IdealGases.BlackBody
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Counting the modes of light

The running waves in a cube of side `L` with periodic boundary conditions have the wave vectors
`2πn/L`, `n ∈ ℤ³`, the frequencies `ω = c |2πn/L|`, and two polarizations each. The number of
modes with frequency at most `ω`, divided by the volume `L³`, tends to `ω³/(3π²c³)` as `L → ∞`.
Its derivative is the density of modes `ω²/(π²c³)` that
`StatisticalMechanics/IdealGases/BlackBody.lean` takes as an input.

## Physical assumptions
The wave vectors allowed by the boundary conditions, the relation `ω = c|k|` and the two
polarizations are inputs, properties of the plane wave solutions of the vacuum Maxwell equations.
They are not derived here.

## Not covered
Standing waves in a cavity with reflecting walls, and cavities of other shapes (Weyl's law).

## Main results
- `tendsto_photonNumber_div_volume`
- `hasDerivAt_integratedPhotonDensity`: its derivative is `photonModeDensity`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §52
-/

@[expose] public section

open Real Filter MeasureTheory Set Module Submodule PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology Pointwise

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-- The frequency `c |2πn/L|` of the running wave with integer vector `n` in a cube of side `L`. -/
noncomputable def photonFrequency (c L : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  c * (2 * π * √(∑ i, (n i : ℝ) ^ 2) / L)

/-- The number of modes, both polarizations counted, with frequency at most `w`. -/
noncomputable def photonNumber (c L w : ℝ) : ℕ :=
  Nat.card {p : (Fin 3 → ℤ) × Fin 2 // photonFrequency c L p.1 ≤ w}

/-- The limit of the number of modes per volume. -/
noncomputable def integratedPhotonDensity (c w : ℝ) : ℝ := w ^ 3 / (3 * π ^ 2 * c ^ 3)

/-- The derivative of the number of modes per volume is `ω²/(π² c³)`. -/
theorem hasDerivAt_integratedPhotonDensity (c w : ℝ) :
    HasDerivAt (integratedPhotonDensity c) (photonModeDensity c w) w := by
  refine ((hasDerivAt_pow 3 w).div_const (3 * π ^ 2 * c ^ 3)).congr_deriv ?_
  rw [photonModeDensity]
  push_cast
  ring

/-- **Counting the modes of light**: `N(ω)/V → ω³/(3π²c³)`. -/
theorem tendsto_photonNumber_div_volume {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    Tendsto (fun L => (photonNumber c L w : ℝ) / L ^ 3) atTop
      (𝓝 (integratedPhotonDensity c w)) := by
  set r : ℝ := w / (2 * π * c) with hr
  have h2πc : 0 < 2 * π * c := by have := pi_pos; positivity
  have hr0 : 0 ≤ r := div_nonneg hw h2πc.le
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
  have hlim := h.const_mul 2
  have e : 2 * volume.real s = integratedPhotonDensity c w := by
    rw [hvol, integratedPhotonDensity, hr]
    have := pi_ne_zero
    have := hc.ne'
    field_simp
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  -- the lattice points of the ball
  set f : (Fin 3 → ℤ) → Fin 3 → ℝ := fun n => L⁻¹ • fun i => (n i : ℝ) with hf
  have hfi : Function.Injective f := fun a b hab => by
    funext i
    have := congrFun hab i
    simp only [hf, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast mul_left_cancel₀ (inv_ne_zero hL.ne') this
  have himage : s ∩ L⁻¹ • (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Set (Fin 3 → ℝ))
      = f '' {n | photonFrequency c L n ≤ w} := by
    have hfreq : ∀ n, photonFrequency c L n ≤ w ↔ f n ∈ s := fun n => by
      have e : √(∑ i, (f n i) ^ 2) = √(∑ i, (n i : ℝ) ^ 2) / L := by
        simp only [hf, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hL.le), inv_mul_eq_div]
      rw [hnorm, e, hr, photonFrequency, le_div_iff₀ h2πc]
      have : c * (2 * π * √(∑ i, (n i : ℝ) ^ 2) / L)
          = √(∑ i, (n i : ℝ) ^ 2) / L * (2 * π * c) := by ring
      rw [this]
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
  have hcard : photonNumber c L w = Nat.card {n // photonFrequency c L n ≤ w} * 2 := by
    rw [photonNumber, Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun n => photonFrequency c L n ≤ w) (β := Fin 2)), Nat.card_prod, Nat.card_fin]
  rw [himage, Nat.card_image_of_injective hfi, hcard, Fintype.card_fin]
  change 2 * ((Nat.card {n // photonFrequency c L n ≤ w} : ℝ) / L ^ 3) = _
  push_cast
  ring

end PhysicsMath.CondensedMatter.LatticeVibrations
