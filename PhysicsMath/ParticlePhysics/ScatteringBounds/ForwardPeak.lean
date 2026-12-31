module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Group.Tannery
public import PhysicsMath.ParticlePhysics.ScatteringBounds.Froissart

/-!
# The width of the forward peak

The absorptive part at the momentum transfer `t`, `A(t) = ∑ (2l+1) Im a_l P_l(1 + t/(2k²))`, has
at `t = 0` the logarithmic slope `b = ∑ (2l+1) l(l+1) Im a_l/(4k² ∑ (2l+1) Im a_l)`, and
`b ≥ σ_tot/(32π) - 1/(8k²)`: **a large cross section makes a narrow peak**.

## Physical assumptions
The conservation of probability for the partial waves, which gives `0 ≤ Im a_l ≤ 1`, and, for
the derivative, that the absorptive part converges at some `t₀ > 0` (analyticity in the momentum
transfer, as in `Froissart.lean`). Units `ħ = c = 1`.

## Main definitions
- `absorptiveAmplitude k a t`
- `forwardSlope k a`

## Main results
- `hasDerivWithinAt_absorptiveAmplitude`: the derivative at `t = 0`, from above
- `le_forwardSlope`: **`b ≥ σ_tot/(32π) - 1/(8k²)`**

## Not covered
The slope of the elastic differential cross section `dσ/dt`, which contains the real part; the
sharper constant of MacDowell and Martin, which uses the elastic cross section as well.

## References
- S. W. MacDowell, A. Martin, *Unitarity Bounds of the Scattering Amplitude and the Diffraction
  Peak*, Phys. Rev. **135**, B960 (1964), doi 10.1103/PhysRev.135.B960
-/

@[expose] public section

open Filter Set
open scoped Real Topology

namespace PhysicsMath.ParticlePhysics.ScatteringBounds

open Mathematics ParticlePhysics.WeakBosons

variable {a : ℕ → ℂ} {k t₀ : ℝ}

/-- **The absorptive part** `∑ (2l+1) Im a_l P_l(1 + t/(2k²))` at the momentum transfer `t`. -/
noncomputable def absorptiveAmplitude (k : ℝ) (a : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval (1 + t / (2 * k ^ 2))

/-- **The logarithmic slope** of the absorptive part at `t = 0`. -/
noncomputable def forwardSlope (k : ℝ) (a : ℕ → ℂ) : ℝ :=
  (∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im)
    / (4 * k ^ 2 * ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im)

/-- If the absorptive part converges at `z > 1`, the series of the slope converges. -/
theorem summable_slope {z : ℝ} (ha : ∀ l, IsElasticUnitary (a l)) (hz : 1 < z)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval z) :
    Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im := by
  have hz1 : 0 < z - 1 := sub_pos.2 hz
  have him : ∀ l, 0 ≤ (a l).im := fun l => im_nonneg_of_unitary (ha l)
  refine .of_nonneg_of_le (fun l => mul_nonneg (by positivity) (him l)) (fun l => ?_)
    (hs.mul_left (2 / (z - 1)))
  have h := mul_sub_one_le_eval_legendrePoly l hz.le
  have h' : (l : ℝ) * (l + 1) ≤ 2 / (z - 1) * (legendrePoly l).eval z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz1]
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity))
    (him l)).trans_eq ?_
  ring

/-- **The derivative of the absorptive part at `t = 0`** is
`∑ (2l+1) Im a_l l(l+1)/(4k²)`. -/
theorem hasDerivWithinAt_absorptiveAmplitude (ha : ∀ l, IsElasticUnitary (a l)) (hk : k ≠ 0)
    (ht : 0 < t₀)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (a l).im
      * (legendrePoly l).eval (1 + t₀ / (2 * k ^ 2))) :
    HasDerivWithinAt (absorptiveAmplitude k a)
      ((∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im) / (4 * k ^ 2)) (Ici 0) 0 := by
  have hk2 : 0 < 2 * k ^ 2 := mul_pos two_pos (pow_two_pos_of_ne_zero hk)
  set z : ℝ → ℝ := fun t => 1 + t / (2 * k ^ 2) with hz
  have hz1 : ∀ t, 0 ≤ t → 1 ≤ z t := fun t h => le_add_of_nonneg_right (div_nonneg h hk2.le)
  have him : ∀ l, 0 ≤ (a l).im := fun l => im_nonneg_of_unitary (ha l)
  have hu : IsUnitaryWaves a := isUnitaryWaves_of_summable ha (hz1 t₀ ht.le) hs
  -- the series converges for `0 ≤ t ≤ t₀`
  have hsum : ∀ t, 0 ≤ t → t ≤ t₀ → Summable fun l : ℕ =>
      (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval (z t) := fun t h0 h1 => by
    refine .of_nonneg_of_le (fun l => mul_nonneg (mul_nonneg (by positivity) (him l))
      (zero_le_one.trans (one_le_eval_legendrePoly l (hz1 t h0))))
      (fun l => mul_le_mul_of_nonneg_left (monotoneOn_eval_legendrePoly l (hz1 t h0)
        (hz1 t₀ ht.le) ?_) (mul_nonneg (by positivity) (him l))) hs
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h1 hk2.le)
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  set q : ℝ → ℕ → ℝ := fun t l =>
    (2 * (l : ℝ) + 1) * (a l).im * (((legendrePoly l).eval (z t) - 1) / t) with hq
  have key : Tendsto (fun t => ∑' l, q t l) (𝓝[>] 0)
      (𝓝 (∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (l * (l + 1) / 2 / (2 * k ^ 2)))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l => (2 * (l : ℝ) + 1) * (a l).im
      * (((legendrePoly l).eval (z t₀) - 1) / t₀)) ?_ (fun l => ?_) ?_
    · have h := (hs.sub hu.summable).mul_right t₀⁻¹
      refine h.congr fun l => ?_
      ring
    · have hd : HasDerivAt (fun t : ℝ => (legendrePoly l).eval (z t))
          (l * (l + 1) / 2 / (2 * k ^ 2)) 0 := by
        have h1 : HasDerivAt z (1 / (2 * k ^ 2)) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).div_const _).const_add 1
        have h0 : z 0 = 1 := by simp [hz]
        have h3 : HasDerivAt (fun x => (legendrePoly l).eval x) (l * (l + 1) / 2) (z 0) := by
          rw [h0]
          exact hasDerivAt_legendrePoly_one l
        have h2 := h3.comp (0 : ℝ) h1
        rwa [mul_one_div] at h2
      refine ((hd.tendsto_slope_zero_right).const_mul _).congr fun t => ?_
      have h0 : z 0 = 1 := by simp [hz]
      simp only [hq, zero_add, h0, legendrePoly_eval_one, smul_eq_mul, div_eq_inv_mul]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
        with t (h0 : 0 < t) (h1 : t < t₀) l
      have hle : z t ≤ z t₀ := add_le_add le_rfl (div_le_div_of_nonneg_right h1.le hk2.le)
      have hP : 0 ≤ (legendrePoly l).eval (z t) - 1 :=
        sub_nonneg.2 (one_le_eval_legendrePoly l (hz1 t h0.le))
      rw [hq, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (him l))
        (div_nonneg hP h0.le))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (him l))
      rw [div_le_div_iff₀ h0 ht]
      have h := eval_legendrePoly_sub_one_mul_le l (hz1 t h0.le) hle
      have e : ∀ u, z u - 1 = u / (2 * k ^ 2) := fun u => by
        rw [hz, add_sub_cancel_left]
      rw [e, e, mul_div_assoc', mul_div_assoc'] at h
      exact (div_le_div_iff_of_pos_right hk2).1 h
  have hval : ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (l * (l + 1) / 2 / (2 * k ^ 2))
      = (∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im) / (4 * k ^ 2) := by
    rw [← tsum_div_const]
    refine tsum_congr fun l => ?_
    ring
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
    with t (h0 : 0 < t) (h1 : t < t₀)
  have e0 : absorptiveAmplitude k a 0 = ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im := by
    refine tsum_congr fun l => ?_
    rw [zero_div, add_zero, legendrePoly_eval_one, mul_one]
  have e1 : absorptiveAmplitude k a t
      = ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im * (legendrePoly l).eval (z t) := rfl
  rw [slope_def_field, sub_zero, e0, e1, ← (hsum t h0.le h1.le).tsum_sub hu.summable,
    ← tsum_div_const]
  refine tsum_congr fun l => ?_
  simp only [hq]
  ring

/-- **A large cross section makes a narrow forward peak**:
`b ≥ σ_tot/(32π) - 1/(8k²)`. -/
theorem le_forwardSlope (ha : ∀ l, IsElasticUnitary (a l)) (hk : k ≠ 0)
    (hs : Summable fun l : ℕ => (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im) :
    totalCrossSection k a / (32 * π) - 1 / (8 * k ^ 2) ≤ forwardSlope k a := by
  have h := le_tsum_two_mul_add_one_mul (x := fun l => (a l).im)
    (fun l => im_nonneg_of_unitary (ha l)) (fun l => im_le_one_of_unitary (ha l)) hs
  set N := ∑' l : ℕ, (2 * (l : ℝ) + 1) * (a l).im with hN
  set T := ∑' l : ℕ, (2 * (l : ℝ) + 1) * (l * (l + 1)) * (a l).im with hT
  have hN0 : 0 ≤ N := tsum_nonneg fun l =>
    mul_nonneg (by positivity) (im_nonneg_of_unitary (ha l))
  have hk2 : 0 < k ^ 2 := pow_two_pos_of_ne_zero hk
  have e : totalCrossSection k a / (32 * π) - 1 / (8 * k ^ 2) = (N - 1) / (8 * k ^ 2) := by
    rw [totalCrossSection, ← hN]
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e, forwardSlope, ← hN, ← hT]
  rcases hN0.eq_or_lt with h0 | h0
  -- without absorption the slope is `0/0 = 0`
  · rw [← h0, mul_zero, div_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 8 * k ^ 2)]

end PhysicsMath.ParticlePhysics.ScatteringBounds
