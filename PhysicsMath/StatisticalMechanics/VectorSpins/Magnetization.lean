module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import PhysicsMath.Mathematics.LipschitzSubsequence
public import PhysicsMath.Mathematics.LogConvexLaplace
public import PhysicsMath.StatisticalMechanics.VectorSpins.LongRangeOrder

/-!
# Spontaneous magnetization

Griffiths' argument. In a field `b` along the unit vector `e` the gain in pressure per site is
`p_L(b) = L^{-d} log ⟨exp (b ∑_x φ_x · e)⟩`. It is convex, even, `p_L(0) = 0` and
`|p_L(b)| ≤ |b|`. For `d ≥ 3` and `β > N`, long-range order gives `p_L(b) ≥ m |b| - c / L^d` with
`m > 0` and `c` independent of `L`. So every limit `p` of the `p_L` along tori of growing size has
a corner at `b = 0`: its slope jumps from at most `-m` to at least `m`. The magnet is magnetized
without a field, in either direction. In the same range of `β` the susceptibility
`L^d ⟨(M · e)²⟩` grows like the volume.

## Physical assumptions
Those of `Basic.lean`, and a measure `ν` of one spin that is invariant under the orthogonal maps
of `ℝ^N`, for instance `unitSphereMeasure N` (`±1` for `N = 1`). The coupling to the field,
`-b ∑_x φ_x · e` in `β H`, is an input that describes the system.

## Main definitions
- `fieldPressure L ν β e b`: `p_L(b)`

## Main results
- `convexOn_fieldPressure`, `fieldPressure_neg`, `lipschitzWith_fieldPressure`
- `torusMean_sq_inner_magnetization`: `⟨(M · e)²⟩ = ⟨‖M‖²⟩ / N`
- `le_fieldPressure`: the lower bound `p_L(b) ≥ m |b| - c / L^d`
- `corner_of_tendsto_fieldPressure`: **spontaneous magnetization**, every limit of the pressures
  has a corner at `b = 0`
- `exists_tendsto_fieldPressure`: such limits exist
- `le_volume_mul_torusMean_sq_inner_magnetization`: the susceptibility

## Not covered
Uniqueness of the limit of `p_L`, and the infinite-volume states with magnetization.

## References
- R. B. Griffiths, *Spontaneous Magnetization in Idealized Ferromagnets*, Phys. Rev. **152**, 240
  (1966)
- J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Commun. Math. Phys. **50**, 79 (1976)
-/

@[expose] public section

open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.CondensedMatter.LatticeVibrations
  PhysicsMath.Mathematics

variable {d N : ℕ} {ν : Measure (Spin N)} {β : ℝ} {e : Spin N}

/-- The gain in pressure per site, `L^{-d} log ⟨exp (b ∑_x φ_x · e)⟩`, from the field `b` along
`e` on the torus `(ℤ/L)^d`. -/
noncomputable def fieldPressure {d : ℕ} (L : ℕ) [NeZero L] (ν : Measure (Spin N)) (β : ℝ)
    (e : Spin N) (b : ℝ) : ℝ :=
  ((L : ℝ) ^ d)⁻¹
    * log (torusMean ν β fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ))

variable {L : ℕ} [NeZero L]

private theorem continuous_fieldSum (e : Spin N) :
    Continuous fun φ : Site d L → Spin N => ∑ x, ⟪φ x, e⟫_ℝ :=
  continuous_finsetSum _ fun x _ => (continuous_apply x).inner continuous_const

private theorem continuous_exp_fieldSum (e : Spin N) (b : ℝ) :
    Continuous fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ) :=
  continuous_exp.comp (continuous_const.mul (continuous_fieldSum e))

/-- There is no unit vector without components. -/
private theorem pos_of_norm_eq_one (he : ‖e‖ = 1) : 0 < N := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  subst h0
  rw [Subsingleton.elim e 0, norm_zero] at he
  exact zero_ne_one he

/-- `∑_x φ_x · e = L^d (M · e)`. -/
private theorem fieldSum_eq (e : Spin N) (φ : Site d L → Spin N) :
    ∑ x, ⟪φ x, e⟫_ℝ = (L : ℝ) ^ d * ⟪magnetization φ, e⟫_ℝ := by
  have hV : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [magnetization, real_inner_smul_left, sum_inner, mul_inv_cancel_left₀ hV]

private theorem abs_fieldSum_le (he : ‖e‖ = 1) {φ : Site d L → Spin N} (hφ : ∀ x, ‖φ x‖ = 1) :
    |∑ x, ⟪φ x, e⟫_ℝ| ≤ (L : ℝ) ^ d := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans_eq
    ?_)
  · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hφ, he, mul_one])
  · rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow]

private theorem abs_inner_magnetization_le_one (he : ‖e‖ = 1) {φ : Site d L → Spin N}
    (hφ : ∀ x, ‖φ x‖ = 1) : |⟪magnetization φ, e⟫_ℝ| ≤ 1 := by
  have hV : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  have h := abs_fieldSum_le he hφ
  rw [fieldSum_eq, abs_mul, abs_of_pos hV] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hV

variable [IsFiniteMeasure ν]

/-- Both signs of the field give the same expectation value. -/
private theorem torusMean_exp_fieldSum_neg (hrot : IsRotationInvariant ν) (e : Spin N) (b : ℝ) :
    torusMean ν β (fun φ : Site d L → Spin N => exp (-b * ∑ x, ⟪φ x, e⟫_ℝ))
      = torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)) := by
  have h := torusMean_comp_isometry (d := d) (L := L) (β := β) hrot (LinearIsometryEquiv.neg ℝ)
    fun φ => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)
  simpa only [LinearIsometryEquiv.coe_neg, inner_neg_left, sum_neg_distrib, mul_neg,
    ← neg_mul] using h

variable [NeZero ν]

private theorem torusMean_exp_fieldSum_pos (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (b : ℝ) (e : Spin N) :
    0 < torusMean ν β fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ) := by
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  rw [torusMean, spinMean_eq_div]
  refine div_pos ?_ (statePartitionFunction_pos hν hE)
  simp only [← exp_add]
  exact integral_exp_pos (integrable_of_continuous hν (continuous_exp.comp
    ((continuous_const.mul hE).add (continuous_const.mul (continuous_fieldSum e)))))

theorem fieldPressure_zero (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) :
    fieldPressure (d := d) L ν β e 0 = 0 := by
  rw [fieldPressure, torusMean]
  simp only [zero_mul, exp_zero]
  rw [spinMean_const hν (continuous_torusEnergy (d := d) (L := L)), log_one, mul_zero]

/-- **The pressure is Lipschitz** with constant one: `|M · e| ≤ 1`. -/
theorem lipschitzWith_fieldPressure (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (he : ‖e‖ = 1) :
    LipschitzWith 1 (fieldPressure (d := d) L ν β e) := by
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  have hN : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  refine LipschitzWith.of_le_add fun a b => ?_
  have hle : torusMean ν β (fun φ : Site d L → Spin N => exp (a * ∑ x, ⟪φ x, e⟫_ℝ))
      ≤ exp (dist a b * (L : ℝ) ^ d)
        * torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)) := by
    rw [torusMean, torusMean, ← spinMean_const_mul]
    refine spinMean_mono hν hE (continuous_exp_fieldSum e a)
      (continuous_const.mul (continuous_exp_fieldSum e b)) fun φ hφ => ?_
    rw [← exp_add, exp_le_exp, Real.dist_eq]
    have h : (a - b) * ∑ x, ⟪φ x, e⟫_ℝ ≤ |a - b| * (L : ℝ) ^ d := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_fieldSum_le he hφ) (abs_nonneg _)
    linear_combination h
  have h := log_le_log (torusMean_exp_fieldSum_pos hν a e) hle
  rw [log_mul (exp_pos _).ne' (torusMean_exp_fieldSum_pos hν b e).ne', log_exp] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hN.le)
  rw [mul_add, mul_left_comm, inv_mul_cancel₀ hN.ne', mul_one] at h'
  rw [fieldPressure, fieldPressure]
  linear_combination h'

/-- **The pressure is convex** in the field: Hölder's inequality. -/
theorem convexOn_fieldPressure (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (e : Spin N) :
    ConvexOn ℝ Set.univ (fieldPressure (d := d) L ν β e) := by
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
  set π₀ := Measure.pi fun _ : Site d L => ν with hπ
  set I : ℝ → ℝ := fun b => ∫ φ, exp (-β * torusEnergy φ + b * ∑ z, ⟪φ z, e⟫_ℝ) ∂π₀ with hI
  have hint : ∀ b : ℝ, Integrable
      (fun φ => exp (-β * torusEnergy φ + b * ∑ z, ⟪φ z, e⟫_ℝ)) π₀ := fun b =>
    integrable_of_continuous hν (continuous_exp.comp
      ((continuous_const.mul hE).add (continuous_const.mul (continuous_fieldSum e))))
  have hIpos : ∀ b, 0 < I b := fun b => integral_exp_pos (hint b)
  have hp : ∀ b, fieldPressure (d := d) L ν β e b
      = ((L : ℝ) ^ d)⁻¹ * (log (I b) - log (statePartitionFunction π₀ torusEnergy β)) := by
    intro b
    rw [fieldPressure, torusMean, spinMean_eq_div]
    simp only [← exp_add]
    rw [log_div (hIpos b).ne' (statePartitionFunction_pos hν hE).ne']
  have hlog := log_le_log (hIpos _)
    (integral_exp_add_mul_le_rpow ha hc hac (hint x) (hint y))
  rw [log_mul (rpow_pos_of_pos (hIpos _) _).ne' (rpow_pos_of_pos (hIpos _) _).ne',
    log_rpow (hIpos _), log_rpow (hIpos _)] at hlog
  simp only [smul_eq_mul, hp]
  have h := mul_le_mul_of_nonneg_left hlog
    (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) d))
  obtain rfl : c = 1 - a := by linarith
  linear_combination h

omit [NeZero ν] in
/-- **The pressure is even** in the field. -/
theorem fieldPressure_neg (hrot : IsRotationInvariant ν) (b : ℝ) :
    fieldPressure (d := d) L ν β e (-b) = fieldPressure (d := d) L ν β e b := by
  rw [fieldPressure, fieldPressure, torusMean_exp_fieldSum_neg hrot]

/-! ### The second moment along one direction -/

omit [NeZero ν] in
/-- **Every direction carries the same share**: `⟨(M · e)²⟩ = ⟨‖M‖²⟩ / N`. -/
theorem torusMean_sq_inner_magnetization (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hrot : IsRotationInvariant ν)
    (he : ‖e‖ = 1) :
    torusMean ν β (fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ ^ 2)
      = torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) / N := by
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  have hc : ∀ a : Spin N, Continuous fun φ : Site d L → Spin N => ⟪magnetization φ, a⟫_ℝ ^ 2 :=
    fun a => (continuous_magnetization.inner continuous_const).pow 2
  have hj : ∀ j : Fin N,
      torusMean ν β (fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ ^ 2)
        = torusMean ν β (fun φ : Site d L → Spin N =>
          ⟪magnetization φ, EuclideanSpace.single j 1⟫_ℝ ^ 2) := by
    intro j
    set u : Spin N := EuclideanSpace.single j 1 with hu
    set R := (ℝ ∙ (e - u))ᗮ.reflection with hR
    have hRe : R e = u := Submodule.reflection_sub (by rw [he, hu, PiLp.norm_single, norm_one])
    have h := torusMean_comp_isometry (d := d) (L := L) (β := β) hrot R
      fun φ => ⟪magnetization φ, u⟫_ℝ ^ 2
    have hM : ∀ φ : Site d L → Spin N, ⟪magnetization (fun x => R (φ x)), u⟫_ℝ
        = ⟪magnetization φ, e⟫_ℝ := fun φ => by
      have h1 : magnetization (fun x => R (φ x)) = R (magnetization φ) := by
        simp only [magnetization, map_smul, map_sum]
      rw [h1, ← hRe, R.inner_map_map]
    simp only [hM] at h
    exact h
  have hsum : ∑ j : Fin N, torusMean ν β (fun φ : Site d L → Spin N =>
        ⟪magnetization φ, EuclideanSpace.single j 1⟫_ℝ ^ 2)
      = torusMean ν β (fun φ : Site d L → Spin N => ‖magnetization φ‖ ^ 2) := by
    simp only [torusMean]
    rw [← spinMean_sum univ hν hE fun j => hc _]
    refine spinMean_congr hν fun φ _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_congr rfl fun j _ => by
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pos_of_norm_eq_one he).ne'
  rw [eq_div_iff hN, ← hsum, sum_congr rfl fun j _ => (hj j).symm, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **The second moment of the magnetization** along `e` is at least `(1 - N/β)/N`. -/
theorem le_torusMean_sq_inner_magnetization (hd : 3 ≤ d) (hL : Even L)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hrot : IsRotationInvariant ν) (he : ‖e‖ = 1) (hβ : 0 < β) :
    (1 - N / β) / N
      ≤ torusMean ν β (fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ ^ 2) := by
  rw [torusMean_sq_inner_magnetization hν hrot he]
  exact div_le_div_of_nonneg_right (le_torusMean_norm_sq_magnetization hd hL hν hβ)
    (Nat.cast_nonneg _)

/-- **The susceptibility grows like the volume** for `β > N`: `L^d ⟨(M · e)²⟩ ≥ L^d (1 - N/β)/N`. -/
theorem le_volume_mul_torusMean_sq_inner_magnetization (hd : 3 ≤ d) (hL : Even L)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hrot : IsRotationInvariant ν) (he : ‖e‖ = 1) (hβ : 0 < β) :
    (L : ℝ) ^ d * ((1 - N / β) / N)
      ≤ (L : ℝ) ^ d
        * torusMean ν β (fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ ^ 2) :=
  mul_le_mul_of_nonneg_left (le_torusMean_sq_inner_magnetization hd hL hν hrot he hβ)
    (pow_nonneg (Nat.cast_nonneg _) _)

/-! ### The corner of the pressure -/

/-- `e^{tm} (X² - m²) ≤ e^{tX} + e^{-tX}` for `|X| ≤ 1`: below `|X| = m` the left side is negative,
and above it `e^{tm} ≤ e^{t|X|}`. -/
private theorem exp_mul_sq_sub_sq_le {t m X : ℝ} (ht : 0 ≤ t) (hX : |X| ≤ 1) :
    exp (t * m) * (X ^ 2 - m ^ 2) ≤ exp (t * X) + exp (-(t * X)) := by
  have habs : exp (t * |X|) ≤ exp (t * X) + exp (-(t * X)) := by
    rcases abs_cases X with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (exp_pos _).le
    · rw [mul_neg]
      exact le_add_of_nonneg_left (exp_pos _).le
  refine le_trans ?_ habs
  rw [← sq_abs X]
  rcases le_total m |X| with h | h
  · have h1 : |X| ^ 2 - m ^ 2 ≤ 1 := by
      linarith [pow_le_one₀ (n := 2) (abs_nonneg X) hX, sq_nonneg m]
    exact (mul_le_of_le_one_right (exp_pos _).le h1).trans
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht))
  · have h1 : |X| ^ 2 - m ^ 2 ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ (abs_nonneg _) h 2)
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h1).trans (exp_pos _).le

/-- **The pressure has at least the slope `m = √((1 - N/β)/(2N))`** on both sides, up to
`c / L^d`. -/
theorem le_fieldPressure (hd : 3 ≤ d) (hL : Even L) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (hrot : IsRotationInvariant ν) (he : ‖e‖ = 1) (hN : (N : ℝ) < β) (b : ℝ) :
    √((1 - N / β) / N / 2) * |b| - log (4 / ((1 - N / β) / N)) / (L : ℝ) ^ d
      ≤ fieldPressure (d := d) L ν β e b := by
  have hN0 : 0 < N := pos_of_norm_eq_one he
  have hβ : 0 < β := (Nat.cast_nonneg N).trans_lt hN
  set m2 : ℝ := (1 - N / β) / N with hm2
  set m : ℝ := √(m2 / 2) with hm
  have hm2pos : 0 < m2 := div_pos (sub_pos.2 ((div_lt_one hβ).2 hN)) (Nat.cast_pos.2 hN0)
  have hmsq : m ^ 2 = m2 / 2 := sq_sqrt (by positivity)
  have hV : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  -- by evenness it suffices to treat `b ≥ 0`
  wlog hb : 0 ≤ b generalizing b
  · have h := this (-b) (by linarith)
    rwa [abs_neg, fieldPressure_neg hrot] at h
  have hE := continuous_torusEnergy (d := d) (L := L) (N := N)
  set t := b * (L : ℝ) ^ d with ht
  have hX : Continuous fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ :=
    continuous_magnetization.inner continuous_const
  -- the second moment of the magnetization bounds the exponential moment from below
  have hmean : exp (t * m) * (m2 / 2)
      ≤ 2 * torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)) := by
    have h1 : torusMean ν β (fun φ : Site d L → Spin N =>
          exp (t * m) * ⟪magnetization φ, e⟫_ℝ ^ 2 + -(exp (t * m) * m ^ 2))
        ≤ torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)
          + exp (-b * ∑ x, ⟪φ x, e⟫_ℝ)) := by
      refine spinMean_mono hν hE ((continuous_const.mul (hX.pow 2)).add continuous_const)
        ((continuous_exp_fieldSum e b).add (continuous_exp_fieldSum e (-b))) fun φ hφ => ?_
      have h := exp_mul_sq_sub_sq_le (m := m) (mul_nonneg hb hV.le)
        (abs_inner_magnetization_le_one he hφ)
      rw [← ht] at h
      rwa [← mul_neg, ← mul_add, ← sub_eq_add_neg, neg_mul, fieldSum_eq, ← mul_assoc, ← ht]
    have h2 : torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)
          + exp (-b * ∑ x, ⟪φ x, e⟫_ℝ))
        = 2 * torusMean ν β (fun φ : Site d L → Spin N => exp (b * ∑ x, ⟪φ x, e⟫_ℝ)) := by
      rw [torusMean, spinMean_add hν hE (continuous_exp_fieldSum e b)
        (continuous_exp_fieldSum e (-b)), ← torusMean, ← torusMean,
        torusMean_exp_fieldSum_neg hrot, two_mul]
    have h3 : torusMean ν β (fun φ : Site d L → Spin N =>
          exp (t * m) * ⟪magnetization φ, e⟫_ℝ ^ 2 + -(exp (t * m) * m ^ 2))
        = exp (t * m)
          * (torusMean ν β (fun φ : Site d L → Spin N => ⟪magnetization φ, e⟫_ℝ ^ 2)
            - m ^ 2) := by
      rw [torusMean, spinMean_add hν hE (f := fun φ : Site d L → Spin N =>
        exp (t * m) * ⟪magnetization φ, e⟫_ℝ ^ 2) (continuous_const.mul (hX.pow 2))
        continuous_const, spinMean_const_mul, spinMean_const hν hE, ← torusMean, ← mul_neg,
        ← mul_add, ← sub_eq_add_neg]
    rw [h2, h3] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) h1
    have h := le_torusMean_sq_inner_magnetization (L := L) hd hL hν hrot he hβ
    rw [← hm2] at h
    linarith
  have hpos := torusMean_exp_fieldSum_pos (d := d) (L := L) (β := β) hν b e
  have hlog := log_le_log (by positivity) hmean
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul two_ne_zero hpos.ne'] at hlog
  have h4 : log (4 / m2) = log 2 - log (m2 / 2) := by
    rw [← log_div two_ne_zero (by positivity)]
    congr 1
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hV.le)
  have e1 : ((L : ℝ) ^ d)⁻¹ * (t * m) = m * b := by
    rw [ht]
    field_simp
  rw [mul_add, e1] at h
  rw [fieldPressure, abs_of_nonneg hb, h4, div_eq_inv_mul]
  linear_combination h

/-- **Spontaneous magnetization** (Griffiths): for `d ≥ 3` and `β > N` every limit `p` of the
pressures along even tori of growing size is convex, even and `p(0) = 0`, and
`p(b) ≥ m |b|` with `m = √((1 - N/β)/(2N)) > 0`. So `p` is not differentiable at `0`. -/
theorem corner_of_tendsto_fieldPressure (hd : 3 ≤ d) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1)
    (hrot : IsRotationInvariant ν) (he : ‖e‖ = 1) (hN : (N : ℝ) < β) {L : ℕ → ℕ}
    [∀ n, NeZero (L n)] (hL : ∀ n, Even (L n)) (hlim : Tendsto L atTop atTop) {p : ℝ → ℝ}
    (hp : ∀ b, Tendsto (fun n => fieldPressure (d := d) (L n) ν β e b) atTop (𝓝 (p b))) :
    ConvexOn ℝ Set.univ p ∧ (∀ b, p (-b) = p b) ∧ p 0 = 0
      ∧ (∀ b, √((1 - N / β) / N / 2) * |b| ≤ p b) ∧ ¬ DifferentiableAt ℝ p 0 := by
  have hN0 : 0 < N := pos_of_norm_eq_one he
  have hβ : 0 < β := (Nat.cast_nonneg N).trans_lt hN
  set m : ℝ := √((1 - N / β) / N / 2) with hm
  have hmpos : 0 < m := sqrt_pos.2 (half_pos
    (div_pos (sub_pos.2 ((div_lt_one hβ).2 hN)) (Nat.cast_pos.2 hN0)))
  have heven : ∀ b, p (-b) = p b := fun b =>
    tendsto_nhds_unique (hp (-b)) (by simpa only [fieldPressure_neg hrot] using hp b)
  have h0 : p 0 = 0 := tendsto_nhds_unique (hp 0)
    (by simpa only [fieldPressure_zero hν] using tendsto_const_nhds)
  have hlow : ∀ b, m * |b| ≤ p b := by
    intro b
    have hV : Tendsto (fun n => (L n : ℝ) ^ d) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp (tendsto_natCast_atTop_atTop.comp hlim)
    have h := (tendsto_const_nhds (x := m * |b|)).sub
      (tendsto_const_nhds (x := log (4 / ((1 - N / β) / N))) |>.div_atTop hV)
    rw [sub_zero] at h
    exact le_of_tendsto_of_tendsto' h (hp b) fun n => le_fieldPressure hd (hL n) hν hrot he hN b
  refine ⟨?_, heven, h0, hlow, fun hdiff => ?_⟩
  · refine ⟨convex_univ, fun x hx y hy a c ha hc hac => ?_⟩
    exact le_of_tendsto_of_tendsto' (hp (a • x + c • y))
      (((hp x).const_smul a).add ((hp y).const_smul c)) fun n =>
        (convexOn_fieldPressure (d := d) (L := L n) (β := β) hν e).2 hx hy ha hc hac
  -- an even function has derivative zero at `0`, against the slope `m`
  have hder := hdiff.hasDerivAt
  have hzero : deriv p 0 = 0 := by
    have h := deriv_comp_neg (f := p) (x := 0)
    simp only [heven, neg_zero] at h
    linarith
  rw [hzero] at hder
  have hslope := hder.tendsto_slope_zero_right
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, m ≤ t⁻¹ • (p (0 + t) - p 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht']
    simpa only [abs_of_pos ht'] using hlow t
  exact absurd (ge_of_tendsto hslope h) (not_le.2 hmpos)

/-- **Limits of the pressures exist**, along a subsequence of any sequence of tori. -/
theorem exists_tendsto_fieldPressure (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (he : ‖e‖ = 1) (L : ℕ → ℕ)
    [∀ n, NeZero (L n)] :
    ∃ (k : ℕ → ℕ) (p : ℝ → ℝ), StrictMono k
      ∧ ∀ b, Tendsto (fun n => fieldPressure (d := d) (L (k n)) ν β e b) atTop (𝓝 (p b)) :=
  exists_subseq_tendsto_of_lipschitz
    (fun n => lipschitzWith_fieldPressure (d := d) (L := L n) hν he)
    fun _ => fieldPressure_zero hν

end PhysicsMath.StatisticalMechanics.VectorSpins
