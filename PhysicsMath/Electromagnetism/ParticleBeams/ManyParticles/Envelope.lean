module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.PotentialWell

/-!
# The envelope of a beam with space charge (Kapchinskij and Vladimirskij; Sacherer)

The radius `R(s)` of a round beam in a smooth focusing channel obeys
`R'' = -kR + ε²/R³ + P/R`: focusing, emittance and space charge. There is exactly one constant
radius, `R² = (P + √(P² + 4kε²))/(2k)`. It minimizes the effective energy, so the envelope of a
beam with nearly this radius stays near it; small breathing oscillations have
`ω² = 4k - 2P/R²`, between `2k` (space charge) and `4k` (emittance), and a single particle still
feels a focusing force.

## Physical assumptions
- Input that describes the system: the envelope equation with constants `k > 0`, `ε`, `P ≥ 0`
  (smooth focusing, linear space charge as in `SpaceCharge.lean`). Its derivation from the second
  moments of the particles is not done here.

## Main definitions
- `IsEnvelopeMotion k ε P R R'`, `envelopePotential`, `matchedRadius`

## Main results
- `envelope_force_eq_zero_iff`: exactly one constant radius
- `IsEnvelopeMotion.energy_eq`, `envelopePotential_lt`, `IsEnvelopeMotion.mem_Ioo`
- `hasDerivAt_envelope_force`, `breathing_frequency_bounds`, `particle_force_eq`

## References
- F. J. Sacherer, *RMS Envelope Equations with Space Charge*, IEEE Trans. Nucl. Sci. **18**, 1105
  (1971), doi 10.1109/TNS.1971.4326293
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

variable {k ε P x : ℝ} {R R' : ℝ → ℝ}

/-- A solution of the envelope equation with a positive radius. -/
structure IsEnvelopeMotion (k ε P : ℝ) (R R' : ℝ → ℝ) : Prop where
  pos : ∀ s, 0 < R s
  /-- `R'` is the slope of the envelope. -/
  hasDerivAt_radius : ∀ s, HasDerivAt R (R' s) s
  /-- The envelope equation. -/
  hasDerivAt_slope : ∀ s, HasDerivAt R' (-k * R s + ε ^ 2 / R s ^ 3 + P / R s) s

/-- The effective potential `kR²/2 + ε²/(2R²) - P ln R`. -/
noncomputable def envelopePotential (k ε P x : ℝ) : ℝ :=
  k * x ^ 2 / 2 + ε ^ 2 / (2 * x ^ 2) - P * log x

/-- The radius of the matched beam. -/
noncomputable def matchedRadius (k ε P : ℝ) : ℝ :=
  √((P + √(P ^ 2 + 4 * k * ε ^ 2)) / (2 * k))

theorem matchedRadius_pos (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) :
    0 < matchedRadius k ε P := by
  refine sqrt_pos.2 (div_pos ?_ (mul_pos two_pos hk))
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg h (sqrt_nonneg _)
  · have := pow_two_pos_of_ne_zero h
    exact add_pos_of_nonneg_of_pos hP (sqrt_pos.2 (by positivity))

/-- `kR⁴ - PR² - ε² = 0` at the matched radius. -/
theorem matchedRadius_eq (hk : 0 < k) (hP : 0 ≤ P) :
    k * matchedRadius k ε P ^ 4 - P * matchedRadius k ε P ^ 2 - ε ^ 2 = 0 := by
  have hD : 0 ≤ P ^ 2 + 4 * k * ε ^ 2 := by positivity
  set D := √(P ^ 2 + 4 * k * ε ^ 2) with hDd
  have hD2 : D ^ 2 = P ^ 2 + 4 * k * ε ^ 2 := sq_sqrt hD
  have h2 : matchedRadius k ε P ^ 2 = (P + D) / (2 * k) :=
    sq_sqrt (div_nonneg (add_nonneg hP (sqrt_nonneg _)) (by positivity))
  rw [show matchedRadius k ε P ^ 4 = (matchedRadius k ε P ^ 2) ^ 2 by ring, h2]
  field_simp
  linear_combination hD2

/-- The force has the sign of `R₀ - x`. -/
private theorem force_factor (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) (hx : 0 < x) :
    ∃ c, 0 < c ∧ -k * x + ε ^ 2 / x ^ 3 + P / x = c * (matchedRadius k ε P - x) := by
  have h0 := matchedRadius_pos hk hP h
  have he := matchedRadius_eq (ε := ε) hk hP
  set r := matchedRadius k ε P
  have hfac : 0 < k * (x ^ 2 + r ^ 2) - P := by
    have h1 : 0 ≤ k * r ^ 2 - P := by
      have : 0 ≤ r ^ 2 * (k * r ^ 2 - P) := by
        have e : r ^ 2 * (k * r ^ 2 - P) = ε ^ 2 := by linear_combination he
        rw [e]
        positivity
      exact nonneg_of_mul_nonneg_right this (pow_pos h0 2)
    have := mul_pos hk (pow_pos hx 2)
    linarith
  refine ⟨(k * (x ^ 2 + r ^ 2) - P) * (x + r) / x ^ 3,
    div_pos (mul_pos hfac (add_pos hx h0)) (pow_pos hx 3), ?_⟩
  field_simp
  linear_combination -he

/-- **Exactly one constant radius**: the matched one. -/
theorem envelope_force_eq_zero_iff (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) (hx : 0 < x) :
    -k * x + ε ^ 2 / x ^ 3 + P / x = 0 ↔ x = matchedRadius k ε P := by
  obtain ⟨c, hc, e⟩ := force_factor hk hP h hx
  rw [e, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]

/-- The matched beam is a solution. -/
theorem isEnvelopeMotion_matched (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) :
    IsEnvelopeMotion k ε P (fun _ => matchedRadius k ε P) fun _ => 0 := by
  have h0 := matchedRadius_pos hk hP h
  refine ⟨fun _ => h0, fun s => hasDerivAt_const s _, fun s => ?_⟩
  exact (hasDerivAt_const s (0 : ℝ)).congr_deriv
    ((envelope_force_eq_zero_iff hk hP h h0).2 rfl).symm

theorem hasDerivAt_envelopePotential (hx : x ≠ 0) :
    HasDerivAt (envelopePotential k ε P) (-(-k * x + ε ^ 2 / x ^ 3 + P / x)) x := by
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h := (((h2.const_mul k).div_const 2).add
    ((hasDerivAt_const x (ε ^ 2)).div (h2.const_mul 2) (by positivity))).sub
    ((hasDerivAt_log hx).const_mul P)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **Conservation of the effective energy** `R'²/2 + U(R)`. -/
theorem IsEnvelopeMotion.energy_eq (h : IsEnvelopeMotion k ε P R R') (s t : ℝ) :
    R' s ^ 2 / 2 + envelopePotential k ε P (R s)
      = R' t ^ 2 / 2 + envelopePotential k ε P (R t) := by
  have hd : ∀ s, HasDerivAt (fun s => R' s ^ 2 / 2 + envelopePotential k ε P (R s)) 0 s :=
    fun s => by
      refine ((((h.hasDerivAt_slope s).pow 2).div_const 2).add
        ((hasDerivAt_envelopePotential (h.pos s).ne').comp s
          (h.hasDerivAt_radius s))).congr_deriv ?_
      push_cast
      ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s t

/-- **The matched radius is the strict minimum** of the effective potential. -/
theorem envelopePotential_lt (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) (hx : 0 < x)
    (hne : x ≠ matchedRadius k ε P) :
    envelopePotential k ε P (matchedRadius k ε P) < envelopePotential k ε P x := by
  have h0 := matchedRadius_pos hk hP h
  set r := matchedRadius k ε P with hr
  have hc : ∀ {a b : ℝ}, 0 < a → ContinuousOn (envelopePotential k ε P) (Icc a b) :=
    fun ha y hy => (hasDerivAt_envelopePotential
      (ha.trans_le hy.1).ne').continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with hlt | hgt
  · have hm : StrictAntiOn (envelopePotential k ε P) (Icc x r) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x r) (hc hx)
        (f' := fun y => -(-k * y + ε ^ 2 / y ^ 3 + P / y)) (fun y hy => ?_) fun y hy => ?_
      all_goals
        rw [interior_Icc] at hy
        have hy0 : 0 < y := hx.trans hy.1
      · exact (hasDerivAt_envelopePotential hy0.ne').hasDerivWithinAt
      · obtain ⟨c, hc, e⟩ := force_factor hk hP h hy0
        rw [e]
        exact neg_neg_of_pos (mul_pos hc (sub_pos.2 hy.2))
    exact hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
  · have hm : StrictMonoOn (envelopePotential k ε P) (Icc r x) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc r x) (hc h0)
        (f' := fun y => -(-k * y + ε ^ 2 / y ^ 3 + P / y)) (fun y hy => ?_) fun y hy => ?_
      all_goals
        rw [interior_Icc] at hy
        have hy0 : 0 < y := h0.trans hy.1
      · exact (hasDerivAt_envelopePotential hy0.ne').hasDerivWithinAt
      · obtain ⟨c, hc, e⟩ := force_factor hk hP h hy0
        rw [e]
        exact neg_pos.2 (mul_neg_of_pos_of_neg hc (sub_neg.2 hy.1))
    exact hm (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt

/-- **The envelope stays close**: within `δ` of the matched radius, if the effective energy is
below the potential at both ends. By `envelopePotential_lt` such energies exist above the
minimum. -/
theorem IsEnvelopeMotion.mem_Ioo (h : IsEnvelopeMotion k ε P R R') {a b : ℝ}
    (h0 : R 0 ∈ Ioo a b)
    (ha : R' 0 ^ 2 / 2 + envelopePotential k ε P (R 0) < envelopePotential k ε P a)
    (hb : R' 0 ^ 2 / 2 + envelopePotential k ε P (R 0) < envelopePotential k ε P b) (s : ℝ) :
    R s ∈ Ioo a b := by
  refine mem_Ioo_of_potential_le (U := envelopePotential k ε P) (y := R)
    (continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_radius s).continuousAt) h0 (fun s => ?_)
    ha hb s
  rw [← h.energy_eq s 0]
  exact le_add_of_nonneg_left (by positivity)

/-- **Breathing**: the derivative of the force at the matched radius is `-(4k - 2P/R²)`. -/
theorem hasDerivAt_envelope_force (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) :
    HasDerivAt (fun x => -k * x + ε ^ 2 / x ^ 3 + P / x)
      (-(4 * k - 2 * P / matchedRadius k ε P ^ 2)) (matchedRadius k ε P) := by
  have h0 := matchedRadius_pos hk hP h
  have he := matchedRadius_eq (ε := ε) hk hP
  set r := matchedRadius k ε P
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hd := (((hasDerivAt_id' r).const_mul (-k)).add
    ((hasDerivAt_const r (ε ^ 2)).div h3 (pow_ne_zero 3 h0.ne'))).add
    ((hasDerivAt_const r P).div (hasDerivAt_id' r) h0.ne')
  refine hd.congr_deriv ?_
  field_simp
  linear_combination (3 : ℝ) * he

/-- The force on a single particle stays focusing: `k - P/R² = ε²/R⁴`. -/
theorem particle_force_eq (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) :
    k - P / matchedRadius k ε P ^ 2 = ε ^ 2 / matchedRadius k ε P ^ 4 := by
  have h0 := matchedRadius_pos hk hP h
  have he := matchedRadius_eq (ε := ε) hk hP
  set r := matchedRadius k ε P
  field_simp
  linear_combination he

/-- The frequency of the breathing oscillations lies between `2k` and `4k`. -/
theorem breathing_frequency_bounds (hk : 0 < k) (hP : 0 ≤ P) (h : 0 < P ∨ ε ≠ 0) :
    2 * k ≤ 4 * k - 2 * P / matchedRadius k ε P ^ 2 ∧
      4 * k - 2 * P / matchedRadius k ε P ^ 2 ≤ 4 * k := by
  have h0 := matchedRadius_pos hk hP h
  have h1 := particle_force_eq hk hP h
  have h2 : 0 ≤ ε ^ 2 / matchedRadius k ε P ^ 4 := by positivity
  have h3 : 0 ≤ P / matchedRadius k ε P ^ 2 := by positivity
  rw [mul_div_assoc]
  constructor <;> linarith

end PhysicsMath.Electromagnetism.ParticleBeams
