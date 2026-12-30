module

public import Mathlib.Data.Set.Card
public import PhysicsMath.CondensedMatter.Ferroelectrics.Landau
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.QuasimonotoneComparison

/-!
# Hysteresis of a ferroelectric

Below the transition (`α < 0`) Landau's energy `α P²/2 + b P⁴/4 - E P` has three equilibria, two
of them local minima, exactly for fields below the **coercive field**
`E_c = 2 |α|^{3/2} / (3 √(3 b))`. The state with a polarization against the field stays a local
minimum up to `E_c` and not beyond. In a field larger than `E_c` the overdamped motion
`P' = -∂F/∂P` leads from every state to the only equilibrium: the polarization is switched.

## Physical assumptions
Landau's free energy of `Landau.lean`, an input (uniform polarization, mean-field theory: in a
real crystal domains switch at much smaller fields). The dynamics `P' = -∂F/∂P` is an input, too:
relaxation without inertia and without noise, in units in which the kinetic coefficient is `1`.

## Main definitions
- `coerciveField`, `IsRelaxation`

## Main results
- `ncard_equilibria_eq_three_iff`, `isLocalMin_landauEnergy_iff`, `ncard_minima`
- `exists_minimum_against_field_iff`
- `exists_isRelaxation`, `IsRelaxation.tendsto_switched`

## References
- W. Cochran, *Crystal Stability and the Theory of Ferroelectricity*,
  Phys. Rev. Lett. **3**, 412 (1959), doi 10.1103/PhysRevLett.3.412
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.CondensedMatter.Ferroelectrics

/-- The **coercive field** `E_c = 2 |α|^{3/2} / (3 √(3 b))`. -/
noncomputable def coerciveField (α b : ℝ) : ℝ := 2 * (-α * √(-α)) / (3 * √(3 * b))

variable {α b E P : ℝ}

/-- The polarization `s = √(-α/(3 b))` at which the curvature of the energy vanishes, and the
identities that it satisfies. -/
private theorem exists_turning_point (hα : α < 0) (hb : 0 < b) :
    ∃ s > 0, α = -(3 * b * s ^ 2) ∧ coerciveField α b = 2 * b * s ^ 3 := by
  have h3b : 0 < 3 * b := by positivity
  have hα' : 0 < -α := neg_pos.mpr hα
  set s := √(-α) / √(3 * b) with hs
  have hs0 : 0 < s := div_pos (Real.sqrt_pos.mpr hα') (Real.sqrt_pos.mpr h3b)
  have hs2 : s ^ 2 = -α / (3 * b) := by
    rw [hs, div_pow, Real.sq_sqrt hα'.le, Real.sq_sqrt h3b.le]
  have h1 : α = -(3 * b * s ^ 2) := by
    rw [hs2]
    field_simp
  refine ⟨s, hs0, h1, ?_⟩
  have h2 : -α * √(-α) / √(3 * b) = -α * s := by rw [hs, mul_div_assoc]
  rw [coerciveField, show 2 * (-α * √(-α)) / (3 * √(3 * b))
    = 2 / 3 * (-α * √(-α) / √(3 * b)) by ring, h2, h1]
  ring

theorem coerciveField_pos (hα : α < 0) (hb : 0 < b) : 0 < coerciveField α b := by
  obtain ⟨s, hs, -, h⟩ := exists_turning_point hα hb
  rw [h]
  positivity

private theorem force_sub_coercive {s : ℝ} (hα : α = -(3 * b * s ^ 2)) (P : ℝ) :
    landauForceField α b P - 2 * b * s ^ 3 = b * (P + s) ^ 2 * (P - 2 * s) ∧
      landauForceField α b P + 2 * b * s ^ 3 = b * (P - s) ^ 2 * (P + 2 * s) := by
  rw [landauForceField, hα]
  constructor <;> ring

private theorem force_lt {s x y : ℝ} (hα : α = -(3 * b * s ^ 2)) (hb : 0 < b)
    (hxy : x < y) (h : 3 * s ^ 2 < x ^ 2 + x * y + y ^ 2) :
    landauForceField α b x < landauForceField α b y := by
  rw [← sub_pos]
  have e : landauForceField α b y - landauForceField α b x
      = b * (y - x) * (x ^ 2 + x * y + y ^ 2 - 3 * s ^ 2) := by
    rw [landauForceField, landauForceField, hα]
    ring
  rw [e]
  exact mul_pos (mul_pos hb (sub_pos.mpr hxy)) (sub_pos.mpr h)

private theorem force_gt {s x y : ℝ} (hα : α = -(3 * b * s ^ 2)) (hb : 0 < b)
    (hxy : x < y) (h : x ^ 2 + x * y + y ^ 2 < 3 * s ^ 2) :
    landauForceField α b y < landauForceField α b x := by
  rw [← sub_pos]
  have e : landauForceField α b x - landauForceField α b y
      = b * (y - x) * (3 * s ^ 2 - (x ^ 2 + x * y + y ^ 2)) := by
    rw [landauForceField, landauForceField, hα]
    ring
  rw [e]
  exact mul_pos (mul_pos hb (sub_pos.mpr hxy)) (sub_pos.mpr h)

/-- The roots of `α P + b P³ = E` below `E_c`: one on each of the three monotone pieces. -/
private theorem exists_three_equilibria {s : ℝ} (hs : 0 < s) (hα : α = -(3 * b * s ^ 2))
    (hb : 0 < b) (hE : |E| < 2 * b * s ^ 3) :
    ∃ p q r : ℝ, -(2 * s) < p ∧ p < -s ∧ -s < q ∧ q < s ∧ s < r ∧
      {P | landauForceField α b P = E} = {p, q, r} := by
  have hc : Continuous (landauForceField α b) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasStrictDerivAt_landauForceField α b x).hasDerivAt.continuousAt
  have h1 : landauForceField α b (-(2 * s)) = -(2 * b * s ^ 3) := by
    rw [landauForceField, hα]; ring
  have h2 : landauForceField α b (-s) = 2 * b * s ^ 3 := by rw [landauForceField, hα]; ring
  have h3 : landauForceField α b s = -(2 * b * s ^ 3) := by rw [landauForceField, hα]; ring
  have h4 : landauForceField α b (2 * s) = 2 * b * s ^ 3 := by rw [landauForceField, hα]; ring
  obtain ⟨hE1, hE2⟩ := abs_lt.mp hE
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := intermediate_value_Ioo (by linarith : -(2 * s) ≤ -s)
    hc.continuousOn (show E ∈ Ioo _ _ by rw [h1, h2]; exact ⟨hE1, hE2⟩)
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := intermediate_value_Ioo' (by linarith : -s ≤ s)
    hc.continuousOn (show E ∈ Ioo _ _ by rw [h2, h3]; exact ⟨hE1, hE2⟩)
  obtain ⟨r, ⟨hr1, -⟩, hr⟩ := intermediate_value_Ioo (by linarith : s ≤ 2 * s)
    hc.continuousOn (show E ∈ Ioo _ _ by rw [h3, h4]; exact ⟨hE1, hE2⟩)
  refine ⟨p, q, r, hp1, hp2, hq1, hq2, hr1, Subset.antisymm (fun x (hx : _ = E) => ?_) ?_⟩
  · -- a cubic has no fourth root
    have key : ∀ z, landauForceField α b z = E → x ≠ z →
        x ^ 2 + x * z + z ^ 2 = 3 * s ^ 2 := fun z hz hxz => by
      have h : b * (x - z) * (x ^ 2 + x * z + z ^ 2 - 3 * s ^ 2) = 0 := by
        have e : landauForceField α b x - landauForceField α b z
            = b * (x - z) * (x ^ 2 + x * z + z ^ 2 - 3 * s ^ 2) := by
          rw [landauForceField, landauForceField, hα]
          ring
        rw [← e, hx, hz, sub_self]
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hb.ne' (sub_ne_zero.mpr hxz)))
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra h
    rw [not_or, not_or] at h
    have k1 := key p hp h.1
    have k2 := key q hq h.2.1
    have k3 := key r hr h.2.2
    have hqp : q - p ≠ 0 := sub_ne_zero.mpr (by linarith : p < q).ne'
    have hrp : r - p ≠ 0 := sub_ne_zero.mpr (by linarith : p < r).ne'
    have e1 : x + p + q = 0 := by
      refine (mul_eq_zero.mp (?_ : (q - p) * (x + p + q) = 0)).resolve_left hqp
      linear_combination k2 - k1
    have e2 : x + p + r = 0 := by
      refine (mul_eq_zero.mp (?_ : (r - p) * (x + p + r) = 0)).resolve_left hrp
      linear_combination k3 - k1
    linarith
  · rintro x (rfl | rfl | rfl)
    exacts [hp, hq, hr]

/-- **Three equilibria exist exactly for fields below the coercive field.** -/
theorem ncard_equilibria_eq_three_iff (hα : α < 0) (hb : 0 < b) :
    {P | landauForceField α b P = E}.ncard = 3 ↔ |E| < coerciveField α b := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc]
  constructor
  · intro h3
    by_contra hE
    rw [not_lt] at hE
    -- outside, all equilibria but `∓s` lie on one monotone piece
    suffices h : ∃ a c : ℝ, {P | landauForceField α b P = E} ⊆ {a, c} by
      obtain ⟨a, c, h⟩ := h
      have h1 := ncard_le_ncard h (toFinite _)
      have h2 := ncard_insert_le a ({c} : Set ℝ)
      rw [ncard_singleton] at h2
      omega
    rcases le_abs.mp hE with h | h
    · by_cases hr : ∃ r, s < r ∧ landauForceField α b r = E
      · obtain ⟨r, hr1, hr2⟩ := hr
        refine ⟨-s, r, fun x (hx : _ = E) => ?_⟩
        have h1 := (force_sub_coercive hα' x).1
        have h2 : 0 ≤ b * (x + s) ^ 2 * (x - 2 * s) := by linarith
        rcases eq_or_ne x (-s) with rfl | hne
        · exact mem_insert _ _
        have h3 : 0 < b * (x + s) ^ 2 :=
          mul_pos hb (sq_pos_of_ne_zero fun h => hne (by linarith))
        have hx2 : 2 * s ≤ x := sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 h3)
        refine Or.inr (mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun h => ?_)
          (not_lt.mp fun h => ?_)))
        · have := force_lt hα' hb h (by nlinarith)
          rw [hr2, hx] at this
          exact lt_irrefl _ this
        · have := force_lt hα' hb h (by nlinarith)
          rw [hr2, hx] at this
          exact lt_irrefl _ this
      · refine ⟨-s, -s, fun x (hx : _ = E) => Or.inl ?_⟩
        have h1 := (force_sub_coercive hα' x).1
        have h2 : 0 ≤ b * (x + s) ^ 2 * (x - 2 * s) := by linarith
        by_contra hne
        have h3 : 0 < b * (x + s) ^ 2 :=
          mul_pos hb (sq_pos_of_ne_zero fun h => hne (by linarith))
        have hx2 : 2 * s ≤ x := sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 h3)
        exact hr ⟨x, by linarith, hx⟩
    · by_cases hl : ∃ l, l < -s ∧ landauForceField α b l = E
      · obtain ⟨l, hl1, hl2⟩ := hl
        refine ⟨s, l, fun x (hx : _ = E) => ?_⟩
        have h1 := (force_sub_coercive hα' x).2
        have h2 : b * (x - s) ^ 2 * (x + 2 * s) ≤ 0 := by linarith
        rcases eq_or_ne x s with rfl | hne
        · exact mem_insert _ _
        have h3 : 0 < b * (x - s) ^ 2 := mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        have hx2 : x ≤ -(2 * s) := by
          have := nonpos_of_mul_nonpos_right h2 h3
          linarith
        refine Or.inr (mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun h => ?_)
          (not_lt.mp fun h => ?_)))
        · have := force_lt hα' hb h (by nlinarith)
          rw [hl2, hx] at this
          exact lt_irrefl _ this
        · have := force_lt hα' hb h (by nlinarith)
          rw [hl2, hx] at this
          exact lt_irrefl _ this
      · refine ⟨s, s, fun x (hx : _ = E) => Or.inl ?_⟩
        have h1 := (force_sub_coercive hα' x).2
        have h2 : b * (x - s) ^ 2 * (x + 2 * s) ≤ 0 := by linarith
        by_contra hne
        have h3 : 0 < b * (x - s) ^ 2 := mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        have hx2 := nonpos_of_mul_nonpos_right h2 h3
        exact hl ⟨x, by linarith, hx⟩
  · intro hE
    obtain ⟨p, q, r, -, hp, hq1, hq2, hr, h⟩ := exists_three_equilibria hs hα' hb hE
    rw [h]
    exact ncard_eq_three.mpr ⟨p, q, r, (hp.trans hq1).ne,
      (hp.trans (by linarith : -s < r)).ne, (hq2.trans hr).ne, rfl⟩

/-- **The local minima** are the equilibria with positive curvature `α + 3 b P²`. -/
theorem isLocalMin_landauEnergy_iff (hα : α < 0) (hb : 0 < b) :
    IsLocalMin (landauEnergy α b E) P ↔
      landauForceField α b P = E ∧ 0 < α + 3 * b * P ^ 2 := by
  refine ⟨fun h => ?_, fun h => isLocalMin_landauEnergy_of_pos h.1 h.2⟩
  have heq : landauForceField α b P = E :=
    sub_eq_zero.mp (h.hasDerivAt_eq_zero (hasDerivAt_landauEnergy α b E P))
  refine ⟨heq, not_le.mp fun hle => ?_⟩
  -- with `F'' ≤ 0` there are lower states arbitrarily close
  have hP : P ≠ 0 ∨ α + 3 * b * P ^ 2 < 0 := by
    rcases eq_or_ne P 0 with h0 | h0
    · exact Or.inr (by rw [h0]; linarith)
    · exact Or.inl h0
  -- a sequence of states on the side of `-P`
  set d : ℝ := if 0 ≤ P then -1 else 1 with hd
  have hd2 : d ^ 2 = 1 := by
    rw [hd]
    split_ifs <;> norm_num
  have hdP : P * d = -|P| := by
    rw [hd]
    split_ifs with h0
    · rw [abs_of_nonneg h0, mul_neg_one]
    · rw [abs_of_neg (not_le.mp h0), mul_one, neg_neg]
  have ht : Tendsto (fun t : ℝ => P + t * d) (𝓝[>] 0) (𝓝 P) := by
    have h : Continuous fun t : ℝ => P + t * d := by fun_prop
    have h0 := h.tendsto 0
    rw [zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), P ≠ 0 → t < |P| := by
    rcases eq_or_ne P 0 with h0 | h0
    · exact Eventually.of_forall fun _ h => absurd h0 h
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr h0)] with t ht _ using ht.2
  have hcurv : ∀ᶠ t in 𝓝[>] (0 : ℝ), α + 3 * b * P ^ 2 < 0 →
      α / 2 + b * ((P + t * d) ^ 2 + 2 * (P + t * d) * P + 3 * P ^ 2) / 4 < 0 := by
    by_cases h0 : α + 3 * b * P ^ 2 < 0
    · have hc : Continuous fun x => α / 2 + b * (x ^ 2 + 2 * x * P + 3 * P ^ 2) / 4 := by
        fun_prop
      have h1 := (hc.tendsto P).comp ht
      filter_upwards [h1.eventually_lt_const (u := 0) (by linarith)] with t ht _ using ht
    · exact Eventually.of_forall fun _ h => absurd h h0
  obtain ⟨t, ⟨⟨hmin, hsm⟩, hcu⟩, ht0⟩ := ((((ht.eventually h).and hsmall).and hcurv).and
    self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  have hdiff := landauEnergy_sub_equilibrium heq (P + t * d)
  have hsq : (P + t * d - P) ^ 2 = t ^ 2 := by
    rw [add_sub_cancel_left, mul_pow, hd2, mul_one]
  rw [hsq] at hdiff
  have hneg : α / 2 + b * ((P + t * d) ^ 2 + 2 * (P + t * d) * P + 3 * P ^ 2) / 4 < 0 := by
    rcases lt_or_eq_of_le hle with h0 | h0
    · exact hcu h0
    have hPne : P ≠ 0 := hP.resolve_right (not_lt.mpr h0.symm.le)
    have htP := hsm hPne
    have e : α / 2 + b * ((P + t * d) ^ 2 + 2 * (P + t * d) * P + 3 * P ^ 2) / 4
        = (α + 3 * b * P ^ 2) / 2 - b * t * (4 * |P| - t) / 4 := by
      linear_combination (b * t ^ 2 / 4) * hd2 + (b * t) * hdP
    rw [e, h0, zero_div, zero_sub, neg_lt_zero]
    have := abs_pos.mpr hPne
    exact div_pos (mul_pos (mul_pos hb ht0') (by linarith)) four_pos
  have hlt := mul_neg_of_pos_of_neg (pow_pos ht0' 2) hneg
  rw [← hdiff] at hlt
  exact hmin.not_gt (sub_neg.mp hlt)

/-- **Below the coercive field there are two local minima.** -/
theorem ncard_minima (hα : α < 0) (hb : 0 < b) (hE : |E| < coerciveField α b) :
    {P | IsLocalMin (landauEnergy α b E) P}.ncard = 2 := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc] at hE
  obtain ⟨p, q, r, -, hp, hq1, hq2, hr, h⟩ := exists_three_equilibria hs hα' hb hE
  have hcurv : ∀ x, 0 < α + 3 * b * x ^ 2 ↔ s ^ 2 < x ^ 2 := fun x => by
    rw [hα', neg_add_eq_sub, sub_pos, mul_lt_mul_iff_right₀ (by positivity)]
  have hset : {P | IsLocalMin (landauEnergy α b E) P} = {p, r} := by
    ext x
    have hx : landauForceField α b x = E ↔ x = p ∨ x = q ∨ x = r := Set.ext_iff.mp h x
    rw [mem_ofPred_eq, isLocalMin_landauEnergy_iff hα hb, hx, hcurv, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, h2⟩
      · exact Or.inl rfl
      · exact absurd (sq_lt_sq' hq1 hq2) (not_lt.mpr h2.le)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by nlinarith⟩
      · exact ⟨Or.inr (Or.inr rfl), pow_lt_pow_left₀ hr hs.le two_ne_zero⟩
  rw [hset]
  exact ncard_pair (hp.trans ((by linarith : -s < s).trans hr)).ne

/-- **The state against the field is a local minimum up to the coercive field and not beyond.** -/
theorem exists_minimum_against_field_iff (hα : α < 0) (hb : 0 < b) (hE : 0 ≤ E) :
    (∃ P < 0, IsLocalMin (landauEnergy α b E) P) ↔ E < coerciveField α b := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc]
  constructor
  · rintro ⟨P, hP, hmin⟩
    obtain ⟨h1, h2⟩ := (isLocalMin_landauEnergy_iff hα hb).mp hmin
    rw [hα', neg_add_eq_sub, sub_pos, mul_lt_mul_iff_right₀ (by positivity)] at h2
    have h3 : P < -s := by
      have := sq_lt_sq.mp h2
      rwa [abs_of_pos hs, abs_of_neg hP, lt_neg] at this
    have h4 := (force_sub_coercive hα' P).1
    have h5 : b * (P + s) ^ 2 * (P - 2 * s) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hb (sq_pos_of_neg (by linarith))) (by linarith)
    linarith
  · intro h
    have hE' : |E| < 2 * b * s ^ 3 := by rwa [abs_of_nonneg hE]
    obtain ⟨p, _, _, _, hp, _, _, _, hset⟩ := exists_three_equilibria hs hα' hb hE'
    have hpE : landauForceField α b p = E := (Set.ext_iff.mp hset p).mpr (Or.inl rfl)
    refine ⟨p, by linarith, (isLocalMin_landauEnergy_iff hα hb).mpr ⟨hpE, ?_⟩⟩
    rw [hα', neg_add_eq_sub, sub_pos, mul_lt_mul_iff_right₀ (by positivity)]
    nlinarith

/-! ### Switching -/

/-- The polarization `P` **relaxes** in the field `E`: `P' = -∂F/∂P` for `t ≥ 0`. -/
def IsRelaxation (α b E : ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt P (E - landauForceField α b (P t)) t

/-- The motion exists from every initial polarization. -/
theorem exists_isRelaxation (α E P₀ : ℝ) (hb : 0 < b) :
    ∃ P : ℝ → ℝ, P 0 = P₀ ∧ IsRelaxation α b E P := by
  -- cut the field off outside an interval into which it points
  obtain ⟨M, hM⟩ : ∃ M : ℝ, |P₀| ≤ M ∧ |E| + |α| + 1 ≤ b * M ^ 2 ∧ 1 ≤ M := by
    refine ⟨|P₀| + (|E| + |α| + 1) / b + 1, ?_, ?_, ?_⟩
    · have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
      linarith
    · set M := |P₀| + (|E| + |α| + 1) / b + 1 with hM
      have h1 : (|E| + |α| + 1) / b ≤ M := by linarith [abs_nonneg P₀]
      have h2 : 1 ≤ M := by
        have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
        linarith [abs_nonneg P₀]
      rw [div_le_iff₀ hb] at h1
      have h3 : M * b ≤ b * M ^ 2 := by
        rw [mul_comm, sq]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) h2) hb.le
      linarith
    · have : 0 ≤ (|E| + |α| + 1) / b := div_nonneg (by positivity) hb.le
      linarith [abs_nonneg P₀]
  obtain ⟨hP0, hbM, hM1⟩ := hM
  have hMM : -M ≤ M := by linarith
  set clip : ℝ → ℝ := fun x => projIcc (-M) M hMM x with hclip
  set v : ℝ → ℝ := fun x => E - landauForceField α b (clip x) with hv
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun x => E - landauForceField α b x) (Icc (-M) M) := by
    have h : ContDiff ℝ 1 fun x => E - landauForceField α b x := by
      unfold landauForceField
      fun_prop
    exact h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hvL : LipschitzWith (K * 1) v := by
    have h := (hK.to_restrict).comp (LipschitzWith.projIcc hMM)
    exact h
  obtain ⟨P, h0, hP⟩ := exists_hasDerivAt_of_lipschitzWith hvL P₀
  have hforce : M * (|E| + 1) ≤ landauForceField α b M * M ∧ |E| < landauForceField α b M := by
    have h1 : |E| + 1 ≤ α + b * M ^ 2 := by
      have := neg_abs_le α
      linarith
    have h2 : (|E| + 1) * 1 ≤ (α + b * M ^ 2) * M :=
      mul_le_mul h1 hM1 zero_le_one (le_trans (by positivity) h1)
    have h3 : landauForceField α b M = (α + b * M ^ 2) * M := by
      rw [landauForceField]
      ring
    rw [mul_one] at h2
    refine ⟨?_, by linarith⟩
    rw [h3, mul_comm M]
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hodd : landauForceField α b (-M) = -landauForceField α b M := by
    rw [landauForceField, landauForceField]
    ring
  have hup : ∀ t, 0 ≤ t → P t ≤ M := by
    intro t ht
    have h := nonneg_of_deriv_ge_at_min (ι := Unit) (q := fun t _ => M - P t)
      (q' := fun t _ => -v (P t)) (L := 0) (fun s _ _ => (hP s).const_sub M)
      (fun s _ _ δ hδ h _ => ?_) (fun _ => by rw [h0]; linarith [le_abs_self P₀]) t ht ()
    · exact sub_nonneg.mp h
    have hc : clip (P s) = M := by
      rw [hclip]
      exact congrArg Subtype.val (projIcc_of_right_le hMM (by linarith))
    rw [zero_mul, neg_zero, neg_nonneg, hv]
    simp only [hc]
    linarith [le_abs_self E, hforce.2]
  have hlo : ∀ t, 0 ≤ t → -M ≤ P t := by
    intro t ht
    have h := nonneg_of_deriv_ge_at_min (ι := Unit) (q := fun t _ => P t - -M)
      (q' := fun t _ => v (P t)) (L := 0) (fun s _ _ => (hP s).sub_const (-M))
      (fun s _ _ δ hδ h _ => ?_) (fun _ => by rw [h0]; linarith [neg_abs_le P₀]) t ht ()
    · exact sub_nonneg.mp h
    have hc : clip (P s) = -M := by
      rw [hclip]
      exact congrArg Subtype.val (projIcc_of_le_left hMM (by linarith))
    rw [zero_mul, neg_zero, hv]
    simp only [hc, hodd]
    linarith [neg_abs_le E, hforce.2]
  refine ⟨P, h0, fun t ht => ?_⟩
  have hc : clip (P t) = P t := by
    rw [hclip]
    exact congrArg Subtype.val (projIcc_of_mem hMM ⟨hlo t ht, hup t ht⟩)
  have h := hP t
  simp only [hv, hc] at h
  exact h

/-- **Switching**: in a field above the coercive field there is a single equilibrium, and every
relaxing polarization tends to it. -/
theorem IsRelaxation.tendsto_switched (hα : α < 0) (hb : 0 < b)
    (hE : coerciveField α b < |E|) :
    ∃ Ps, landauForceField α b Ps = E ∧ (∀ x, landauForceField α b x = E → x = Ps) ∧
      ∀ P, IsRelaxation α b E P → Tendsto P atTop (𝓝 Ps) := by
  obtain ⟨s, hs, hα', hc⟩ := exists_turning_point hα hb
  rw [hc] at hE
  -- an equilibrium beyond `±2s`
  have hcont : Continuous (landauForceField α b) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasStrictDerivAt_landauForceField α b x).hasDerivAt.continuousAt
  obtain ⟨Ps, hPs, hbig⟩ : ∃ Ps, landauForceField α b Ps = E ∧ (2 * s) ^ 2 < Ps ^ 2 := by
    set M := 2 * s + |E| / (b * s ^ 2) + 1 with hM
    have hq : 0 ≤ |E| / (b * s ^ 2) := div_nonneg (abs_nonneg _) (by positivity)
    have hM2 : 2 * s ≤ M := by linarith
    have hbig : |E| ≤ landauForceField α b M := by
      have h1 : |E| ≤ M * (b * s ^ 2) := by
        rw [← div_le_iff₀ (by positivity)]
        linarith
      have h2 : M * (b * s ^ 2) ≤ landauForceField α b M := by
        have e : landauForceField α b M - M * (b * s ^ 2) = b * M * (M ^ 2 - (2 * s) ^ 2) := by
          rw [landauForceField, hα']
          ring
        have h3 : 0 ≤ b * M * (M ^ 2 - (2 * s) ^ 2) :=
          mul_nonneg (mul_nonneg hb.le (by linarith))
            (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hM2 2))
        linarith
      exact h1.trans h2
    have h4 : landauForceField α b (2 * s) = 2 * b * s ^ 3 := by rw [landauForceField, hα']; ring
    have h5 : landauForceField α b (-(2 * s)) = -(2 * b * s ^ 3) := by
      rw [landauForceField, hα']; ring
    have hodd : landauForceField α b (-M) = -landauForceField α b M := by
      rw [landauForceField, landauForceField]
      ring
    rcases lt_abs.mp hE with h | h
    · rw [abs_of_pos (lt_trans (by positivity) h)] at hbig
      obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc hM2 hcont.continuousOn
        (⟨h4.symm ▸ h.le, hbig⟩ : E ∈ Icc _ _)
      refine ⟨x, hxE, pow_lt_pow_left₀ (lt_of_le_of_ne hx.1 fun e => ?_) (by positivity)
        two_ne_zero⟩
      rw [← e, h4] at hxE
      exact h.ne hxE
    · have hneg : E < 0 := by
        have : 0 < 2 * b * s ^ 3 := by positivity
        linarith
      rw [abs_of_neg hneg] at hbig
      obtain ⟨x, hx, hxE⟩ := intermediate_value_Icc (neg_le_neg hM2) hcont.continuousOn
        (⟨by rw [hodd]; linarith, h5.symm ▸ (by linarith)⟩ : E ∈ Icc _ _)
      refine ⟨x, hxE, ?_⟩
      have hx2 : x < -(2 * s) := lt_of_le_of_ne hx.2 fun e => by
        rw [e, h5] at hxE
        linarith
      rw [← neg_sq x]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  set c := α + 3 / 4 * b * Ps ^ 2 with hcdef
  have hc0 : 0 < c := by
    have e : c = 3 / 4 * b * (Ps ^ 2 - (2 * s) ^ 2) := by
      rw [hcdef, hα']
      ring
    rw [e]
    exact mul_pos (by positivity) (sub_pos.mpr hbig)
  -- the force is monotone towards this equilibrium, at least with the slope `c`
  have hslope : ∀ x, c * (x - Ps) ^ 2 ≤ (x - Ps) * (landauForceField α b x - E) := fun x => by
    have e : (x - Ps) * (landauForceField α b x - E) - c * (x - Ps) ^ 2
        = b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 := by
      rw [← hPs, hcdef, landauForceField, landauForceField]
      ring
    have h : 0 ≤ b * (x - Ps) ^ 2 * (x + Ps / 2) ^ 2 :=
      mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _)
    linarith
  refine ⟨Ps, hPs, fun x hx => ?_, fun P hP => ?_⟩
  · have h := hslope x
    rw [hx, sub_self, mul_zero] at h
    have h1 : (x - Ps) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hc0) (sq_nonneg _)
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  set W : ℝ → ℝ := fun t => (P t - Ps) ^ 2 * exp (2 * c * t) with hW
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W (2 * exp (2 * c * t) *
      (c * (P t - Ps) ^ 2 - (P t - Ps) * (landauForceField α b (P t) - E))) t := fun t ht => by
    have h1 := ((hP t ht).sub_const Ps).fun_pow 2
    have h2 : HasDerivAt (fun t => exp (2 * c * t)) (exp (2 * c * t) * (2 * c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
    refine (h1.mul h2).congr_deriv ?_
    push_cast
    ring
  have hanti : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hWd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hWd t (interior_subset ht)).hasDerivWithinAt) fun t _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hslope _))
  have h0 : Tendsto (fun t => W 0 * exp (-(2 * c * t))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (mul_pos two_pos hc0))
    simpa using h.const_mul (W 0)
  have hsq : Tendsto (fun t => (P t - Ps) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h := hanti self_mem_Ici ht ht
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact h
  have h := hsq.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr h)

end PhysicsMath.CondensedMatter.Ferroelectrics
