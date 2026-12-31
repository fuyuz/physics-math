module

public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Thermodynamics.Mixtures.Freezing

/-!
# A eutectic

Two substances `A` and `B` mix in the melt but not in the solid. The melt is in equilibrium with
solid `A` on the line `z = x_A(T)`, with `ln x_A = -L_A (1/T - 1/T_A)` (`Freezing.lean`), where `z`
is the mole fraction of `A` in the melt, and with solid `B` on the line `1 - z = x_B(T)`. There is
exactly one temperature with `x_A + x_B = 1`: the eutectic temperature, below both melting points.
A melt can exist exactly at and above it.

## Physical assumptions
- **Ideal melt**, pure solids, **constant latent heats** `L_A`, `L_B` (approximations), so that the
  liquidus lines are those of `Freezing.lean`.
- A melt of the composition `z` is stable if neither solid would grow: the chemical potential of
  each substance in the melt is at most that in its pure solid, `z ≤ x_A(T)` and
  `1 - z ≤ x_B(T)`.

## Main results
- `existsUnique_eutectic`: one temperature with `x_A(T) + x_B(T) = 1`, below `T_A` and `T_B`
- `exists_isStableMelt_iff`: a melt exists exactly at temperatures `T ≥ T_e`

## Not covered
Solid solutions, compounds, and the way a melt solidifies.

## References
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Thermodynamics.Mixtures

/-- The mole fraction `exp (-L (1/T - 1/T₀))` of a substance in the ideal melt that is in
equilibrium with its pure solid: the liquidus. -/
noncomputable def liquidus (L T₀ T : ℝ) : ℝ := exp (-L * (T⁻¹ - T₀⁻¹))

variable {L T₀ T S L_A L_B T_A T_B z : ℝ}

/-- The liquidus solves the equation of the freezing point. -/
theorem log_liquidus (L T₀ T : ℝ) : log (liquidus L T₀ T) = -L * (T⁻¹ - T₀⁻¹) :=
  log_exp _

theorem liquidus_self (L T₀ : ℝ) : liquidus L T₀ T₀ = 1 := by
  rw [liquidus, sub_self, mul_zero, exp_zero]

theorem liquidus_strictMonoOn (hL : 0 < L) (T₀ : ℝ) : StrictMonoOn (liquidus L T₀) (Ioi 0) := by
  intro a ha b _ hab
  have h := inv_strictAnti₀ ha hab
  refine exp_lt_exp.2 (mul_lt_mul_of_neg_left ?_ (neg_neg_of_pos hL))
  linarith

theorem continuousOn_liquidus (L T₀ : ℝ) : ContinuousOn (liquidus L T₀) (Ioi 0) := by
  refine continuous_exp.comp_continuousOn (continuousOn_const.mul
    (ContinuousOn.sub ?_ continuousOn_const))
  exact continuousOn_inv₀.mono fun x (hx : 0 < x) => hx.ne'

/-- At low temperatures the liquidus is as small as one likes. -/
private theorem exists_liquidus_le (hL : 0 < L) (hT₀ : 0 < T₀) :
    ∃ τ, 0 < τ ∧ liquidus L T₀ τ = 1 / 4 := by
  have h : 0 < T₀⁻¹ + log 4 / L :=
    add_pos (inv_pos.2 hT₀) (div_pos (log_pos (by norm_num)) hL)
  refine ⟨(T₀⁻¹ + log 4 / L)⁻¹, inv_pos.2 h, ?_⟩
  have e : -L * ((T₀⁻¹ + log 4 / L)⁻¹⁻¹ - T₀⁻¹) = -log 4 := by
    rw [inv_inv, add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hL.ne']
  rw [liquidus, e, exp_neg, exp_log (by norm_num), one_div]

/-- **The eutectic point**: there is exactly one temperature at which the two liquidus lines meet,
`x_A(T) + x_B(T) = 1`, and it lies below both melting points. -/
theorem existsUnique_eutectic (hA : 0 < L_A) (hB : 0 < L_B) (hTA : 0 < T_A) (hTB : 0 < T_B) :
    ∃ T_e, 0 < T_e ∧ T_e < T_A ∧ T_e < T_B
      ∧ liquidus L_A T_A T_e + liquidus L_B T_B T_e = 1
      ∧ ∀ T, 0 < T → liquidus L_A T_A T + liquidus L_B T_B T = 1 → T = T_e := by
  set h := fun T => liquidus L_A T_A T + liquidus L_B T_B T with hh
  have hmono : StrictMonoOn h (Ioi 0) :=
    (liquidus_strictMonoOn hA T_A).add (liquidus_strictMonoOn hB T_B)
  have hcont : ContinuousOn h (Ioi 0) :=
    (continuousOn_liquidus _ _).add (continuousOn_liquidus _ _)
  obtain ⟨a, ha, hAa⟩ := exists_liquidus_le hA hTA
  obtain ⟨b, hb, hBb⟩ := exists_liquidus_le hB hTB
  set lo := min a b with hlo
  set hi := min T_A T_B with hhi
  have hlo0 : 0 < lo := lt_min ha hb
  have hhi0 : 0 < hi := lt_min hTA hTB
  have h1 : h lo < 1 := by
    have e1 := (liquidus_strictMonoOn hA T_A).monotoneOn hlo0 ha (min_le_left a b)
    have e2 := (liquidus_strictMonoOn hB T_B).monotoneOn hlo0 hb (min_le_right a b)
    simp only [hh]
    linarith
  have h2 : 1 < h hi := by
    simp only [hh, hhi]
    rcases min_choice T_A T_B with e | e <;> rw [e]
    · rw [liquidus_self]
      exact lt_add_of_pos_right _ (exp_pos _)
    · rw [liquidus_self]
      exact lt_add_of_pos_left _ (exp_pos _)
  have hlohi : lo ≤ hi :=
    ((hmono.lt_iff_lt hlo0 hhi0).1 (h1.trans h2)).le
  obtain ⟨T_e, hTe, heq⟩ := intermediate_value_Ioo hlohi
    (hcont.mono fun x hx => hlo0.trans_le hx.1) ⟨h1, h2⟩
  have hTe0 : 0 < T_e := hlo0.trans hTe.1
  refine ⟨T_e, hTe0, hTe.2.trans_le (min_le_left _ _), hTe.2.trans_le (min_le_right _ _), heq,
    fun T hT he => ?_⟩
  exact hmono.injOn hT hTe0 (he.trans heq.symm)

/-- A melt with the mole fraction `z` of `A` at the temperature `T` from which neither solid
crystallizes. -/
def IsStableMelt (L_A T_A L_B T_B T z : ℝ) : Prop :=
  z ∈ Icc (0 : ℝ) 1 ∧ z ≤ liquidus L_A T_A T ∧ 1 - z ≤ liquidus L_B T_B T

/-- A stable melt exists exactly if `x_A(T) + x_B(T) ≥ 1`. -/
private theorem exists_isStableMelt_iff_one_le :
    (∃ z, IsStableMelt L_A T_A L_B T_B T z) ↔ 1 ≤ liquidus L_A T_A T + liquidus L_B T_B T := by
  constructor
  · rintro ⟨z, _, h1, h2⟩
    linarith
  · intro h
    have hA : 0 < liquidus L_A T_A T := exp_pos _
    have hB : 0 < liquidus L_B T_B T := exp_pos _
    refine ⟨min (liquidus L_A T_A T) 1, ⟨le_min hA.le zero_le_one, min_le_right _ _⟩,
      min_le_left _ _, ?_⟩
    rcases min_cases (liquidus L_A T_A T) 1 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- **The melt can exist exactly at and above the eutectic temperature.** -/
theorem exists_isStableMelt_iff {T_e : ℝ} (hA : 0 < L_A) (hB : 0 < L_B) (hTe : 0 < T_e)
    (he : liquidus L_A T_A T_e + liquidus L_B T_B T_e = 1) (hT : 0 < T) :
    (∃ z, IsStableMelt L_A T_A L_B T_B T z) ↔ T_e ≤ T := by
  rw [exists_isStableMelt_iff_one_le, ← he]
  exact ((liquidus_strictMonoOn hA T_A).add (liquidus_strictMonoOn hB T_B)).le_iff_le hTe hT

/-- At the eutectic temperature there is one stable melt, and it is in equilibrium with both
solids. -/
theorem isStableMelt_eutectic_iff (he : liquidus L_A T_A T + liquidus L_B T_B T = 1) :
    IsStableMelt L_A T_A L_B T_B T z
      ↔ z = liquidus L_A T_A T ∧ 1 - z = liquidus L_B T_B T := by
  have hA : 0 < liquidus L_A T_A T := exp_pos _
  have hB : 0 < liquidus L_B T_B T := exp_pos _
  constructor
  · rintro ⟨_, h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, h1.le, h2.le⟩

end PhysicsMath.Thermodynamics.Mixtures
