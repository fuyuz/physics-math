module

public import Mathlib.Algebra.BigOperators.Field
public import PhysicsMath.Thermodynamics.HeatEngines.ReversibleEngines

/-!
# Absolute temperature and Clausius' inequality

The second law gives the reservoirs a temperature. For every reservoir `θ` other than a fixed one
`θ₀`, run a reversible engine that cancels the heat of a cycle at `θ`. What remains exchanges heat
with `θ₀` only, and Kelvin's statement applies to it.

## Physical assumptions
Combination, the first law, dissipation, Kelvin's statement and reversible engines
(`Postulates.lean`). Each theorem lists the ones it uses. No numerical temperature is assumed.

## Main definitions
- `IsAbsoluteTemperature P T`: `T` is positive and Clausius' inequality holds for `P`
- `clausiusCycles T`: all records allowed by the first law and Clausius' inequality

## Main results
- `exists_isAbsoluteTemperature`: an absolute temperature exists
- `IsAbsoluteTemperature.clausiusSum_eq_zero`: equality for reversible cycles
- `IsAbsoluteTemperature.unique`: it is unique up to one positive factor
- `kelvin_iff_exists_isAbsoluteTemperature`: the converse
- `IsAbsoluteTemperature.eq_clausiusCycles`: the postulates fix `P` completely

## Not covered
- A continuum of reservoirs: the sum `∑ Q θ / T θ` is finite, and `∮ δQ / T` is not defined.
- The matter of the reservoirs themselves.

## References
- E. Fermi, *Thermodynamics*, §9–§11
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ : Type*} {P : Set (Record Θ)} {T T' : Θ → ℝ} {c : Record Θ}

/-- `T` is an **absolute temperature** of the reservoirs for the set `P` of possible cycles: it is
positive, and every possible cycle satisfies **Clausius' inequality** `∑ θ, Q θ / T θ ≤ 0`. -/
structure IsAbsoluteTemperature (P : Set (Record Θ)) (T : Θ → ℝ) : Prop where
  pos : ∀ θ, 0 < T θ
  clausius : ∀ c ∈ P, clausiusSum T c.1 ≤ 0

/-- The records allowed by the first law and Clausius' inequality with temperature `T`. -/
def clausiusCycles (T : Θ → ℝ) : Set (Record Θ) :=
  {c | c.2 = totalHeat c.1 ∧ clausiusSum T c.1 ≤ 0}

/-- Clausius' inequality is an equality for reversible cycles. -/
theorem IsAbsoluteTemperature.clausiusSum_eq_zero (hT : IsAbsoluteTemperature P T)
    (hc : IsReversible P c) : clausiusSum T c.1 = 0 := by
  have h := hT.clausius _ hc.2
  rw [Prod.fst_neg, clausiusSum_neg] at h
  linarith [hT.clausius _ hc.1]

/-- A positive multiple of an absolute temperature is an absolute temperature. -/
theorem IsAbsoluteTemperature.const_mul (hT : IsAbsoluteTemperature P T) {a : ℝ} (ha : 0 < a) :
    IsAbsoluteTemperature P (fun θ => a * T θ) := by
  refine ⟨fun θ => mul_pos ha (hT.pos θ), fun c hc => ?_⟩
  have h : clausiusSum (fun θ => a * T θ) c.1 = clausiusSum T c.1 / a := by
    simp only [clausiusSum, Finsupp.sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun θ _ => by rw [div_div, mul_comm]
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg (hT.clausius c hc) ha.le

/-- Reversible engines measure ratios of temperatures. -/
private theorem IsAbsoluteTemperature.exists_ratio (hT : IsAbsoluteTemperature P T)
    (hrev : HasReversibleEngines P) {θ₁ θ₂ : Θ} (hne : θ₁ ≠ θ₂) :
    ∃ c, IsReversible P c ∧ IsBetween θ₁ θ₂ c ∧ c.1 θ₁ = 1 ∧ T θ₂ = -c.1 θ₂ * T θ₁ := by
  obtain ⟨c, hc, hb, h1⟩ := hrev θ₁ θ₂ hne 1 one_pos
  refine ⟨c, hc, hb, h1, ?_⟩
  have h := hT.clausiusSum_eq_zero hc
  rw [hb.fst_eq hne, clausiusSum_add, clausiusSum_single, clausiusSum_single, h1,
    div_add_div _ _ (hT.pos θ₁).ne' (hT.pos θ₂).ne', div_eq_zero_iff] at h
  rcases h with h | h
  · linear_combination h
  · exact absurd h (mul_pos (hT.pos θ₁) (hT.pos θ₂)).ne'

/-- **The absolute temperature is unique up to one positive factor**, the choice of the unit. -/
theorem IsAbsoluteTemperature.unique (hT : IsAbsoluteTemperature P T)
    (hT' : IsAbsoluteTemperature P T') (hrev : HasReversibleEngines P) :
    ∃ a : ℝ, 0 < a ∧ ∀ θ, T' θ = a * T θ := by
  rcases isEmpty_or_nonempty Θ with h | ⟨⟨θ₀⟩⟩
  · exact ⟨1, one_pos, fun θ => (h.false θ).elim⟩
  refine ⟨T' θ₀ / T θ₀, div_pos (hT'.pos θ₀) (hT.pos θ₀), fun θ => ?_⟩
  have h0 := (hT.pos θ₀).ne'
  by_cases hθ : θ₀ = θ
  · rw [← hθ, div_mul_cancel₀ _ h0]
  obtain ⟨c, hc, hb, h1, hr⟩ := hT.exists_ratio hrev hθ
  have h' := hT'.clausiusSum_eq_zero hc
  rw [hb.fst_eq hθ, clausiusSum_add, clausiusSum_single, clausiusSum_single, h1,
    div_add_div _ _ (hT'.pos θ₀).ne' (hT'.pos θ).ne', div_eq_zero_iff] at h'
  rcases h' with h' | h'
  · rw [hr, div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination T θ₀ * h'
  · exact absurd h' (mul_pos (hT'.pos θ₀) (hT'.pos θ)).ne'

/-- Running reversible engines alongside a cycle moves all its heat exchange to the single
reservoir `θ₀`: there is a reversible record `e` with `c.1 + e.1` concentrated at `θ₀`, with the
value given by Clausius' sum. -/
private theorem exists_compensation (hcomb : IsCombinable P) {θ₀ : Θ}
    (h0 : (0 : Record Θ) ∈ P)
    (heng : ∀ (θ : Θ) (q : ℝ), ∃ e, IsReversible P e ∧
      e.1 = Finsupp.single θ₀ (q / T θ) + Finsupp.single θ (-q)) (Q : Θ →₀ ℝ) :
    ∃ e, IsReversible P e ∧ Q + e.1 = Finsupp.single θ₀ (clausiusSum T Q) := by
  induction Q using Finsupp.induction_linear with
  | zero => exact ⟨0, ⟨h0, by simpa using h0⟩, by simp⟩
  | add Q Q' hQ hQ' =>
    obtain ⟨e, he, h⟩ := hQ
    obtain ⟨e', he', h'⟩ := hQ'
    refine ⟨e + e', ⟨hcomb _ he.1 _ he'.1, ?_⟩, ?_⟩
    · rw [neg_add]
      exact hcomb _ he.2 _ he'.2
    · rw [Prod.fst_add, clausiusSum_add, Finsupp.single_add, ← h, ← h']
      abel
  | single θ q =>
    obtain ⟨e, he, h⟩ := heng θ q
    refine ⟨e, he, ?_⟩
    rw [h, clausiusSum_single, add_left_comm, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, add_zero]

/-- The engines used in the proof of Clausius' inequality: positive numbers `T θ` and, for
every heat `q` at every reservoir `θ`, a reversible engine to `θ₀` that takes `-q` from `θ`. -/
private theorem exists_engines (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hdis : HasDissipation P) (hK : SatisfiesKelvin P) (hrev : HasReversibleEngines P) (θ₀ : Θ) :
    ∃ T : Θ → ℝ, (∀ θ, 0 < T θ) ∧ ∀ (θ : Θ) (q : ℝ), ∃ e, IsReversible P e ∧
      e.1 = Finsupp.single θ₀ (q / T θ) + Finsupp.single θ (-q) := by
  classical
  have h0 : (0 : Record Θ) ∈ P := by
    have h := hdis θ₀ 0 le_rfl
    simpa [Prod.mk_zero_zero] using h
  have hex (θ : Θ) : ∃ k : ℝ, 0 < k ∧ ∀ q : ℝ, ∃ e, IsReversible P e ∧
      e.1 = Finsupp.single θ₀ (q / k) + Finsupp.single θ (-q) := by
    by_cases hθ : θ = θ₀
    · refine ⟨1, one_pos, fun q => ⟨0, ⟨h0, by simpa using h0⟩, ?_⟩⟩
      rw [hθ, div_one, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero]
      rfl
    have hne : θ₀ ≠ θ := Ne.symm hθ
    obtain ⟨k, hk, hratio⟩ := exists_heat_ratio hcomb h1 hdis hK hrev hne
    refine ⟨k, hk, fun q => ?_⟩
    have hengine : ∃ e, IsReversible P e ∧ IsBetween θ₀ θ e ∧ e.1 θ₀ = q / k := by
      rcases lt_trichotomy (q / k) 0 with hq | hq | hq
      · obtain ⟨e, he, hb, heq⟩ := hrev θ₀ θ hne (-(q / k)) (neg_pos.2 hq)
        exact ⟨-e, he.neg, fun θ' ha hb' => by simp [hb θ' ha hb'], by simp [heq]⟩
      · exact ⟨0, ⟨h0, by simpa using h0⟩, fun _ _ _ => rfl, by simp [hq]⟩
      · exact hrev θ₀ θ hne _ hq
    obtain ⟨e, he, hb, heq⟩ := hengine
    refine ⟨e, he, ?_⟩
    rw [hb.fst_eq hne, hratio e he hb, heq, neg_mul, mul_div_cancel₀ _ hk.ne']
  choose T hpos heng using hex
  exact ⟨T, hpos, heng⟩

/-- **Existence of the absolute temperature, and Clausius' inequality.** -/
theorem exists_isAbsoluteTemperature (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hdis : HasDissipation P) (hK : SatisfiesKelvin P) (hrev : HasReversibleEngines P) :
    ∃ T : Θ → ℝ, IsAbsoluteTemperature P T := by
  rcases isEmpty_or_nonempty Θ with h | ⟨⟨θ₀⟩⟩
  · refine ⟨fun _ => 1, fun _ => one_pos, fun c _ => ?_⟩
    rw [Subsingleton.elim c.1 0, clausiusSum_zero]
  obtain ⟨T, hpos, heng⟩ := exists_engines hcomb h1 hdis hK hrev θ₀
  have h0 : (0 : Record Θ) ∈ P := by
    have h := hdis θ₀ 0 le_rfl
    simpa [Prod.mk_zero_zero] using h
  refine ⟨T, hpos, fun c hc => ?_⟩
  obtain ⟨e, he, h⟩ := exists_compensation hcomb h0 heng c.1
  have hmem := hcomb c hc e he.1
  have hW := h1 _ hmem
  rw [Prod.fst_add, h, totalHeat_single] at hW
  have e' : c + e = (Finsupp.single θ₀ (clausiusSum T c.1), (c + e).2) := Prod.ext h rfl
  rw [e'] at hmem
  have := hK _ _ _ hmem
  rwa [hW] at this

/-- **The converse**: a positive temperature with Clausius' inequality implies Kelvin's
statement. -/
theorem IsAbsoluteTemperature.satisfiesKelvin (hT : IsAbsoluteTemperature P T)
    (h1 : SatisfiesFirstLaw P) : SatisfiesKelvin P := by
  intro θ q W hmem
  have hW : W = q := by simpa using h1 _ hmem
  have h := hT.clausius _ hmem
  rw [clausiusSum_single] at h
  have h' := mul_nonpos_of_nonpos_of_nonneg h (hT.pos θ).le
  rw [div_mul_cancel₀ _ (hT.pos θ).ne'] at h'
  exact hW ▸ h'

/-- **Kelvin's statement is equivalent to Clausius' inequality** with a positive temperature, given
the other postulates. -/
theorem kelvin_iff_exists_isAbsoluteTemperature (hcomb : IsCombinable P)
    (h1 : SatisfiesFirstLaw P) (hdis : HasDissipation P) (hrev : HasReversibleEngines P) :
    SatisfiesKelvin P ↔ ∃ T : Θ → ℝ, IsAbsoluteTemperature P T :=
  ⟨fun hK => exists_isAbsoluteTemperature hcomb h1 hdis hK hrev,
    fun ⟨_, hT⟩ => hT.satisfiesKelvin h1⟩

/-- **The second law fixes the possible cycles completely**: they are all the records allowed by the
first law and Clausius' inequality. -/
theorem IsAbsoluteTemperature.eq_clausiusCycles [Nonempty Θ] (hT : IsAbsoluteTemperature P T)
    (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P) (hdis : HasDissipation P)
    (hrev : HasReversibleEngines P) : P = clausiusCycles T := by
  refine Set.Subset.antisymm (fun c hc => ⟨h1 c hc, hT.clausius c hc⟩) fun c hc => ?_
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  obtain ⟨T₀, -, heng⟩ :=
    exists_engines hcomb h1 hdis (hT.satisfiesKelvin h1) hrev θ₀
  have h0 : (0 : Record Θ) ∈ P := by
    have h := hdis θ₀ 0 le_rfl
    simpa [Prod.mk_zero_zero] using h
  obtain ⟨e, he, h⟩ := exists_compensation hcomb h0 heng c.1
  -- `T₀` is proportional to `T`; here only the sign of Clausius' sum is needed.
  have hsum : clausiusSum T₀ c.1 ≤ 0 := by
    have hzero := hT.clausiusSum_eq_zero he
    have hcomp : clausiusSum T c.1 + clausiusSum T e.1 = clausiusSum T₀ c.1 / T θ₀ := by
      rw [← clausiusSum_add, h, clausiusSum_single]
    rw [hzero, add_zero] at hcomp
    have := mul_nonpos_of_nonpos_of_nonneg (hcomp ▸ hc.2) (hT.pos θ₀).le
    rwa [div_mul_cancel₀ _ (hT.pos θ₀).ne'] at this
  have hd := hdis θ₀ (-clausiusSum T₀ c.1) (neg_nonneg.2 hsum)
  rw [neg_neg] at hd
  have hmem := hcomb _ he.2 _ hd
  have hQ : -e.1 + Finsupp.single θ₀ (clausiusSum T₀ c.1) = c.1 := by
    rw [← h]
    abel
  have hc' : -e + (Finsupp.single θ₀ (clausiusSum T₀ c.1), clausiusSum T₀ c.1) = c := by
    refine Prod.ext hQ ?_
    have hW := h1 _ hmem
    rw [Prod.fst_add, Prod.fst_neg, hQ] at hW
    rw [hW, hc.1]
  rwa [hc'] at hmem

end PhysicsMath.Thermodynamics.HeatEngines
