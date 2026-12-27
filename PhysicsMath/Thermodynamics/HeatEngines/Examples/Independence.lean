module

public import PhysicsMath.Thermodynamics.HeatEngines.Examples.Consistency

/-!
# No postulate on cycles follows from the others

For each of the five postulates there is a set of records that satisfies the other four and
violates it. The reservoirs are `Bool`.

## Main results
- `independent_combination`: the cycles of two different temperature scales together
- `independent_firstLaw`: work can be lost
- `independent_dissipation`: all cycles absorb equal heat from the two reservoirs; then there is no
  absolute temperature
- `independent_kelvin`: every cycle allowed by the first law
- `independent_reversibleEngines`: dissipation only
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

/-- Without **Kelvin's statement**: all records that satisfy the first law. -/
theorem independent_kelvin :
    ∃ P : Set (Record Bool), IsCombinable P ∧ SatisfiesFirstLaw P ∧ HasDissipation P ∧
      HasReversibleEngines P ∧ ¬SatisfiesKelvin P := by
  refine ⟨{c | c.2 = totalHeat c.1}, ?_, fun c hc => hc, ?_, ?_, ?_⟩
  · intro a ha b hb
    change (a + b).2 = totalHeat (a + b).1
    rw [Prod.snd_add, Prod.fst_add, totalHeat_add, ha, hb]
  · intro θ q _
    exact (totalHeat_single θ (-q)).symm
  · intro θ₁ θ₂ hne q _
    refine ⟨(Finsupp.single θ₁ q, q), ⟨?_, ?_⟩, fun θ h1 _ => ?_, ?_⟩
    · change q = totalHeat (Finsupp.single θ₁ q)
      rw [totalHeat_single]
    · change -q = totalHeat (-Finsupp.single θ₁ q)
      rw [totalHeat_neg, totalHeat_single]
    · exact Finsupp.single_eq_of_ne h1
    · exact Finsupp.single_eq_same
  · intro h
    have h1 := h true 1 1 (totalHeat_single true 1).symm
    exact absurd h1 (by norm_num)

/-- Without the **first law**: cycles may deliver less work than the heat that they absorb, the
rest of the energy being lost. -/
theorem independent_firstLaw :
    ∃ P : Set (Record Bool), IsCombinable P ∧ HasDissipation P ∧ SatisfiesKelvin P ∧
      HasReversibleEngines P ∧ ¬SatisfiesFirstLaw P := by
  let T : Bool → ℝ := fun _ => 1
  have hT : ∀ θ, 0 < T θ := fun _ => one_pos
  have hsub : clausiusCycles T ⊆ {c | c.2 ≤ totalHeat c.1 ∧ clausiusSum T c.1 ≤ 0} :=
    fun c hc => ⟨hc.1.le, hc.2⟩
  refine ⟨{c | c.2 ≤ totalHeat c.1 ∧ clausiusSum T c.1 ≤ 0}, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine ⟨?_, ?_⟩
    · rw [Prod.snd_add, Prod.fst_add, totalHeat_add]
      exact add_le_add ha.1 hb.1
    · rw [Prod.fst_add, clausiusSum_add]
      linarith [ha.2, hb.2]
  · exact fun θ q hq => hsub (clausiusCycles_hasDissipation hT θ q hq)
  · intro θ q W h
    have h1 : W ≤ q := by simpa using h.1
    have h2 : q ≤ 0 := by simpa [T] using h.2
    exact h1.trans h2
  · intro θ₁ θ₂ hne q hq
    obtain ⟨c, hc, hb, h⟩ := clausiusCycles_hasReversibleEngines hT θ₁ θ₂ hne q hq
    exact ⟨c, ⟨hsub hc.1, hsub hc.2⟩, hb, h⟩
  · intro h
    have hmem : ((0, -1) : Record Bool) ∈
        {c : Record Bool | c.2 ≤ totalHeat c.1 ∧ clausiusSum T c.1 ≤ 0} := by
      constructor <;> simp
    have h0 := h _ hmem
    simp at h0

/-- Without **dissipation**: all cycles absorb the same heat from both reservoirs. Kelvin's
statement holds because a cycle with one reservoir then exchanges no heat at all. No absolute
temperature exists, so Clausius' inequality needs dissipation. -/
theorem independent_dissipation :
    ∃ P : Set (Record Bool), IsCombinable P ∧ SatisfiesFirstLaw P ∧ SatisfiesKelvin P ∧
      HasReversibleEngines P ∧ ¬HasDissipation P ∧ ¬∃ T, IsAbsoluteTemperature P T := by
  let P : Set (Record Bool) := {c | c.2 = totalHeat c.1 ∧ c.1 true = c.1 false}
  -- the cycle that absorbs `q` from each reservoir
  let Q (q : ℝ) : Bool →₀ ℝ := Finsupp.single true q + Finsupp.single false q
  have hmem (q : ℝ) : (Q q, totalHeat (Q q)) ∈ P := ⟨rfl, by simp [Q]⟩
  have hrev (q : ℝ) : IsReversible P (Q q, totalHeat (Q q)) :=
    ⟨hmem q, by simp, by simpa using (hmem q).2⟩
  refine ⟨P, ?_, fun c hc => hc.1, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine ⟨?_, ?_⟩
    · rw [Prod.snd_add, Prod.fst_add, totalHeat_add, ha.1, hb.1]
    · rw [Prod.fst_add, add_apply, add_apply, ha.2, hb.2]
  · intro θ q W h
    have h0 : q = 0 := by
      have h2 : Finsupp.single θ q true = Finsupp.single θ q false := h.2
      cases θ
      · simpa using h2.symm
      · simpa using h2
    have h1 : W = q := by simpa using h.1
    rw [h1, h0]
  · intro θ₁ θ₂ hne q _
    refine ⟨_, hrev q, fun θ h1 h2 => ?_, ?_⟩
    · revert hne h1 h2
      cases θ₁ <;> cases θ₂ <;> cases θ <;> simp
    · cases θ₁ <;> simp [Q]
  · intro h
    have h1 := (h true 1 zero_le_one).2
    norm_num at h1
  · rintro ⟨T, hT⟩
    have h := hT.clausiusSum_eq_zero (hrev 1)
    simp only [Q, clausiusSum_add, clausiusSum_single] at h
    have h1 := div_pos one_pos (hT.pos true)
    have h2 := div_pos one_pos (hT.pos false)
    linarith

/-- Without **reversible engines**: the only cycles turn work into heat. -/
theorem independent_reversibleEngines :
    ∃ P : Set (Record Bool), IsCombinable P ∧ SatisfiesFirstLaw P ∧ HasDissipation P ∧
      SatisfiesKelvin P ∧ ¬HasReversibleEngines P := by
  refine ⟨{c | c.2 = totalHeat c.1 ∧ ∀ θ, c.1 θ ≤ 0}, ?_, fun c hc => hc.1, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine ⟨?_, fun θ => ?_⟩
    · rw [Prod.snd_add, Prod.fst_add, totalHeat_add, ha.1, hb.1]
    · rw [Prod.fst_add, add_apply]
      exact add_nonpos (ha.2 θ) (hb.2 θ)
  · intro θ q hq
    refine ⟨(totalHeat_single θ (-q)).symm, fun θ' => ?_⟩
    change Finsupp.single θ (-q) θ' ≤ 0
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> linarith
  · intro θ q W h
    have h1 : W = q := by simpa using h.1
    have h2 : q ≤ 0 := by simpa using h.2 θ
    exact h1.trans_le h2
  · intro h
    obtain ⟨c, hc, -, h1⟩ := h true false (by decide) 1 one_pos
    have h2 := hc.1.2 true
    linarith

/-- Without **combination**: the cycles allowed by either of two temperature scales that disagree
about which reservoir is hotter. -/
theorem independent_combination :
    ∃ P : Set (Record Bool), SatisfiesFirstLaw P ∧ HasDissipation P ∧ SatisfiesKelvin P ∧
      HasReversibleEngines P ∧ ¬IsCombinable P := by
  let T : Bool → ℝ := fun θ => if θ then 2 else 1
  let T' : Bool → ℝ := fun θ => if θ then 1 else 2
  have hT : ∀ θ, 0 < T θ := fun θ => by cases θ <;> simp [T]
  have hT' : ∀ θ, 0 < T' θ := fun θ => by cases θ <;> simp [T']
  refine ⟨clausiusCycles T ∪ clausiusCycles T', ?_, ?_, ?_, ?_, ?_⟩
  · rintro c (hc | hc) <;> exact hc.1
  · exact fun θ q hq => Or.inl (clausiusCycles_hasDissipation hT θ q hq)
  · rintro θ q W (h | h)
    · exact clausiusCycles_satisfiesKelvin hT θ q W h
    · exact clausiusCycles_satisfiesKelvin hT' θ q W h
  · intro θ₁ θ₂ hne q hq
    obtain ⟨c, hc, hb, h⟩ := clausiusCycles_hasReversibleEngines hT θ₁ θ₂ hne q hq
    exact ⟨c, ⟨Or.inl hc.1, Or.inl hc.2⟩, hb, h⟩
  · intro h
    let Q : Bool →₀ ℝ := Finsupp.single true 2 + Finsupp.single false (-1)
    let Q' : Bool →₀ ℝ := Finsupp.single true (-1) + Finsupp.single false 2
    have hQ : (Q, totalHeat Q) ∈ clausiusCycles T := ⟨rfl, by norm_num [Q, T]⟩
    have hQ' : (Q', totalHeat Q') ∈ clausiusCycles T' := ⟨rfl, by norm_num [Q', T']⟩
    rcases h _ (Or.inl hQ) _ (Or.inr hQ') with h | h
    · have := h.2
      norm_num [Q, Q', T] at this
    · have := h.2
      norm_num [Q, Q', T'] at this

end PhysicsMath.Thermodynamics.HeatEngines
