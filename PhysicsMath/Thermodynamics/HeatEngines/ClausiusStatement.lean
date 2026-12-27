module

public import PhysicsMath.Thermodynamics.HeatEngines.AbsoluteTemperature

/-!
# Clausius' statement of the second law

Heat does not pass by itself from a colder to a hotter reservoir. Clausius' statement follows from
Kelvin's, and implies it.

## Physical assumptions
For the first direction, an absolute temperature, which exists by the postulates
(`Postulates.lean`). For the second, combination, the first law, dissipation and Clausius'
statement for a relation `Hotter` under which every reservoir has a hotter one.

## Main definitions
- `SatisfiesClausiusStatement P Hotter`

## Main results
- `IsAbsoluteTemperature.le_of_heat_flow`: if heat passes from `θ₁` to `θ₂`, `T θ₂ ≤ T θ₁`
- `IsAbsoluteTemperature.satisfiesClausiusStatement`
- `satisfiesKelvin_of_clausiusStatement`

## References
- E. Fermi, *Thermodynamics*, §7
-/

@[expose] public section

namespace PhysicsMath.Thermodynamics.HeatEngines

variable {Θ : Type*} {P : Set (Record Θ)} {T : Θ → ℝ}

/-- **Clausius' statement** for a relation `Hotter θ' θ`, "`θ'` is hotter than `θ`": no cycle has
as its only effect to move heat `q > 0` from a reservoir to a hotter one. -/
def SatisfiesClausiusStatement (P : Set (Record Θ)) (Hotter : Θ → Θ → Prop) : Prop :=
  ∀ θ θ' : Θ, ∀ q : ℝ, Hotter θ' θ → 0 < q →
    (Finsupp.single θ q + Finsupp.single θ' (-q), 0) ∉ P

/-- If heat `q > 0` can pass from `θ₁` to `θ₂` with no other effect, `θ₂` is not hotter than
`θ₁`. -/
theorem IsAbsoluteTemperature.le_of_heat_flow (hT : IsAbsoluteTemperature P T) {θ₁ θ₂ : Θ}
    {q : ℝ} (hq : 0 < q) (hc : (Finsupp.single θ₁ q + Finsupp.single θ₂ (-q), 0) ∈ P) :
    T θ₂ ≤ T θ₁ := by
  have h := hT.clausius _ hc
  simp only [clausiusSum_add, clausiusSum_single, neg_div] at h
  have h' : q / T θ₁ ≤ q / T θ₂ := by linarith
  exact (div_le_div_iff_of_pos_left hq (hT.pos θ₁) (hT.pos θ₂)).1 h'

/-- Clausius' statement holds for the order of the absolute temperature. -/
theorem IsAbsoluteTemperature.satisfiesClausiusStatement (hT : IsAbsoluteTemperature P T) :
    SatisfiesClausiusStatement P (fun θ' θ => T θ < T θ') :=
  fun _ _ _ hlt hq hc => (hT.le_of_heat_flow hq hc).not_gt hlt

/-- **Clausius' statement implies Kelvin's**: the work of a cycle with one reservoir `θ` could be
turned into heat at a hotter reservoir, which would move heat from `θ` to it. -/
theorem satisfiesKelvin_of_clausiusStatement (hcomb : IsCombinable P) (h1 : SatisfiesFirstLaw P)
    (hdis : HasDissipation P) {Hotter : Θ → Θ → Prop} (hex : ∀ θ, ∃ θ', Hotter θ' θ)
    (hC : SatisfiesClausiusStatement P Hotter) : SatisfiesKelvin P := by
  intro θ q W hmem
  by_contra hW
  rw [not_le] at hW
  have hq : W = q := by simpa using h1 _ hmem
  subst hq
  obtain ⟨θ', hθ'⟩ := hex θ
  have h := hcomb _ hmem _ (hdis θ' W hW.le)
  rw [Prod.mk_add_mk, add_neg_cancel] at h
  exact hC θ θ' W hθ' hW h

end PhysicsMath.Thermodynamics.HeatEngines
