module

public import PhysicsMath.FluidDynamics.Sound.Gas
public import PhysicsMath.FluidDynamics.Sound.Strings.StandingWaves
public import PhysicsMath.Mathematics.TanRoots

/-!
# The resonator of Helmholtz

A closed cavity (length `L₁`, cross section `S₁`) with a neck (`L₂`, `S₂`) that is open at its
end. Plane waves in both, with the same pressure and volume flow at the junction, stand exactly if
`S₁ sin kL₁ sin kL₂ = S₂ cos kL₁ cos kL₂`, `k = ω/c`. The lowest `k` obeys `k² L₁L₂ < S₂/S₁` and
`k² L₁L₂ S₁/S₂ → 1` for a narrow neck: `ω = c √(S₂/(V L₂))` with the volume `V = S₁L₁` only,
not the shape, and the wavelength is much longer than the bottle. It is the frequency of the mass
`ρS₂L₂` of the air in the neck on the spring of the enclosed gas.

## Physical assumptions
- The wave equation in the cavity and in the neck, with plane waves (`Strings/StandingWaves.lean`).
- At the closed end `∂_x p = 0`, at the open end `p = 0`, and at the junction the pressure and the
  volume flow are continuous (the flow is proportional to `S ∂_x p`). Plane waves across a sudden
  change of the cross section and `p = 0` at the open end are **approximations** (inputs).

## Main definitions
- `IsResonatorMode c ω L₁ L₂ S₁ S₂ X₁ X₂`: profiles of the pressure in cavity and neck
- `resonance c L₁ L₂ r`: the lowest frequency, `r = S₂/S₁`

## Main results
- `exists_resonatorMode_iff`: the condition for standing waves
- `isLeast_resonance`, `resonance_sq_lt`, `tendsto_resonance`: the lowest frequency
- `spring_constant`: the gas in the cavity is a spring of the stiffness `γp₀S₂²/V`

## Not covered
The correction of the length of the neck, losses, radiation.

## References
- H. von Helmholtz, *Theorie der Luftschwingungen in Röhren mit offenen Enden*, J. reine angew.
  Math. **57**, 1 (1860), doi 10.1515/crll.1860.57.1
- J. W. Strutt (Lord Rayleigh), *On the theory of resonance*, Phil. Trans. R. Soc. Lond. **161**,
  77 (1871), doi 10.1098/rstl.1871.0006
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- A standing wave of the frequency `ω` in the resonator: `X₁` in the cavity, from the closed end
`x = 0` to the junction `x = L₁`, and `X₂` in the neck, from the junction `s = 0` to the open end
`s = L₂`. -/
structure IsResonatorMode (c ω L₁ L₂ S₁ S₂ : ℝ) (X₁ X₂ : ℝ → ℝ) : Prop where
  cavity : IsStandingWave c ω L₁ X₁
  neck : IsStandingWave c ω L₂ X₂
  /-- The end of the cavity is closed. -/
  closed : deriv X₁ 0 = 0
  /-- The end of the neck is open. -/
  opened : X₂ L₂ = 0
  /-- The pressure is continuous at the junction. -/
  pressure : X₁ L₁ = X₂ 0
  /-- The volume flow is continuous at the junction. -/
  flow : S₁ * deriv X₁ L₁ = S₂ * deriv X₂ 0

variable {c ω L₁ L₂ S₁ S₂ : ℝ}

/-- **Standing waves that are not zero exist** exactly if
`S₁ sin kL₁ sin kL₂ = S₂ cos kL₁ cos kL₂`, `k = ω/c`. -/
theorem exists_resonatorMode_iff (hc : 0 < c) (hω : 0 < ω) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hS₁ : S₁ ≠ 0) (hS₂ : S₂ ≠ 0) :
    (∃ X₁ X₂, IsResonatorMode c ω L₁ L₂ S₁ S₂ X₁ X₂ ∧
        ((∃ x ∈ Icc 0 L₁, X₁ x ≠ 0) ∨ ∃ s ∈ Icc 0 L₂, X₂ s ≠ 0)) ↔
      S₁ * (sin (ω / c * L₁) * sin (ω / c * L₂))
        = S₂ * (cos (ω / c * L₁) * cos (ω / c * L₂)) := by
  set k := ω / c with hk
  have hk0 : 0 < k := div_pos hω hc
  constructor
  · rintro ⟨X₁, X₂, h, hne⟩
    obtain ⟨e1, e1'⟩ := h.cavity.eqOn hc hω h₁
    obtain ⟨e2, -⟩ := h.neck.eqOn hc hω h₂
    rw [← hk] at e1 e1' e2
    have hB : X₂ 0 = X₁ 0 * cos (k * L₁) := by
      rw [← h.pressure, e1 (right_mem_Icc.2 h₁.le)]
      simp [h.closed]
    have hD : S₂ * deriv X₂ 0 = -(S₁ * (X₁ 0 * k * sin (k * L₁))) := by
      rw [← h.flow, e1' (right_mem_Icc.2 h₁.le)]
      simp only [h.closed, zero_mul, add_zero]
      ring
    have hA : X₁ 0 ≠ 0 := by
      intro hA
      rw [hA, zero_mul] at hB
      rw [hA, zero_mul, zero_mul, mul_zero, neg_zero, mul_eq_zero, or_iff_right hS₂] at hD
      rcases hne with ⟨x, hx, hx0⟩ | ⟨s, hs, hs0⟩
      · exact hx0 (by rw [e1 hx]; simp [hA, h.closed])
      · exact hs0 (by rw [e2 hs]; simp [hB, hD])
    have he := e2 (right_mem_Icc.2 h₂.le)
    simp only [h.opened, hB] at he
    refine mul_left_cancel₀ (mul_ne_zero hA hk0.ne') ?_
    have hD' : deriv X₂ 0 / k = -(S₁ / S₂ * X₁ 0 * sin (k * L₁)) := by
      have := hk0.ne'
      field_simp
      linear_combination hD
    rw [hD'] at he
    linear_combination (norm := (field_simp; ring)) (S₂ * k) * he
  · intro hcond
    have mk : ∀ a b : ℝ, IsStandingWave c ω L₁ (fun x => a * cos (k * x) + b * sin (k * x)) ∧
        IsStandingWave c ω L₂ (fun x => a * cos (k * x) + b * sin (k * x)) := by
      intro a b
      have h : ∀ L, IsStandingWave c ω L fun x => a * cos (k * x) + b * sin (k * x) := by
        intro L
        refine (isStandingWave_iff hc.ne').2 ⟨by fun_prop, fun x _ => ?_⟩
        have e : (deriv fun x => a * cos (k * x) + b * sin (k * x))
            = fun x => b * k * cos (k * x) + -(a * k) * sin (k * x) := by
          funext y
          rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv]
          ring
        rw [e, (hasDerivAt_cos_add_sin _ _ _ _).deriv, ← hk]
        ring
      exact ⟨h L₁, h L₂⟩
    refine ⟨fun x => 1 * cos (k * x) + 0 * sin (k * x),
      fun s => cos (k * L₁) * cos (k * s) + -(S₁ / S₂ * sin (k * L₁)) * sin (k * s),
      ⟨(mk 1 0).1, (mk _ _).2, ?_, ?_, ?_, ?_⟩, Or.inl ⟨0, left_mem_Icc.2 h₁.le, by simp⟩⟩
    · rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv]
      simp
    · field_simp
      linear_combination -hcond
    · simp
    · rw [(hasDerivAt_cos_add_sin _ _ _ _).deriv, (hasDerivAt_cos_add_sin _ _ _ _).deriv]
      simp only [mul_zero, sin_zero, cos_zero, mul_one, zero_add]
      field_simp
      ring

/-- The lowest frequency of the resonator with the ratio `r = S₂/S₁` of the cross sections. -/
noncomputable def resonance (c L₁ L₂ r : ℝ) : ℝ := c * sInf (tanRoots L₁ L₂ r)

private theorem mem_tanRoots_iff {k : ℝ} (hS₁ : 0 < S₁) :
    k ∈ tanRoots L₁ L₂ (S₂ / S₁) ↔ 0 < k ∧ S₁ * (sin (k * L₁) * sin (k * L₂))
      = S₂ * (cos (k * L₁) * cos (k * L₂)) := by
  rw [tanRoots, mem_ofPred_eq, div_mul_eq_mul_div, eq_div_iff hS₁.ne', mul_comm _ S₁]

/-- **The lowest frequency**: `resonance` is the smallest `ω > 0` with standing waves. -/
theorem isLeast_resonance (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hS₁ : 0 < S₁)
    (hS₂ : 0 < S₂) :
    IsLeast {ω | 0 < ω ∧ ∃ X₁ X₂, IsResonatorMode c ω L₁ L₂ S₁ S₂ X₁ X₂ ∧
        ((∃ x ∈ Icc 0 L₁, X₁ x ≠ 0) ∨ ∃ s ∈ Icc 0 L₂, X₂ s ≠ 0)}
      (resonance c L₁ L₂ (S₂ / S₁)) := by
  obtain ⟨k, hk, -, -⟩ := exists_isLeast_sin_mul_sin h₁ h₂ (div_pos hS₂ hS₁)
  have e : resonance c L₁ L₂ (S₂ / S₁) = c * k := by rw [resonance, hk.csInf_eq]
  have key : ∀ ω, 0 < ω → ((∃ X₁ X₂, IsResonatorMode c ω L₁ L₂ S₁ S₂ X₁ X₂ ∧
      ((∃ x ∈ Icc 0 L₁, X₁ x ≠ 0) ∨ ∃ s ∈ Icc 0 L₂, X₂ s ≠ 0))
        ↔ ω / c ∈ tanRoots L₁ L₂ (S₂ / S₁)) := fun ω hω => by
    rw [exists_resonatorMode_iff hc hω h₁ h₂ hS₁.ne' hS₂.ne', mem_tanRoots_iff hS₁,
      and_iff_right (div_pos hω hc)]
  have ek : c * k / c = k := mul_div_cancel_left₀ _ hc.ne'
  rw [e]
  refine ⟨⟨mul_pos hc hk.1.1, (key _ (mul_pos hc hk.1.1)).2 (ek.symm ▸ hk.1)⟩, fun ω hω => ?_⟩
  have h := hk.2 ((key ω hω.1).1 hω.2)
  rwa [le_div_iff₀ hc, mul_comm] at h

/-- `ω² < c² S₂/(V L₂)` with `V = S₁L₁`: the wavelength `2πc/ω` is longer than
`2π√(V L₂/S₂)`. -/
theorem resonance_sq_lt (hc : 0 < c) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    resonance c L₁ L₂ (S₂ / S₁) ^ 2 < c ^ 2 * S₂ / (S₁ * L₁ * L₂) := by
  obtain ⟨k, hk, -, h⟩ := exists_isLeast_sin_mul_sin h₁ h₂ (div_pos hS₂ hS₁)
  rw [resonance, hk.csInf_eq, mul_pow, mul_div_assoc]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos hc 2)
  rw [lt_div_iff₀ (mul_pos (mul_pos hS₁ h₁) h₂)]
  rw [lt_div_iff₀ hS₁] at h
  linear_combination h

/-- **A narrow neck**: `ω² V L₂ / (c² S₂) → 1` for `r = S₂/S₁ → 0`, with `V = S₁L₁`; here
`V/S₂ = L₁/r`. -/
theorem tendsto_resonance (hc : c ≠ 0) (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    Tendsto (fun r => resonance c L₁ L₂ r ^ 2 * (L₁ * L₂) / (c ^ 2 * r)) (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_sInf_sin_mul_sin h₁ h₂).congr fun r => ?_
  rw [resonance, mul_pow, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **The spring of the enclosed gas**: a piston of the area `S₂` that enters a volume `V` of gas
at constant entropy by `x` feels the force `S₂ p`; its stiffness is `γp₀S₂²/V`. With the mass
`ρS₂L₂` of the gas in the neck this gives `ω² = c²S₂/(V L₂)`, `c² = γp₀/ρ`. -/
theorem spring_constant {V : ℝ} (hV : V ≠ 0) (p₀ γ ρ : ℝ) {S₂ L₂ : ℝ} (hS : S₂ ≠ 0)
    (hL : L₂ ≠ 0) (hρ : ρ ≠ 0) :
    HasDerivAt (fun x => S₂ * adiabaticPressure p₀ 1 γ (V / (V - S₂ * x)))
      (γ * p₀ * S₂ ^ 2 / V) 0 ∧
      γ * p₀ * S₂ ^ 2 / V / (ρ * S₂ * L₂) = γ * p₀ / ρ * S₂ / (V * L₂) := by
  refine ⟨?_, by field_simp⟩
  have d : HasDerivAt (fun x => V - S₂ * x) (-S₂) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul S₂).const_sub V
  have dq : HasDerivAt (fun x => V / (V - S₂ * x)) (S₂ / V) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) V).fun_div d (by simpa using hV)).congr_deriv ?_
    simp only [mul_zero, sub_zero]
    field_simp
    ring
  have h1 : V / (V - S₂ * 0) = 1 := by rw [mul_zero, sub_zero, div_self hV]
  have dp := hasDerivAt_adiabaticPressure (ρ₀ := 1) one_ne_zero p₀ γ
  refine ((dp.comp_of_eq 0 dq h1.symm).const_mul S₂).congr_deriv ?_
  ring

end PhysicsMath.FluidDynamics.Sound
