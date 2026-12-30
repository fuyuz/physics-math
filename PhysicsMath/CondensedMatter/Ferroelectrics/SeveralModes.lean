module

public import PhysicsMath.Electromagnetism.Matter.Response
public import PhysicsMath.Mathematics.SecularZeros

/-!
# An ionic crystal with several polar modes

With several polar modes `u_j'' = -ω_j² u_j + g_j E` and `P = ∑ g_j u_j + (ε_∞ - 1) E` the
permittivity is `ε(ω) = ε_∞ + ∑_j S_j ω_j²/(ω_j² - ω²)` with the strengths `S_j = g_j²/ω_j²`.
Between two resonances, and above the last one, it has exactly one zero, a longitudinal frequency.
The product of the squares of the longitudinal frequencies over the product of the squares of the
resonance frequencies is `ε(0)/ε_∞`, the relation of Lyddane, Sachs and Teller for several modes.

## Physical assumptions
Huang's equations for each mode, an input that describes the material: linear response, no
damping, long waves, and modes that are coupled only through the electric field, with distinct
frequencies.

## Main definitions
- `PolarModes`, `PolarModes.permittivity`, `PolarModes.strength`

## Main results
- `PolarModes.polarization_eq`
- `PolarModes.existsUnique_longitudinal`
- `PolarModes.prod_longitudinal`

## References
- R. H. Lyddane, R. G. Sachs, E. Teller, *On the Polar Vibrations of Alkali Halides*,
  Phys. Rev. **59**, 673 (1941), doi 10.1103/PhysRev.59.673
- K. Huang, *Lattice Vibrations and Optical Waves in Ionic Crystals*, Nature **167**, 779
  (1951), doi 10.1038/167779b0
-/

@[expose] public section

open Complex Finset PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Matter

namespace PhysicsMath.CondensedMatter.Ferroelectrics

/-- An ionic crystal with the polar modes `j : ι`. -/
structure PolarModes (ι : Type*) where
  /-- The frequency of each mode in the absence of an electric field. -/
  ω : ι → ℝ
  /-- The coupling of each mode to the field. -/
  g : ι → ℝ
  /-- The permittivity at frequencies far above the lattice vibrations. -/
  εInf : ℝ
  ω_pos : ∀ j, 0 < ω j
  ω_injective : Function.Injective ω
  g_ne_zero : ∀ j, g j ≠ 0
  εInf_pos : 0 < εInf

/-- An example with two modes. -/
def PolarModes.pair : PolarModes (Fin 2) where
  ω := ![1, 2]
  g := ![1, 1]
  εInf := 1
  ω_pos j := by fin_cases j <;> simp
  ω_injective i j h := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  g_ne_zero j := by fin_cases j <;> simp
  εInf_pos := one_pos

namespace PolarModes

variable {ι : Type*} [Fintype ι] (M : PolarModes ι)

/-- The strength `S_j = g_j²/ω_j²` of a mode: its share of the static permittivity. -/
noncomputable def strength (j : ι) : ℝ := M.g j ^ 2 / M.ω j ^ 2

/-- The permittivity `ε(ω) = ε_∞ + ∑_j S_j ω_j²/(ω_j² - ω²)`. -/
noncomputable def permittivity (w : ℝ) : ℝ :=
  M.εInf + ∑ j, M.strength j * M.ω j ^ 2 / (M.ω j ^ 2 - w ^ 2)

omit [Fintype ι] in
theorem strength_pos (j : ι) : 0 < M.strength j :=
  div_pos (sq_pos_of_ne_zero (M.g_ne_zero j)) (pow_pos (M.ω_pos j) 2)

theorem permittivity_eq_secularSum (w : ℝ) :
    M.permittivity w
      = secularSum M.εInf (fun j => M.strength j * M.ω j ^ 2) (fun j => M.ω j ^ 2) (w ^ 2) := rfl

/-- **The response**: in a steady oscillation away from the resonances, with each mode obeying
`(ω_j² - ω²) u_j = g_j E`, the polarization is `P = (ε(ω) - 1) E`. -/
theorem polarization_eq {w : ℝ} (hw : ∀ j, w ^ 2 ≠ M.ω j ^ 2) {u : ι → ℂ} {E : ℂ}
    (h : ∀ j, ((M.ω j : ℂ) ^ 2 - w ^ 2) * u j = M.g j * E) :
    ∑ j, M.g j * u j + (M.εInf - 1) * E = (M.permittivity w - 1) * E := by
  have h1 : ∀ j, (M.g j : ℂ) * u j
      = ((M.strength j * M.ω j ^ 2 / (M.ω j ^ 2 - w ^ 2) : ℝ) : ℂ) * E := fun j => by
    have hd : (M.ω j : ℂ) ^ 2 - w ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (hw j).symm
    have hu : u j = M.g j * E / ((M.ω j : ℂ) ^ 2 - w ^ 2) := by
      rw [eq_div_iff hd, mul_comm, h j]
    rw [strength, div_mul_cancel₀ _ (pow_pos (M.ω_pos j) 2).ne', hu]
    push_cast
    ring
  rw [permittivity, sum_congr rfl fun j _ => h1 j, ← sum_mul]
  push_cast
  ring

omit [Fintype ι] in
private theorem sq_injective : Function.Injective fun j => M.ω j ^ 2 := fun i j h =>
  M.ω_injective ((pow_left_inj₀ (M.ω_pos i).le (M.ω_pos j).le two_ne_zero).mp h)

omit [Fintype ι] in
private theorem sq_lt_iff {w : ℝ} (hw : 0 ≤ w) (j : ι) : M.ω j ^ 2 < w ^ 2 ↔ M.ω j < w :=
  pow_lt_pow_iff_left₀ (M.ω_pos j).le hw two_ne_zero

/-- **Above each resonance and below the next one there is exactly one longitudinal
frequency**, a zero of the permittivity. -/
theorem existsUnique_longitudinal (a : ι) :
    ∃! w, M.ω a < w ∧ (∀ i, M.ω a < M.ω i → w < M.ω i) ∧ M.permittivity w = 0 := by
  have hc : ∀ j, 0 < M.strength j * M.ω j ^ 2 := fun j =>
    mul_pos (M.strength_pos j) (pow_pos (M.ω_pos j) 2)
  obtain ⟨z, ⟨hz1, hz2, hz3⟩, huniq⟩ :=
    existsUnique_secularSum_eq_zero M.εInf_pos hc M.sq_injective a
  have hz0 : 0 ≤ z := (sq_nonneg _).trans hz1.le
  have hsz : √z ^ 2 = z := Real.sq_sqrt hz0
  have hs0 : 0 ≤ √z := Real.sqrt_nonneg _
  refine ⟨√z, ⟨?_, fun i hi => ?_, ?_⟩, fun w hw => ?_⟩
  · rw [← M.sq_lt_iff hs0, hsz]
    exact hz1
  · have h := hz2 i (pow_lt_pow_left₀ hi (M.ω_pos a).le two_ne_zero)
    rw [← hsz] at h
    exact lt_of_pow_lt_pow_left₀ 2 (M.ω_pos i).le h
  · rw [M.permittivity_eq_secularSum, hsz]
    exact hz3
  · have hw0 : 0 ≤ w := (M.ω_pos a).le.trans hw.1.le
    have h := huniq (w ^ 2) ⟨pow_lt_pow_left₀ hw.1 (M.ω_pos a).le two_ne_zero,
      fun i hi => pow_lt_pow_left₀ (hw.2.1 i ((M.sq_lt_iff (M.ω_pos i).le a).mp hi)) hw0
        two_ne_zero,
      hw.2.2⟩
    rw [← h, Real.sqrt_sq hw0]

/-- **The relation of Lyddane, Sachs and Teller for several modes**: if `w a` is the longitudinal
frequency above the resonance `ω a`, then `ε_∞ ∏ w_a² = ε(0) ∏ ω_a²`. -/
theorem prod_longitudinal {w : ι → ℝ}
    (hw : ∀ a, M.ω a < w a ∧ (∀ i, M.ω a < M.ω i → w a < M.ω i) ∧ M.permittivity (w a) = 0) :
    (∏ a, w a ^ 2) / ∏ a, M.ω a ^ 2 = M.permittivity 0 / M.εInf := by
  have hw0 : ∀ a, 0 ≤ w a := fun a => (M.ω_pos a).le.trans (hw a).1.le
  have hne : ∀ k j, M.ω j ^ 2 ≠ w k ^ 2 := fun k j h => by
    have h' : M.ω j = w k := (pow_left_inj₀ (M.ω_pos j).le (hw0 k) two_ne_zero).mp h
    rcases lt_or_ge (M.ω k) (M.ω j) with hkj | hkj
    · exact ((hw k).2.1 j hkj).ne' h'
    · exact absurd ((hw k).1.trans_eq h'.symm) (not_lt.mpr hkj)
  have hinj : Function.Injective fun a => w a ^ 2 := fun a b h => by
    have h' : w a = w b := (pow_left_inj₀ (hw0 a) (hw0 b) two_ne_zero).mp h
    refine M.ω_injective (le_antisymm (not_lt.mp fun hab => ?_) (not_lt.mp fun hab => ?_))
    · exact lt_irrefl _ (((hw b).2.1 a hab).trans (h' ▸ (hw a).1))
    · exact lt_irrefl _ (((hw a).2.1 b hab).trans (h'.symm ▸ (hw b).1))
  have h := mul_prod_zeros_eq (e := M.εInf) (c := fun j => M.strength j * M.ω j ^ 2)
    (x := fun j => M.ω j ^ 2) hinj hne (fun k => (hw k).2.2)
    fun j => (pow_pos (M.ω_pos j) 2).ne'
  have h0 : secularSum M.εInf (fun j => M.strength j * M.ω j ^ 2) (fun j => M.ω j ^ 2) 0
      = M.permittivity 0 := by
    rw [M.permittivity_eq_secularSum, zero_pow two_ne_zero]
  rw [h0] at h
  rw [div_eq_div_iff (prod_pos fun a _ => pow_pos (M.ω_pos a) 2).ne' M.εInf_pos.ne',
    mul_comm, h]

end PolarModes

end PhysicsMath.CondensedMatter.Ferroelectrics
