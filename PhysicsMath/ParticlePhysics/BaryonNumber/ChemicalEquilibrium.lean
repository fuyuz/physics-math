module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The number of baryons in the hot universe (Harvey, Turner)

Above the transition of the weak interaction the reactions of the Yukawa couplings, the exchange
of gauge bosons and the processes that violate `B + L` (Kuzmin, Rubakov, Shaposhnikov) are fast.
In equilibrium with total hypercharge zero the chemical potentials then fix the baryon number in
terms of the conserved `B - L`:

`B = (8 N + 4 N_H)/(22 N + 13 N_H) (B - L)`

for `N` generations and `N_H` Higgs doublets: `28/79` for three generations and one doublet. If
`B - L = 0`, all baryons disappear.

## Physical assumptions
All of the following are **inputs**, not theorems of this library: the field content of the
Standard Model with `N_H` doublets; that the densities of particles minus antiparticles are
proportional to the chemical potentials (massless particles at small potentials), with the factor
2 for bosons; that the gauge interactions give equal potentials to the members of a multiplet and
the mixing of the quarks equal potentials to all generations of quarks; that the Yukawa
interactions, and the `(B + L)`-violating reaction which creates from nothing nine quarks and three
leptons for three generations, are in equilibrium; and that the hypercharge of the universe is
zero. The common factor `T²/6` of all densities is left out.

## Main definitions
- `ChemicalPotentials N`, `IsChemicalEquilibrium N_H μ`
- `baryonDensity μ`, `leptonDensity μ`

## Main results
- `baryon_eq_of_equilibrium`, `baryon_eq_of_equilibrium_three_one`
- `eq_zero_of_baryon_sub_lepton_eq_zero`
- `exists_equilibrium`: every value of `B - L` occurs

## Not covered
The rate of the reactions; masses of the particles near the transition; asymmetries of the single
numbers `B/3 - L_i`; leptogenesis, which produces the `B - L`.

## References
- V. A. Kuzmin, V. A. Rubakov, M. E. Shaposhnikov, *On anomalous electroweak baryon-number
  non-conservation in the early universe*, Phys. Lett. B **155**, 36 (1985),
  doi 10.1016/0370-2693(85)91028-7
- J. A. Harvey, M. S. Turner, *Cosmological baryon and lepton number in the presence of
  electroweak fermion-number violation*, Phys. Rev. D **42**, 3344 (1990),
  doi 10.1103/PhysRevD.42.3344
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.BaryonNumber

variable {N N_H : ℕ}

/-- The chemical potentials: of the left-handed quarks, the right-handed up and down quarks (the
same for all generations), of the lepton doublets and right-handed leptons of each generation, and
of the Higgs doublets. -/
structure ChemicalPotentials (N : ℕ) where
  /-- Left-handed quarks. -/
  quark : ℝ
  /-- Right-handed up quarks. -/
  up : ℝ
  /-- Right-handed down quarks. -/
  down : ℝ
  /-- Lepton doublets. -/
  lepton : Fin N → ℝ
  /-- Right-handed charged leptons. -/
  chargedLepton : Fin N → ℝ
  /-- Higgs doublets. -/
  higgs : ℝ

/-- **Equilibrium** of the reactions, with total hypercharge zero, for `N_H` Higgs doublets. -/
structure IsChemicalEquilibrium (N_H : ℕ) (μ : ChemicalPotentials N) : Prop where
  /-- The Yukawa coupling of the up quarks: `q + H ↔ u`. -/
  yukawa_up : μ.up = μ.quark + μ.higgs
  /-- The Yukawa coupling of the down quarks: `q ↔ H + d`. -/
  yukawa_down : μ.quark = μ.higgs + μ.down
  /-- The Yukawa coupling of the charged leptons: `l ↔ H + e`. -/
  yukawa_lepton : ∀ i, μ.lepton i = μ.higgs + μ.chargedLepton i
  /-- The `(B + L)`-violating reaction: three quarks and one lepton of each generation. -/
  anomaly : 3 * N * μ.quark + ∑ i, μ.lepton i = 0
  /-- The total hypercharge is zero. -/
  hypercharge : ∑ i, (μ.quark + 2 * μ.up - μ.down - μ.lepton i - μ.chargedLepton i)
    + 2 * N_H * μ.higgs = 0

/-- The baryon number: `6` states of `q` and `3` each of `u` and `d` per generation, each with
`B = 1/3`. -/
noncomputable def baryonDensity (μ : ChemicalPotentials N) : ℝ :=
  N * (2 * μ.quark + μ.up + μ.down)

/-- The lepton number. -/
noncomputable def leptonDensity (μ : ChemicalPotentials N) : ℝ :=
  ∑ i, (2 * μ.lepton i + μ.chargedLepton i)

/-- In equilibrium `B = 4 N μ_q`, `L = -9 N μ_q - N μ_H` and `8 N μ_q + (4N + 2N_H) μ_H = 0`. -/
private theorem densities_of_equilibrium {μ : ChemicalPotentials N}
    (h : IsChemicalEquilibrium N_H μ) :
    baryonDensity μ = 4 * N * μ.quark ∧
      leptonDensity μ = -(9 * N * μ.quark) - N * μ.higgs ∧
      8 * N * μ.quark + (4 * N + 2 * N_H) * μ.higgs = 0 := by
  have he : ∀ i, μ.chargedLepton i = μ.lepton i - μ.higgs := fun i => by
    rw [h.yukawa_lepton i]
    ring
  have hd : μ.down = μ.quark - μ.higgs := by linear_combination -h.yukawa_down
  have hsum : ∑ i, μ.lepton i = -(3 * N * μ.quark) := by linear_combination h.anomaly
  refine ⟨?_, ?_, ?_⟩
  · rw [baryonDensity, h.yukawa_up, hd]
    ring
  · have h1 : ∀ i, 2 * μ.lepton i + μ.chargedLepton i = 3 * μ.lepton i - μ.higgs := fun i => by
      rw [he]
      ring
    rw [leptonDensity, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have h1 : ∀ i, μ.quark + 2 * μ.up - μ.down - μ.lepton i - μ.chargedLepton i
        = (2 * μ.quark + 4 * μ.higgs) - 2 * μ.lepton i := fun i => by
      rw [he, hd, h.yukawa_up]
      ring
    have h2 := h.hypercharge
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linear_combination h2

/-- **The relation of Harvey and Turner**: `(22N + 13N_H) B = (8N + 4N_H) (B - L)`. -/
theorem baryon_eq_of_equilibrium {μ : ChemicalPotentials N}
    (h : IsChemicalEquilibrium N_H μ) :
    (22 * N + 13 * N_H) * baryonDensity μ
      = (8 * N + 4 * N_H) * (baryonDensity μ - leptonDensity μ) := by
  obtain ⟨hB, hL, hY⟩ := densities_of_equilibrium h
  rw [hB, hL]
  linear_combination (-(2 * (N : ℝ))) * hY

/-- **Three generations and one doublet**: `B = 28/79 (B - L)`. -/
theorem baryon_eq_of_equilibrium_three_one {μ : ChemicalPotentials 3}
    (h : IsChemicalEquilibrium 1 μ) :
    baryonDensity μ = 28 / 79 * (baryonDensity μ - leptonDensity μ) := by
  have h1 := baryon_eq_of_equilibrium h
  push_cast at h1
  linear_combination (1 / 79 : ℝ) * h1

/-- **Without `B - L` all baryons disappear**, and with them the leptons. -/
theorem eq_zero_of_baryon_sub_lepton_eq_zero {μ : ChemicalPotentials N}
    (h : IsChemicalEquilibrium N_H μ) (h0 : baryonDensity μ - leptonDensity μ = 0) :
    baryonDensity μ = 0 ∧ leptonDensity μ = 0 := by
  have h1 := baryon_eq_of_equilibrium h
  rw [h0, mul_zero] at h1
  have hB : baryonDensity μ = 0 := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simp [baryonDensity, hN]
    · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  rw [hB, zero_sub, neg_eq_zero] at h0
  exact ⟨hB, h0⟩

/-- **Every value of `B - L` occurs**: for at least one generation there is an equilibrium with
`B - L = d`. -/
theorem exists_equilibrium (hN : 0 < N) (N_H : ℕ) (d : ℝ) :
    ∃ μ : ChemicalPotentials N, IsChemicalEquilibrium N_H μ
      ∧ baryonDensity μ - leptonDensity μ = d := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (0 : ℝ) < 2 * N + N_H := by positivity
  have h2 : (0 : ℝ) < 22 * N + 13 * N_H := by positivity
  set q : ℝ := d * (2 * N + N_H) / (N * (22 * N + 13 * N_H)) with hq
  set η : ℝ := -(4 * N * q) / (2 * N + N_H) with hη
  set μ : ChemicalPotentials N :=
    ⟨q, q + η, q - η, fun _ => -(3 * q), fun _ => -(3 * q) - η, η⟩ with hμ
  have h : IsChemicalEquilibrium N_H μ := by
    refine ⟨rfl, (add_sub_cancel η q).symm, fun _ => (add_sub_cancel η _).symm, ?_, ?_⟩
    · simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hη]
      field_simp
      ring
  refine ⟨μ, h, ?_⟩
  obtain ⟨hB, hL, -⟩ := densities_of_equilibrium h
  rw [hB, hL]
  simp only [hμ, hη, hq]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.BaryonNumber
