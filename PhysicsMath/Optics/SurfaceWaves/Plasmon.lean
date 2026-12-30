module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.Optics.SurfaceWaves.Polariton

/-!
# The surface plasmon

A metal whose electrons move without friction has `ε = 1 - ω_p²/ω²` (Drude). On its surface to
the vacuum there is, for each wave number `β`, exactly one frequency of a bound wave,
`ω² = ω_p²/2 + β² - √(ω_p⁴/4 + β⁴)`. It increases with `β`, lies below the line of light
`ω < |β|` and tends to `ω_p/√2`. So no plane wave in the vacuum has its wave number; inside a
prism of index `n` one does, for one angle, exactly if `n² > ε/(1 + ε)`.

## Physical assumptions
- The permittivity of Drude's model without friction, `1 - ω_p²/ω²`, an input that describes the
  metal (`Electromagnetism/Matter/Response.lean`).
- `MaxwellEps` and the conditions at the surface of `Polariton.lean`.

## Main definitions
- `plasmaPermittivity`, `plasmonFrequency`

## Main results
- `exists_isBoundWave_plasma_iff`
- `strictMonoOn_plasmonFrequency`, `plasmonFrequency_lt`, `tendsto_plasmonFrequency`
- `existsUnique_prism_angle_iff`

## Not covered
Losses, spatial dispersion, and how much light a prism couples into the wave (the arrangements of
Otto and of Kretschmann): only the matching of the wave numbers is stated.

## References
- R. H. Ritchie, *Plasma Losses by Fast Electrons in Thin Films*, Phys. Rev. **106**, 874 (1957),
  doi 10.1103/PhysRev.106.874
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Optics.SurfaceWaves

/-- The permittivity `1 - ω_p²/ω²` of a metal without friction. -/
noncomputable def plasmaPermittivity (ωp ω : ℝ) : ℝ := 1 - ωp ^ 2 / ω ^ 2

/-- The frequency of the surface plasmon with the wave number `β`. -/
noncomputable def plasmonFrequency (ωp β : ℝ) : ℝ :=
  √(ωp ^ 2 / 2 + β ^ 2 - √(ωp ^ 4 / 4 + β ^ 4))

variable {ωp ω β : ℝ}

private theorem sq_sqrt_term (ωp β : ℝ) :
    √(ωp ^ 4 / 4 + β ^ 4) ^ 2 = ωp ^ 4 / 4 + β ^ 4 :=
  Real.sq_sqrt (by positivity)

private theorem lt_sqrt_term (hp : 0 < ωp) (β : ℝ) :
    β ^ 2 < √(ωp ^ 4 / 4 + β ^ 4) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have h : 0 < ωp ^ 4 := pow_pos hp 4
  have e : (β ^ 2) ^ 2 = β ^ 4 := by ring
  linarith

private theorem half_lt_sqrt_term (hβ : β ≠ 0) : ωp ^ 2 / 2 < √(ωp ^ 4 / 4 + β ^ 4) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have h : 0 < β ^ 4 := (show Even 4 by decide).pow_pos hβ
  have e : (ωp ^ 2 / 2) ^ 2 = ωp ^ 4 / 4 := by ring
  linarith

/-- The square of the plasmon frequency is positive for `β ≠ 0`. -/
private theorem radicand_pos (hp : 0 < ωp) (hβ : β ≠ 0) :
    0 < ωp ^ 2 / 2 + β ^ 2 - √(ωp ^ 4 / 4 + β ^ 4) := by
  have hb : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hp2 : 0 < ωp ^ 2 := pow_pos hp 2
  rw [sub_pos, Real.sqrt_lt' (by positivity)]
  have h := mul_pos hp2 hb
  have e : (ωp ^ 2 / 2 + β ^ 2) ^ 2 = ωp ^ 4 / 4 + β ^ 4 + ωp ^ 2 * β ^ 2 := by ring
  linarith

theorem plasmonFrequency_sq (hp : 0 < ωp) (hβ : β ≠ 0) :
    plasmonFrequency ωp β ^ 2 = ωp ^ 2 / 2 + β ^ 2 - √(ωp ^ 4 / 4 + β ^ 4) :=
  Real.sq_sqrt (radicand_pos hp hβ).le

theorem plasmonFrequency_pos (hp : 0 < ωp) (hβ : β ≠ 0) : 0 < plasmonFrequency ωp β :=
  Real.sqrt_pos.mpr (radicand_pos hp hβ)

/-- The surface plasmon lies below `ω_p/√2`. -/
theorem plasmonFrequency_sq_lt (hp : 0 < ωp) (hβ : β ≠ 0) :
    plasmonFrequency ωp β ^ 2 < ωp ^ 2 / 2 := by
  rw [plasmonFrequency_sq hp hβ]
  linarith [lt_sqrt_term hp β]

/-- The condition of `exists_isBoundWave_tm_iff` for a metal and the vacuum selects one
frequency. -/
private theorem condition_iff (hp : 0 < ωp) (hω : 0 < ω) (hβ : β ≠ 0) :
    (1 * plasmaPermittivity ωp ω < 0 ∧ 1 + plasmaPermittivity ωp ω < 0 ∧
        β ^ 2 = ω ^ 2 * (1 * plasmaPermittivity ωp ω) / (1 + plasmaPermittivity ωp ω)) ↔
      ω = plasmonFrequency ωp β := by
  have hω2 : 0 < ω ^ 2 := pow_pos hω 2
  have hsum : 1 + plasmaPermittivity ωp ω < 0 ↔ ω ^ 2 < ωp ^ 2 / 2 := by
    have e : 1 + plasmaPermittivity ωp ω = (2 * ω ^ 2 - ωp ^ 2) / ω ^ 2 := by
      rw [plasmaPermittivity]
      field_simp
      ring
    rw [e, div_lt_iff₀ hω2, zero_mul]
    constructor <;> intro h <;> linarith
  have hrel : ω ^ 2 < ωp ^ 2 / 2 →
      (β ^ 2 = ω ^ 2 * (1 * plasmaPermittivity ωp ω) / (1 + plasmaPermittivity ωp ω) ↔
        ω ^ 2 = plasmonFrequency ωp β ^ 2) := fun h => by
    have hs := (hsum.mpr h).ne
    have e : (ω ^ 2 * (1 * plasmaPermittivity ωp ω) - β ^ 2 * (1 + plasmaPermittivity ωp ω))
        * ω ^ 2
        = (ω ^ 2 - (ωp ^ 2 / 2 + β ^ 2 - √(ωp ^ 4 / 4 + β ^ 4)))
          * (ω ^ 2 - (ωp ^ 2 / 2 + β ^ 2 + √(ωp ^ 4 / 4 + β ^ 4))) := by
      have h1 := sq_sqrt_term ωp β
      generalize √(ωp ^ 4 / 4 + β ^ 4) = s at h1 ⊢
      rw [plasmaPermittivity]
      field_simp
      linear_combination 4 * h1
    have hne : ω ^ 2 - (ωp ^ 2 / 2 + β ^ 2 + √(ωp ^ 4 / 4 + β ^ 4)) ≠ 0 := by
      have h2 := Real.sqrt_nonneg (ωp ^ 4 / 4 + β ^ 4)
      have h3 := sq_nonneg β
      exact (by linarith : ω ^ 2 - (ωp ^ 2 / 2 + β ^ 2 + √(ωp ^ 4 / 4 + β ^ 4)) < 0).ne
    rw [eq_div_iff hs, plasmonFrequency_sq hp hβ, eq_comm, ← sub_eq_zero,
      ← mul_left_inj' hω2.ne', zero_mul, e, mul_eq_zero, or_iff_left hne, sub_eq_zero]
  constructor
  · rintro ⟨-, h2, h3⟩
    have h := (hrel (hsum.mp h2)).mp h3
    exact (pow_left_inj₀ hω.le (plasmonFrequency_pos hp hβ).le two_ne_zero).mp h
  · intro h
    have hlt : ω ^ 2 < ωp ^ 2 / 2 := h ▸ plasmonFrequency_sq_lt hp hβ
    have h2 := hsum.mpr hlt
    refine ⟨?_, h2, (hrel hlt).mpr (by rw [h])⟩
    rw [one_mul]
    linarith

/-- At the frequency `ω_p`, where the permittivity of the metal vanishes, Ampère's law leaves no
TM wave: `β b_y = 0` in the metal, and then `b_y = 0` in the vacuum as well. -/
private theorem magnetic_eq_zero_of_permittivity_zero {a₁ b₁ a₂ b₂ : ℝ → Fin 3 → ℂ}
    (hω : ω ≠ 0) (hβ : β ≠ 0) (h : IsBoundWave 1 0 ω β a₁ b₁ a₂ b₂)
    (htm : IsBoundWave.IsTM b₁ b₂) : (∀ z ≤ 0, b₁ z 1 = 0) ∧ ∀ z, 0 ≤ z → b₂ z 1 = 0 := by
  have h2 : ∀ z, 0 ≤ z → b₂ z 1 = 0 := fun z hz => by
    have hm := (h.maxwell₂ (fun _ => z) hz).ampere 2
    rw [spatialCurl_surfaceField fun i => differentiable_pi.1 h.diff_b₂ i _, zero_smul] at hm
    simpa [hβ, Interfaces.phase_ne_zero, Complex.I_ne_zero] using hm
  obtain ⟨c, h1, -, hc⟩ := IsBoundWave.tm_profile_lower one_ne_zero hω h htm
  have hc0 : c = 0 := by rw [← hc, h.continuity.2.2.2, h2 0 le_rfl]
  exact ⟨fun z hz => by rw [h1 z hz, hc0, zero_mul], h2⟩

/-- **Exactly one frequency** for each wave number `β ≠ 0`: a bound wave between the vacuum and a
metal without friction exists exactly at the frequency of the surface plasmon. -/
theorem exists_isBoundWave_plasma_iff (hp : 0 < ωp) (hω : 0 < ω) (hβ : β ≠ 0) :
    (∃ a₁ b₁ a₂ b₂, IsBoundWave 1 (plasmaPermittivity ωp ω) ω β a₁ b₁ a₂ b₂ ∧
        IsBoundWave.IsTM b₁ b₂ ∧
        ((∃ z ≤ 0, b₁ z 1 ≠ 0) ∨ ∃ z, 0 ≤ z ∧ b₂ z 1 ≠ 0)) ↔
      ω = plasmonFrequency ωp β := by
  rcases eq_or_ne ω ωp with rfl | hres
  · have e : plasmaPermittivity ω ω = 0 := by
      rw [plasmaPermittivity, div_self (pow_ne_zero 2 hω.ne'), sub_self]
    have hlt : plasmonFrequency ω β ≠ ω := fun h => by
      have h1 := condition_iff hp hω hβ |>.2 h.symm
      rw [e, mul_zero] at h1
      exact lt_irrefl _ h1.1
    refine iff_of_false ?_ fun h => hlt h.symm
    rintro ⟨a₁, b₁, a₂, b₂, hw, htm, hne⟩
    rw [e] at hw
    obtain ⟨h1, h2⟩ := magnetic_eq_zero_of_permittivity_zero hω.ne' hβ hw htm
    rcases hne with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
    exacts [h (h1 z hz), h (h2 z hz)]
  have h2 : plasmaPermittivity ωp ω ≠ 0 := by
    rw [plasmaPermittivity, sub_ne_zero, ne_comm, Ne,
      div_eq_one_iff_eq (pow_ne_zero 2 hω.ne'), pow_left_inj₀ hp.le hω.le two_ne_zero]
    exact hres.symm
  rw [exists_isBoundWave_tm_iff one_ne_zero h2 hω.ne', condition_iff hp hω hβ]

/-- **The surface plasmon increases with the wave number.** -/
theorem strictMonoOn_plasmonFrequency (hp : 0 < ωp) :
    StrictMonoOn (plasmonFrequency ωp) (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  have hp2 : 0 < ωp ^ 2 := pow_pos hp 2
  have key : ∀ y : ℝ, 0 ≤ y → ωp ^ 2 / 2 + y - √(ωp ^ 4 / 4 + y ^ 2)
      = ωp ^ 2 / 2 - ωp ^ 4 / 4 / (y + √(ωp ^ 4 / 4 + y ^ 2)) := fun y hy => by
    have hs := Real.sq_sqrt (show 0 ≤ ωp ^ 4 / 4 + y ^ 2 by positivity)
    have h0 : 0 < √(ωp ^ 4 / 4 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hd : y + √(ωp ^ 4 / 4 + y ^ 2) ≠ 0 := (add_pos_of_nonneg_of_pos hy h0).ne'
    generalize √(ωp ^ 4 / 4 + y ^ 2) = s at hs hd ⊢
    field_simp
    linear_combination (-8) * hs
  have e : ∀ c : ℝ, c ^ 4 = (c ^ 2) ^ 2 := fun c => by ring
  refine Real.sqrt_lt_sqrt ?_ ?_
  · have h := Real.sqrt_le_iff.mpr (show 0 ≤ ωp ^ 2 / 2 + a ^ 2 ∧
      ωp ^ 4 / 4 + a ^ 4 ≤ (ωp ^ 2 / 2 + a ^ 2) ^ 2 from ⟨by positivity, by
        have h1 := mul_nonneg hp2.le (sq_nonneg a)
        have h2 : (ωp ^ 2 / 2 + a ^ 2) ^ 2 = ωp ^ 4 / 4 + a ^ 4 + ωp ^ 2 * a ^ 2 := by ring
        linarith⟩)
    exact sub_nonneg.mpr h
  · rw [e a, e b, key _ (sq_nonneg a), key _ (sq_nonneg b)]
    have h4 : 0 < ωp ^ 4 := pow_pos hp 4
    have hda : 0 < a ^ 2 + √(ωp ^ 4 / 4 + (a ^ 2) ^ 2) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.sqrt_pos.mpr (by positivity))
    have hlt : a ^ 2 + √(ωp ^ 4 / 4 + (a ^ 2) ^ 2) < b ^ 2 + √(ωp ^ 4 / 4 + (b ^ 2) ^ 2) := by
      refine add_lt_add_of_lt_of_le hsq (Real.sqrt_le_sqrt ?_)
      have := pow_le_pow_left₀ (sq_nonneg a) hsq.le 2
      linarith
    exact sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) hda hlt) _

/-- **Below the line of light**: `ω < |β|`. -/
theorem plasmonFrequency_lt (hp : 0 < ωp) (hβ : β ≠ 0) : plasmonFrequency ωp β < |β| := by
  have h : plasmonFrequency ωp β ^ 2 < |β| ^ 2 := by
    rw [sq_abs, plasmonFrequency_sq hp hβ]
    linarith [half_lt_sqrt_term (ωp := ωp) hβ]
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) h

/-- No plane wave in the vacuum has the wave number of the surface plasmon along the surface. -/
theorem ne_vacuum_dispersion_plasmon (hp : 0 < ωp) (hβ : β ≠ 0) (q : ℝ) :
    β ^ 2 + q ^ 2 ≠ plasmonFrequency ωp β ^ 2 := by
  have h := pow_lt_pow_left₀ (plasmonFrequency_lt hp hβ) (plasmonFrequency_pos hp hβ).le
    two_ne_zero
  rw [sq_abs] at h
  exact (h.trans_le (le_add_of_nonneg_right (sq_nonneg q))).ne'

/-- **Short waves**: the frequency tends to `ω_p/√2`. -/
theorem tendsto_plasmonFrequency (hp : 0 < ωp) :
    Tendsto (plasmonFrequency ωp) atTop (𝓝 (ωp / √2)) := by
  have h0 : Tendsto (fun β : ℝ => ωp ^ 4 / 4 / (β ^ 2 + √(ωp ^ 4 / 4 + β ^ 4))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_mono (fun β => le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (tendsto_pow_atTop two_ne_zero)
  have h1 : Tendsto (fun β : ℝ => ωp ^ 2 / 2 + β ^ 2 - √(ωp ^ 4 / 4 + β ^ 4)) atTop
      (𝓝 (ωp ^ 2 / 2)) := by
    have h := (tendsto_const_nhds (x := ωp ^ 2 / 2)).sub h0
    rw [sub_zero] at h
    refine h.congr fun β => ?_
    have hs := sq_sqrt_term ωp β
    have h0 : 0 < √(ωp ^ 4 / 4 + β ^ 4) := Real.sqrt_pos.mpr (by positivity)
    have hd : β ^ 2 + √(ωp ^ 4 / 4 + β ^ 4) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) h0).ne'
    generalize √(ωp ^ 4 / 4 + β ^ 4) = s at hs hd ⊢
    field_simp
    linear_combination 8 * hs
  have h := h1.sqrt
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le] at h

/-- **The prism**: a wave in a medium of index `n` has the wave number `ω √(ε/(1 + ε))` of the
surface wave along the surface for one angle of incidence exactly if `n² > ε/(1 + ε)`. -/
theorem existsUnique_prism_angle_iff {n ε : ℝ} (hω : 0 < ω) (hn : 0 < n) (hε : ε < -1) :
    (∃! θ, θ ∈ Ioo 0 (π / 2) ∧ n * ω * sin θ = ω * √(ε / (1 + ε))) ↔ ε / (1 + ε) < n ^ 2 := by
  have hq : 0 < ε / (1 + ε) := div_pos_of_neg_of_neg (by linarith) (by linarith)
  set s := √(ε / (1 + ε)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq
  have hiff : ε / (1 + ε) < n ^ 2 ↔ s < n := (Real.sqrt_lt' hn).symm
  have heq : ∀ θ, n * ω * sin θ = ω * s ↔ sin θ = s / n := fun θ => by
    rw [eq_div_iff hn.ne', show n * ω * sin θ = ω * (sin θ * n) by ring,
      mul_right_inj' hω.ne']
  rw [hiff]
  constructor
  · rintro ⟨θ, ⟨hθ, h⟩, -⟩
    have h1 : sin θ < 1 := by
      rw [← sin_pi_div_two]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos]) le_rfl hθ.2
    rwa [(heq θ).mp h, div_lt_one hn] at h1
  · intro h
    have h1 : s / n < 1 := (div_lt_one hn).mpr h
    have h0 : 0 < s / n := div_pos hs0 hn
    have hsin : sin (arcsin (s / n)) = s / n := sin_arcsin (by linarith) h1.le
    refine ⟨arcsin (s / n), ⟨⟨arcsin_pos.mpr h0, arcsin_lt_pi_div_two.mpr h1⟩,
      (heq _).mpr hsin⟩, fun θ hθ => ?_⟩
    rw [← (heq θ).mp hθ.2, arcsin_sin (by linarith [hθ.1.1, pi_pos]) hθ.1.2.le]

end PhysicsMath.Optics.SurfaceWaves
