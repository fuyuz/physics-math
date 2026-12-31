module

public import PhysicsMath.Optics.Crystals.Uniaxial

/-!
# Phase matching in a uniaxial crystal

The second harmonic grows over a long distance only if `k(2ω) = 2 k(ω)`, that is if the two waves
have the same index. In a uniaxial crystal this can be reached with an ordinary wave of frequency
`ω` and an extraordinary wave of frequency `2ω` at the right angle `θ` to the optic axis.

## Physical assumptions
Those of `Crystals/Uniaxial.lean`, with principal indices that depend on the frequency (an input):
`m = n_o(ω)` is the ordinary index at `ω`, and `o = n_o(2ω)`, `e = n_e(2ω)` are the principal
indices at `2ω`.

Not covered: walk-off between the two rays, matching with two different waves of frequency
`ω`.

## Main results
- `exists_phaseMatching_iff`: a matching angle exists exactly if `m` lies between `o` and `e`
- `phaseMatching_iff_sin_sq`: the angle
- `isCrystalWave_phaseMatched`: then the two waves have wave vectors `k` and `2k`

## References
- J. A. Giordmaine, *Mixing of Light Beams in Crystals*, Phys. Rev. Lett. **8**, 19 (1962)
-/

@[expose] public section

open Set Real PhysicsMath.Optics.Crystals
open scoped Matrix

namespace PhysicsMath.Optics.NonlinearOptics

variable {m o e θ : ℝ}

/-- **The matching angle**: `cos²θ/o² + sin²θ/e² = 1/m²` holds exactly for
`sin²θ = (m⁻² - o⁻²)/(e⁻² - o⁻²)`. -/
theorem phaseMatching_iff_sin_sq (ho : 0 < o) (he : 0 < e) (hoe : o ≠ e) :
    cos θ ^ 2 / o ^ 2 + sin θ ^ 2 / e ^ 2 = 1 / m ^ 2
      ↔ sin θ ^ 2 = ((m ^ 2)⁻¹ - (o ^ 2)⁻¹) / ((e ^ 2)⁻¹ - (o ^ 2)⁻¹) := by
  have hd : (e ^ 2)⁻¹ - (o ^ 2)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_inj, sq_eq_sq₀ he.le ho.le]
    exact hoe.symm
  have h : cos θ ^ 2 / o ^ 2 + sin θ ^ 2 / e ^ 2
      = sin θ ^ 2 * ((e ^ 2)⁻¹ - (o ^ 2)⁻¹) + (o ^ 2)⁻¹ := by
    rw [cos_sq']
    ring
  rw [h, one_div, eq_div_iff hd, eq_sub_iff_add_eq]

/-- **A matching angle exists** exactly if the index `m` of the fundamental wave lies between the
two principal indices at the double frequency. -/
theorem exists_phaseMatching_iff (hm : 0 < m) (ho : 0 < o) (he : 0 < e) :
    (∃ θ, cos θ ^ 2 / o ^ 2 + sin θ ^ 2 / e ^ 2 = 1 / m ^ 2) ↔ m ∈ uIcc o e := by
  have inv_le : ∀ a b : ℝ, 0 < a → 0 < b → ((a ^ 2)⁻¹ ≤ (b ^ 2)⁻¹ ↔ b ≤ a) := by
    intro a b ha hb
    rw [inv_le_inv₀ (pow_pos ha 2) (pow_pos hb 2), sq_le_sq₀ hb.le ha.le]
  have h : ∀ θ, cos θ ^ 2 / o ^ 2 + sin θ ^ 2 / e ^ 2
      = (1 - sin θ ^ 2) * (o ^ 2)⁻¹ + sin θ ^ 2 * (e ^ 2)⁻¹ := by
    intro θ
    rw [cos_sq']
    ring
  have key : (1 / m ^ 2) ∈ uIcc (o ^ 2)⁻¹ (e ^ 2)⁻¹ ↔ m ∈ uIcc o e := by
    rw [one_div, mem_uIcc, mem_uIcc, inv_le o m ho hm, inv_le m e hm he, inv_le e m he hm,
      inv_le m o hm ho]
    tauto
  rw [← key, ← segment_eq_uIcc]
  constructor
  · rintro ⟨θ, hθ⟩
    exact ⟨1 - sin θ ^ 2, sin θ ^ 2, sub_nonneg.2 (sin_sq_le_one θ), sq_nonneg _,
      sub_add_cancel _ _, by simp only [smul_eq_mul, ← hθ, h]⟩
  · rintro ⟨a, b, ha, hb, hab, hc⟩
    have hb1 : b ≤ 1 := by linarith
    have hs : sin (arcsin √b) = √b :=
      sin_arcsin (le_trans (by norm_num) (sqrt_nonneg _))
        (sqrt_le_one.2 hb1)
    refine ⟨arcsin √b, ?_⟩
    rw [h, hs, sq_sqrt hb, ← hc, show a = 1 - b by linarith, smul_eq_mul, smul_eq_mul]

/-- **The matched waves**: at a matching angle the extraordinary wave of frequency `2ω` has the
index `m` of the ordinary wave of frequency `ω`, so that its wave vector is twice that of the
fundamental wave. -/
theorem isCrystalWave_phaseMatched (ho : 0 < o) (he : 0 < e) (hm : 0 < m)
    (h : cos θ ^ 2 / o ^ 2 + sin θ ^ 2 / e ^ 2 = 1 / m ^ 2) (ω : ℝ) :
    IsCrystalWave (uniaxial (m ^ 2) (m ^ 2)) (axisDirection θ) m (complexVector ![0, 1, 0]) ∧
      IsCrystalWave (uniaxial (o ^ 2) (e ^ 2)) (axisDirection θ) m
        (complexVector (extraordinaryField (o ^ 2) (e ^ 2) θ)) ∧
      waveVector m (2 * ω) (axisDirection θ) = (2 : ℂ) • waveVector m ω (axisDirection θ) := by
  refine ⟨isCrystalWave_ordinary θ rfl,
    isCrystalWave_extraordinary (pow_ne_zero 2 ho.ne') (pow_ne_zero 2 he.ne') ?_, ?_⟩
  · rw [h, mul_one_div_cancel (pow_ne_zero 2 hm.ne')]
  · rw [waveVector, waveVector, smul_smul]
    congr 1
    push_cast
    ring

end PhysicsMath.Optics.NonlinearOptics
