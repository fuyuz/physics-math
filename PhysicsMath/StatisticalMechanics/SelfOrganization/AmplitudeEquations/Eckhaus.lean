module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Modes

/-!
# The instability of Eckhaus

The stationary pattern `R e^{iqx}`, `R² = 1 - q²`, of the real equation
`∂ₜA = A + ∂ₓ²A - |A|² A`, disturbed by `(u + iv) e^{iqx}`. The linearized equations are
`∂ₜu = ∂ₓ²u - 2q ∂ₓv - 2R² u`, `∂ₜv = ∂ₓ²v + 2q ∂ₓu`. Disturbances of the wave number `k` have
two real growth rates, the roots of `σ² + 2(k² + R²)σ + k²(k² + 2R² - 4q²)`, and one of them is
positive exactly if `k² < 4q² - 2R²`: the patterns with `q² > 1/3` are unstable.

## Physical assumptions
None. Stability is that of the **linearized** equation.

## Main definitions
- `IsEckhausRate q R k σ`: a disturbance of wave number `k` grows as `e^{σt}`

## Main results
- `isEckhausRate_iff`: the growth rates solve the quadratic equation
- `eckhaus_rate_real`: its complex roots are real
- `exists_growing_eckhaus_iff`: a growing disturbance of wave number `k` exists exactly if
  `k² < 4q² - 2R²`
- `antitone_eckhaus_disturbance`: otherwise no disturbance of this wave number grows
- `eckhaus_unstable_iff`: the pattern is unstable exactly if `q² > 1/3`
- `eckhaus_unstable_ring_iff`: on a ring of length `L` exactly if `q² > 1/3 + (2π/L)²/6`

## Not covered
Disturbances as superpositions of different wave numbers; the nonlinear stage.

## References
- L. Kramer, W. Zimmermann, *On the Eckhaus instability for spatially periodic patterns*,
  Physica D **16**, 221 (1985), doi 10.1016/0167-2789(85)90059-4
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993), doi 10.1103/RevModPhys.65.851
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

variable {q R k σ : ℝ}

/-- `σ` is a **growth rate** of the wave number `k`: the linearized equations are solved by a
nonzero disturbance `u = α e^{σt} cos kx`, `v = β e^{σt} sin kx`. -/
def IsEckhausRate (q R k σ : ℝ) : Prop :=
  ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ IsLinearizedGinzburgLandau 0 0 q R
    (disturbanceMode k (fun t => α * Real.exp (σ * t)) fun t => I * β * Real.exp (σ * t))

private theorem exists_kernel_iff (m₁₁ m₁₂ m₂₂ : ℝ) :
    (∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ m₁₁ * α + m₁₂ * β = 0 ∧ m₁₂ * α + m₂₂ * β = 0)
      ↔ m₁₁ * m₂₂ - m₁₂ ^ 2 = 0 := by
  constructor
  · rintro ⟨α, β, h0, h1, h2⟩
    have ha : (m₁₁ * m₂₂ - m₁₂ ^ 2) * α = 0 := by linear_combination m₂₂ * h1 - m₁₂ * h2
    have hb : (m₁₁ * m₂₂ - m₁₂ ^ 2) * β = 0 := by linear_combination m₁₁ * h2 - m₁₂ * h1
    rcases h0 with h0 | h0
    · exact (mul_eq_zero.1 ha).resolve_right h0
    · exact (mul_eq_zero.1 hb).resolve_right h0
  · intro h
    by_cases h0 : m₁₁ = 0 ∧ m₁₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.1], by simp [h0.2]⟩
    refine ⟨m₁₂, -m₁₁, ?_, by ring, by linear_combination -h⟩
    by_contra h'
    rw [not_or, not_not, not_not, neg_eq_zero] at h'
    exact h0 ⟨h'.2, h'.1⟩

/-- **The growth rates** of the wave number `k ≠ 0` are the roots of
`σ² + 2(k² + R²)σ + k²(k² + 2R² - 4q²)`. -/
theorem isEckhausRate_iff (hk : k ≠ 0) :
    IsEckhausRate q R k σ
      ↔ σ ^ 2 + 2 * (k ^ 2 + R ^ 2) * σ + k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) = 0 := by
  have mode : ∀ α β : ℝ, IsLinearizedGinzburgLandau 0 0 q R
        (disturbanceMode k (fun t => α * Real.exp (σ * t)) fun t => I * β * Real.exp (σ * t))
      ↔ (σ + k ^ 2 + 2 * R ^ 2) * α + 2 * q * k * β = 0
        ∧ 2 * q * k * α + (σ + k ^ 2) * β = 0 := by
    intro α β
    have de : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.exp (σ * t) : ℂ))
        (σ * Real.exp (σ * t)) t := fun t => by
      have u : HasDerivAt (fun t => σ * t) σ t := by simpa using (hasDerivAt_id t).const_mul σ
      refine u.exp.ofReal_comp.congr_deriv ?_
      push_cast
      ring
    rw [isLinearizedGinzburgLandau_mode_iff hk]
    have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (α : ℂ) * Real.exp (σ * t))
        (α * (σ * Real.exp (σ * t))) t := fun t => (de t).const_mul _
    have d2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => I * β * (Real.exp (σ * t) : ℂ))
        (I * β * (σ * Real.exp (σ * t))) t := fun t => (de t).const_mul _
    have e1 : ∀ t : ℝ, (1 + I * (0 : ℝ)) * (-k ^ 2 * (α * Real.exp (σ * t))
            + 2 * I * q * k * (I * β * Real.exp (σ * t)))
          - (1 + I * (0 : ℝ)) * R ^ 2 * (α * Real.exp (σ * t)
            + conj ((α : ℂ) * Real.exp (σ * t)))
        = ((-(k ^ 2 + 2 * R ^ 2) * α - 2 * q * k * β : ℝ) : ℂ) * Real.exp (σ * t) := by
      intro t
      simp only [ofReal_zero, mul_zero, add_zero, one_mul, map_mul, conj_ofReal]
      push_cast
      linear_combination 2 * q * k * β * Complex.exp (σ * t) * I_sq
    have e2 : ∀ t : ℝ, (1 + I * (0 : ℝ)) * (-k ^ 2 * (I * β * Real.exp (σ * t))
            - 2 * I * q * k * (α * Real.exp (σ * t)))
          - (1 + I * (0 : ℝ)) * R ^ 2 * (I * β * Real.exp (σ * t)
            + conj (I * β * (Real.exp (σ * t) : ℂ)))
        = I * ((-(k ^ 2) * β - 2 * q * k * α : ℝ) : ℂ) * Real.exp (σ * t) := by
      intro t
      simp only [ofReal_zero, mul_zero, add_zero, one_mul, map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    simp only [e1, e2]
    constructor
    · intro h
      have h1 := (d1 0).unique (h 0).1
      have h2 := (d2 0).unique (h 0).2
      simp only [mul_zero, Real.exp_zero, ofReal_one, mul_one] at h1 h2
      have h1' : α * σ = -(k ^ 2 + 2 * R ^ 2) * α - 2 * q * k * β := by exact_mod_cast h1
      have h2' : β * σ = -(k ^ 2) * β - 2 * q * k * α := by
        rw [mul_assoc] at h2
        exact_mod_cast mul_left_cancel₀ I_ne_zero h2
      exact ⟨by linear_combination h1', by linear_combination h2'⟩
    · rintro ⟨h1, h2⟩ t
      have h1' : α * σ = -(k ^ 2 + 2 * R ^ 2) * α - 2 * q * k * β := by linear_combination h1
      have h2' : β * σ = -(k ^ 2) * β - 2 * q * k * α := by linear_combination h2
      refine ⟨(d1 t).congr_deriv ?_, (d2 t).congr_deriv ?_⟩
      · rw [← h1']
        push_cast
        ring
      · rw [← h2']
        push_cast
        ring
  simp only [IsEckhausRate, mode]
  rw [exists_kernel_iff]
  constructor <;> intro h <;> linear_combination h

/-- **The growth rates are real**: every complex root of the quadratic equation is real. -/
theorem eckhaus_rate_real (q R k : ℝ) {z : ℂ}
    (hz : z ^ 2 + 2 * (k ^ 2 + R ^ 2) * z + k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) = 0) :
    z.im = 0 := by
  have h : (z + (k ^ 2 + R ^ 2 : ℝ)) ^ 2 = (R ^ 4 + 4 * q ^ 2 * k ^ 2 : ℝ) := by
    push_cast
    linear_combination hz
  have hd : 0 ≤ R ^ 4 + 4 * q ^ 2 * k ^ 2 := by positivity
  rw [← Real.sq_sqrt hd, ofReal_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h <;>
  · have := congrArg Complex.im h
    simpa only [add_im, neg_im, ofReal_im, add_zero, neg_zero] using this

/-- **Some disturbance of the wave number `k` grows** exactly if `k² < 4q² - 2R²`. -/
theorem exists_growing_eckhaus_iff (hk : k ≠ 0) :
    (∃ σ, 0 < σ ∧ IsEckhausRate q R k σ) ↔ k ^ 2 < 4 * q ^ 2 - 2 * R ^ 2 := by
  simp only [isEckhausRate_iff hk]
  have k0 : 0 < k ^ 2 := by positivity
  constructor
  · rintro ⟨σ, hσ, h⟩
    have h1 : 0 ≤ 2 * (k ^ 2 + R ^ 2) * σ := by positivity
    have h2 : k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) < 0 := by nlinarith [mul_pos hσ hσ]
    linarith [neg_of_mul_neg_right h2 k0.le]
  · intro h
    have h2 : k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) < 0 :=
      mul_neg_of_pos_of_neg k0 (by linarith)
    set B := k ^ 2 + R ^ 2 with hB
    set D := k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) with hD
    have B0 : 0 ≤ B := by positivity
    have s := Real.sq_sqrt (show 0 ≤ B ^ 2 - D by nlinarith [sq_nonneg B])
    refine ⟨√(B ^ 2 - D) - B, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), ?_⟩
    linear_combination s

/-- **The stable side**: if `k² ≥ 4q² - 2R²`, the size `|W₁|² + |W₂|²` of no disturbance
`W₁ cos kx + W₂ sin kx` of the wave number `k ≠ 0` increases. -/
theorem antitone_eckhaus_disturbance {W₁ W₂ : ℝ → ℂ} (hk : k ≠ 0)
    (h : IsLinearizedGinzburgLandau 0 0 q R (disturbanceMode k W₁ W₂))
    (hs : 4 * q ^ 2 - 2 * R ^ 2 ≤ k ^ 2) :
    Antitone fun t => normSq (W₁ t) + normSq (W₂ t) := by
  rw [isLinearizedGinzburgLandau_mode_iff hk] at h
  have dn : ∀ {W : ℝ → ℂ} {W' : ℂ} {t : ℝ}, HasDerivAt W W' t →
      HasDerivAt (fun t => normSq (W t)) (2 * ((W t).re * W'.re + (W t).im * W'.im)) t := by
    intro W W' t hW
    have hr := reCLM.hasFDerivAt.comp_hasDerivAt t hW
    have hi := imCLM.hasFDerivAt.comp_hasDerivAt t hW
    have := (hr.fun_mul hr).fun_add (hi.fun_mul hi)
    simp only [Function.comp_apply, reCLM_apply, imCLM_apply] at this
    simp only [normSq_apply]
    exact this.congr_deriv (by ring)
  refine antitone_of_hasDerivAt_nonpos
    (fun t => (dn (h t).1).fun_add (dn (h t).2)) fun t => ?_
  simp only [ofReal_zero, mul_zero, add_zero, one_mul, sub_re, sub_im, add_re, add_im, mul_re,
    mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im, re_ofNat,
    im_ofNat, ← ofReal_pow, zero_mul, sub_zero, mul_one, zero_add, neg_zero, Pi.zero_apply]
  -- two negative semidefinite quadratic forms
  have k0 : 0 < k ^ 2 := by positivity
  have hA : 0 < k ^ 2 + 2 * R ^ 2 := by positivity
  have form : ∀ x y : ℝ, 0 ≤ (k ^ 2 + 2 * R ^ 2) * x ^ 2 + 4 * q * k * x * y + k ^ 2 * y ^ 2 := by
    intro x y
    refine nonneg_of_mul_nonneg_right ?_ hA
    have e : (k ^ 2 + 2 * R ^ 2) * ((k ^ 2 + 2 * R ^ 2) * x ^ 2 + 4 * q * k * x * y
          + k ^ 2 * y ^ 2)
        = ((k ^ 2 + 2 * R ^ 2) * x + 2 * q * k * y) ^ 2
          + k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2) * y ^ 2 := by ring
    rw [e]
    have : 0 ≤ k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2 := by linarith
    positivity
  linarith [form (W₁ t).re (W₂ t).im, form (W₂ t).re (-(W₁ t).im)]

/-- **The instability of Eckhaus**: some disturbance of the pattern `R e^{iqx}`, `R² = 1 - q²`,
grows exactly if `q² > 1/3`. -/
theorem eckhaus_unstable_iff (hR : R ^ 2 = 1 - q ^ 2) :
    (∃ k σ, k ≠ 0 ∧ 0 < σ ∧ IsEckhausRate q R k σ) ↔ 1 / 3 < q ^ 2 := by
  constructor
  · rintro ⟨k, σ, hk, h⟩
    have h1 := (exists_growing_eckhaus_iff hk).1 ⟨σ, h⟩
    linarith [sq_nonneg k]
  · intro h
    have h0 : 0 < 6 * q ^ 2 - 2 := by linarith
    set k := √(6 * q ^ 2 - 2) / 2 with hk
    have k0 : k ≠ 0 := (div_pos (Real.sqrt_pos.2 h0) two_pos).ne'
    have k2 : k ^ 2 = (6 * q ^ 2 - 2) / 4 := by
      rw [hk, div_pow, Real.sq_sqrt h0.le]
      norm_num
    obtain ⟨σ, hσ⟩ := (exists_growing_eckhaus_iff (q := q) (R := R) k0).2 (by
      rw [k2, hR]
      linarith)
    exact ⟨k, σ, k0, hσ⟩

/-- **On a ring of length `L`** the disturbances have the wave numbers `k = 2πm/L`; one of them
with `m ≠ 0` grows exactly if `q² > 1/3 + (2π/L)²/6`. -/
theorem eckhaus_unstable_ring_iff {L : ℝ} (hL : 0 < L) (hR : R ^ 2 = 1 - q ^ 2) :
    (∃ m : ℕ, ∃ σ, m ≠ 0 ∧ 0 < σ ∧ IsEckhausRate q R (2 * Real.pi * m / L) σ)
      ↔ 1 / 3 + (2 * Real.pi / L) ^ 2 / 6 < q ^ 2 := by
  have k0 : ∀ m : ℕ, m ≠ 0 → 2 * Real.pi * m / L ≠ 0 := fun m hm => by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have := Real.pi_ne_zero
    have := hL.ne'
    positivity
  constructor
  · rintro ⟨m, σ, hm, h⟩
    have h1 := (exists_growing_eckhaus_iff (k0 m hm)).1 ⟨σ, h⟩
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
    have h2 : 2 * Real.pi / L ≤ 2 * Real.pi * m / L := by
      rw [div_le_div_iff_of_pos_right hL]
      exact le_mul_of_one_le_right (by positivity) m1
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    linarith
  · intro h
    have h1 : (2 * Real.pi * (1 : ℕ) / L) ^ 2 < 4 * q ^ 2 - 2 * R ^ 2 := by
      rw [Nat.cast_one, mul_one, hR]
      linarith
    obtain ⟨σ, hσ⟩ := (exists_growing_eckhaus_iff (k0 1 one_ne_zero)).2 h1
    exact ⟨1, σ, one_ne_zero, hσ⟩

end PhysicsMath.StatisticalMechanics.SelfOrganization
