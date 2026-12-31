module

public import PhysicsMath.Mathematics.PlanarLinearSystem
public import PhysicsMath.Mathematics.QuadraticRoots
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Modes

/-!
# The instability of Benjamin, Feir and Newell

The homogeneous oscillation `e^{-ict}` of the complex equation of Ginzburg and Landau, disturbed
by `(1 + u + iv) e^{-ict}`. The linearized equations are `∂ₜu = ∂ₓ²u - b ∂ₓ²v - 2u`,
`∂ₜv = ∂ₓ²v + b ∂ₓ²u - 2cu`. Disturbances of the wave number `k` have the growth rates that solve
`σ² + 2(1 + k²)σ + k²(2(1 + bc) + (1 + b²)k²)`, so some disturbance grows exactly if `1 + bc < 0`,
namely those with `0 < k² < -2(1 + bc)/(1 + b²)`. For small `k` the slow rate is
`-(1 + bc)k² - b²(1 + c²)k⁴/2 + O(k⁶)`: the phase diffuses with a negative coefficient and is
damped at short waves. These are the linear terms of the equation of Kuramoto and Sivashinsky.

## Physical assumptions
None. Stability is that of the **linearized** equation.

## Main definitions
- `IsBenjaminFeirRate b c k σ`, `benjaminFeirSlowRate`

## Main results
- `isBenjaminFeirRate_iff`, `exists_root_benjaminFeir_iff`: the growth rates
- `exists_growing_benjaminFeir_iff`: a growing disturbance of wave number `k` exists exactly if
  `0 < -2(1 + bc) - (1 + b²)k²`
- `bounded_benjaminFeir_disturbance`: otherwise all disturbances of this wave number stay bounded
- `benjaminFeir_unstable_iff`: the oscillation is unstable exactly if `1 + bc < 0`
- `abs_benjaminFeirSlowRate_sub_le`: the expansion for small wave numbers, with a bound

## Not covered
The nonlinear stage of the instability; the derivation of the equation of Kuramoto and
Sivashinsky for the phase.

## References
- T. B. Benjamin, J. E. Feir, *The disintegration of wave trains on deep water*,
  J. Fluid Mech. **27**, 417 (1967), doi 10.1017/S002211206700045X
- J. T. Stuart, R. C. DiPrima, *The Eckhaus and Benjamin-Feir resonance mechanisms*,
  Proc. R. Soc. Lond. A **362**, 27 (1978), doi 10.1098/rspa.1978.0118
- I. S. Aranson, L. Kramer, *The world of the complex Ginzburg-Landau equation*,
  Rev. Mod. Phys. **74**, 99 (2002), doi 10.1103/RevModPhys.74.99
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {b c k σ : ℝ}

/-- `σ` is a **growth rate** of the wave number `k`: the linearized equations are solved by the
nonzero disturbance `(α + iβ) e^{σt} cos kx` with real `α`, `β`. -/
def IsBenjaminFeirRate (b c k σ : ℝ) : Prop :=
  ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ IsLinearizedGinzburgLandau b c 0 1
    (disturbanceMode k (fun t => (α + I * β) * Real.exp (σ * t)) fun _ => 0)

/-- The right-hand side for one of the coefficients of a mode, in real and imaginary parts. -/
private theorem rhs_homogeneous (b c k : ℝ) (W W' : ℂ) :
    (1 + I * b) * (-k ^ 2 * W + 2 * I * (0 : ℝ) * k * W')
        - (1 + I * c) * (1 : ℝ) ^ 2 * (W + conj W)
      = ((-(k ^ 2) - 2) * W.re + b * k ^ 2 * W.im : ℝ)
        + I * ((-(b * k ^ 2) - 2 * c) * W.re + -(k ^ 2) * W.im : ℝ) := by
  apply Complex.ext <;> simp [← ofReal_pow] <;> ring

/-- **The growth rates** of the wave number `k ≠ 0` are the roots of
`σ² + 2(1 + k²)σ + k²(2(1 + bc) + (1 + b²)k²)`. -/
theorem isBenjaminFeirRate_iff (hk : k ≠ 0) :
    IsBenjaminFeirRate b c k σ
      ↔ σ ^ 2 + 2 * (1 + k ^ 2) * σ + k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2) = 0 := by
  have mode : ∀ α β : ℝ, IsLinearizedGinzburgLandau b c 0 1
        (disturbanceMode k (fun t => (α + I * β) * Real.exp (σ * t)) fun _ => 0)
      ↔ (σ + k ^ 2 + 2) * α + -(b * k ^ 2) * β = 0
        ∧ (b * k ^ 2 + 2 * c) * α + (σ + k ^ 2) * β = 0 := by
    intro α β
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (α + I * β) * (Real.exp (σ * t) : ℂ))
        ((α + I * β) * (σ * Real.exp (σ * t))) t := fun t => by
      have u : HasDerivAt (fun t => σ * t) σ t := by simpa using (hasDerivAt_id t).const_mul σ
      refine (u.exp.ofReal_comp.const_mul _).congr_deriv ?_
      push_cast
      ring
    have z : ∀ t : ℝ, (1 + I * b) * (-k ^ 2 * (0 : ℂ)
          - 2 * I * (0 : ℝ) * k * ((α + I * β) * Real.exp (σ * t)))
        - (1 + I * c) * (1 : ℝ) ^ 2 * (0 + conj 0) = 0 := fun t => by simp
    have re : ∀ t : ℝ, ((α + I * β) * (Real.exp (σ * t) : ℂ)).re = α * Real.exp (σ * t) :=
      fun t => by simp [-ofReal_exp]
    have im : ∀ t : ℝ, ((α + I * β) * (Real.exp (σ * t) : ℂ)).im = β * Real.exp (σ * t) :=
      fun t => by simp [-ofReal_exp]
    rw [isLinearizedGinzburgLandau_mode_iff hk]
    simp only [rhs_homogeneous, re, im, z]
    constructor
    · intro h
      have h1 := (d 0).unique (h 0).1
      simp only [mul_zero, Real.exp_zero, ofReal_one, mul_one] at h1
      have hr := congrArg Complex.re h1
      have hi := congrArg Complex.im h1
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul,
        mul_zero, one_mul, sub_self, add_zero, sub_zero, zero_add] at hr hi
      exact ⟨by linear_combination hr, by linear_combination hi⟩
    · rintro ⟨h1, h2⟩ t
      refine ⟨(d t).congr_deriv ?_, hasDerivAt_const t _⟩
      have h1' : (α : ℂ) * σ = (-(k ^ 2) - 2) * α + b * k ^ 2 * β := by
        exact_mod_cast show α * σ = (-(k ^ 2) - 2) * α + b * k ^ 2 * β by linear_combination h1
      have h2' : (β : ℂ) * σ = (-(b * k ^ 2) - 2 * c) * α + -(k ^ 2) * β := by
        exact_mod_cast show β * σ = (-(b * k ^ 2) - 2 * c) * α + -(k ^ 2) * β by
          linear_combination h2
      push_cast
      linear_combination (Complex.exp (σ * t)) * h1' + I * Complex.exp (σ * t) * h2'
  simp only [IsBenjaminFeirRate, mode]
  rw [exists_ne_zero_two_iff]
  constructor <;> intro h <;> linear_combination h

/-- **Some root has a positive real part** exactly if `k²(2(1 + bc) + (1 + b²)k²) < 0`. -/
theorem exists_root_benjaminFeir_iff (b c k : ℝ) :
    (∃ z : ℂ, z ^ 2 + 2 * (1 + k ^ 2) * z
        + k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2) = 0 ∧ 0 < z.re)
      ↔ k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2) < 0 := by
  have h := exists_root_re_pos_iff (τ := -(2 * (1 + k ^ 2)))
    (δ := k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2))
  push_cast at h
  simp only [neg_mul, sub_neg_eq_add] at h
  rw [h, or_iff_right (by nlinarith [sq_nonneg k])]

/-- **A growing disturbance of the wave number `k ≠ 0`** exists exactly if
`(1 + b²)k² < -2(1 + bc)`. -/
theorem exists_growing_benjaminFeir_iff (hk : k ≠ 0) :
    (∃ σ, 0 < σ ∧ IsBenjaminFeirRate b c k σ) ↔ (1 + b ^ 2) * k ^ 2 < -2 * (1 + b * c) := by
  simp only [isBenjaminFeirRate_iff hk]
  have k0 : 0 < k ^ 2 := by positivity
  set D := k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2) with hD
  have sign : D < 0 ↔ (1 + b ^ 2) * k ^ 2 < -2 * (1 + b * c) := by
    constructor
    · intro h
      linarith [neg_of_mul_neg_right h k0.le]
    · intro h
      exact mul_neg_of_pos_of_neg k0 (by linarith)
  rw [← sign]
  constructor
  · rintro ⟨σ, hσ, h⟩
    nlinarith [mul_pos hσ hσ, mul_nonneg k0.le hσ.le]
  · intro h
    have s := Real.sq_sqrt (show 0 ≤ (1 + k ^ 2) ^ 2 - D by nlinarith [sq_nonneg (1 + k ^ 2)])
    refine ⟨√((1 + k ^ 2) ^ 2 - D) - (1 + k ^ 2),
      sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), ?_⟩
    linear_combination s

/-- **The stable wave numbers**: if `(1 + b²)k² ≥ -2(1 + bc)`, every disturbance
`W₁ cos kx + W₂ sin kx` of the wave number `k ≠ 0` stays bounded. -/
theorem bounded_benjaminFeir_disturbance {W₁ W₂ : ℝ → ℂ} (hk : k ≠ 0)
    (h : IsLinearizedGinzburgLandau b c 0 1 (disturbanceMode k W₁ W₂))
    (hs : -2 * (1 + b * c) ≤ (1 + b ^ 2) * k ^ 2) :
    ∃ C, ∀ t, 0 ≤ t → ‖W₁ t‖ ≤ C ∧ ‖W₂ t‖ ≤ C := by
  rw [isLinearizedGinzburgLandau_mode_iff hk] at h
  have one : ∀ W : ℝ → ℂ, (∀ t, HasDerivAt W
        (((-(k ^ 2) - 2) * (W t).re + b * k ^ 2 * (W t).im : ℝ)
          + I * ((-(b * k ^ 2) - 2 * c) * (W t).re + -(k ^ 2) * (W t).im : ℝ)) t) →
      ∃ C, ∀ t, 0 ≤ t → ‖W t‖ ≤ C := by
    intro W hW
    have dre : ∀ t, HasDerivAt (fun t => (W t).re)
        ((-(k ^ 2) - 2) * (W t).re + b * k ^ 2 * (W t).im) t := fun t => by
      have := reCLM.hasFDerivAt.comp_hasDerivAt t (hW t)
      simp only [reCLM_apply, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
        mul_zero, sub_self, add_zero] at this
      exact this
    have dim : ∀ t, HasDerivAt (fun t => (W t).im)
        ((-(b * k ^ 2) - 2 * c) * (W t).re + -(k ^ 2) * (W t).im) t := fun t => by
      have := imCLM.hasFDerivAt.comp_hasDerivAt t (hW t)
      simp only [imCLM_apply, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, one_mul,
        ofReal_re, zero_add] at this
      exact this
    obtain ⟨C, hC⟩ := bounded_of_trace_neg_of_det_nonneg (by nlinarith [sq_nonneg k])
      (by
        have e : (-(k ^ 2) - 2) * -(k ^ 2) - b * k ^ 2 * (-(b * k ^ 2) - 2 * c)
            = k ^ 2 * (2 * (1 + b * c) + (1 + b ^ 2) * k ^ 2) := by ring
        rw [e]
        exact mul_nonneg (sq_nonneg k) (by linarith)) dre dim
    exact ⟨C + C, fun t ht => (norm_le_abs_re_add_abs_im _).trans
      (add_le_add (hC t ht).1 (hC t ht).2)⟩
  obtain ⟨C₁, h1⟩ := one W₁ fun t => (h t).1.congr_deriv (rhs_homogeneous b c k _ _)
  obtain ⟨C₂, h2⟩ := one W₂ fun t => (h t).2.congr_deriv (by
    rw [← rhs_homogeneous b c k (W₂ t) (W₁ t)]
    simp)
  exact ⟨max C₁ C₂, fun t ht => ⟨(h1 t ht).trans (le_max_left _ _),
    (h2 t ht).trans (le_max_right _ _)⟩⟩

/-- **The instability of Benjamin, Feir and Newell**: some disturbance of the homogeneous
oscillation grows exactly if `1 + bc < 0`. -/
theorem benjaminFeir_unstable_iff (b c : ℝ) :
    (∃ k σ, k ≠ 0 ∧ 0 < σ ∧ IsBenjaminFeirRate b c k σ) ↔ 1 + b * c < 0 := by
  have b0 : 0 < 1 + b ^ 2 := by positivity
  constructor
  · rintro ⟨k, σ, hk, h⟩
    have h1 := (exists_growing_benjaminFeir_iff hk).1 ⟨σ, h⟩
    nlinarith [mul_nonneg b0.le (sq_nonneg k)]
  · intro h
    have h0 : 0 < -(1 + b * c) / (1 + b ^ 2) := div_pos (by linarith) b0
    set k := √(-(1 + b * c) / (1 + b ^ 2)) with hk
    have k0 : k ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have e : (1 + b ^ 2) * k ^ 2 = -(1 + b * c) := by
      rw [hk, Real.sq_sqrt h0.le, mul_div_cancel₀ _ b0.ne']
    obtain ⟨σ, hσ⟩ := (exists_growing_benjaminFeir_iff (b := b) (c := c) k0).2
      (by rw [e]; linarith)
    exact ⟨k, σ, k0, hσ⟩

/-! ### Long waves -/

/-- The slow growth rate `-(1 + k²) + √(1 - 2bck² - b²k⁴)`, which vanishes at `k = 0`. -/
noncomputable def benjaminFeirSlowRate (b c k : ℝ) : ℝ :=
  -(1 + k ^ 2) + √(1 - 2 * b * c * k ^ 2 - b ^ 2 * k ^ 4)

/-- The slow rate is a growth rate, for long waves. -/
theorem isBenjaminFeirRate_slowRate (hk : k ≠ 0)
    (h : 0 ≤ 1 - 2 * b * c * k ^ 2 - b ^ 2 * k ^ 4) :
    IsBenjaminFeirRate b c k (benjaminFeirSlowRate b c k) := by
  rw [isBenjaminFeirRate_iff hk, benjaminFeirSlowRate]
  linear_combination Real.sq_sqrt h

/-- **The diffusion of the phase**: for long waves the slow rate is
`-(1 + bc)k² - b²(1 + c²)k⁴/2`, up to a term of order `k⁶`. -/
theorem abs_benjaminFeirSlowRate_sub_le (h1 : 4 * |b * c| * k ^ 2 ≤ 1)
    (h2 : 2 * b ^ 2 * (1 + c ^ 2) * k ^ 4 ≤ 1) :
    |benjaminFeirSlowRate b c k
        - (-(1 + b * c) * k ^ 2 - b ^ 2 * (1 + c ^ 2) / 2 * k ^ 4)|
      ≤ 2 * (|b ^ 3 * c| * (1 + c ^ 2) + b ^ 4 * (1 + c ^ 2) ^ 2 / 4 * k ^ 2) * k ^ 6 := by
  set x := k ^ 2 with hx
  have x0 : 0 ≤ x := sq_nonneg k
  have e4 : k ^ 4 = x ^ 2 := by rw [hx]; ring
  have e6 : k ^ 6 = x ^ 3 := by rw [hx]; ring
  rw [e4] at h2
  have bc : |b * c * x| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg x0]
    linarith
  have quad : 0 ≤ b ^ 2 * (1 + c ^ 2) * x ^ 2 := by positivity
  have bx : b ^ 2 * x ^ 2 ≤ b ^ 2 * (1 + c ^ 2) * x ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg x)) (sq_nonneg c)]
  have radicand : 0 ≤ 1 - 2 * b * c * x - b ^ 2 * x ^ 2 := by
    linarith [le_abs_self (b * c * x)]
  set P := 1 - b * c * x - b ^ 2 * (1 + c ^ 2) / 2 * x ^ 2 with hP
  set S := √(1 - 2 * b * c * x - b ^ 2 * x ^ 2) with hS
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have P0 : 1 / 2 ≤ P := by
    rw [hP]
    linarith [le_abs_self (b * c * x)]
  have diff : (S - P) * (S + P)
      = -(b ^ 3 * c * (1 + c ^ 2) + b ^ 4 * (1 + c ^ 2) ^ 2 / 4 * x) * x ^ 3 := by
    have := Real.sq_sqrt radicand
    rw [← hS] at this
    rw [hP]
    linear_combination this
  rw [e4, e6]
  have e : benjaminFeirSlowRate b c k - (-(1 + b * c) * x - b ^ 2 * (1 + c ^ 2) / 2 * x ^ 2)
      = S - P := by
    rw [benjaminFeirSlowRate, e4, ← hx, ← hS, hP]
    ring
  rw [e]
  have rhs : |(S - P) * (S + P)|
      ≤ (|b ^ 3 * c| * (1 + c ^ 2) + b ^ 4 * (1 + c ^ 2) ^ 2 / 4 * x) * x ^ 3 := by
    rw [diff, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg x0 3)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans_eq ?_) (pow_nonneg x0 3)
    rw [abs_mul (b ^ 3 * c), abs_of_nonneg (show 0 ≤ 1 + c ^ 2 by positivity),
      abs_of_nonneg (show 0 ≤ b ^ 4 * (1 + c ^ 2) ^ 2 / 4 * x by positivity)]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ S + P by linarith)] at rhs
  have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ S + P by linarith) (abs_nonneg (S - P))
  linarith

end PhysicsMath.StatisticalMechanics.SelfOrganization
