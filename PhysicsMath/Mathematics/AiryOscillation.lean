module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import PhysicsMath.Mathematics.AiryDecay
public import PhysicsMath.Mathematics.LiouvilleGreen

/-!
# The function of Airy on the negative axis

The three solutions `Ai z`, `Ai (ωz)`, `Ai (ω²z)` of the equation of Airy, `ω = e^{2πi/3}`,
are linearly dependent. With the behaviour on the rays `arg z = ±π/3` this gives, with
`ζ = (2/3) x^{3/2}`,

`√π x^{1/4} Ai (-x) - cos (ζ - π/4) → 0`, `√π x^{-1/4} Ai' (-x) - sin (ζ - π/4) → 0`,

and the approximation of Liouville and Green gives a bound of the error for **all** `x > 0`:
`|√π x^{1/4} Ai (-x) - cos (ζ - π/4)| ≤ e^{5/(36 ζ)} - 1`. No physical assumption is used.

## Main definitions
- `airyRoot`: `ω = e^{2πi/3}`
- `airyZeta`: `ζ = (2/3) x^{3/2}`

## Main results
- `airyAi_add_rotated`: `Ai z + ω Ai (ωz) + ω² Ai (ω²z) = 0`
- `tendsto_airy_neg`, `tendsto_airy'_neg`: the phase `π/4`
- `abs_airy_neg_sub_le`: **the bound of the error**

## References
- H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second
  Order*, Proc. Lond. Math. Soc. **s2-23**, 428 (1925)
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace PhysicsMath.Mathematics

/-- The third root of unity `ω = e^{2πi/3}`. -/
noncomputable def airyRoot : ℂ := exp ((2 * π / 3 : ℝ) * I)

theorem airyRoot_cube : airyRoot ^ 3 = 1 := by
  rw [airyRoot, ← exp_natCast_mul]
  have e : ((3 : ℕ) : ℂ) * (((2 * π / 3 : ℝ) : ℂ) * I) = 2 * π * I := by
    push_cast
    ring
  rw [e, exp_two_pi_mul_I]

theorem airyRoot_ne_one : airyRoot ≠ 1 := by
  intro h
  have h' := congrArg Complex.im h
  rw [airyRoot, exp_ofReal_mul_I_im, one_im] at h'
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne' h'

theorem one_add_airyRoot_add_sq : 1 + airyRoot + airyRoot ^ 2 = 0 := by
  have h : (airyRoot - 1) * (1 + airyRoot + airyRoot ^ 2) = 0 := by
    linear_combination airyRoot_cube
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 airyRoot_ne_one)

/-- **The connection formula** `Ai z + ω Ai (ωz) + ω² Ai (ω²z) = 0`. -/
theorem airyAi_add_rotated (z : ℂ) :
    airyAi z + airyRoot * airyAi (airyRoot * z)
      + airyRoot ^ 2 * airyAi (airyRoot ^ 2 * z) = 0 := by
  set w := airyRoot with hw
  set g : ℂ → ℂ := fun z => airyAi z + w * airyAi (w * z) + w ^ 2 * airyAi (w ^ 2 * z) with hg
  set g' : ℂ → ℂ := fun z => airyAiDeriv z + w ^ 2 * airyAiDeriv (w * z)
    + w ^ 4 * airyAiDeriv (w ^ 2 * z) with hg'
  have rot : ∀ (f f' : ℂ → ℂ), (∀ z, HasDerivAt f (f' z) z) → ∀ a z : ℂ,
      HasDerivAt (fun z => f (a * z)) (f' (a * z) * a) z := fun f f' hf a z => by
    have h := (hf (a * z)).comp z ((hasDerivAt_id z).const_mul a)
    rwa [mul_one] at h
  have d1 : ∀ z, HasDerivAt g (g' z) z := fun z => by
    refine (((hasDerivAt_airyAi z).add
      ((rot _ _ hasDerivAt_airyAi w z).const_mul w)).add
      ((rot _ _ hasDerivAt_airyAi (w ^ 2) z).const_mul (w ^ 2))).congr_deriv ?_
    simp only [hg']
    ring
  have d2 : ∀ z, HasDerivAt g' (z * g z) z := fun z => by
    refine (((hasDerivAt_airyAiDeriv z).add
      ((rot _ _ hasDerivAt_airyAiDeriv w z).const_mul (w ^ 2))).add
      ((rot _ _ hasDerivAt_airyAiDeriv (w ^ 2) z).const_mul (w ^ 4))).congr_deriv ?_
    simp only [hg]
    linear_combination (z * w * airyAi (w * z)
      + (w ^ 3 + 1) * z * w ^ 2 * airyAi (w ^ 2 * z)) * airyRoot_cube
  have sum : 1 + w + w ^ 2 = 0 := one_add_airyRoot_add_sq
  have g0 : g 0 = 0 := by
    simp only [hg, mul_zero]
    linear_combination airyAi 0 * sum
  have g0' : g' 0 = 0 := by
    simp only [hg', mul_zero]
    have h4 : w ^ 4 = w := by linear_combination w * airyRoot_cube
    rw [h4]
    linear_combination airyAiDeriv 0 * sum
  -- on the real line `g` vanishes by the uniqueness theorem
  have sol : IsSecondOrderSolution (fun x => x) (fun t : ℝ => g t) fun t : ℝ => g' t :=
    ⟨fun x => (d1 x).comp_ofReal, continuous_iff_continuousAt.2 fun x =>
      (d2 x).comp_ofReal.continuousAt, ∅, countable_empty, fun x _ => by
        rw [real_smul]
        exact (d2 x).comp_ofReal⟩
  have real := (sol.ext (isSecondOrderSolution_zero _)
    (isRegularCoefficient_of_continuous continuous_id) (x₀ := 0)
    (by rw [Pi.zero_apply, ofReal_zero, g0]) (by rw [Pi.zero_apply, ofReal_zero, g0'])).1
  have an : AnalyticOnNhd ℂ g univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.2 fun z => (d1 z).differentiableAt
  have freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have t : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ofReal_ne_zero.2 hx
    exact t.frequently (Frequently.of_forall fun x => congrFun real x)
  exact an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) freq
    (mem_univ z)

theorem airyAiDeriv_add_rotated (z : ℂ) :
    airyAiDeriv z + airyRoot ^ 2 * airyAiDeriv (airyRoot * z)
      + airyRoot * airyAiDeriv (airyRoot ^ 2 * z) = 0 := by
  have h4 : airyRoot ^ 4 = airyRoot := by linear_combination airyRoot * airyRoot_cube
  have rot : ∀ a : ℂ, HasDerivAt (fun z => airyAi (a * z)) (airyAiDeriv (a * z) * a) z := by
    intro a
    have h := (hasDerivAt_airyAi (a * z)).comp z ((hasDerivAt_id z).const_mul a)
    rwa [mul_one] at h
  have d := ((hasDerivAt_airyAi z).add ((rot airyRoot).const_mul airyRoot)).add
    ((rot (airyRoot ^ 2)).const_mul (airyRoot ^ 2))
  have e : (airyAi + fun z => airyRoot * airyAi (airyRoot * z))
      + (fun z => airyRoot ^ 2 * airyAi (airyRoot ^ 2 * z)) = fun _ => 0 :=
    funext airyAi_add_rotated
  rw [e] at d
  have := d.unique (hasDerivAt_const z (0 : ℂ))
  linear_combination this - airyAiDeriv (airyRoot ^ 2 * z) * h4

/-- The variable `ζ = (2/3) x^{3/2}`. -/
noncomputable def airyZeta (x : ℝ) : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)

private theorem sqrt_pi_div_exp {θ : ℝ} (h1 : -π < θ) (h2 : θ < π) :
    (π / exp (θ * I)) ^ (1 / 2 : ℂ) = √π * exp (-(θ / 2) * I) := by
  have e : (π : ℂ) / exp (θ * I) = exp ((Real.log π : ℂ) + (-θ : ℝ) * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log Real.pi_pos, div_eq_mul_inv, ← exp_neg]
    push_cast
    ring_nf
  have hs : exp ((Real.log π : ℂ) * (1 / 2)) = (√π : ℂ) := by
    have h : Real.exp (Real.log π * (1 / 2)) = √π := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
    rw [← h, ofReal_exp]
    push_cast
    rfl
  have hlog : log (π / exp (θ * I)) = (Real.log π : ℂ) + (-θ : ℝ) * I := by
    rw [e, log_exp] <;> simp <;> linarith
  rw [cpow_def_of_ne_zero (e ▸ exp_ne_zero _), hlog, add_mul, exp_add, hs]
  congr 2
  push_cast
  ring

/-- The limits on the two rays `c² = e^{±iπ/3}`. -/
private theorem airy_neg_aux {θ : ℝ} (hθ : θ = π / 6 ∨ θ = -(π / 6)) :
    Tendsto (fun q : ℝ => (q : ℂ) * exp (2 / 3 * (q : ℂ) ^ 6 * exp (θ * I) ^ 3)
        * airyAi ((q : ℂ) ^ 4 * exp (θ * I) ^ 2))
      atTop (𝓝 (exp (-(θ / 2) * I) / (2 * √π))) ∧
    Tendsto (fun q : ℝ => (q : ℂ)⁻¹ * exp (2 / 3 * (q : ℂ) ^ 6 * exp (θ * I) ^ 3)
        * airyAiDeriv ((q : ℂ) ^ 4 * exp (θ * I) ^ 2))
      atTop (𝓝 (-exp (θ * I) * (exp (-(θ / 2) * I) / (2 * √π)))) := by
  have h6 : |θ| = π / 6 := by
    rcases hθ with rfl | rfl
    · exact abs_of_pos (by positivity)
    · rw [abs_neg, abs_of_pos (by positivity)]
  obtain ⟨h1, h2⟩ := abs_le.1 h6.le
  have hπ := Real.pi_pos
  have hc : 0 < (exp (θ * I)).re := by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : (2 * π : ℂ)⁻¹ * (π / exp (θ * I)) ^ (1 / 2 : ℂ)
      = exp (-(θ / 2) * I) / (2 * √π) := by
    rw [sqrt_pi_div_exp (by linarith) (by linarith)]
    have hsq : (√π : ℂ) ^ 2 = π := by
      rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
    have hs0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    rw [hsq]
  rw [← e]
  exact ⟨tendsto_airyAi_saddle hc, tendsto_airyAiDeriv_saddle hc⟩

private theorem exp_exp_I (a b : ℝ) : exp (a * I) * exp (b * I) = exp ((a + b : ℝ) * I) := by
  rw [← exp_add]
  push_cast
  ring_nf

/-- The two limits in the variable `q = x^{1/4}`. -/
private theorem tendsto_airy_neg_quarter :
    Tendsto (fun q : ℝ => √π * q * airy (-q ^ 4) - Real.cos (2 / 3 * q ^ 6 - π / 4))
        atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ => √π * q⁻¹ * airy' (-q ^ 4) - Real.sin (2 / 3 * q ^ 6 - π / 4))
        atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hs0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  obtain ⟨p, p'⟩ := airy_neg_aux (Or.inl rfl)
  obtain ⟨m, m'⟩ := airy_neg_aux (Or.inr rfl)
  set cp := exp ((π / 6 : ℝ) * I) with hcp
  set cm := exp ((-(π / 6) : ℝ) * I) with hcm
  -- the rotations
  have rm : airyRoot = -cm ^ 2 := by
    have e : cm ^ 2 = exp ((-(π / 3) : ℝ) * I) := by
      rw [hcm, pow_two, exp_exp_I]
      ring_nf
    have e2 : exp ((-(π / 3) : ℝ) * I) * exp (π * I) = airyRoot := by
      rw [airyRoot, exp_exp_I]
      ring_nf
    rw [e, ← e2, exp_pi_mul_I, mul_neg_one]
  have rp : airyRoot ^ 2 = -cp ^ 2 := by
    have e : cp ^ 2 = exp ((π / 3 : ℝ) * I) := by
      rw [hcp, pow_two, exp_exp_I]
      ring_nf
    have e2 : exp ((π / 3 : ℝ) * I) * exp (π * I) = airyRoot ^ 2 := by
      rw [airyRoot, pow_two, exp_exp_I, exp_exp_I]
      ring_nf
    rw [e, ← e2, exp_pi_mul_I, mul_neg_one]
  have cp3 : cp ^ 3 = I := by
    have e : cp ^ 3 = exp ((π / 2 : ℝ) * I) := by
      rw [hcp, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e]
    push_cast
    exact exp_pi_div_two_mul_I
  have cm3 : cm ^ 3 = -I := by
    have e : cm ^ 3 = exp (-π / 2 * I) := by
      rw [hcm, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [e]
    exact exp_neg_pi_div_two_mul_I
  -- the phase factors have modulus one
  set ζ : ℝ → ℝ := fun q => 2 / 3 * q ^ 6 with hζ
  have bounded : ∀ (f : ℝ → ℂ), Tendsto f atTop (𝓝 0) → ∀ σ : ℝ → ℝ,
      Tendsto (fun q => exp (σ q * I) * f q) atTop (𝓝 0) := fun f hf σ => by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
    refine hf.congr fun q => ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have osc : ∀ (s : ℂ) (q : ℝ), s = I ∨ s = -I →
      exp (2 / 3 * (q : ℂ) ^ 6 * s) * exp (-(2 / 3 * (q : ℂ) ^ 6 * s)) = 1 := fun s q _ => by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have eζ : ∀ q : ℝ, exp ((ζ q : ℂ) * I) = exp (2 / 3 * (q : ℂ) ^ 6 * I) := fun q => by
    simp only [hζ]
    push_cast
    rfl
  have eζ' : ∀ q : ℝ, exp (((-ζ q : ℝ) : ℂ) * I) = exp (-(2 / 3 * (q : ℂ) ^ 6 * I)) :=
    fun q => by
    simp only [hζ]
    push_cast
    ring_nf
  have ecos : ∀ q : ℝ, ((Real.cos (ζ q - π / 4) : ℝ) : ℂ)
      = (exp ((ζ q : ℂ) * I) * exp ((-(π / 4) : ℝ) * I)
        + exp (((-ζ q : ℝ) : ℂ) * I) * exp ((π / 4 : ℝ) * I)) / 2 := fun q => by
    rw [exp_exp_I, exp_exp_I, ofReal_cos, Complex.cos]
    congr 3
    push_cast
    ring
  have esin : ∀ q : ℝ, ((Real.sin (ζ q - π / 4) : ℝ) : ℂ)
      = (exp ((ζ q : ℂ) * I) * exp ((-(3 * π / 4) : ℝ) * I)
        + exp (((-ζ q : ℝ) : ℂ) * I) * exp ((3 * π / 4 : ℝ) * I)) / 2 := fun q => by
    have h1 : exp ((-(3 * π / 4) : ℝ) * I) = exp ((-(π / 4) : ℝ) * I) * -I := by
      rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
      congr 1
      push_cast
      ring
    have h2 : exp ((3 * π / 4 : ℝ) * I) = exp ((π / 4 : ℝ) * I) * I := by
      have e : exp (π / 2 * I) = I := exp_pi_div_two_mul_I
      conv_rhs => arg 2; rw [← e]
      rw [← exp_add]
      congr 1
      push_cast
      ring
    have a : exp ((ζ q : ℂ) * I) * exp ((-(π / 4) : ℝ) * I)
        = exp (((ζ q - π / 4 : ℝ) : ℂ) * I) := by
      rw [exp_exp_I]
      congr 3
    have b : exp (((-ζ q : ℝ) : ℂ) * I) * exp ((π / 4 : ℝ) * I)
        = exp (-((ζ q - π / 4 : ℝ) : ℂ) * I) := by
      rw [exp_exp_I]
      congr 1
      push_cast
      ring
    rw [h1, h2, ← mul_assoc, ← mul_assoc, a, b, ofReal_sin, Complex.sin]
    ring
  have id1 : ∀ q : ℝ, ((airy (-q ^ 4) : ℝ) : ℂ)
      = -airyRoot * airyAi ((q : ℂ) ^ 4 * cm ^ 2)
        - airyRoot ^ 2 * airyAi ((q : ℂ) ^ 4 * cp ^ 2) := fun q => by
    have h := airyAi_add_rotated ((-q ^ 4 : ℝ) : ℂ)
    have a : airyRoot * ((-q ^ 4 : ℝ) : ℂ) = (q : ℂ) ^ 4 * cm ^ 2 := by
      rw [rm]
      push_cast
      ring
    have b : airyRoot ^ 2 * ((-q ^ 4 : ℝ) : ℂ) = (q : ℂ) ^ 4 * cp ^ 2 := by
      rw [rp]
      push_cast
      ring
    rw [a, b, airyAi_ofReal] at h
    linear_combination h
  have id2 : ∀ q : ℝ, ((airy' (-q ^ 4) : ℝ) : ℂ)
      = -airyRoot ^ 2 * airyAiDeriv ((q : ℂ) ^ 4 * cm ^ 2)
        - airyRoot * airyAiDeriv ((q : ℂ) ^ 4 * cp ^ 2) := fun q => by
    have h := airyAiDeriv_add_rotated ((-q ^ 4 : ℝ) : ℂ)
    have a : airyRoot * ((-q ^ 4 : ℝ) : ℂ) = (q : ℂ) ^ 4 * cm ^ 2 := by
      rw [rm]
      push_cast
      ring
    have b : airyRoot ^ 2 * ((-q ^ 4 : ℝ) : ℂ) = (q : ℂ) ^ 4 * cp ^ 2 := by
      rw [rp]
      push_cast
      ring
    rw [a, b, airyAiDeriv_ofReal] at h
    linear_combination h
  -- the constants
  have k1 : -airyRoot * exp (-(((-(π / 6) : ℝ) : ℂ) / 2) * I) = exp ((-(π / 4) : ℝ) * I) := by
    have e : -airyRoot = exp ((-(π / 3) : ℝ) * I) := by
      rw [rm, neg_neg, hcm, pow_two, exp_exp_I]
      ring_nf
    rw [e, ← exp_add]
    congr 1
    push_cast
    ring
  have k2 : -airyRoot ^ 2 * exp (-(((π / 6 : ℝ) : ℂ) / 2) * I) = exp ((π / 4 : ℝ) * I) := by
    have e : -airyRoot ^ 2 = exp ((π / 3 : ℝ) * I) := by
      rw [rp, neg_neg, hcp, pow_two, exp_exp_I]
      ring_nf
    rw [e, ← exp_add]
    congr 1
    push_cast
    ring
  have k3 : -airyRoot ^ 2 * (-cm * exp (-(((-(π / 6) : ℝ) : ℂ) / 2) * I))
      = exp ((-(3 * π / 4) : ℝ) * I) := by
    have e : airyRoot ^ 2 = exp ((4 * π / 3 : ℝ) * I) := by
      rw [airyRoot, pow_two, exp_exp_I]
      ring_nf
    have e2 : exp ((-(3 * π / 4) : ℝ) * I)
        = exp ((-(3 * π / 4) : ℝ) * I) * exp (2 * π * I) := by
      rw [exp_two_pi_mul_I, mul_one]
    rw [neg_mul cm, neg_mul_neg, e, e2, hcm, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have k4 : -airyRoot * (-cp * exp (-(((π / 6 : ℝ) : ℂ) / 2) * I))
      = exp ((3 * π / 4 : ℝ) * I) := by
    rw [neg_mul cp, neg_mul_neg, airyRoot, hcp, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have vanish : ∀ (f : ℝ → ℂ) (L k K : ℂ), Tendsto f atTop (𝓝 L) → k * L = K / (2 * √π) →
      Tendsto (fun q => √π * k * f q - K / 2) atTop (𝓝 0) := fun f L k K hf hk => by
    have h := (hf.const_mul (√π * k)).sub_const (K / 2)
    have e : √π * k * L - K / 2 = 0 := by
      rw [mul_assoc, hk]
      field_simp
      ring
    rwa [e] at h
  constructor
  · have l1 := vanish _ _ (-airyRoot) (exp ((-(π / 4) : ℝ) * I)) m (by
      rw [← mul_div_assoc, k1])
    have l2 := vanish _ _ (-airyRoot ^ 2) (exp ((π / 4 : ℝ) * I)) p (by
      rw [← mul_div_assoc, k2])
    have sum := (bounded _ l1 ζ).add (bounded _ l2 fun q => -ζ q)
    rw [add_zero] at sum
    have key : Tendsto (fun q : ℝ => ((√π * q * airy (-q ^ 4)
        - Real.cos (2 / 3 * q ^ 6 - π / 4) : ℝ) : ℂ)) atTop (𝓝 0) := by
      refine sum.congr fun q => ?_
      have hz : Real.cos (2 / 3 * q ^ 6 - π / 4) = Real.cos (ζ q - π / 4) := rfl
      rw [ofReal_sub, hz, ecos q, ofReal_mul (√π * q), ofReal_mul √π, id1, eζ, eζ', cp3, cm3]
      have a := osc (-I) q (Or.inr rfl)
      have b := osc I q (Or.inl rfl)
      rw [mul_neg, neg_neg] at a
      rw [mul_neg]
      push_cast
      linear_combination (norm := ring_nf)
        (-(√π : ℂ) * q * airyRoot * airyAi ((q : ℂ) ^ 4 * cm ^ 2)) * b
        - ((√π : ℂ) * q * airyRoot ^ 2 * airyAi ((q : ℂ) ^ 4 * cp ^ 2)) * a
    have h := (continuous_re.tendsto _).comp key
    simpa only [Function.comp_def, ofReal_re, zero_re] using h
  · have l1 := vanish _ _ (-airyRoot ^ 2) (exp ((-(3 * π / 4) : ℝ) * I)) m' (by
      rw [← mul_div_assoc, ← mul_div_assoc, k3])
    have l2 := vanish _ _ (-airyRoot) (exp ((3 * π / 4 : ℝ) * I)) p' (by
      rw [← mul_div_assoc, ← mul_div_assoc, k4])
    have sum := (bounded _ l1 ζ).add (bounded _ l2 fun q => -ζ q)
    rw [add_zero] at sum
    have key : Tendsto (fun q : ℝ => ((√π * q⁻¹ * airy' (-q ^ 4)
        - Real.sin (2 / 3 * q ^ 6 - π / 4) : ℝ) : ℂ)) atTop (𝓝 0) := by
      refine sum.congr fun q => ?_
      have hz : Real.sin (2 / 3 * q ^ 6 - π / 4) = Real.sin (ζ q - π / 4) := rfl
      rw [ofReal_sub, hz, esin q, ofReal_mul (√π * q⁻¹), ofReal_mul √π, ofReal_inv, id2, eζ, eζ',
        cp3, cm3]
      have a := osc (-I) q (Or.inr rfl)
      have b := osc I q (Or.inl rfl)
      rw [mul_neg, neg_neg] at a
      rw [mul_neg]
      push_cast
      linear_combination (norm := ring_nf)
        (-(√π : ℂ) * (q : ℂ)⁻¹ * airyRoot ^ 2 * airyAiDeriv ((q : ℂ) ^ 4 * cm ^ 2)) * b
        - ((√π : ℂ) * (q : ℂ)⁻¹ * airyRoot * airyAiDeriv ((q : ℂ) ^ 4 * cp ^ 2)) * a
    have h := (continuous_re.tendsto _).comp key
    simpa only [Function.comp_def, ofReal_re, zero_re] using h

private theorem quarter_pow {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x ∧ 2 / 3 * (x ^ (1 / 4 : ℝ)) ^ 6 = airyZeta x := by
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · rw [airyZeta, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num

/-- **The phase `π/4`**: `√π x^{1/4} Ai (-x) - cos (ζ - π/4) → 0`. -/
theorem tendsto_airy_neg :
    Tendsto (fun x => √π * x ^ (1 / 4 : ℝ) * airy (-x) - Real.cos (airyZeta x - π / 4))
      atTop (𝓝 0) := by
  refine (tendsto_airy_neg_quarter.1.comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  obtain ⟨h4, h6⟩ := quarter_pow hx
  simp only [Function.comp_def, h4, h6]

/-- `√π x^{-1/4} Ai' (-x) - sin (ζ - π/4) → 0`. -/
theorem tendsto_airy'_neg :
    Tendsto (fun x => √π * (x ^ (1 / 4 : ℝ))⁻¹ * airy' (-x) - Real.sin (airyZeta x - π / 4))
      atTop (𝓝 0) := by
  refine (tendsto_airy_neg_quarter.2.comp
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  obtain ⟨h4, h6⟩ := quarter_pow hx
  simp only [Function.comp_def, h4, h6]

/-- The momentum `√x` of the equation `y'' = -x y` on `[a, b]`, `a > 0`. -/
noncomputable def airyMomentum {a b : ℝ} (ha : 0 < a) : SmoothPositive a b :=
  .sqrt (fun x => x) (fun _ => 1) (fun _ => 0) continuous_id (fun x _ => hasDerivAt_id x)
    (fun x _ => hasDerivAt_const x 1) continuousOn_const fun _ hx => ha.trans_le hx.1

private theorem airyMomentum_data {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (airyMomentum (b := b) ha).p t = √t ∧
      (airyMomentum (b := b) ha).amp t = (t ^ (1 / 4 : ℝ))⁻¹ ∧
      (airyMomentum (b := b) ha).damp t = -((t ^ (1 / 4 : ℝ))⁻¹ / (4 * t)) ∧
      (airyMomentum (b := b) ha).amp t * (airyMomentum (b := b) ha).ddamp t
        = 5 / (16 * √t ^ 5) := by
  have hq : t ^ (1 / 4 : ℝ) = √(√t) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    norm_num
  have h1 : 0 < √t := Real.sqrt_pos.2 ht
  have h2 : 0 < √(√t) := Real.sqrt_pos.2 h1
  have e2 : √(√t) ^ 2 = √t := Real.sq_sqrt h1.le
  have e1 : √t ^ 2 = t := Real.sq_sqrt ht.le
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [SmoothPositive.amp, airyMomentum, SmoothPositive.sqrt, hq]
  · simp only [SmoothPositive.damp, airyMomentum, SmoothPositive.sqrt, hq]
    generalize hr : √(√t) = r at *
    generalize hs : √t = s at *
    subst e1
    field_simp
    ring
  · simp only [SmoothPositive.amp, SmoothPositive.ddamp, airyMomentum, SmoothPositive.sqrt]
    generalize hr : √(√t) = r at *
    generalize hs : √t = s at *
    subst e1
    rw [← e2]
    have hr0 : r ≠ 0 := h2.ne'
    field_simp
    ring

/-- The bound between `x` and a far point `b`, in terms of the error at `b`. -/
private theorem airy_neg_bound_from {x b : ℝ} (hx : 0 < x) (hb : x ≤ b) :
    let δ := |√π * b ^ (1 / 4 : ℝ) * airy (-b) - Real.cos (airyZeta b - π / 4)|
      + |√π * ((b ^ (1 / 4 : ℝ))⁻¹ * airy' (-b)
          - (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)) - Real.sin (airyZeta b - π / 4)|
    let e := (1 + δ) * Real.exp (5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹)) - 1
    |√π * x ^ (1 / 4 : ℝ) * airy (-x) - Real.cos (airyZeta x - π / 4)| ≤ e ∧
      |√π * ((x ^ (1 / 4 : ℝ))⁻¹ * airy' (-x) - (x ^ (1 / 4 : ℝ))⁻¹ / (4 * x) * airy (-x))
        - Real.sin (airyZeta x - π / 4)| ≤ e := by
  intro δ e
  have hb0 : 0 < b := hx.trans_le hb
  set P := airyMomentum (b := b) hx with hP
  -- the momentum and the solution in the mirrored variable `s = -t`
  set Q := P.reflect with hQ
  set χ : ℝ → ℝ := fun s => √π * airy s with hχ
  set ξ : ℝ → ℝ := fun s => √π * airy' s
  have dχ : ∀ s ∈ Icc (-b) (-x), HasDerivAt χ (ξ s) s := fun s _ =>
    (hasDerivAt_airy s).const_mul _
  have dξ : ∀ s ∈ Icc (-b) (-x), HasDerivAt ξ (-(Q.p s / 1) ^ 2 • χ s) s := fun s hs => by
    refine ((hasDerivAt_airy' s).const_mul √π).congr_deriv ?_
    have hs0 : 0 ≤ -s := neg_nonneg.2 (hs.2.trans (neg_nonpos.2 hx.le))
    have e : Q.p s = √(-s) := rfl
    rw [e, div_one, Real.sq_sqrt hs0, smul_eq_mul]
    simp only [hχ]
    ring
  have mem : -x ∈ Icc (-b) (-x) := ⟨neg_le_neg hb, le_rfl⟩
  have main := Q.norm_sub_wave_le (ψ := χ) (φ := ξ) (K := 1) one_pos dχ dξ
    (Real.cos (airyZeta b - π / 4)) (Real.sin (airyZeta b - π / 4)) (fun θ => by
      rw [smul_eq_mul, smul_eq_mul, ← Real.cos_sub, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _) (-x) mem
  -- the phase
  have act : ∀ t ∈ Icc x b, P.action t = airyZeta t - airyZeta x := fun t ht => by
    have i : ∫ u in x..t, P.p u = ∫ u in x..t, √u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rfl
    rw [SmoothPositive.action, i]
    simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num)), airyZeta, airyZeta]
    norm_num
    ring
  have hxb : x ∈ Icc x b := ⟨le_rfl, hb⟩
  have hbb : b ∈ Icc x b := ⟨hb, le_rfl⟩
  have phase : Q.action (-x) = airyZeta b - airyZeta x := by
    rw [hQ, P.reflect_action, act b hbb, P.action_left, sub_zero]
  have ctl : ∀ t ∈ Icc x b, P.control t = 5 / 24 * ((√x ^ 3)⁻¹ - (√t ^ 3)⁻¹) := fun t ht => by
    have d : ∀ u ∈ uIcc x t, HasDerivAt (fun u => -(5 / 24) * (√u ^ 3)⁻¹)
        |P.amp u * P.ddamp u| u := by
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have hu0 : 0 < u := hx.trans_le hu.1
      have hs : 0 < √u := Real.sqrt_pos.2 hu0
      rw [(airyMomentum_data hx hu0).2.2.2, abs_of_pos (by positivity)]
      refine ((((Real.hasDerivAt_sqrt hu0.ne').pow 3).fun_inv
        (pow_ne_zero 3 hs.ne')).const_mul (-(5 / 24))).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp
      ring
    have int : IntervalIntegrable (fun u => |P.amp u * P.ddamp u|) volume x t :=
      (P.continuousOn_amp_mul_ddamp.abs.mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [SmoothPositive.control, intervalIntegral.integral_eq_sub_of_hasDerivAt d int]
    ring
  have ctl' : Q.control (-x) = 5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹) := by
    rw [hQ, P.reflect_control hxb, ctl b hbb, ctl x hxb]
    ring
  -- the values of `u` and `du/dθ`
  have val : ∀ t ∈ Icc x b, Q.scaled χ (-t) = √π * t ^ (1 / 4 : ℝ) * airy (-t) ∧
      (1 : ℝ) • Q.scaledDeriv χ ξ (-t)
        = √π * ((t ^ (1 / 4 : ℝ))⁻¹ * airy' (-t)
          - (t ^ (1 / 4 : ℝ))⁻¹ / (4 * t) * airy (-t)) := fun t ht => by
    have t0 : 0 < t := hx.trans_le ht.1
    obtain ⟨-, ha, hd, -⟩ := airyMomentum_data (b := b) hx t0
    have qa : Q.amp (-t) = (t ^ (1 / 4 : ℝ))⁻¹ := by
      rw [hQ, P.reflect_amp, neg_neg, hP, ha]
    have qd : Q.damp (-t) = (t ^ (1 / 4 : ℝ))⁻¹ / (4 * t) := by
      rw [hQ, P.reflect_damp, neg_neg, hP, hd, neg_neg]
    constructor
    · rw [Q.scaled_eq_inv_amp, qa, inv_inv]
      simp only [hχ, smul_eq_mul]
      ring
    · rw [one_smul, SmoothPositive.scaledDeriv, qa, qd]
      simp only [hχ, ξ, smul_eq_mul]
      ring
  have e1 : -Real.sin ((airyZeta b - airyZeta x) / 1) • Real.cos (airyZeta b - π / 4)
      + Real.cos ((airyZeta b - airyZeta x) / 1) • Real.sin (airyZeta b - π / 4)
      = Real.sin (airyZeta x - π / 4) := by
    have h : airyZeta x - π / 4 = airyZeta b - π / 4 - (airyZeta b - airyZeta x) := by ring
    rw [h, Real.sin_sub (airyZeta b - π / 4), div_one, smul_eq_mul, smul_eq_mul]
    ring
  have e0 : Real.cos ((airyZeta b - airyZeta x) / 1) • Real.cos (airyZeta b - π / 4)
      + Real.sin ((airyZeta b - airyZeta x) / 1) • Real.sin (airyZeta b - π / 4)
      = Real.cos (airyZeta x - π / 4) := by
    have h : airyZeta x - π / 4 = airyZeta b - π / 4 - (airyZeta b - airyZeta x) := by ring
    rw [h, Real.cos_sub (airyZeta b - π / 4), div_one, smul_eq_mul, smul_eq_mul]
    ring
  rw [phase, e0, e1, ctl', one_mul, (val b hbb).1, (val b hbb).2, (val x hxb).1,
    (val x hxb).2] at main
  simpa only [Real.norm_eq_abs] using main

/-- **The error bound of Liouville and Green for the function of Airy** (Olver): for all `x > 0`,
with `ζ = (2/3) x^{3/2}`, both `|√π x^{1/4} Ai (-x) - cos (ζ - π/4)|` and the corresponding
difference for the derivative with respect to `ζ` are at most `e^{5/(36 ζ)} - 1`. -/
theorem abs_airy_neg_sub_le {x : ℝ} (hx : 0 < x) :
    |√π * x ^ (1 / 4 : ℝ) * airy (-x) - Real.cos (airyZeta x - π / 4)|
        ≤ Real.exp (5 / (36 * airyZeta x)) - 1 ∧
      |√π * ((x ^ (1 / 4 : ℝ))⁻¹ * airy' (-x) - (x ^ (1 / 4 : ℝ))⁻¹ / (4 * x) * airy (-x))
          - Real.sin (airyZeta x - π / 4)| ≤ Real.exp (5 / (36 * airyZeta x)) - 1 := by
  have hE : 5 / (36 * airyZeta x) = 5 / 24 * (√x ^ 3)⁻¹ := by
    have e : x ^ (3 / 2 : ℝ) = √x ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    have : 0 < √x := Real.sqrt_pos.2 hx
    rw [airyZeta, e]
    field_simp
    ring
  set δ := fun b => |√π * b ^ (1 / 4 : ℝ) * airy (-b) - Real.cos (airyZeta b - π / 4)|
      + |√π * ((b ^ (1 / 4 : ℝ))⁻¹ * airy' (-b)
          - (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)) - Real.sin (airyZeta b - π / 4)| with hδ
  have dlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := tendsto_airy_neg.abs
    have small : Tendsto (fun b : ℝ => √π * (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b))
        atTop (𝓝 0) := by
      -- it is the bounded function `√π b^{1/4} Ai (-b)` times `b^{-3/2}/4`
      have bdd : ∀ᶠ b in atTop, |√π * b ^ (1 / 4 : ℝ) * airy (-b)| ≤ 2 := by
        filter_upwards [h1.eventually_lt_const (show |(0 : ℝ)| < 1 by simp)] with b hb
        have := abs_sub_abs_le_abs_sub (√π * b ^ (1 / 4 : ℝ) * airy (-b))
          (Real.cos (airyZeta b - π / 4))
        linarith [Real.abs_cos_le_one (airyZeta b - π / 4)]
      refine squeeze_zero_norm' (a := fun b : ℝ => 2 * b⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ))
      filter_upwards [bdd, eventually_ge_atTop 1] with b hb h1b
      have b0 : 0 < b := one_pos.trans_le h1b
      have q1 : 1 ≤ b ^ (1 / 4 : ℝ) := Real.one_le_rpow h1b (by norm_num)
      have q0 : 0 < b ^ (1 / 4 : ℝ) := one_pos.trans_le q1
      have e : √π * (b ^ (1 / 4 : ℝ))⁻¹ / (4 * b) * airy (-b)
          = (√π * b ^ (1 / 4 : ℝ) * airy (-b)) * (((b ^ (1 / 4 : ℝ)) ^ 2)⁻¹ * (4 * b)⁻¹) := by
        field_simp
      have le : ((b ^ (1 / 4 : ℝ)) ^ 2)⁻¹ * (4 * b)⁻¹ ≤ b⁻¹ := by
        refine (mul_le_of_le_one_left (inv_nonneg.2 (by positivity))
          (inv_le_one_of_one_le₀ (one_le_pow₀ q1))).trans ?_
        exact inv_anti₀ b0 (by linarith)
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := _ * (4 * b)⁻¹) (by positivity)]
      exact mul_le_mul hb le (by positivity) zero_le_two
    have h2 := (tendsto_airy'_neg.sub small).abs
    rw [sub_zero, abs_zero] at h2
    rw [abs_zero] at h1
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun b => ?_
    simp only [hδ]
    congr 2
    ring
  have s3 : Tendsto (fun b : ℝ => (√b ^ 3)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop three_ne_zero).comp Real.tendsto_sqrt_atTop).inv_tendsto_atTop
  have elim : Tendsto (fun b => (1 + δ b) * Real.exp (5 / 24 * ((√x ^ 3)⁻¹ - (√b ^ 3)⁻¹)) - 1)
      atTop (𝓝 (Real.exp (5 / (36 * airyZeta x)) - 1)) := by
    have h := ((dlim.const_add 1).mul (((s3.const_sub ((√x ^ 3)⁻¹)).const_mul
      (5 / 24)).rexp)).sub_const 1
    rwa [add_zero, one_mul, sub_zero, ← hE] at h
  have ev := eventually_ge_atTop x
  exact ⟨ge_of_tendsto elim (ev.mono fun b hb => (airy_neg_bound_from hx hb).1),
    ge_of_tendsto elim (ev.mono fun b hb => (airy_neg_bound_from hx hb).2)⟩

end PhysicsMath.Mathematics
