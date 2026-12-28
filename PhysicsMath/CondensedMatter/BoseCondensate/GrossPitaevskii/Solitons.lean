module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.CondensedMatter.BoseCondensate.GrossPitaevskii.Basic
public import PhysicsMath.Mathematics.ComplexFields

/-!
# Solitons of a condensate in one dimension

Without a potential and in one dimension the equation of Gross and Pitaevskii has solutions that
keep their shape. With a repulsion, `g > 0`, a **dark soliton** is a dip of the density that moves
slower than sound, `c = √(g n₀/m)`; the density at its centre is `n₀ v²/c²`. With an attraction,
`g < 0`, a **bright soliton** is a wave packet that does not spread.

## Physical assumptions
- The equation of Gross and Pitaevskii (`SolvesGrossPitaevskii`) with `V = 0` and `d = 1`.

## Main results
- `solvesGrossPitaevskii_travellingWave`: the reduction to an ordinary differential equation
- `solvesGrossPitaevskii_darkSoliton`, `norm_sq_darkSoliton_centre`
- `solvesGrossPitaevskii_brightSoliton`, `norm_brightSoliton`

## Not covered
Stability of the solitons, collisions of solitons (inverse scattering) and dimensions above one.

## References
- T. Tsuzuki, *Nonlinear waves in the Pitaevskii–Gross equation*, J. Low Temp. Phys. **4**, 441
  (1971)
- E. P. Gross, *Structure of a quantized vortex in boson systems*, Nuovo Cimento **20**, 454 (1961)
-/

@[expose] public section

open scoped ComplexConjugate
open PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ħ m g v n₀ a : ℝ}

/-- The wave `f(x - vt) e^{i(kx - ωt)}` in one dimension; `x 0` is the time and `x 1` the
position. -/
noncomputable def travellingWave (f : ℝ → ℂ) (v k ω : ℝ) (x : Fin 2 → ℝ) : ℂ :=
  f (x 1 - v * x 0) * Complex.exp ((k * x 1 - ω * x 0 : ℝ) * Complex.I)

/-- A travelling wave solves the equation of Gross and Pitaevskii without potential if its profile
solves the corresponding ordinary differential equation. -/
theorem solvesGrossPitaevskii_travellingWave (hħ : 0 < ħ) (hm : 0 < m) {f f' f'' : ℝ → ℂ}
    {k ω : ℝ} (hf : ∀ ξ, HasDerivAt f (f' ξ) ξ) (hf' : ∀ ξ, HasDerivAt f' (f'' ξ) ξ)
    (hf'' : Continuous f'')
    (heq : ∀ ξ, Complex.I * ħ * (-v * f' ξ - Complex.I * ω * f ξ)
      = -(ħ ^ 2 / (2 * m) : ℝ) * (f'' ξ + 2 * Complex.I * k * f' ξ - k ^ 2 * f ξ)
        + (g * ‖f ξ‖ ^ 2 : ℝ) * f ξ) :
    SolvesGrossPitaevskii (d := 1) ħ m g 0 (travellingWave f v k ω) := by
  set X := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1 with hX
  set T := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 with hT
  set L : (Fin 2 → ℝ) →L[ℝ] ℝ := X - v • T with hL
  set Φ : (Fin 2 → ℝ) →L[ℝ] ℝ := k • X - ω • T with hΦ
  have hψ : travellingWave f v k ω
      = fun y => f (L y) * Complex.exp ((Φ y : ℂ) * Complex.I) := rfl
  have h1f : ContDiff ℝ 1 f' := by
    refine contDiff_one_iff_deriv.2 ⟨fun ξ => (hf' ξ).differentiableAt, ?_⟩
    rw [show deriv f' = f'' from funext fun ξ => (hf' ξ).deriv]
    exact hf''
  have h2f : ContDiff ℝ 2 f := by
    refine (contDiff_succ_iff_deriv (n := 1)).2
      ⟨fun ξ => (hf ξ).differentiableAt, by simp, ?_⟩
    rw [show deriv f = f' from funext fun ξ => (hf ξ).deriv]
    exact h1f
  have hcd : ContDiff ℝ 2 (travellingWave f v k ω) :=
    (h2f.comp L.contDiff).mul
      (((Complex.ofRealCLM.contDiff.comp Φ.contDiff).mul contDiff_const).cexp)
  -- the derivatives of a wave with the profile `h`
  have hD : ∀ (h h' : ℝ → ℂ), (∀ ξ, HasDerivAt h (h' ξ) ξ) → ∀ μ : Fin 2,
      partialDeriv μ (fun y => h (L y) * Complex.exp ((Φ y : ℂ) * Complex.I))
        = fun y => ((L (Pi.single μ 1) : ℂ) * h' (L y)
            + Complex.I * (Φ (Pi.single μ 1) : ℂ) * h (L y))
          * Complex.exp ((Φ y : ℂ) * Complex.I) := by
    intro h h' hh μ
    funext y
    have dA : DifferentiableAt ℝ (fun z => h (L z)) y :=
      (hh (L y)).differentiableAt.comp y L.differentiableAt
    rw [partialDeriv_mul_exp_I dA Φ.differentiableAt, partialDeriv_comp_clm L (hh (L y)),
      partialDeriv_clm]
  have hL0 : L (Pi.single 0 1) = -v := by simp [hL, hX, hT]
  have hL1 : L (Pi.single 1 1) = 1 := by simp [hL, hX, hT]
  have hΦ0 : Φ (Pi.single 0 1) = -ω := by simp [hΦ, hX, hT]
  have hΦ1 : Φ (Pi.single 1 1) = k := by simp [hΦ, hX, hT]
  refine ⟨hħ, hm, hcd, fun x => ?_⟩
  set e := Complex.exp ((Φ x : ℂ) * Complex.I) with he
  have d0 : partialDeriv 0 (travellingWave f v k ω) x
      = (-v * f' (L x) - Complex.I * ω * f (L x)) * e := by
    rw [hψ, hD f f' hf]
    simp only [hL0, hΦ0, ← he]
    push_cast
    ring
  have d1 : partialDeriv 1 (travellingWave f v k ω)
      = fun y => (fun ξ => f' ξ + Complex.I * k * f ξ) (L y)
        * Complex.exp ((Φ y : ℂ) * Complex.I) := by
    rw [hψ, hD f f' hf]
    simp only [hL1, hΦ1, Complex.ofReal_one, one_mul]
  have d11 : spatialLaplacian (travellingWave f v k ω) x
      = (f'' (L x) + 2 * Complex.I * k * f' (L x) - k ^ 2 * f (L x)) * e := by
    have h2 : ∀ ξ, HasDerivAt (fun ξ => f' ξ + Complex.I * k * f ξ)
        (f'' ξ + Complex.I * k * f' ξ) ξ := fun ξ => (hf' ξ).add ((hf ξ).const_mul _)
    rw [spatialLaplacian, Fin.sum_univ_one, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, d1,
      hD _ _ h2]
    simp only [hL1, hΦ1, ← he, Complex.ofReal_one, one_mul]
    linear_combination (k : ℂ) ^ 2 * f (L x) * e * Complex.I_sq
  have hn : ‖travellingWave f v k ω x‖ = ‖f (L x)‖ := by
    rw [hψ]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [d0, d11, hn, show travellingWave f v k ω x = f (L x) * e from rfl, Pi.zero_apply, zero_add]
  linear_combination e * heq (L x)

/-! ### The dark soliton -/

/-- The **dark soliton** with the velocity `v` in a condensate of density `n₀`:
`√n₀ (γ tanh (γ m c (x - vt)/ħ) + i v/c) e^{-i g n₀ t/ħ}` with `c = √(g n₀/m)` and
`γ = √(1 - v²/c²)`. -/
noncomputable def darkSoliton (ħ m g n₀ v : ℝ) : (Fin 2 → ℝ) → ℂ :=
  let c := √(g * n₀ / m)
  let γ := √(1 - v ^ 2 / c ^ 2)
  travellingWave (fun ξ => √n₀ * ((γ * Real.tanh (ξ * (γ * m * c / ħ)) : ℝ)
    + Complex.I * (v / c : ℝ))) v 0 (g * n₀ / ħ)

/-- **The dark soliton solves the equation** of Gross and Pitaevskii if it is slower than sound. -/
theorem solvesGrossPitaevskii_darkSoliton (hħ : 0 < ħ) (hm : 0 < m) (hg : 0 < g) (hn : 0 < n₀)
    (hv : |v| ≤ √(g * n₀ / m)) :
    SolvesGrossPitaevskii (d := 1) ħ m g 0 (darkSoliton ħ m g n₀ v) := by
  set c := √(g * n₀ / m) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : g * n₀ = m * c ^ 2 := by
    rw [hc, Real.sq_sqrt (by positivity)]
    field_simp
  set β := v / c with hβ
  have hv2 : v = β * c := by
    rw [hβ]
    field_simp
  set γ := √(1 - v ^ 2 / c ^ 2) with hγ
  have hγ2 : γ ^ 2 = 1 - β ^ 2 := by
    have h1 : v ^ 2 / c ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [hγ, Real.sq_sqrt (by linarith), hβ, div_pow]
  set κ := γ * m * c / ħ with hκ
  set T : ℝ → ℝ := fun ξ => Real.tanh (ξ * κ) with hT
  have hTd : ∀ ξ, HasDerivAt (fun s => γ * T s) (γ * κ * (1 - T ξ ^ 2)) ξ := fun ξ =>
    hasDerivAt_tanh_mul γ κ ξ
  set f : ℝ → ℂ := fun ξ => √n₀ * ((γ * T ξ : ℝ) + Complex.I * β) with hf
  set f' : ℝ → ℂ := fun ξ => √n₀ * ((γ * κ * (1 - T ξ ^ 2) : ℝ) : ℂ) with hf'
  set f'' : ℝ → ℂ := fun ξ =>
    √n₀ * ((γ * κ * (-(2 * T ξ * (κ * (1 - T ξ ^ 2)))) : ℝ) : ℂ) with hf''
  have h1 : ∀ ξ, HasDerivAt f (f' ξ) ξ := fun ξ =>
    ((hTd ξ).ofReal_comp.add_const _).const_mul _
  have h2 : ∀ ξ, HasDerivAt f' (f'' ξ) ξ := by
    intro ξ
    have hT1 : HasDerivAt T (κ * (1 - T ξ ^ 2)) ξ := by
      simpa only [hT, one_mul] using hasDerivAt_tanh_mul 1 κ ξ
    have h := (((hT1.fun_pow 2).const_sub 1).const_mul (γ * κ)).ofReal_comp.const_mul (√n₀ : ℂ)
    refine h.congr_deriv ?_
    simp only [hf'']
    push_cast
    ring
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun ξ => ?_
    exact (show HasDerivAt T (κ * (1 - T ξ ^ 2)) ξ by
      simpa only [hT, one_mul] using hasDerivAt_tanh_mul 1 κ ξ).continuousAt
  have h3 : Continuous f'' := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul ?_))
    exact ((continuous_const.mul hTc).mul (continuous_const.mul
      (continuous_const.sub (hTc.pow 2)))).neg
  refine solvesGrossPitaevskii_travellingWave hħ hm h1 h2 h3 fun ξ => ?_
  have hnorm : ‖f ξ‖ ^ 2 = n₀ * ((γ * T ξ) ^ 2 + β ^ 2) := by
    rw [hf]
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hn.le, Complex.sq_norm, mul_comm Complex.I, Complex.normSq_add_mul_I]
  have hsn : (√n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hn).ne'
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hgc : (g : ℂ) * n₀ = m * c ^ 2 := by exact_mod_cast hc2
  have hγc : (γ : ℂ) ^ 2 = 1 - β ^ 2 := by exact_mod_cast hγ2
  have hvc : (v : ℂ) = β * c := by exact_mod_cast hv2
  rw [hnorm]
  clear_value β γ c T
  simp only [hf, hf', hf'', hκ, hvc]
  push_cast
  field_simp
  linear_combination
    (2 * Complex.I * m * β * c ^ 2 - 2 * Complex.I * m * β * γ ^ 2 * (T ξ : ℂ) ^ 2
      - 2 * Complex.I * m * β ^ 3 - 2 * Complex.I ^ 2 * m * γ * (T ξ : ℂ)
      - 2 * Complex.I ^ 3 * m * β - 2 * m * β ^ 2 * γ * (T ξ : ℂ) + 2 * m * c ^ 2 * γ * (T ξ : ℂ)
      - 2 * m * γ ^ 3 * (T ξ : ℂ) ^ 3
      - 2 * m * c ^ 2 * (γ * (T ξ : ℂ) + Complex.I * β)) * hgc
    - 2 * (m : ℂ) ^ 2 * c ^ 2 * (γ * (T ξ : ℂ) + Complex.I * β) * hγc
    - 2 * (m : ℂ) ^ 2 * c ^ 2 * (γ * (T ξ : ℂ) + Complex.I * β) * Complex.I_sq

/-- The density at the centre of the dark soliton is `n₀ v²/c²`: it vanishes for a soliton at
rest. -/
theorem norm_sq_darkSoliton_centre (hn : 0 ≤ n₀) (t : ℝ) :
    ‖darkSoliton ħ m g n₀ v ![t, v * t]‖ ^ 2 = n₀ * (v ^ 2 / √(g * n₀ / m) ^ 2) := by
  simp only [darkSoliton, travellingWave, Matrix.cons_val_one, Matrix.cons_val_zero, sub_self,
    zero_mul, Real.tanh_zero, mul_zero, Complex.ofReal_zero, zero_add, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I, one_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hn, Real.norm_eq_abs,
    sq_abs, div_pow]

/-! ### The bright soliton -/

/-- The **bright soliton** of amplitude `a` and velocity `v`:
`a sech (a √(m|g|) (x - vt)/ħ) e^{i (m v x - (m v²/2 - |g| a²/2) t)/ħ}`. -/
noncomputable def brightSoliton (ħ m g a v : ℝ) : (Fin 2 → ℝ) → ℂ :=
  travellingWave (fun ξ => (a * (Real.cosh (ξ * (a * √(m * |g|) / ħ)))⁻¹ : ℝ)) v (m * v / ħ)
    ((m * v ^ 2 / 2 - |g| * a ^ 2 / 2) / ħ)

/-- **The bright soliton solves the equation** of Gross and Pitaevskii with an attraction. -/
theorem solvesGrossPitaevskii_brightSoliton (hħ : 0 < ħ) (hm : 0 < m) (hg : g < 0) :
    SolvesGrossPitaevskii (d := 1) ħ m g 0 (brightSoliton ħ m g a v) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = a * √(m * |g|) / ħ := ⟨_, rfl⟩
  have hκ2 : ħ ^ 2 * κ ^ 2 = -(m * g * a ^ 2) := by
    have h : √(m * |g|) ^ 2 = m * |g| := Real.sq_sqrt (by positivity)
    rw [hκ, div_pow, mul_pow, h, abs_of_neg hg]
    field_simp
  rw [brightSoliton, ← hκ]
  set C : ℝ → ℝ := fun ξ => Real.cosh (ξ * κ) with hC
  set S : ℝ → ℝ := fun ξ => Real.sinh (ξ * κ) with hS
  have hC0 : ∀ ξ, C ξ ≠ 0 := fun ξ => (Real.cosh_pos _).ne'
  have hx : ∀ ξ : ℝ, HasDerivAt (fun s : ℝ => s * κ) κ ξ := fun ξ => by
    simpa using (hasDerivAt_id ξ).mul_const κ
  have hCd : ∀ ξ, HasDerivAt C (S ξ * κ) ξ := fun ξ => (hx ξ).cosh
  have hSd : ∀ ξ, HasDerivAt S (C ξ * κ) ξ := fun ξ => (hx ξ).sinh
  have h1 : ∀ ξ, HasDerivAt (fun s => a * (C s)⁻¹) (-(a * κ * S ξ / C ξ ^ 2)) ξ := by
    intro ξ
    refine (((hCd ξ).fun_inv (hC0 ξ)).const_mul a).congr_deriv ?_
    ring
  have h2 : ∀ ξ, HasDerivAt (fun s => -(a * κ * S s / C s ^ 2))
      (a * κ ^ 2 * (C ξ)⁻¹ * (1 - 2 * (C ξ)⁻¹ ^ 2)) ξ := by
    intro ξ
    refine ((((hSd ξ).const_mul (a * κ)).fun_div ((hCd ξ).fun_pow 2)
      (pow_ne_zero 2 (hC0 ξ))).fun_neg).congr_deriv ?_
    have hsq : S ξ ^ 2 = C ξ ^ 2 - 1 := Real.sinh_sq _
    have := hC0 ξ
    field_simp
    push_cast
    linear_combination (2 * a * κ ^ 2 * C ξ) * hsq
  have hCc : Continuous C := Real.continuous_cosh.comp (continuous_id.mul continuous_const)
  have h3 : Continuous fun ξ => ((a * κ ^ 2 * (C ξ)⁻¹ * (1 - 2 * (C ξ)⁻¹ ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul (hCc.inv₀ hC0)).mul
      (continuous_const.sub (continuous_const.mul ((hCc.inv₀ hC0).pow 2))))
  refine solvesGrossPitaevskii_travellingWave hħ hm (fun ξ => (h1 ξ).ofReal_comp)
    (fun ξ => (h2 ξ).ofReal_comp) h3 fun ξ => ?_
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hC' : (C ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hC0 ξ)
  have hgc : (ħ : ℂ) ^ 2 * κ ^ 2 = -(m * g * a ^ 2) := by exact_mod_cast hκ2
  change Complex.I * ħ * (-v * ((-(a * κ * S ξ / C ξ ^ 2) : ℝ) : ℂ)
      - Complex.I * (((m * v ^ 2 / 2 - |g| * a ^ 2 / 2) / ħ : ℝ) : ℂ) * ((a * (C ξ)⁻¹ : ℝ) : ℂ))
    = -(ħ ^ 2 / (2 * m) : ℝ)
      * (((a * κ ^ 2 * (C ξ)⁻¹ * (1 - 2 * (C ξ)⁻¹ ^ 2) : ℝ) : ℂ)
        + 2 * Complex.I * ((m * v / ħ : ℝ) : ℂ) * ((-(a * κ * S ξ / C ξ ^ 2) : ℝ) : ℂ)
        - ((m * v / ħ : ℝ) : ℂ) ^ 2 * ((a * (C ξ)⁻¹ : ℝ) : ℂ))
      + (g * ‖((a * (C ξ)⁻¹ : ℝ) : ℂ)‖ ^ 2 : ℝ) * ((a * (C ξ)⁻¹ : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_neg hg]
  push_cast
  field_simp
  linear_combination (a : ℂ) * ((C ξ : ℂ) ^ 2 - 2) * hgc
    - (a : ℂ) * (C ξ : ℂ) ^ 2 * m * ((v : ℂ) ^ 2 * m + (a : ℂ) ^ 2 * g) * Complex.I_sq

/-- The bright soliton keeps its shape: `|ψ(t, x)| = |a| sech (κ (x - vt))`. -/
theorem norm_brightSoliton (ħ m g a v t x : ℝ) :
    ‖brightSoliton ħ m g a v ![t, x]‖
      = |a| * (Real.cosh ((x - v * t) * (a * √(m * |g|) / ħ)))⁻¹ := by
  simp only [brightSoliton, travellingWave, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (Real.cosh_pos _)]

end PhysicsMath.CondensedMatter.BoseCondensate
