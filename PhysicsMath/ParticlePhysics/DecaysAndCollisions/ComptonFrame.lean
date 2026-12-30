module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonSquare

/-!
# Compton scattering in the centre of momentum frame

The squared amplitude as a function of the momentum `p` of the outgoing photon in the centre of
momentum frame, of length `r` at the cosine `z` with the incoming one, and its integral over `z`
on the energy shell, written with the angle in the rest frame of the electron. Algebra and
calculus for `ComptonCrossSection.lean`; nothing is assumed about nature beyond the amplitude.

## Main definitions
- `comptonY`, `comptonDensity`, `kleinNishinaIntegrand`

## Main results
- `comptonDensity_integral`: the angular integral on the energy shell

## References
- O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen
  relativistischen Quantendynamik von Dirac*, Z. Phys. **52**, 853 (1929)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Set Real PhysicsMath.Mathematics

/-- The integrand of the distribution, `r² (r + 1/r - (1 - c²))` with `r = 1/(1 + X (1 - c))`
and `X = ω/m`. -/
noncomputable def kleinNishinaIntegrand (X c : ℝ) : ℝ :=
  ((1 + X * (1 - c))⁻¹) ^ 2
    * ((1 + X * (1 - c))⁻¹ + (1 + X * (1 - c)) - (1 - c ^ 2))

/-! ### The kinematics in the centre of momentum frame

`x = p·k`, `q` the momentum of the photon and `E` the energy of the electron. -/

/-- The value of `p·k'` at which `comptonCos m x (p·k') = c`. -/
noncomputable def comptonY (m x c : ℝ) : ℝ := (1 / x + (1 - c) / m ^ 2)⁻¹

/-- The squared amplitude over `4 |p| E_{p}` for a final photon of momentum of length `r` at the
cosine `z` with the initial one, with `p·k'` and `r` bounded from below. -/
noncomputable def comptonDensity (e m x q E r₀ r z : ℝ) : ℝ :=
  comptonPoly e m x (max (r * (E + q * z)) (comptonY m x (-1))) (q * r * (1 - z))
    (E * shellEnergy m r - q * r * z) (q * shellEnergy m r + q * r * z)
    (r * shellEnergy m r + r ^ 2) / (4 * max r r₀ * shellEnergy m r)

variable {e m x q E r₀ : ℝ}

theorem comptonY_den (hm : 0 < m) (hx : 0 < x) {c : ℝ} (hc : c ≤ 1) :
    0 < 1 / x + (1 - c) / m ^ 2 :=
  add_pos_of_pos_of_nonneg (one_div_pos.2 hx)
    (div_nonneg (sub_nonneg.2 hc) (pow_pos hm 2).le)

theorem comptonY_pos (hm : 0 < m) (hx : 0 < x) {c : ℝ} (hc : c ≤ 1) :
    0 < comptonY m x c :=
  inv_pos.2 (comptonY_den hm hx hc)

theorem comptonY_mono (hm : 0 < m) (hx : 0 < x) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    comptonY m x a ≤ comptonY m x b :=
  inv_anti₀ (comptonY_den hm hx hb)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))

theorem continuous_comptonDensity (hm : 0 < m) (hx : 0 < x) (hr₀ : 0 < r₀) :
    Continuous (Function.uncurry (comptonDensity e m x q E r₀)) := by
  have hy₀ : 0 < comptonY m x (-1) := comptonY_pos hm hx (by norm_num)
  have hshell : ∀ r, shellEnergy m r ≠ 0 := fun r =>
    (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))).ne'
  have hinv : Continuous fun v : ℝ × ℝ =>
      (2 * max (v.1 * (E + q * v.2)) (comptonY m x (-1)))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun v =>
      mul_ne_zero two_ne_zero (hy₀.trans_le (le_max_right _ _)).ne'
  have hnum : Continuous fun v : ℝ × ℝ => comptonPoly e m x
      (max (v.1 * (E + q * v.2)) (comptonY m x (-1))) (q * v.1 * (1 - v.2))
      (E * shellEnergy m v.1 - q * v.1 * v.2) (q * shellEnergy m v.1 + q * v.1 * v.2)
      (v.1 * shellEnergy m v.1 + v.1 ^ 2) := by
    simp only [comptonPoly]
    fun_prop
  refine hnum.div (by fun_prop) fun v => ?_
  exact mul_ne_zero (mul_ne_zero four_ne_zero (hr₀.trans_le (le_max_right _ _)).ne') (hshell _)

/-- The angular integral of the density on the energy shell, in terms of the angle in the rest
frame of the electron. -/
theorem comptonDensity_integral {ω c₁ c₂ : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hxω : x = m * ω) (h1 : -1 ≤ c₁) (h12 : c₁ ≤ c₂) (h2 : c₂ ≤ 1) (hq : 0 < q)
    (hE : E = shellEnergy m q) (hqE : q * (E + q) = x) (hr₀ : r₀ ≤ q) :
    ∫ z in (comptonY m x c₁ / q - E) / q..(comptonY m x c₂ / q - E) / q,
        comptonDensity e m x q E r₀ q z
      = e ^ 4 * x ^ 2 / (2 * q ^ 3 * E * m ^ 2)
        * ∫ c in c₁..c₂, kleinNishinaIntegrand (ω / m) c := by
  have hx : 0 < x := hxω ▸ mul_pos hm hω
  have hE0 : 0 < E := hE ▸ shellEnergy_pos m hq
  have hE2 : E ^ 2 = q ^ 2 + m ^ 2 := by rw [hE, shellEnergy_sq]
  set Y := comptonY m x with hY
  set ζ : ℝ → ℝ := fun c => (Y c / q - E) / q with hζ
  have hm1 : ∀ c ∈ uIcc c₁ c₂, -1 ≤ c ∧ c ≤ 1 := fun c hc => by
    rw [uIcc_of_le h12] at hc
    exact ⟨h1.trans hc.1, hc.2.trans h2⟩
  have hsub : ∫ z in ζ c₁..ζ c₂, comptonDensity e m x q E r₀ q z
      = ∫ c in c₁..c₂, comptonDensity e m x q E r₀ q (ζ c) * (Y c ^ 2 / m ^ 2 / q ^ 2) := by
    refine (intervalIntegral.integral_comp_mul_deriv (f := ζ)
      (f' := fun c => Y c ^ 2 / m ^ 2 / q ^ 2) (g := comptonDensity e m x q E r₀ q) ?_ ?_
      ?_).symm
    · intro c hc
      have h3 : HasDerivAt (fun c => 1 / x + (1 - c) / m ^ 2) (-1 / m ^ 2) c :=
        (((hasDerivAt_id' c).const_sub 1).div_const _).const_add _
      have h4 := ((h3.fun_inv (comptonY_den hm hx (hm1 c hc).2).ne').div_const q
        |>.sub_const E).div_const q
      refine h4.congr_deriv ?_
      simp only [hY, comptonY, inv_pow]
      ring
    · have h3 : ContinuousOn Y (uIcc c₁ c₂) :=
        ContinuousOn.inv₀ (by fun_prop) fun c hc => (comptonY_den hm hx (hm1 c hc).2).ne'
      exact ((h3.pow 2).div_const _).div_const _
    · have hr₀' : 0 < max q r₀ := hq.trans_le (le_max_left _ _)
      have hy₀ : 0 < comptonY m x (-1) := comptonY_pos hm hx (by norm_num)
      have hinv : Continuous fun z : ℝ => (2 * max (q * (E + q * z)) (comptonY m x (-1)))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun z =>
          mul_ne_zero two_ne_zero (hy₀.trans_le (le_max_right _ _)).ne'
      unfold comptonDensity comptonPoly
      fun_prop
  rw [hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun c hc => ?_
  obtain ⟨hcl, hcu⟩ := hm1 c hc
  have hyc : q * (E + q * ζ c) = Y c := by
    simp only [hζ]
    field_simp
    ring
  have hyl : comptonY m x (-1) ≤ Y c := comptonY_mono hm hx hcl hcu
  have hYc : Y c ≠ 0 := (comptonY_pos hm hx hcu).ne'
  have hWq : comptonDensity e m x q E r₀ q (ζ c)
      = comptonPoly e m x (Y c) (x - Y c) (m ^ 2 + x - Y c) (Y c) x / (4 * q * E) := by
    have e1 : q * q * (1 - ζ c) = x - Y c := by linear_combination hqE - hyc
    have e2 : E * E - q * q * ζ c = m ^ 2 + x - Y c := by linear_combination hE2 + hqE - hyc
    have e3 : q * E + q * q * ζ c = Y c := by linear_combination hyc
    have e4 : q * E + q ^ 2 = x := by linear_combination hqE
    simp only [comptonDensity, ← hE]
    rw [hyc, max_eq_left hyl, max_eq_left hr₀, e1, e2, e3, e4]
  have hcY : c = 1 - m ^ 2 * (1 / Y c - 1 / x) := by
    have := hm.ne'
    simp only [hY, comptonY, one_div, inv_inv]
    field_simp
    ring
  have hX : (1 + ω / m * (1 - c))⁻¹ = Y c / x := by
    have h3 : 1 + ω / m * (1 - c) = x * (1 / x + (1 - c) / m ^ 2) := by
      have := hm.ne'
      have := hω.ne'
      rw [hxω]
      field_simp
    rw [h3, mul_inv]
    simp only [hY, comptonY]
    ring
  have hK : kleinNishinaIntegrand (ω / m) c
      = (Y c / x) ^ 2 * (Y c / x + x / Y c - (1 - c ^ 2)) := by
    have h3 : 1 + ω / m * (1 - c) = x / Y c := by rw [← inv_inv (1 + _), hX, inv_div]
    rw [kleinNishinaIntegrand, hX, h3]
  have hbr : Y c / x + x / Y c + 2 * m ^ 2 * (1 / x - 1 / Y c)
      + m ^ 4 * (1 / x - 1 / Y c) ^ 2 = Y c / x + x / Y c - (1 - c ^ 2) := by
    have h3 : m ^ 2 * (1 / x - 1 / Y c) = c - 1 := by linear_combination -hcY
    linear_combination (2 + m ^ 2 * (1 / x - 1 / Y c) + (c - 1)) * h3
  rw [hWq, comptonPoly_onShell e m hx.ne' hYc, hbr, hK]
  have := hq.ne'
  have := hm.ne'
  have := hx.ne'
  have := hE0.ne'
  field_simp
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
