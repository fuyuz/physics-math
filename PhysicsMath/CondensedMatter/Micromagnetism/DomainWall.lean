module

public import PhysicsMath.CondensedMatter.Micromagnetism.SphereProfile
public import PhysicsMath.Mathematics.LinearODENonvanishing
public import PhysicsMath.Mathematics.MonotoneLimitIntegral

/-!
# The domain wall of Bloch

A magnetization `m : ℝ → S²` that depends on one coordinate, with exchange energy and an easy axis
`e_z`: the energy per area is `E = ∫ A |m'|² + K (1 - m_z²)`. Every wall between `m_z = -1` and
`m_z = +1` has at least the energy `4√(AK)`, with equality exactly for

  `m = (cos φ₀ sech u, sin φ₀ sech u, tanh u)`, `u = (x - x₀)/Δ`, `Δ = √(A/K)`.

## Physical assumptions
The energy density (exchange and uniaxial anisotropy) is an input that describes the model.

Not covered: the demagnetizing field, walls that depend on more than one coordinate, and walls of
finite samples. For the motion of walls see `WallMotion.lean`, for chiral walls `ChiralWall.lean`.

## Main definitions
- `wallDensity A K m x`, `wallProfile Δ x₀ φ`

## Main results
- `four_mul_sqrt_le_wallEnergy`: `E ≥ 4√(AK)`
- `wallEnergy_eq_iff`: the walls of least energy
- `wallEnergy_wallProfile`

## References
- F. Bloch, *Zur Theorie des Austauschproblems und der Remanenzerscheinung der Ferromagnetika*,
  Z. Phys. **74**, 295 (1932)
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The energy density `A |m'|² + K (1 - m_z²)`. -/
noncomputable def wallDensity (A K : ℝ) (m : ℝ → Fin 3 → ℝ) (x : ℝ) : ℝ :=
  A * (deriv m x ⬝ᵥ deriv m x) + K * (1 - m x 2 ^ 2)

/-- The wall with the width `Δ`, the centre `x₀` and the azimuth `φ`. -/
noncomputable def wallProfile (Δ x₀ φ x : ℝ) : Fin 3 → ℝ := sphereProfile ((x - x₀) / Δ) φ

/-- A continuously differentiable wall: a field of unit vectors on the line that goes from
`m_z = -1` to `m_z = +1`. -/
structure IsWall (m : ℝ → Fin 3 → ℝ) : Prop where
  /-- The field is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 m
  /-- Its values are unit vectors. -/
  unit : ∀ x, m x ⬝ᵥ m x = 1
  /-- Far to the left it points along `-e_z`. -/
  tendsto_atBot : Tendsto (fun x => m x 2) atBot (𝓝 (-1))
  /-- Far to the right it points along `+e_z`. -/
  tendsto_atTop : Tendsto (fun x => m x 2) atTop (𝓝 1)

variable {A K : ℝ} {m : ℝ → Fin 3 → ℝ}

/-- `(1 - m_z²) |m'|² - m_z'² = (m_x m_y' - m_y m_x')²` for unit vectors `m ⊥ m'`. -/
private theorem wronskian_identity {p v : Fin 3 → ℝ} (h1 : p ⬝ᵥ p = 1) (h0 : p ⬝ᵥ v = 0) :
    (v ⬝ᵥ v) * (1 - p 2 ^ 2) - v 2 ^ 2 = (p 0 * v 1 - p 1 * v 0) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at h1 h0 ⊢
  linear_combination -(v 0 * v 0 + v 1 * v 1) * h1
    + (p 0 * v 0 + p 1 * v 1 + p 2 * v 2 - 2 * (p 2 * v 2)) * h0

private theorem IsWall.hasDerivAt (h : IsWall m) (x : ℝ) : HasDerivAt m (deriv m x) x :=
  (h.contDiff.differentiable one_ne_zero x).hasDerivAt

private theorem IsWall.hasDerivAt_z (h : IsWall m) (x : ℝ) :
    HasDerivAt (fun x => m x 2) (deriv m x 2) x :=
  hasDerivAt_pi.1 (h.hasDerivAt x) 2

private theorem IsWall.orthogonal (h : IsWall m) (x : ℝ) : m x ⬝ᵥ deriv m x = 0 :=
  dotProduct_eq_zero_of_hasDerivAt_unit (h.hasDerivAt x) h.unit

private theorem IsWall.one_sub_sq_nonneg (h : IsWall m) (x : ℝ) : 0 ≤ 1 - m x 2 ^ 2 := by
  have h1 := h.unit x
  simp only [dotProduct, Fin.sum_univ_three] at h1
  nlinarith [mul_self_nonneg (m x 0), mul_self_nonneg (m x 1)]

/-- The pointwise bound: `2√(AK) |m_z'|` is at most the energy density. -/
private theorem IsWall.pointwise (h : IsWall m) (hA : 0 ≤ A) (hK : 0 ≤ K) (x : ℝ) :
    wallDensity A K m x - 2 * √(A * K) * deriv m x 2
        = (√A * √(deriv m x ⬝ᵥ deriv m x) - √K * √(1 - m x 2 ^ 2)) ^ 2
          + 2 * √(A * K) * (√(deriv m x ⬝ᵥ deriv m x) * √(1 - m x 2 ^ 2) - deriv m x 2) ∧
      |deriv m x 2| ≤ √(deriv m x ⬝ᵥ deriv m x) * √(1 - m x 2 ^ 2) := by
  have hv : 0 ≤ deriv m x ⬝ᵥ deriv m x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs := h.one_sub_sq_nonneg x
  constructor
  · rw [wallDensity, sqrt_mul hA]
    have h1 := sq_sqrt hA
    have h2 := sq_sqrt hK
    have h3 := sq_sqrt hv
    have h4 := sq_sqrt hs
    linear_combination (-(√(deriv m x ⬝ᵥ deriv m x)) ^ 2) * h1 - A * h3
      - (√(1 - m x 2 ^ 2)) ^ 2 * h2 - K * h4
  · rw [← sqrt_mul hv]
    refine abs_le_sqrt ?_
    have := wronskian_identity (h.unit x) (h.orthogonal x)
    nlinarith [sq_nonneg (m x 0 * deriv m x 1 - m x 1 * deriv m x 0)]

private theorem IsWall.integrable_deriv_z (h : IsWall m) (hA : 0 < A) (hK : 0 < K)
    (hE : Integrable (wallDensity A K m)) : Integrable fun x => deriv m x 2 := by
  have hc : 0 < 2 * √(A * K) := mul_pos two_pos (sqrt_pos.2 (mul_pos hA hK))
  refine (hE.div_const (2 * √(A * K))).mono'
    ((continuous_apply 2).comp (h.contDiff.continuous_deriv le_rfl)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  obtain ⟨h1, h2⟩ := h.pointwise hA.le hK.le x
  have h3 := neg_le_abs (deriv m x 2)
  have h4 : 0 ≤ wallDensity A K m x + 2 * √(A * K) * deriv m x 2 ∧
      0 ≤ wallDensity A K m x - 2 * √(A * K) * deriv m x 2 := by
    have h5 := h2.trans' (le_abs_self _)
    have h6 := h2.trans' (neg_le_abs _)
    have h7 := sq_nonneg (√A * √(deriv m x ⬝ᵥ deriv m x) - √K * √(1 - m x 2 ^ 2))
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hc.le (show 0 ≤ √(deriv m x ⬝ᵥ deriv m x) * √(1 - m x 2 ^ 2)
        + deriv m x 2 by linarith)]
    · nlinarith [mul_nonneg hc.le (show 0 ≤ √(deriv m x ⬝ᵥ deriv m x) * √(1 - m x 2 ^ 2)
        - deriv m x 2 by linarith)]
  rw [Real.norm_eq_abs, le_div_iff₀ hc, ← abs_of_pos hc, ← abs_mul, abs_le]
  constructor <;> nlinarith [h4.1, h4.2]

private theorem IsWall.integral_deriv_z (h : IsWall m) (hA : 0 < A) (hK : 0 < K)
    (hE : Integrable (wallDensity A K m)) : ∫ x, deriv m x 2 = 2 := by
  rw [integral_of_hasDerivAt_of_tendsto h.hasDerivAt_z (h.integrable_deriv_z hA hK hE)
    h.tendsto_atBot h.tendsto_atTop]
  norm_num

/-- **A wall costs at least `4√(AK)`.** -/
theorem four_mul_sqrt_le_wallEnergy (h : IsWall m) (hA : 0 < A) (hK : 0 < K)
    (hE : Integrable (wallDensity A K m)) : 4 * √(A * K) ≤ ∫ x, wallDensity A K m x := by
  have h1 : ∫ x, 2 * √(A * K) * deriv m x 2 ≤ ∫ x, wallDensity A K m x := by
    refine integral_mono ((h.integrable_deriv_z hA hK hE).const_mul _) hE fun x => ?_
    obtain ⟨h2, h3⟩ := h.pointwise hA.le hK.le x
    have h4 := h3.trans' (le_abs_self _)
    have h5 : 0 ≤ 2 * √(A * K) * (√(deriv m x ⬝ᵥ deriv m x) * √(1 - m x 2 ^ 2)
        - deriv m x 2) := mul_nonneg (by positivity) (sub_nonneg.2 h4)
    have h6 := sq_nonneg (√A * √(deriv m x ⬝ᵥ deriv m x) - √K * √(1 - m x 2 ^ 2))
    linarith
  rw [integral_const_mul, h.integral_deriv_z hA hK hE] at h1
  linarith

/-! ### The profile of least energy -/

theorem hasDerivAt_wallProfile (Δ x₀ φ x : ℝ) :
    HasDerivAt (wallProfile Δ x₀ φ) (Δ⁻¹ • sphereProfileDu ((x - x₀) / Δ) φ) x := by
  have hu : HasDerivAt (fun x => (x - x₀) / Δ) Δ⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const x₀).div_const Δ
  have h := hasDerivAt_sphereProfile hu (hasDerivAt_const x φ)
  rw [zero_smul, add_zero] at h
  exact h

theorem wallDensity_wallProfile (A K Δ x₀ φ x : ℝ) :
    wallDensity A K (wallProfile Δ x₀ φ) x = (A / Δ ^ 2 + K) / cosh ((x - x₀) / Δ) ^ 2 := by
  have hc := (cosh_pos ((x - x₀) / Δ)).ne'
  have h1 : sphereProfileDu ((x - x₀) / Δ) φ ⬝ᵥ sphereProfileDu ((x - x₀) / Δ) φ
      = 1 / cosh ((x - x₀) / Δ) ^ 2 := by
    simp only [sphereProfileDu, dotProduct, Fin.sum_univ_three, cons_val, tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination sinh ((x - x₀) / Δ) ^ 2 * sin_sq_add_cos_sq φ
      - cosh_sq_sub_sinh_sq ((x - x₀) / Δ)
  have h2 : 1 - wallProfile Δ x₀ φ x 2 ^ 2 = 1 / cosh ((x - x₀) / Δ) ^ 2 :=
    one_sub_tanh_sq _
  rw [wallDensity, (hasDerivAt_wallProfile Δ x₀ φ x).deriv, smul_dotProduct, dotProduct_smul,
    h1, h2, smul_eq_mul, smul_eq_mul]
  ring

private theorem contDiff_wallProfile (Δ x₀ φ : ℝ) : ContDiff ℝ 1 (wallProfile Δ x₀ φ) := by
  have hu : ContDiff ℝ 1 fun x : ℝ => (x - x₀) / Δ := by fun_prop
  have hc : ∀ x : ℝ, cosh ((x - x₀) / Δ) ≠ 0 := fun x => (cosh_pos _).ne'
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [wallProfile, sphereProfile, Fin.reduceFinMk, cons_val]
  · exact contDiff_const.div hu.cosh hc
  · exact contDiff_const.div hu.cosh hc
  · simp only [tanh_eq_sinh_div_cosh]
    exact hu.sinh.div hu.cosh hc

theorem isWall_wallProfile {Δ : ℝ} (hΔ : 0 < Δ) (x₀ φ : ℝ) : IsWall (wallProfile Δ x₀ φ) := by
  have h1 : Tendsto (fun x : ℝ => (x - x₀) / Δ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-x₀) tendsto_id).atTop_div_const hΔ
  have h2 : Tendsto (fun x : ℝ => (x - x₀) / Δ) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (-x₀) tendsto_id).atBot_div_const hΔ
  exact ⟨contDiff_wallProfile Δ x₀ φ, fun x => sphereProfile_dotProduct_self _ _,
    tendsto_tanh_atBot.comp h2, tendsto_tanh_atTop.comp h1⟩

/-- `∫ sech²((x - x₀)/Δ) dx = 2Δ`, and the integrand is integrable. -/
private theorem integral_sech_sq {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : ℝ) :
    Integrable (fun x => 1 / cosh ((x - x₀) / Δ) ^ 2) ∧
      ∫ x, 1 / cosh ((x - x₀) / Δ) ^ 2 = 2 * Δ := by
  have hd : ∀ x, HasDerivAt (fun x => Δ * Real.tanh ((x - x₀) / Δ))
      (1 / cosh ((x - x₀) / Δ) ^ 2) x := fun x => by
    have hu : HasDerivAt (fun x => (x - x₀) / Δ) (1 / Δ) x :=
      ((hasDerivAt_id x).sub_const x₀).div_const Δ
    refine (((hasDerivAt_tanh _).comp x hu).const_mul Δ).congr_deriv ?_
    field_simp
  have hc : Continuous fun x : ℝ => 1 / cosh ((x - x₀) / Δ) ^ 2 :=
    continuous_const.div (by fun_prop) fun x => pow_ne_zero 2 (cosh_pos _).ne'
  have h0 : ∀ x : ℝ, 0 ≤ 1 / cosh ((x - x₀) / Δ) ^ 2 := fun x => by positivity
  have h := isWall_wallProfile hΔ x₀ 0
  have hbot := (h.tendsto_atBot).const_mul Δ
  have htop := (h.tendsto_atTop).const_mul Δ
  refine ⟨integrable_of_hasDerivAt_of_nonneg_of_tendsto hd hc h0 hbot htop, ?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto hd hc h0 hbot htop]
  ring

/-- **The energy of the profile** with the width `√(A/K)` is `4√(AK)`. -/
theorem wallEnergy_wallProfile (hA : 0 < A) (hK : 0 < K) (x₀ φ : ℝ) :
    Integrable (wallDensity A K (wallProfile √(A / K) x₀ φ)) ∧
      ∫ x, wallDensity A K (wallProfile √(A / K) x₀ φ) x = 4 * √(A * K) := by
  have hΔ : 0 < √(A / K) := sqrt_pos.2 (div_pos hA hK)
  obtain ⟨hi, hv⟩ := integral_sech_sq hΔ x₀
  have e : wallDensity A K (wallProfile √(A / K) x₀ φ)
      = fun x => 2 * K * (1 / cosh ((x - x₀) / √(A / K)) ^ 2) := by
    funext x
    rw [wallDensity_wallProfile, sq_sqrt (div_pos hA hK).le]
    field_simp
    ring
  refine ⟨e ▸ hi.const_mul _, ?_⟩
  have h1 : K * √(A / K) = √(A * K) := by
    conv_lhs => lhs; rw [← sqrt_sq hK.le]
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  rw [e, integral_const_mul, hv]
  linear_combination 4 * h1

/-- A wall of least energy satisfies `m_z' = (1 - m_z²)/Δ` and `m_x m_y' = m_y m_x'`. -/
private theorem IsWall.first_order (h : IsWall m) (hA : 0 < A) (hK : 0 < K)
    (hE : Integrable (wallDensity A K m)) (hmin : ∫ x, wallDensity A K m x = 4 * √(A * K))
    (x : ℝ) : deriv m x 2 = (1 - m x 2 ^ 2) / √(A / K) ∧
      m x 0 * deriv m x 1 = m x 1 * deriv m x 0 := by
  have hc : 0 < 2 * √(A * K) := mul_pos two_pos (sqrt_pos.2 (mul_pos hA hK))
  set f : ℝ → ℝ := fun x => wallDensity A K m x - 2 * √(A * K) * deriv m x 2 with hf
  have hfi : Integrable f := hE.sub ((h.integrable_deriv_z hA hK hE).const_mul _)
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    obtain ⟨h2, h3⟩ := h.pointwise hA.le hK.le x
    rw [hf]
    simp only
    rw [h2]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hc.le (sub_nonneg.2 (h3.trans' (le_abs_self _))))
  have hfc : Continuous f := by
    have h1 : Continuous (deriv m) := h.contDiff.continuous_deriv le_rfl
    have h2 := h.contDiff.continuous
    rw [hf]
    unfold wallDensity dotProduct
    fun_prop
  have hint : ∫ x, f x = 0 := by
    rw [hf, integral_sub hE ((h.integrable_deriv_z hA hK hE).const_mul _), integral_const_mul,
      h.integral_deriv_z hA hK hE, hmin]
    ring
  have hzero : f x = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg hf0 hfi).1 hint
    exact congrFun (Measure.eq_of_ae_eq hae hfc continuous_const) x
  obtain ⟨h2, h3⟩ := h.pointwise hA.le hK.le x
  have h4 := h3.trans' (le_abs_self _)
  rw [hf] at hzero
  simp only at hzero
  rw [h2, add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hc.le (sub_nonneg.2 h4)),
    sq_eq_zero_iff, sub_eq_zero, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero] at hzero
  obtain ⟨ha, hb⟩ := hzero
  set n := √(deriv m x ⬝ᵥ deriv m x) with hn
  set s := √(1 - m x 2 ^ 2) with hs
  have hs2 : s ^ 2 = 1 - m x 2 ^ 2 := sq_sqrt (h.one_sub_sq_nonneg x)
  have hn2 : n ^ 2 = deriv m x ⬝ᵥ deriv m x :=
    sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hsA : 0 < √A := sqrt_pos.2 hA
  have hsK : 0 < √K := sqrt_pos.2 hK
  have hn' : n = s / √(A / K) := by
    rw [sqrt_div hA.le]
    field_simp
    linear_combination ha
  refine ⟨by rw [← hb, hn', ← hs2]; ring, ?_⟩
  have h5 := wronskian_identity (h.unit x) (h.orthogonal x)
  rw [← hn2, ← hs2, ← hb] at h5
  have h6 : (m x 0 * deriv m x 1 - m x 1 * deriv m x 0) ^ 2 = 0 := by
    rw [← h5]
    ring
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 h6)

/-- **The walls of least energy** `4√(AK)` are exactly the profiles
`(cos φ sech u, sin φ sech u, tanh u)` with `u = (x - x₀)/√(A/K)`. -/
theorem wallEnergy_eq_iff (h : IsWall m) (hA : 0 < A) (hK : 0 < K)
    (hE : Integrable (wallDensity A K m)) :
    ∫ x, wallDensity A K m x = 4 * √(A * K) ↔ ∃ x₀ φ, m = wallProfile √(A / K) x₀ φ := by
  refine ⟨fun hmin => ?_, ?_⟩
  swap
  · rintro ⟨x₀, φ, rfl⟩
    exact (wallEnergy_wallProfile hA hK x₀ φ).2
  set Δ := √(A / K) with hΔd
  have hΔ : 0 < Δ := sqrt_pos.2 (div_pos hA hK)
  have h1 := h.first_order hA hK hE hmin
  have hzc : Continuous fun x => m x 2 := (continuous_apply 2).comp h.contDiff.continuous
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, m x₀ 2 = 0 := by
    obtain ⟨a, ha⟩ := (h.tendsto_atBot.eventually_lt_const (show (-1 : ℝ) < 0 by norm_num)).exists
    obtain ⟨b, hb⟩ := (h.tendsto_atTop.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)).exists
    exact mem_range_of_exists_le_of_exists_ge hzc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hu : ∀ x, HasDerivAt (fun x => (x - x₀) / Δ) (1 / Δ) x := fun x =>
    ((hasDerivAt_id x).sub_const x₀).div_const Δ
  -- the third component is `tanh`
  have hz : ∀ x, m x 2 = Real.tanh ((x - x₀) / Δ) := by
    set d : ℝ → ℝ := fun x => m x 2 - Real.tanh ((x - x₀) / Δ) with hd
    set c : ℝ → ℝ := fun x => -(m x 2 + Real.tanh ((x - x₀) / Δ)) / Δ with hc
    have hcc : Continuous c := by
      have h2 : Continuous fun x => Real.tanh ((x - x₀) / Δ) :=
        continuous_tanh.comp (by fun_prop)
      exact (hzc.add h2).neg.div_const Δ
    have hdd : ∀ x, HasDerivAt d (c x * d x) x := fun x => by
      refine ((h.hasDerivAt_z x).sub
        ((hasDerivAt_tanh_one_sub_sq _).comp x (hu x))).congr_deriv ?_
      rw [(h1 x).1]
      simp only [hc, hd]
      ring
    have h0 : ∀ x, d x = 0 := fun x => by
      by_contra hx
      refine ne_zero_of_hasDerivAt_mul (s := univ) isOpen_univ convex_univ hcc.continuousOn
        (fun x _ => hdd x) (mem_univ x) (mem_univ x₀) hx ?_
      simp [hd, hx₀]
    exact fun x => sub_eq_zero.1 (h0 x)
  -- the horizontal components are multiples of `sech`
  have hconst : ∀ i : Fin 3, i ≠ 2 → ∀ x, m x i * cosh ((x - x₀) / Δ) = m x₀ i := by
    intro i hi x
    have hd : ∀ x, HasDerivAt (fun x => m x i * cosh ((x - x₀) / Δ)) 0 x := fun x => by
      refine ((hasDerivAt_pi.1 (h.hasDerivAt x) i).mul (hu x).cosh).congr_deriv ?_
      have hch := (cosh_pos ((x - x₀) / Δ)).ne'
      have hs : 0 < 1 - m x 2 ^ 2 := by
        rw [hz, one_sub_tanh_sq]
        positivity
      have h2 := h.orthogonal x
      have h3 := h.unit x
      simp only [dotProduct, Fin.sum_univ_three] at h2 h3
      obtain ⟨h4, h5⟩ := h1 x
      have key : deriv m x i = -(m x 2 * m x i) / Δ := by
        have h6 : deriv m x i * (1 - m x 2 ^ 2)
            = -(m x 2 * m x i) / Δ * (1 - m x 2 ^ 2) := by
          have h7 : deriv m x i * (1 - m x 2 ^ 2) = -(m x 2 * m x i * deriv m x 2) := by
            have h8 : i = 0 ∨ i = 1 := by omega
            rcases h8 with rfl | rfl
            · linear_combination (-(deriv m x 0)) * h3 + m x 0 * h2 - m x 1 * h5
            · linear_combination (-(deriv m x 1)) * h3 + m x 1 * h2 + m x 0 * h5
          rw [h7, h4]
          ring
        exact mul_right_cancel₀ hs.ne' h6
      have h9 : sinh ((x - x₀) / Δ) = m x 2 * cosh ((x - x₀) / Δ) := by
        rw [hz, tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hch]
      rw [key, h9]
      ring
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
      x x₀
    simpa using this
  obtain ⟨φ, hφ⟩ := eq_sphereProfile_of_unit (h.unit x₀) (u := 0) (by rw [hx₀, Real.tanh_zero])
  refine ⟨x₀, φ, funext fun x => funext fun i => ?_⟩
  have hch := (cosh_pos ((x - x₀) / Δ)).ne'
  fin_cases i <;> simp only [wallProfile, sphereProfile, Fin.reduceFinMk, cons_val]
  · rw [eq_div_iff hch, hconst 0 (by decide), hφ]
    simp [sphereProfile]
  · rw [eq_div_iff hch, hconst 1 (by decide), hφ]
    simp [sphereProfile]
  · exact hz x

end PhysicsMath.CondensedMatter.Micromagnetism
