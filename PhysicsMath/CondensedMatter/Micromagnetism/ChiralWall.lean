module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.MonotoneLimitIntegral
public import PhysicsMath.Mathematics.Tanhc

/-!
# Chiral domain walls and the spiral

A magnetization `m = (sin θ, 0, cos θ)` on a line with exchange, easy axis and the interaction of
Dzyaloshinskii and Moriya has the energy `∫ A θ'² + K sin² θ - D θ'`. A wall with
`θ(∞) - θ(-∞) = π` has at least the energy `4√(AK) - πD`, which is attained. For
`|D| < 4√(AK)/π` no configuration with `θ(±∞)` in `πℤ` has less energy than the uniform state; for
`D > 4√(AK)/π` walls lower the energy without limit. Without anisotropy the density
`A θ'² - D θ'` is smallest for the spiral `θ' = D/2A` of period `4πA/D`.

## Physical assumptions
The energy density (exchange, anisotropy, interaction of Dzyaloshinskii and Moriya) is an input
that describes the model, and so is the restriction of `m` to a plane. The finiteness of the energy
is stated for the exchange and anisotropy part, together with the integrability of `θ'`, so that
the chiral term `-D ∫ θ'` is an absolutely convergent integral.

Not covered: the ground state for `D > 4√(AK)/π` (a periodic soliton lattice), and fields that
leave the plane.

## Main definitions
- `planarDensity A K θ x`, `chiralDensity A K D θ x`, `IsPlanarField A K θ a b`, `wallAngle Δ x`

## Main results
- `chiralWall_le_energy`, `energy_wallAngle`
- `chiralEnergy_nonneg`: the uniform state is the lowest for weak interaction
- `exists_chiralEnergy_lt`: walls lower the energy without limit for strong interaction
- `spiral_le_density`, `spiralDensity_eq_iff`, `periodic_spiral`

## References
- I. Dzyaloshinsky, *A thermodynamic theory of "weak" ferromagnetism of antiferromagnetics*,
  J. Phys. Chem. Solids **4**, 241 (1958)
- T. Moriya, *Anisotropic Superexchange Interaction and Weak Ferromagnetism*, Phys. Rev. **120**,
  91 (1960)
-/

@[expose] public section

open Real MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The density `A θ'² + K sin² θ` of exchange and anisotropy. -/
noncomputable def planarDensity (A K : ℝ) (θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  A * deriv θ x ^ 2 + K * sin (θ x) ^ 2

/-- The density `A θ'² + K sin² θ - D θ'` with the interaction of Dzyaloshinskii and Moriya. -/
noncomputable def chiralDensity (A K D : ℝ) (θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  planarDensity A K θ x - D * deriv θ x

/-- A continuously differentiable angle of finite energy with the limits `a` and `b`. -/
structure IsPlanarField (A K : ℝ) (θ : ℝ → ℝ) (a b : ℝ) : Prop where
  /-- The angle is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 θ
  /-- The energy of exchange and anisotropy is finite. -/
  integrable : Integrable (planarDensity A K θ)
  /-- The derivative is integrable. -/
  integrable_deriv : Integrable (deriv θ)
  /-- The limit far to the left. -/
  tendsto_atBot : Tendsto θ atBot (𝓝 a)
  /-- The limit far to the right. -/
  tendsto_atTop : Tendsto θ atTop (𝓝 b)

variable {A K D a b : ℝ} {θ : ℝ → ℝ}

private theorem IsPlanarField.hasDerivAt (h : IsPlanarField A K θ a b) (x : ℝ) :
    HasDerivAt θ (deriv θ x) x :=
  (h.contDiff.differentiable one_ne_zero x).hasDerivAt

theorem IsPlanarField.integrable_chiralDensity (h : IsPlanarField A K θ a b) (D : ℝ) :
    Integrable (chiralDensity A K D θ) :=
  h.integrable.sub (h.integrable_deriv.const_mul D)

/-- The energy is the exchange and anisotropy energy minus `D (θ(∞) - θ(-∞))`. -/
theorem IsPlanarField.integral_chiralDensity (h : IsPlanarField A K θ a b) (D : ℝ) :
    ∫ x, chiralDensity A K D θ x = (∫ x, planarDensity A K θ x) - D * (b - a) := by
  unfold chiralDensity
  rw [integral_sub h.integrable (h.integrable_deriv.const_mul D), integral_const_mul,
    integral_of_hasDerivAt_of_tendsto h.hasDerivAt h.integrable_deriv h.tendsto_atBot
      h.tendsto_atTop]

/-- The limits of an angle of finite energy are multiples of `π`. -/
theorem IsPlanarField.sin_limits (h : IsPlanarField A K θ a b) (hA : 0 ≤ A) (hK : 0 < K) :
    sin a = 0 ∧ sin b = 0 := by
  have hs : Integrable fun x => sin (θ x) ^ 2 := by
    refine (h.integrable.div_const K).mono'
      ((continuous_sin.comp h.contDiff.continuous).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ hK, planarDensity]
    nlinarith [mul_nonneg hA (sq_nonneg (deriv θ x))]
  have key : ∀ (l : Filter ℝ) [l.NeBot] [TendstoIxxClass Icc l l]
      [IsMeasurablyGenerated l] (c : ℝ), (∀ s ∈ l, volume s = ⊤) → Tendsto θ l (𝓝 c) →
      sin c = 0 := fun l _ _ _ c hl hc => by
    have h1 : Tendsto (fun x => sin (θ x) ^ 2) l (𝓝 (sin c ^ 2)) :=
      ((continuous_sin.tendsto c).comp hc).pow 2
    exact sq_eq_zero_iff.1 ((hs.integrableAtFilter l).eq_zero_of_tendsto hl h1)
  refine ⟨key atBot a (fun s hs => ?_) h.tendsto_atBot,
    key atTop b (fun s hs => ?_) h.tendsto_atTop⟩
  · obtain ⟨c, hc⟩ := mem_atBot_sets.1 hs
    exact measure_mono_top (fun x hx => hc x hx) volume_Iic
  · obtain ⟨c, hc⟩ := mem_atTop_sets.1 hs
    exact measure_mono_top (fun x hx => hc x hx) volume_Ici

/-- The primitive `∫₀^t |sin|`. -/
private noncomputable def absSinPrimitive (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, |sin s|

/-- **The bound**: `2√(AK) |∫_{θ(-∞)}^{θ(∞)} |sin|| ≤ ∫ (A θ'² + K sin² θ)`. -/
private theorem IsPlanarField.le_planarEnergy (h : IsPlanarField A K θ a b) (hA : 0 < A)
    (hK : 0 < K) : 2 * √(A * K) * |(∫ s in a..b, |sin s|)| ≤ ∫ x, planarDensity A K θ x := by
  have hc : Continuous fun s => |sin s| := continuous_sin.abs
  have hG : ∀ t, HasDerivAt absSinPrimitive |sin t| t := fun t =>
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hcomp : ∀ x, HasDerivAt (fun x => absSinPrimitive (θ x)) (|sin (θ x)| * deriv θ x) x :=
    fun x => (hG (θ x)).comp x (h.hasDerivAt x)
  have hi : Integrable fun x => |sin (θ x)| * deriv θ x := by
    refine h.integrable_deriv.norm.mono' (((hc.comp h.contDiff.continuous).mul
      (h.contDiff.continuous_deriv le_rfl)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  have hcont : Continuous absSinPrimitive :=
    continuous_iff_continuousAt.2 fun t => (hG t).continuousAt
  have hint := integral_of_hasDerivAt_of_tendsto hcomp hi
    ((hcont.tendsto a).comp h.tendsto_atBot) ((hcont.tendsto b).comp h.tendsto_atTop)
  have e : absSinPrimitive b - absSinPrimitive a = ∫ s in a..b, |sin s| :=
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  rw [← e, ← hint, ← Real.norm_eq_abs]
  have hsq : 0 < 2 * √(A * K) := mul_pos two_pos (sqrt_pos.2 (mul_pos hA hK))
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hsq.le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hi.norm.const_mul _) h.integrable fun x => ?_
  rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs, planarDensity,
    sqrt_mul hA.le]
  have h1 := sq_sqrt hA.le
  have h2 := sq_sqrt hK.le
  have h3 := sq_nonneg (√A * |deriv θ x| - √K * |sin (θ x)|)
  have h4 := sq_abs (deriv θ x)
  have h5 := sq_abs (sin (θ x))
  have e2 : (√A * |deriv θ x| - √K * |sin (θ x)|) ^ 2 = A * deriv θ x ^ 2
      + K * sin (θ x) ^ 2 - 2 * (√A * √K) * (|sin (θ x)| * |deriv θ x|) := by
    linear_combination |deriv θ x| ^ 2 * h1 + |sin (θ x)| ^ 2 * h2 + A * h4 + K * h5
  linarith

private theorem integral_abs_sin_int (k n : ℤ) :
    ∫ s in (k * π)..(k * π + n * π), |sin s| = 2 * n := by
  have hp : Function.Periodic (fun s => |sin s|) π := fun s => by
    simp only [sin_add_pi, abs_neg]
  have h1 : ∫ s in (0 : ℝ)..π, |sin s| = 2 := by
    have e : EqOn (fun s => |sin s|) sin (uIcc 0 π) := fun s hs => by
      rw [uIcc_of_le pi_pos.le] at hs
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
    rw [intervalIntegral.integral_congr e, integral_sin]
    norm_num
  have h2 := hp.intervalIntegral_add_zsmul_eq n (k * π)
  have h3 := hp.intervalIntegral_add_eq (k * π) 0
  rw [zero_add, h1] at h3
  rw [zsmul_eq_mul, zsmul_eq_mul] at h2
  rw [h2 fun _ _ => continuous_sin.abs.intervalIntegrable _ _, h3]
  ring

/-- An angle of finite energy that turns by `nπ` costs at least `4√(AK) |n|`. -/
theorem IsPlanarField.four_mul_sqrt_le (h : IsPlanarField A K θ a b) (hA : 0 < A) (hK : 0 < K)
    {n : ℤ} (hn : b - a = n * π) : 4 * √(A * K) * |(n : ℝ)| ≤ ∫ x, planarDensity A K θ x := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (h.sin_limits hA.le hK).1
  have hb : b = k * π + n * π := by linear_combination hn - hk
  have h1 := h.le_planarEnergy hA hK
  rw [← hk, hb, integral_abs_sin_int, abs_mul, abs_two] at h1
  linarith

/-- **A chiral wall costs at least `4√(AK) - πD`.** -/
theorem chiralWall_le_energy (h : IsPlanarField A K θ a b) (hA : 0 < A) (hK : 0 < K) (D : ℝ)
    (hab : b - a = π) : 4 * √(A * K) - π * D ≤ ∫ x, chiralDensity A K D θ x := by
  have h1 := h.four_mul_sqrt_le hA hK (n := 1) (by rw [hab, Int.cast_one, one_mul])
  rw [Int.cast_one, abs_one, mul_one] at h1
  rw [h.integral_chiralDensity, hab]
  linear_combination h1

/-- **The uniform state is the lowest** for `|D| < 4√(AK)/π`: no angle of finite energy whose
limits are multiples of `π` has negative energy. -/
theorem chiralEnergy_nonneg (h : IsPlanarField A K θ a b) (hA : 0 < A) (hK : 0 < K)
    (hD : |D| ≤ 4 * √(A * K) / π) : 0 ≤ ∫ x, chiralDensity A K D θ x := by
  obtain ⟨hsa, hsb⟩ := h.sin_limits hA.le hK
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsa
  obtain ⟨l, hl⟩ := sin_eq_zero_iff.1 hsb
  have hn : b - a = (l - k : ℤ) * π := by
    push_cast
    linear_combination hk - hl
  have h1 := h.four_mul_sqrt_le hA hK hn
  have h2 : D * (b - a) ≤ 4 * √(A * K) * |((l - k : ℤ) : ℝ)| := by
    refine (le_abs_self _).trans ?_
    rw [hn, abs_mul, abs_mul, abs_of_pos pi_pos]
    have h3 := mul_le_mul_of_nonneg_right ((le_div_iff₀ pi_pos).1 hD)
      (abs_nonneg ((l - k : ℤ) : ℝ))
    linear_combination h3
  rw [h.integral_chiralDensity]
  linarith

/-- The uniform state has the energy zero. -/
theorem chiralEnergy_uniform (A K D : ℝ) : ∫ x, chiralDensity A K D (fun _ => 0) x = 0 := by
  have e : chiralDensity A K D (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [chiralDensity, planarDensity]
  rw [e, integral_zero]

/-! ### The wall that attains the bound -/

/-- The angle `2 arctan e^{x/Δ}` of a wall of width `Δ`. -/
noncomputable def wallAngle (Δ x : ℝ) : ℝ := 2 * arctan (exp (x / Δ))

theorem hasDerivAt_wallAngle (Δ x : ℝ) :
    HasDerivAt (wallAngle Δ) ((cosh (x / Δ))⁻¹ / Δ) x := by
  have hu : HasDerivAt (fun x => x / Δ) (1 / Δ) x := (hasDerivAt_id x).div_const Δ
  refine (hu.exp.arctan.const_mul 2).congr_deriv ?_
  have h1 : (0 : ℝ) < 1 + exp (x / Δ) ^ 2 := by positivity
  rw [cosh_eq, exp_neg]
  have h2 := (exp_pos (x / Δ)).ne'
  field_simp
  ring

theorem sin_wallAngle (Δ x : ℝ) : sin (wallAngle Δ x) = (cosh (x / Δ))⁻¹ := by
  rw [wallAngle, sin_two_mul, sin_arctan, cos_arctan, cosh_eq, exp_neg]
  set e := exp (x / Δ) with he
  have h0 : 0 < e := exp_pos _
  have h1 : (0 : ℝ) < 1 + e ^ 2 := by positivity
  have h2 := sq_sqrt h1.le
  have h3 := (sqrt_pos.2 h1).ne'
  field_simp
  linear_combination -h2

private theorem continuous_wallRate (Δ : ℝ) : Continuous fun x : ℝ => (cosh (x / Δ))⁻¹ / Δ :=
  ((continuous_cosh.comp (continuous_id.div_const Δ)).inv₀ fun _ => (cosh_pos _).ne').div_const Δ

theorem tendsto_wallAngle {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (wallAngle Δ) atBot (𝓝 0) ∧ Tendsto (wallAngle Δ) atTop (𝓝 π) := by
  constructor
  · have h := tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hΔ (r := Δ))
    have h2 := ((continuous_arctan.tendsto 0).comp h).const_mul 2
    rw [arctan_zero, mul_zero] at h2
    exact h2
  · have h := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hΔ (r := Δ))
    have h2 := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h).const_mul 2
    have e : 2 * (π / 2) = π := by ring
    rw [e] at h2
    exact h2

/-- `sech(x/Δ)` is integrable. -/
private theorem integrable_sech {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable fun x : ℝ => (cosh (x / Δ))⁻¹ := by
  have h : Integrable fun x : ℝ => (cosh (x / Δ))⁻¹ / Δ :=
    integrable_of_hasDerivAt_of_nonneg_of_tendsto (hasDerivAt_wallAngle Δ)
      (continuous_wallRate Δ)
      (fun x => div_nonneg (inv_nonneg.2 (cosh_pos _).le) hΔ.le) (tendsto_wallAngle hΔ).1
      (tendsto_wallAngle hΔ).2
  refine (h.const_mul Δ).congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp

private theorem integrable_sech_mul {Δ : ℝ} (hΔ : 0 < Δ) (c d : ℝ) :
    Integrable fun x : ℝ => (cosh ((x - c) / Δ))⁻¹ * (cosh ((x - d) / Δ))⁻¹ := by
  refine ((integrable_sech hΔ).comp_sub_right c).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
  · exact ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne').mul
      ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne')
  · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (cosh_pos _).le)
      (inv_nonneg.2 (cosh_pos _).le))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (cosh_pos _).le)
      (inv_le_one_of_one_le₀ (one_le_cosh _))

private theorem integral_sech_sq_eq {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) :
    ∫ x : ℝ, (cosh ((x - c) / Δ))⁻¹ * (cosh ((x - c) / Δ))⁻¹ = 2 * Δ := by
  rw [integral_sub_right_eq_self (fun x : ℝ => (cosh (x / Δ))⁻¹ * (cosh (x / Δ))⁻¹) c]
  have hd : ∀ x, HasDerivAt (fun x => Δ * Real.tanh (x / Δ))
      ((cosh (x / Δ))⁻¹ * (cosh (x / Δ))⁻¹) x := fun x => by
    have hu : HasDerivAt (fun x => x / Δ) (1 / Δ) x := (hasDerivAt_id x).div_const Δ
    refine (((hasDerivAt_tanh _).comp x hu).const_mul Δ).congr_deriv ?_
    field_simp
  have hc : Continuous fun x : ℝ => (cosh (x / Δ))⁻¹ * (cosh (x / Δ))⁻¹ := by
    have h : Continuous fun x : ℝ => (cosh (x / Δ))⁻¹ :=
      (continuous_cosh.comp (continuous_id.div_const Δ)).inv₀ fun _ => (cosh_pos _).ne'
    exact h.mul h
  have hbot := ((tendsto_tanh_atBot.comp
    (tendsto_id.atBot_div_const hΔ (r := Δ))).const_mul Δ)
  have htop := ((tendsto_tanh_atTop.comp
    (tendsto_id.atTop_div_const hΔ (r := Δ))).const_mul Δ)
  rw [integral_eq_sub_of_hasDerivAt_of_nonneg_of_tendsto hd hc
    (fun x => mul_self_nonneg _) hbot htop]
  ring

/-- The overlap of two walls vanishes as they move apart. -/
private theorem tendsto_integral_overlap {Δ : ℝ} (hΔ : 0 < Δ) {j k : ℝ} (hjk : j ≠ k) :
    Tendsto (fun L => ∫ x : ℝ, (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹)
      atTop (𝓝 0) := by
  have e : ∀ L, ∫ x : ℝ, (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹
      = ∫ x : ℝ, (cosh (x / Δ))⁻¹ * (cosh ((x + (j - k) * L) / Δ))⁻¹ := fun L => by
    rw [← integral_add_right_eq_self
      (fun x : ℝ => (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹) (j * L)]
    congr 1 with x
    rw [add_sub_cancel_right]
    congr 3
    ring
  simp only [e]
  have h0 : Tendsto (fun y : ℝ => (cosh y)⁻¹) (Bornology.cobounded ℝ) (𝓝 0) := by
    refine Tendsto.inv_tendsto_atTop ?_
    rw [← comap_norm_atTop, ]
    refine tendsto_atTop_mono (fun y => ?_) (tendsto_exp_atTop.comp tendsto_comap
      |>.atTop_div_const two_pos)
    rw [Function.comp_apply, cosh_eq, Real.norm_eq_abs]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      linarith [exp_pos (-y)]
    · rw [abs_of_nonpos h]
      linarith [exp_pos y]
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
    (F := fun L x => (cosh (x / Δ))⁻¹ * (cosh ((x + (j - k) * L) / Δ))⁻¹)
    (f := fun _ => 0) (fun x => (cosh (x / Δ))⁻¹)
    (Eventually.of_forall fun L => ?_) (Eventually.of_forall fun L =>
      Eventually.of_forall fun x => ?_) (integrable_sech hΔ) (Eventually.of_forall fun x => ?_)
  · simpa using h
  · refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne').mul
      ((continuous_cosh.comp (by fun_prop)).inv₀ fun _ => (cosh_pos _).ne')
  · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 (cosh_pos _).le)
      (inv_nonneg.2 (cosh_pos _).le))]
    exact mul_le_of_le_one_right (inv_nonneg.2 (cosh_pos _).le)
      (inv_le_one_of_one_le₀ (one_le_cosh _))
  · have h1 : Tendsto (fun L => (x + (j - k) * L) / Δ) atTop (Bornology.cobounded ℝ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      have h2 : Tendsto (fun L => |(j - k) / Δ| * L - |x / Δ|) atTop atTop :=
        tendsto_atTop_add_const_right atTop _
          (tendsto_id.const_mul_atTop (abs_pos.2 (div_ne_zero (sub_ne_zero.2 hjk) hΔ.ne')))
      refine tendsto_atTop_mono' atTop ?_ h2
      filter_upwards [eventually_ge_atTop 0] with L hL
      have e2 : (x + (j - k) * L) / Δ = (j - k) / Δ * L - -(x / Δ) := by ring
      rw [Real.norm_eq_abs, e2]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
      rw [abs_neg, abs_mul, abs_of_nonneg hL]
    simpa using (h0.comp h1).const_mul (cosh (x / Δ))⁻¹

/-- `n` walls of width `Δ` at the distances `L`. -/
private noncomputable def wallTrain (Δ L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, wallAngle Δ (x - k * L)

private theorem hasDerivAt_wallTrain (Δ L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wallTrain Δ L n)
      (∑ k ∈ Finset.range n, (cosh ((x - k * L) / Δ))⁻¹ / Δ) x :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_wallAngle Δ _).comp_sub_const x (k * L)

private theorem abs_sin_sum_le (s : Finset ℕ) (f : ℕ → ℝ) :
    |sin (∑ k ∈ s, f k)| ≤ ∑ k ∈ s, |sin (f k)| := by
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, sin_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ih

/-- The train of walls has finite energy, at most `2K ∫ (∑ sech)²`. -/
private theorem wallTrain_spec {Δ : ℝ} (hΔ : 0 < Δ) (hK : 0 < K) (hAΔ : A / Δ ^ 2 = K)
    (hA : 0 ≤ A) (L : ℝ) (n : ℕ) :
    IsPlanarField A K (wallTrain Δ L n) 0 (n * π) ∧
      ∫ x, planarDensity A K (wallTrain Δ L n) x
        ≤ 2 * K * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          ∫ x : ℝ, (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹ := by
  set S : ℝ → ℝ := fun x => ∑ k ∈ Finset.range n, (cosh ((x - k * L) / Δ))⁻¹ with hS
  have hd : deriv (wallTrain Δ L n) = fun x => S x / Δ := by
    funext x
    rw [(hasDerivAt_wallTrain Δ L n x).deriv, hS, Finset.sum_div]
  have hsum : ∀ x, S x ^ 2 = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹ := fun x => by
    rw [sq, hS, Finset.sum_mul_sum]
  have hint : ∀ j ∈ Finset.range n, Integrable fun x : ℝ => ∑ k ∈ Finset.range n,
      (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹ := fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_sech_mul hΔ _ _
  have hSi : Integrable fun x => 2 * K * S x ^ 2 := by
    simp only [hsum]
    exact (integrable_finsetSum _ hint).const_mul _
  have hle : ∀ x, planarDensity A K (wallTrain Δ L n) x ≤ 2 * K * S x ^ 2 := fun x => by
    have h1 : |sin (wallTrain Δ L n x)| ≤ S x := by
      refine (abs_sin_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [sin_wallAngle, abs_of_nonneg (inv_nonneg.2 (cosh_pos _).le)]
    have h2 : sin (wallTrain Δ L n x) ^ 2 ≤ S x ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : A * (S x / Δ) ^ 2 = K * S x ^ 2 := by
      rw [← hAΔ]
      ring
    rw [planarDensity, hd]
    simp only
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left h2 hK.le]
  have hcd : ContDiff ℝ 1 (wallTrain Δ L n) := by
    refine contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_wallTrain Δ L n x).differentiableAt, ?_⟩
    rw [hd]
    exact (continuous_finsetSum _ fun k _ => (continuous_cosh.comp (by fun_prop)).inv₀
      fun _ => (cosh_pos _).ne').div_const Δ
  have hpi : Integrable (planarDensity A K (wallTrain Δ L n)) := by
    refine hSi.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun x => ?_)
    · have h1 := hcd.continuous_deriv le_rfl
      have h2 := hcd.continuous
      unfold planarDensity
      fun_prop
    · rw [Real.norm_of_nonneg]
      · exact hle x
      · unfold planarDensity
        positivity
  refine ⟨⟨hcd, hpi, ?_, ?_, ?_⟩, ?_⟩
  · rw [hd]
    simp only [hS]
    exact (integrable_finsetSum (Finset.range n) fun (k : ℕ) _ =>
      (integrable_sech hΔ).comp_sub_right (k * L)).div_const Δ
  · have h : Tendsto (wallTrain Δ L n) atBot (𝓝 (∑ _k ∈ Finset.range n, (0 : ℝ))) :=
      tendsto_finsetSum _ fun k _ => (tendsto_wallAngle hΔ).1.comp
        (tendsto_atBot_add_const_right atBot (-(k * L)) tendsto_id)
    rwa [Finset.sum_const_zero] at h
  · have h : Tendsto (wallTrain Δ L n) atTop (𝓝 (∑ _k ∈ Finset.range n, π)) :=
      tendsto_finsetSum _ fun k _ => (tendsto_wallAngle hΔ).2.comp
        (tendsto_atTop_add_const_right atTop (-(k * L)) tendsto_id)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  · refine (integral_mono hpi hSi hle).trans_eq ?_
    simp only [hsum]
    rw [integral_const_mul, integral_finsetSum _ hint]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      integral_finsetSum _ fun k _ => integrable_sech_mul hΔ _ _

private theorem div_sq_width (hA : 0 < A) (hK : 0 < K) :
    A / √(A / K) ^ 2 = K ∧ K * √(A / K) = √(A * K) := by
  refine ⟨?_, ?_⟩
  · rw [sq_sqrt (div_pos hA hK).le]
    field_simp
  · conv_lhs => lhs; rw [← sqrt_sq hK.le]
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp

/-- **The bound is attained**: the wall `2 arctan e^{x/√(A/K)}` has the energy `4√(AK) - πD`. -/
theorem energy_wallAngle (hA : 0 < A) (hK : 0 < K) (D : ℝ) :
    IsPlanarField A K (wallAngle √(A / K)) 0 π ∧
      ∫ x, chiralDensity A K D (wallAngle √(A / K)) x = 4 * √(A * K) - π * D := by
  have hΔ : 0 < √(A / K) := sqrt_pos.2 (div_pos hA hK)
  obtain ⟨h1, h2⟩ := div_sq_width hA hK
  have h := wallTrain_spec (A := A) (K := K) hΔ hK h1 hA.le 0 1
  have e : wallTrain √(A / K) 0 1 = wallAngle √(A / K) := by
    funext x
    simp [wallTrain]
  rw [e, Nat.cast_one, one_mul] at h
  obtain ⟨hf, hle⟩ := h
  refine ⟨hf, le_antisymm ?_ (chiralWall_le_energy hf hA hK D (sub_zero π))⟩
  rw [hf.integral_chiralDensity, sub_zero]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero] at hle
  rw [integral_sech_sq_eq hΔ] at hle
  linear_combination hle + 4 * h2

/-- **For strong interaction walls lower the energy without limit**: if `D > 4√(AK)/π`, there are
angles of finite energy, with limits in `πℤ`, of arbitrarily low energy. -/
theorem exists_chiralEnergy_lt (hA : 0 < A) (hK : 0 < K) (hD : 4 * √(A * K) / π < D) (C : ℝ) :
    ∃ (θ : ℝ → ℝ) (n : ℕ), IsPlanarField A K θ 0 (n * π) ∧
      ∫ x, chiralDensity A K D θ x < C := by
  have hΔ : 0 < √(A / K) := sqrt_pos.2 (div_pos hA hK)
  obtain ⟨h1, h2⟩ := div_sq_width hA hK
  have hgap : 0 < D * π - 4 * √(A * K) := sub_pos.2 ((div_lt_iff₀ pi_pos).1 hD)
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - C) / (D * π - 4 * √(A * K)))
  rw [div_lt_iff₀ hgap] at hn
  -- the energy of the train tends to that of separate walls
  set Δ := √(A / K) with hΔd
  have hlim : Tendsto (fun L => 2 * K * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        ∫ x : ℝ, (cosh ((x - j * L) / Δ))⁻¹ * (cosh ((x - k * L) / Δ))⁻¹) atTop
      (𝓝 (2 * K * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        if j = k then 2 * Δ else 0)) := by
    refine (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_).const_mul _
    split_ifs with hjk
    · rw [hjk]
      simp only [integral_sech_sq_eq hΔ]
      exact tendsto_const_nhds
    · exact tendsto_integral_overlap hΔ (Nat.cast_injective.ne hjk)
  have hval : 2 * K * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (if j = k then 2 * Δ else 0) = n * (4 * √(A * K)) := by
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.1 hj), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    linear_combination 4 * (n : ℝ) * h2
  rw [hval] at hlim
  obtain ⟨L, hL⟩ := (hlim.eventually_lt_const (lt_add_one _)).exists
  obtain ⟨hf, hle⟩ := wallTrain_spec (A := A) (K := K) hΔ hK h1 hA.le L n
  refine ⟨_, n, hf, ?_⟩
  rw [hf.integral_chiralDensity, sub_zero]
  linear_combination hle + hL + hn

/-! ### Without anisotropy: the spiral -/

/-- **Without anisotropy** `A θ'² - D θ' ≥ -D²/4A`. -/
theorem spiral_le_density (hA : 0 < A) (D : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    -(D ^ 2 / (4 * A)) ≤ chiralDensity A 0 D θ x := by
  have e : chiralDensity A 0 D θ x + D ^ 2 / (4 * A) = A * (deriv θ x - D / (2 * A)) ^ 2 := by
    rw [chiralDensity, planarDensity]
    field_simp
    ring
  have : 0 ≤ A * (deriv θ x - D / (2 * A)) ^ 2 := by positivity
  linarith

/-- Equality holds exactly for `θ' = D/2A`. -/
theorem spiralDensity_eq_iff (hA : 0 < A) (D : ℝ) (θ : ℝ → ℝ) (x : ℝ) :
    chiralDensity A 0 D θ x = -(D ^ 2 / (4 * A)) ↔ deriv θ x = D / (2 * A) := by
  have e : chiralDensity A 0 D θ x - -(D ^ 2 / (4 * A))
      = A * (deriv θ x - D / (2 * A)) ^ 2 := by
    rw [chiralDensity, planarDensity]
    field_simp
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hA.ne', sq_eq_zero_iff, sub_eq_zero]

/-- **The spiral** `θ = Dx/2A` has the lowest density everywhere, and its sine and cosine have the
period `4πA/D`. -/
theorem periodic_spiral (hA : 0 < A) (hD : D ≠ 0) :
    (∀ x, chiralDensity A 0 D (fun x => D / (2 * A) * x) x = -(D ^ 2 / (4 * A))) ∧
      Function.Periodic (fun x => sin (D / (2 * A) * x)) (4 * π * A / D) ∧
      Function.Periodic (fun x => cos (D / (2 * A) * x)) (4 * π * A / D) := by
  have e : ∀ x, D / (2 * A) * (x + 4 * π * A / D) = D / (2 * A) * x + 2 * π := fun x => by
    field_simp
    ring
  refine ⟨fun x => (spiralDensity_eq_iff hA D _ x).2 ?_, fun x => ?_, fun x => ?_⟩
  · simp
  · simp only [e, sin_add_two_pi]
  · simp only [e, cos_add_two_pi]

end PhysicsMath.CondensedMatter.Micromagnetism
